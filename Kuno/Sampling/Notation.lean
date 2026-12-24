import Kuno.Sampling.Syntax
import Lean.Elab.Command

/-!
# Named sampling programs

`kuno sampler` elaborates to an ordinary `Sampling.Program`. Only the
declaration uses custom syntax. The generated definitions remain usable
from Lean, including the shape and the individual slot and buffer indices.
-/

namespace Kuno.Sampling
open Lean Elab Command

declare_syntax_cat kunoExpr
syntax:max ident : kunoExpr
syntax:max num : kunoExpr
syntax:max "(" kunoExpr ")" : kunoExpr
-- A tuple assignment on the following line starts a new command.
syntax:max ident colGt "(" kunoExpr ")" : kunoExpr
syntax:65 kunoExpr:65 " + " kunoExpr:66 : kunoExpr
syntax:65 kunoExpr:65 " - " kunoExpr:66 : kunoExpr
syntax:60 kunoExpr:60 " >>> " num : kunoExpr
syntax:55 kunoExpr:55 " &&& " kunoExpr:56 : kunoExpr
syntax:50 kunoExpr:51 " < " kunoExpr:51 : kunoExpr
syntax:50 kunoExpr:51 " ≤ " kunoExpr:51 : kunoExpr
syntax:50 kunoExpr:51 " > " kunoExpr:51 : kunoExpr
syntax:50 kunoExpr:51 " ≥ " kunoExpr:51 : kunoExpr
syntax:50 kunoExpr:51 " = " kunoExpr:51 : kunoExpr
syntax:50 kunoExpr:51 " != " kunoExpr:51 : kunoExpr
syntax:40 "!" kunoExpr:40 : kunoExpr
syntax:35 kunoExpr:35 " && " kunoExpr:36 : kunoExpr

declare_syntax_cat kunoStmt
syntax kunoBlock := colGt sepBy1IndentSemicolon(kunoStmt)
syntax kunoNeed := &"or " &"need " ident "(" kunoExpr,* ")"
syntax ident " ← " &"uniform" "(" kunoExpr ")" (kunoNeed)? : kunoStmt
syntax ident " ← " &"word" (kunoNeed)? : kunoStmt
syntax ident " ← " ident "[" kunoExpr "]" : kunoStmt
syntax ident "[" kunoExpr "]" " := " kunoExpr : kunoStmt
syntax ident " := " kunoExpr : kunoStmt
syntax "(" ident "," ident ")" " := " ident "(" kunoExpr "," kunoExpr ")" : kunoStmt
syntax "if " kunoExpr " then " kunoBlock (colGe "else " kunoBlock)? : kunoStmt
syntax "while " kunoExpr " do " kunoBlock : kunoStmt
syntax "return " ident "(" kunoExpr,* ")" : kunoStmt

syntax kunoArg := "(" ident+ " : " ident ")"
syntax kunoExit := ident "(" ident,* ")"
syntax kunoLocals := withPosition(&"var " (colGt ident)+)
scoped syntax (name := samplerDecl) (docComment)? "kuno " &"sampler " ident kunoArg*
  &"given " num &"returns " kunoExit,+ (&"requests " kunoExit,+)?
  (&"scratch " num)? "where" (colGt kunoLocals)* kunoBlock : command

namespace Notation

private abbrev ExprStx := TSyntax `kunoExpr
private abbrev Block := TSyntax ``kunoBlock
private abbrev Signature := List (String × Nat)
private abbrev Live := List Name

private structure Frame where
  name : Ident
  width : Nat
  args : Nat
  slots : Array Ident
  buffers : Array (Ident × Lang.Access)
  results : Signature
  requests : Signature

private def fieldName (id : Ident) : CommandElabM String := do
  let name := id.getId.eraseMacroScopes
  unless name.isAtomic do throwErrorAt id "expected a simple name"
  return name.getString!

private def signature (xs : Array (TSyntax ``kunoExit)) : CommandElabM Signature := do
  let mut out := []
  for clause in xs do
    let `(kunoExit| $tag:ident($fields:ident,*)) := clause | throwUnsupportedSyntax
    let label ← fieldName tag
    if (out.lookup label).isSome then throwErrorAt tag "duplicate tag '{tag}'"
    for t in fields.getElems do
      unless t.getId == `Word do throwErrorAt t "result and checkpoint fields must be Word"
    out := (label, fields.getElems.size) :: out
  return out.reverse

private def frame (name : Ident) (width : NumLit) (args : Array (TSyntax ``kunoArg))
    (vars : Array (TSyntax ``kunoLocals)) (results requests : Signature) :
    CommandElabM Frame := do
  if width.getNat == 0 then throwErrorAt width "word width must be positive"
  let mut slots := #[]
  let mut buffers := #[]
  let mut seen := []
  let fresh := fun (names : List String) (x : Ident) => do
    let key ← fieldName x
    if names.contains key then throwErrorAt x "duplicate sampler variable '{x}'"
    return key :: names
  for arg in args do
    let `(kunoArg| ($ids:ident* : $t:ident)) := arg | throwUnsupportedSyntax
    for id in ids do
      seen ← fresh seen id
      match t.getId with
      | `Word => slots := slots.push id
      | `RWBuffer => buffers := buffers.push (id, Lang.Access.rw)
      | `ROBuffer => buffers := buffers.push (id, Lang.Access.ro)
      | _ => throwErrorAt t "expected Word, ROBuffer or RWBuffer"
  let n := slots.size
  for v in vars do
    let `(kunoLocals| var $ids:ident*) := v | throwUnsupportedSyntax
    for id in ids do seen ← fresh seen id
    slots := slots ++ ids
  return ⟨name, width.getNat, n, slots, buffers, results, requests⟩

private def Frame.ref (f : Frame) (group : Name) (x : Ident) : Ident :=
  mkIdentFrom x (f.name.getId ++ group ++ x.getId)

private def Frame.slot (f : Frame) (x : Ident) : CommandElabM Ident := do
  unless f.slots.any (·.getId == x.getId) do throwErrorAt x "unknown word variable '{x}'"
  return f.ref `slots x

private def Frame.buffer (f : Frame) (x : Ident) (write := false) : CommandElabM Ident := do
  let some (_, mode) := f.buffers.find? (·.1.getId == x.getId)
    | throwErrorAt x "unknown buffer '{x}'"
  if write && mode == .ro then throwErrorAt x "cannot write to read-only buffer '{x}'"
  return f.ref `buffers x

private partial def unparen (e : ExprStx) : ExprStx :=
  match e with
  | `(kunoExpr| ($a)) => unparen a
  | _ => e

private partial def word (f : Frame) (live : Live) (e : ExprStx) : CommandElabM Term := do
  let go := word f live
  match unparen e with
  | `(kunoExpr| $n:num) =>
    if n.getNat.log2 ≥ f.width then
      throwErrorAt n "literal {n} does not fit in {f.width} bits"
    `(.lit $n:num)
  | `(kunoExpr| $x:ident) =>
    let slot ← f.slot x
    unless live.contains x.getId do throwErrorAt x "'{x}' may be uninitialized here"
    `(.slot $slot)
  | `(kunoExpr| $fn:ident($arg)) =>
    if fn.getId == `uniform then throwErrorAt fn "write a draw as 'x ← uniform(n)'"
    unless fn.getId == `len do throwErrorAt fn "expected len(buffer) in a word expression"
    let `(kunoExpr| $x:ident) := arg | throwErrorAt arg "expected a buffer name"
    `(.len $(← f.buffer x))
  | `(kunoExpr| $a + $b) => `(.add $(← go a) $(← go b))
  | `(kunoExpr| $a - $b) => `(.sub $(← go a) $(← go b))
  | `(kunoExpr| $a &&& $b) => `(.mask $(← go a) $(← go b))
  | `(kunoExpr| $a >>> $n:num) =>
    if n.getNat ≥ f.width then throwErrorAt n "shift must be below {f.width}"
    `(.shr $(← go a) ⟨$n:num, by decide⟩)
  | _ => throwErrorAt e "expected a word expression"

private partial def test (f : Frame) (live : Live) (e : ExprStx) : CommandElabM Term := do
  let val := word f live
  match unparen e with
  | `(kunoExpr| $a < $b) => `(.lt $(← val a) $(← val b))
  | `(kunoExpr| $a > $b) => `(.lt $(← val b) $(← val a))
  | `(kunoExpr| $a ≤ $b) => `(.neg (.lt $(← val b) $(← val a)))
  | `(kunoExpr| $a ≥ $b) => `(.neg (.lt $(← val a) $(← val b)))
  | `(kunoExpr| $a = $b) => `(.eq $(← val a) $(← val b))
  | `(kunoExpr| $a != $b) => `(.neg (.eq $(← val a) $(← val b)))
  | `(kunoExpr| ! $a) => `(.neg $(← test f live a))
  | `(kunoExpr| $a && $b) => `(.both $(← test f live a) $(← test f live b))
  | _ => throwErrorAt e "expected a comparison or boolean test"

private def fields (f : Frame) (live : Live) (sig : Signature) (kind : String)
    (tag : Ident) (args : Array ExprStx) : CommandElabM (Term × Term) := do
  let label ← fieldName tag
  let some n := sig.lookup label | throwErrorAt tag "undeclared {kind} '{tag}'"
  unless args.size == n do
    let unit := if n == 1 then "field" else "fields"
    throwErrorAt tag "{kind} '{tag}' expects {n} {unit}, got {args.size}"
  let es ← args.mapM (word f live)
  return (quote label, ← `([$es,*]))

private def onEmpty (f : Frame) (live : Live) (k : Option (TSyntax ``kunoNeed)) :
    CommandElabM Term := do
  let some spec := k | return ← `(.unspecified)
  let `(kunoNeed| or need $tag:ident($es,*)) := spec | throwUnsupportedSyntax
  let (s, args) ← fields f live f.requests "checkpoint" tag es.getElems
  `(.need $s $args)

-- The name analysis gives errors at the offending identifier. Only
-- Cmd.valid certifies the generated program. A missing continuation means
-- every branch returned, so its locals do not constrain the other arm.
private def join (left right : Option Live) : Option Live :=
  match left, right with
  | none, xs | xs, none => xs
  | some xs, some ys => some (xs.filter ys.contains)

mutual

private partial def block (f : Frame) (live : Live) (b : Block) :
    CommandElabM (Term × Option Live) := do
  let mut out := #[]
  let mut flow := some live
  for s in b.raw[0].getSepArgs do
    let some before := flow | throwErrorAt s "unreachable command after return"
    let (cmd, after) ← statement f before ⟨s⟩
    flow := after
    out := out.push cmd
  return (← `(.block [$out,*]), flow)

private partial def statement (f : Frame) (live : Live) (s : TSyntax `kunoStmt) :
    CommandElabM (Term × Option Live) := do
  let val := word f live
  match s with
  | `(kunoStmt| $x:ident ← uniform($n) $[$k:kunoNeed]?) =>
    let dst ← f.slot x
    let e ← match unparen n with
      | `(kunoExpr| $lit:num) => do
        if lit.getNat == 0 then throwErrorAt lit "uniform bound must be positive"
        if lit.getNat.log2 ≥ f.width then
          if lit.getNat == 2 ^ f.width then
            throwErrorAt lit "use 'word' to draw from the full {f.width}-bit range"
          throwErrorAt lit "uniform bound {lit} does not fit in {f.width} bits"
        `(bound $lit:num)
      | _ => val n
    return (← `(.uniform $dst $e $(← onEmpty f live k)), some (x.getId :: live))
  | `(kunoStmt| $x:ident ← word $[$k:kunoNeed]?) =>
    return (← `(.word $(← f.slot x) $(← onEmpty f live k)), some (x.getId :: live))
  | `(kunoStmt| $x:ident ← $a:ident[$i]) =>
    return (← `(.op (.load $(← f.slot x) $(← f.buffer a) $(← val i))), some (x.getId :: live))
  | `(kunoStmt| $a:ident[$i] := $e) =>
    return (← `(.op (.store $(← f.buffer a true) $(← val i) $(← val e))), some live)
  | `(kunoStmt| $x:ident := $e) =>
    let dst ← f.slot x
    let cmd ← match unparen e with
      | `(kunoExpr| $fn:ident($a)) =>
        if fn.getId == `ctz then `(.op (.ctz $dst $(← val a)))
        else `(.op (.set $dst $(← val e)))
      | _ => `(.op (.set $dst $(← val e)))
    return (cmd, some (x.getId :: live))
  | `(kunoStmt| ($x:ident, $y:ident) := $fn:ident($a, $b)) =>
    let u ← f.slot x
    let v ← f.slot y
    if x.getId == y.getId then throwErrorAt y "the two destinations must be distinct"
    let cmd ← match fn.getId with
      | `divRem => `(.op (.divRem $u $v $(← val a) $(← val b)))
      | `mulWide => `(.op (.mulWide $u $v $(← val a) $(← val b)))
      | _ => throwErrorAt fn "expected divRem or mulWide"
    return (cmd, some (x.getId :: y.getId :: live))
  | `(kunoStmt| return $tag:ident($es,*)) =>
    let (label, args) ← fields f live f.results "result" tag es.getElems
    return (← `(.done $label $args), none)
  | `(kunoStmt| while $p do $body:kunoBlock) =>
    let guard ← test f live p
    let (c, _) ← block f live body
    return (← `(.loop $guard $c), some live)
  | `(kunoStmt| if $p then $yes:kunoBlock $[else $no:kunoBlock]?) =>
    let guard ← test f live p
    let (c, left) ← block f live yes
    let (d, right) ← match no with
      | some b => block f live b
      | none => do pure (← `(.op .skip), some live)
    return (← `(.branch $guard $c $d), join left right)
  | _ => throwUnsupportedSyntax

end

private def declareFrame (f : Frame) (scratch : Nat) : CommandElabM Ident := do
  let shape := mkIdentFrom f.name (f.name.getId ++ `shape)
  let names := mkIdentFrom f.name (f.name.getId ++ `names)
  let slots : Array Ident := f.slots.map (f.ref `slots)
  let buffers : Array Ident := f.buffers.map fun (x, _) => f.ref `buffers x
  -- Check every generated name before adding declarations to the environment.
  for id in #[f.name, shape, names] ++ slots ++ buffers do
    withRef id do discard <| mkDeclName (← getCurrNamespace) {} id.getId
  let modes ← f.buffers.mapM fun (_, mode) =>
    match mode with
    | .ro => `(.ro)
    | .rw => `(.rw)
  -- Anonymous scratch slots have no source identifier or initial value.
  -- Equal interfaces from two declarations must unify during rewriting.
  elabCommand (← `(abbrev $shape : Lang.Shape :=
    { slots := $(quote (f.slots.size + scratch)), args := $(quote f.args), buffers := [$modes,*]
      results := $(quote f.results), requests := $(quote f.requests) }))
  for id in slots, i in [:slots.size] do
    elabCommand (← `(abbrev $id : Lang.Slot $shape := ⟨$(quote i), by decide⟩))
  for id in buffers, i in [:buffers.size] do
    elabCommand (← `(abbrev $id : Lang.Buffer $shape := ⟨$(quote i), by decide⟩))
  let bindings := fun (ids : Array Ident) => ids.mapM fun (id : Ident) =>
    `(($(quote id.getId.eraseMacroScopes.getString!), $id:ident))
  let words ← bindings slots
  let arrays ← bindings buffers
  elabCommand (← `(def $names : Names $shape :=
    { slots := [$words,*], buffers := [$arrays,*] }))
  return shape

elab_rules : command
  | `($[$doc:docComment]? kuno sampler $nm:ident $args:kunoArg* given $width:num
        returns $rs:kunoExit,* $[requests $ks:kunoExit,*]? $[scratch $extra:num]? where
        $vars:kunoLocals* $body:kunoBlock) => do
    let results ← signature rs.getElems
    let requests ← signature (ks.map (·.getElems) |>.getD #[])
    let f ← frame nm width args vars results requests
    let (code, flow) ← block f ((f.slots.take f.args).toList.map (·.getId)) body
    if flow.isSome then throwErrorAt nm "sampler can reach the end without returning a result"
    let shape ← declareFrame f (extra.map TSyntax.getNat |>.getD 0)
    elabCommand (← `($[$doc:docComment]? def $nm : Program $width:num $shape where
      body := $code
      checked := rfl))

end Notation
end Kuno.Sampling
