import RelationalOutcomeLogic.Generic.Language
import RelationalOutcomeLogic.Set.Assertions

/-!
# The Set while-language

Commands over program states, their semantics, the judgment notation
`⦃R⦄ c ~ c' ⦃S⦄`, and the `symexec` tactic for concrete stores.
-/

/-!
## A nondeterministic while-language with powerset semantics

Commands are the generic ones over `Set State`; `assign` updates one variable.
The lemmas below restate the generic semantics in Set normal form.

Notation (scoped): `SKIP`, `x ::= e`, `c₁ ;; c₂`, `c₁ + c₂`, `IF b THEN c₁ ELSE c₂ END`,
`WHILE b DO c END`. Expressions and guards are program expressions: identifiers are
program variables, `↑t` splices a Lean term, `⟦e⟧` is the denoted function.
Precedence: `::=` (70) > `+` (65) > `;;` (50); parenthesise choice branches.
-/

namespace RelOL

/-- Nondeterministic commands over integer stores. -/
abbrev Cmd := Generic.Cmd Set State

namespace Cmd

export Generic.Cmd (skip act seq ite choice «while»)

/-- `x := e`. -/
def assign (x : String) (e : State → Int) : Cmd :=
  Generic.Cmd.assign fun s => Function.update s x (e s)

/-- Loop-free, and every primitive action has an outcome. -/
@[simp] def Total : Cmd → Prop
  | .skip => True
  | .act k => ∀ s, (k s).Nonempty
  | .seq c d => Total c ∧ Total d
  | .ite _ c d => Total c ∧ Total d
  | .choice c d => Total c ∧ Total d
  | .while _ _ => False

@[simp] theorem total_assign (x : String) (e : State → Int) : Total (assign x e) :=
  fun _ => Set.singleton_nonempty _

end Cmd

scoped notation "SKIP" => (Generic.Cmd.skip : Cmd)
scoped infixr:50 " ;; " => Generic.Cmd.seq
/-- `c₁ + c₂` is nondeterministic choice. -/
scoped instance : Add Cmd := ⟨Generic.Cmd.choice⟩

@[simp] theorem Cmd.add_def (c₁ c₂ : Cmd) : c₁ + c₂ = Generic.Cmd.choice c₁ c₂ := rfl

/-- Program expressions (`Int`-valued). -/
declare_syntax_cat rexp

/-- Program guards (`Prop`-valued). -/
declare_syntax_cat rbexp

syntax num : rexp
syntax "-" num : rexp
syntax ident : rexp
syntax str : rexp
syntax:65 rexp:65 " + " rexp:66 : rexp
syntax:65 rexp:65 " - " rexp:66 : rexp
syntax:70 rexp:70 " * " rexp:71 : rexp
syntax "(" rexp ")" : rexp
syntax "↑" term:max : rexp

syntax:50 rexp:51 " = " rexp:51 : rbexp
syntax:50 rexp:51 " ≠ " rexp:51 : rbexp
syntax:50 rexp:51 " < " rexp:51 : rbexp
syntax:50 rexp:51 " ≤ " rexp:51 : rbexp
syntax:50 rexp:51 " > " rexp:51 : rbexp
syntax:50 rexp:51 " ≥ " rexp:51 : rbexp
syntax:35 rbexp:36 " ∧ " rbexp:35 : rbexp
syntax:30 rbexp:31 " ∨ " rbexp:30 : rbexp
syntax:40 "¬" rbexp:40 : rbexp
syntax "(" rbexp ")" : rbexp
syntax "↑" term:max : rbexp
-- constant guards `True`/`False` (as `ident`: string literals would become global keywords)
syntax ident : rbexp

/-- (internal) value of the program expression in state `s`. -/
syntax "rexp% " ident rexp : term
/-- (internal) truth of the program guard in state `s`. -/
syntax "rbexp% " ident rbexp : term

macro_rules
  | `(rexp% $_ $n:num)              => `(($n : Int))
  | `(rexp% $_ -$n:num)             => `((-$n : Int))
  | `(rexp% $s $x:ident)            => `($s $(Lean.quote x.getId.toString))
  | `(rexp% $s $x:str)              => `($s $x)
  | `(rexp% $s $a:rexp + $b:rexp)   => `((rexp% $s $a) + (rexp% $s $b))
  | `(rexp% $s $a:rexp - $b:rexp)   => `((rexp% $s $a) - (rexp% $s $b))
  | `(rexp% $s $a:rexp * $b:rexp)   => `((rexp% $s $a) * (rexp% $s $b))
  | `(rexp% $s ($a:rexp))           => `(rexp% $s $a)
  | `(rexp% $s ↑$t)                 => `(($t : State → Int) $s)

macro_rules
  | `(rbexp% $s $a:rexp = $b:rexp)  => `((rexp% $s $a) = (rexp% $s $b))
  | `(rbexp% $s $a:rexp ≠ $b:rexp)  => `((rexp% $s $a) ≠ (rexp% $s $b))
  | `(rbexp% $s $a:rexp < $b:rexp)  => `((rexp% $s $a) < (rexp% $s $b))
  | `(rbexp% $s $a:rexp ≤ $b:rexp)  => `((rexp% $s $a) ≤ (rexp% $s $b))
  | `(rbexp% $s $a:rexp > $b:rexp)  => `((rexp% $s $a) > (rexp% $s $b))
  | `(rbexp% $s $a:rexp ≥ $b:rexp)  => `((rexp% $s $a) ≥ (rexp% $s $b))
  | `(rbexp% $s $a:rbexp ∧ $b:rbexp) => `((rbexp% $s $a) ∧ (rbexp% $s $b))
  | `(rbexp% $s $a:rbexp ∨ $b:rbexp) => `((rbexp% $s $a) ∨ (rbexp% $s $b))
  | `(rbexp% $s ¬$a:rbexp)          => `(¬ (rbexp% $s $a))
  | `(rbexp% $s ($a:rbexp))         => `(rbexp% $s $a)
  | `(rbexp% $s ↑$t)                => `(($t : State → Prop) $s)
  | `(rbexp% $_ $x:ident)           => do
      if x.getId.eraseMacroScopes == `True then `(True)
      else if x.getId.eraseMacroScopes == `False then `(False)
      else Lean.Macro.throwUnsupported

scoped syntax "⟦" rexp "⟧" : term
scoped syntax "⟦" rbexp "⟧" : term

macro_rules
  | `(⟦$e:rexp⟧)  => `((fun s => rexp% s $e : State → Int))
  | `(⟦$b:rbexp⟧) => `((fun s => rbexp% s $b : State → Prop))

scoped syntax:70 ident " ::= " rexp : term
scoped syntax:70 str " ::= " rexp : term
scoped syntax:70 "↑" term:max " ::= " rexp : term

macro_rules
  | `($x:ident ::= $e:rexp) => `(Cmd.assign $(Lean.quote x.getId.toString) ⟦$e:rexp⟧)
  | `($x:str ::= $e:rexp)   => `(Cmd.assign $x ⟦$e:rexp⟧)
  | `(↑$x ::= $e:rexp)      => `(Cmd.assign $x ⟦$e:rexp⟧)

scoped syntax "IF " rbexp " THEN " term " ELSE " term " END" : term
scoped syntax "WHILE " rbexp " DO " term " END" : term

macro_rules
  | `(IF $b:rbexp THEN $c₁ ELSE $c₂ END) => `((Generic.Cmd.ite ⟦$b:rbexp⟧ $c₁ $c₂ : Cmd))
  | `(WHILE $b:rbexp DO $c END)          => `((Generic.Cmd.while ⟦$b:rbexp⟧ $c : Cmd))

-- fully-escaped forms elaborate straight to the constructors (tried first)
macro_rules
  | `($x:ident ::= ↑$t) => `(Cmd.assign $(Lean.quote x.getId.toString) ($t : State → Int))
  | `($x:str ::= ↑$t)   => `(Cmd.assign $x ($t : State → Int))
  | `(↑$x ::= ↑$t)      => `(Cmd.assign $x ($t : State → Int))

macro_rules
  | `(IF ↑$t THEN $c₁ ELSE $c₂ END) => `((Generic.Cmd.ite ($t : State → Prop) $c₁ $c₂ : Cmd))
  | `(WHILE ↑$t DO $c END)          => `((Generic.Cmd.while ($t : State → Prop) $c : Cmd))

export Generic (sem sem_act sem_ite_pos sem_ite_neg sem_while sem_while_eq_unroll
  sem_guarded_unroll)

@[simp] theorem sem_skip (s : State) : sem (.skip : Cmd) s = {s} := rfl

@[simp] theorem sem_assign (x : String) (e : State → Int) (s : State) :
    sem (Cmd.assign x e) s = {Function.update s x (e s)} := rfl

@[simp] theorem sem_seq (c₁ c₂ : Cmd) (s : State) :
    sem (.seq c₁ c₂ : Cmd) s = kleisli (sem c₂) (sem c₁ s) := rfl

@[simp] theorem sem_choice (c₁ c₂ : Cmd) (s : State) :
    sem (.choice c₁ c₂ : Cmd) s = sem c₁ s ∪ sem c₂ s := rfl

/-- The lifted semantics the logic speaks about. -/
noncomputable def semLift (c : Cmd) : Set State → Set State :=
  kleisli (sem c)

theorem sem_while_pos {b : State → Prop} {s : State} (h : b s) (c : Cmd) :
    sem (.while b c : Cmd) s = semLift (.while b c) (sem c s) :=
  Generic.sem_while_pos h c

theorem sem_while_neg {b : State → Prop} {s : State} (h : ¬ b s) (c : Cmd) :
    sem (.while b c : Cmd) s = {s} :=
  Generic.sem_while_neg h c

/-- Divergence is the empty outcome set. -/
theorem sem_while_true (c : Cmd) (s : State) : sem (.while (fun _ => True) c : Cmd) s = ∅ :=
  congrFun (Generic.sem_while_true c) s

/-- Total commands never diverge. -/
theorem sem_nonempty {c : Cmd} (hc : Cmd.Total c) (s : State) : (sem c s).Nonempty := by
  induction c generalizing s with
  | skip => exact ⟨s, rfl⟩
  | act k => exact hc s
  | seq c₁ c₂ ih₁ ih₂ => exact kleisli_nonempty (ih₁ hc.1 s) fun t _ => ih₂ hc.2 t
  | ite b c₁ c₂ ih₁ ih₂ =>
    by_cases h : b s
    · rw [sem_ite_pos h]; exact ih₁ hc.1 s
    · rw [sem_ite_neg h]; exact ih₂ hc.2 s
  | choice c₁ c₂ ih₁ ih₂ => exact (ih₁ hc.1 s).inl
  | «while» b c ih => exact hc.elim

/-! ### Lifted semantics -/

@[simp] theorem mem_semLift {c : Cmd} {m : Set State} {t : State} :
    t ∈ semLift c m ↔ ∃ s ∈ m, t ∈ sem c s := mem_kleisli

@[simp] theorem semLift_empty (c : Cmd) : semLift c ∅ = ∅ := kleisli_empty _

@[simp] theorem semLift_singleton (c : Cmd) (s : State) : semLift c {s} = sem c s :=
  kleisli_singleton _ _

@[simp] theorem semLift_skip (m : Set State) : semLift .skip m = m := by
  ext t; simp

@[simp] theorem semLift_union (c : Cmd) (m₁ m₂ : Set State) :
    semLift c (m₁ ∪ m₂) = semLift c m₁ ∪ semLift c m₂ :=
  kleisli_union _ _ _

@[simp] theorem semLift_seq (c₁ c₂ : Cmd) (m : Set State) :
    semLift (.seq c₁ c₂) m = semLift c₂ (semLift c₁ m) :=
  (kleisli_comp (sem c₁) (sem c₂) m).symm

@[simp] theorem semLift_choice (c₁ c₂ : Cmd) (m : Set State) :
    semLift (.choice c₁ c₂) m = semLift c₁ m ∪ semLift c₂ m :=
  kleisli_pointwise_union (sem c₁) (sem c₂) m

theorem semLift_nonempty {c : Cmd} (hc : Cmd.Total c) {m : Set State} (hm : m.Nonempty) :
    (semLift c m).Nonempty :=
  kleisli_nonempty hm fun s _ => sem_nonempty hc s

@[simp] theorem semLift_assign (x : String) (e : State → Int) (m : Set State) :
    semLift (Cmd.assign x e) m = (fun s => Function.update s x (e s)) '' m := by
  ext t
  simp [Set.mem_image, eq_comm]

theorem semLift_ite_pos {b : State → Prop} {m : Set State} (h : ∀ s ∈ m, b s) (c₁ c₂ : Cmd) :
    semLift (.ite b c₁ c₂) m = semLift c₁ m :=
  kleisli_congr fun s hs => sem_ite_pos (h s hs) c₁ c₂

theorem semLift_ite_neg {b : State → Prop} {m : Set State} (h : ∀ s ∈ m, ¬ b s) (c₁ c₂ : Cmd) :
    semLift (.ite b c₁ c₂) m = semLift c₂ m :=
  kleisli_congr fun s hs => sem_ite_neg (h s hs) c₁ c₂

theorem semLift_while_neg {b : State → Prop} {m : Set State} (h : ∀ s ∈ m, ¬ b s) (c : Cmd) :
    semLift (.while b c) m = m := by
  rw [semLift, kleisli_congr fun s hs => sem_while_neg (h s hs) c]
  ext t
  simp

theorem semLift_while_pos {b : State → Prop} {m : Set State} (h : ∀ s ∈ m, b s) (c : Cmd) :
    semLift (.while b c) m = semLift (.while b c) (semLift c m) := by
  rw [semLift, kleisli_congr fun s hs => sem_while_pos (h s hs) c, semLift, semLift, kleisli_comp]

end RelOL

/-!
## The quadruple `⦃R⦄ c ~ c' ⦃S⦄`

The judgment is the generic `quad` on the two command semantics. `⟪R⟫ F , G ⟪S⟫` is
the semantic judgment over arbitrary outcome transformers. `⌈…⌉` and `⌈…⌉ʷ` also
accept two-state program assertions: unprimed variables read the left state, primed
ones the right, e.g. `⌈y = 1 ∧ y' = 1⌉`.
-/

namespace RelOL

export Generic (quadSem quad)

scoped notation:50 "⦃" R "⦄ " c:50 " ~ " c':50 " ⦃" S "⦄" =>
  Generic.quad R (Generic.sem c) (Generic.sem c') S
scoped notation:50 "⟪" R "⟫ " F:51 " , " G:51 " ⟪" S "⟫" => Generic.quadSem F G R S

/-- Prove a quadruple on lifted outcome sets. -/
theorem quad_of {R S : RAssn State State} {c c' : Cmd}
    (h : ∀ m m', R m m' → S (semLift c m) (semLift c' m')) : ⦃R⦄ c ~ c' ⦃S⦄ := h

/-- Use a quadruple on lifted outcome sets. -/
theorem quad_apply {R S : RAssn State State} {c c' : Cmd} (h : ⦃R⦄ c ~ c' ⦃S⦄)
    {m m' : Set State} (hm : R m m') : S (semLift c m) (semLift c' m') := h m m' hm

/-- Two-state program expressions: `x` reads the left state, `x'` the right. -/
declare_syntax_cat rrexp

/-- Two-state assertions on program expressions (the `⌈…⌉` sugar). -/
declare_syntax_cat rassn

syntax num : rrexp
syntax "-" num : rrexp
syntax ident : rrexp
syntax str : rrexp
syntax:65 rrexp:65 " + " rrexp:66 : rrexp
syntax:65 rrexp:65 " - " rrexp:66 : rrexp
syntax:70 rrexp:70 " * " rrexp:71 : rrexp
syntax "(" rrexp ")" : rrexp
syntax "↑" term:max : rrexp

syntax:50 rrexp:51 " = " rrexp:51 : rassn
syntax:50 rrexp:51 " ≠ " rrexp:51 : rassn
syntax:50 rrexp:51 " < " rrexp:51 : rassn
syntax:50 rrexp:51 " ≤ " rrexp:51 : rassn
syntax:50 rrexp:51 " > " rrexp:51 : rassn
syntax:50 rrexp:51 " ≥ " rrexp:51 : rassn
syntax:35 rassn:36 " ∧ " rassn:35 : rassn
syntax:30 rassn:31 " ∨ " rassn:30 : rassn
syntax:40 "¬" rassn:40 : rassn
syntax "(" rassn ")" : rassn
syntax ident : rassn
syntax "↑" term:max : rassn

/-- (internal) value of a two-state expression in states `s`, `s'`. -/
syntax "rrexp% " ident ident rrexp : term
/-- (internal) truth of a two-state assertion in states `s`, `s'`. -/
syntax "rassn% " ident ident rassn : term

macro_rules
  | `(rrexp% $_ $_ $n:num)  => `(($n : Int))
  | `(rrexp% $_ $_ -$n:num) => `((-$n : Int))
  | `(rrexp% $s $s' $x:ident) => do
      let n := x.getId.toString
      if n.endsWith "'" then `($s' $(Lean.quote (String.ofList n.toList.dropLast)))
      else `($s $(Lean.quote n))
  | `(rrexp% $s $_ $x:str)  => `($s $x)
  | `(rrexp% $s $s' $a:rrexp + $b:rrexp) => `((rrexp% $s $s' $a) + (rrexp% $s $s' $b))
  | `(rrexp% $s $s' $a:rrexp - $b:rrexp) => `((rrexp% $s $s' $a) - (rrexp% $s $s' $b))
  | `(rrexp% $s $s' $a:rrexp * $b:rrexp) => `((rrexp% $s $s' $a) * (rrexp% $s $s' $b))
  | `(rrexp% $s $s' ($a:rrexp)) => `(rrexp% $s $s' $a)
  | `(rrexp% $s $s' ↑$t)    => `(($t : State → State → Int) $s $s')

macro_rules
  | `(rassn% $s $s' $a:rrexp = $b:rrexp) => `((rrexp% $s $s' $a) = (rrexp% $s $s' $b))
  | `(rassn% $s $s' $a:rrexp ≠ $b:rrexp) => `((rrexp% $s $s' $a) ≠ (rrexp% $s $s' $b))
  | `(rassn% $s $s' $a:rrexp < $b:rrexp) => `((rrexp% $s $s' $a) < (rrexp% $s $s' $b))
  | `(rassn% $s $s' $a:rrexp ≤ $b:rrexp) => `((rrexp% $s $s' $a) ≤ (rrexp% $s $s' $b))
  | `(rassn% $s $s' $a:rrexp > $b:rrexp) => `((rrexp% $s $s' $a) > (rrexp% $s $s' $b))
  | `(rassn% $s $s' $a:rrexp ≥ $b:rrexp) => `((rrexp% $s $s' $a) ≥ (rrexp% $s $s' $b))
  | `(rassn% $s $s' $a:rassn ∧ $b:rassn) => `((rassn% $s $s' $a) ∧ (rassn% $s $s' $b))
  | `(rassn% $s $s' $a:rassn ∨ $b:rassn) => `((rassn% $s $s' $a) ∨ (rassn% $s $s' $b))
  | `(rassn% $s $s' ¬$a:rassn) => `(¬ (rassn% $s $s' $a))
  | `(rassn% $s $s' ($a:rassn)) => `(rassn% $s $s' $a)
  | `(rassn% $_ $_ $x:ident) => do
      -- only the constants; anything else falls back to the term form `⌈r⌉`
      if x.getId.eraseMacroScopes == `True then `(True)
      else if x.getId.eraseMacroScopes == `False then `(False)
      else Lean.Macro.throwUnsupported
  | `(rassn% $s $s' ↑$t)    => `(($t : State → State → Prop) $s $s')

scoped syntax "⌈" rassn "⌉" : term
scoped syntax "⌈" rassn "⌉ʷ" : term

macro_rules
  | `(⌈$a:rassn⌉)  => `(atom (fun s s' => rassn% s s' $a))
  | `(⌈$a:rassn⌉ʷ) => `(atomW (fun s s' => rassn% s s' $a))

end RelOL

/-!
## `symexec`: forward execution on concrete stores

A closed `simp only` bundle (never `sem_while_unfold`, which loops): it evaluates
`semLift c {s}` to an explicit outcome set, deciding guards on the concrete store, and
reduces singleton atoms/couplings to their relation. `symexec [defs]` adds program
definitions, store lemmas, or the lemmas of another language to the bundle.
-/

namespace RelOL

open Lean.Parser.Tactic in
syntax "symexec" (" [" (simpStar <|> simpErase <|> simpLemma),* "]")? (location)? : tactic

macro_rules
  -- the splice below needs a nonempty list; `and_true` is already in the bundle
  | `(tactic| symexec $[$loc:location]?) => `(tactic| symexec [and_true] $[$loc]?)
  | `(tactic| symexec [$ts,*] $[$loc:location]?) =>
    `(tactic| simp only [$ts,*, set_bind_eq, set_pure_eq, set_add_eq, set_empty_eq,
        semLift_singleton, sem_seq, sem_assign, sem_skip, sem_choice,
        Cmd.add_def, kleisli_singleton, kleisli_union, kleisli_insert, kleisli_empty,
        sem_ite_pos, sem_ite_neg, sem_while_pos, sem_while_neg,
        Function.update_self, Function.update_of_ne, ne_eq, String.reduceEq,
        Int.reduceLT, Int.reduceLE, Int.reduceGT, Int.reduceGE, Int.reduceAdd, Int.reduceSub,
        Int.reduceMul, Int.reduceEq, Int.reduceNeg, Int.reduceMod,
        gt_iff_lt, ge_iff_le, not_lt, not_le, Set.union_singleton, Set.singleton_union,
        Set.union_insert, Set.insert_union, Set.union_empty, Set.empty_union,
        Set.mem_singleton_iff, Set.mem_insert_iff, atom_singleton_iff, atomW_singleton_iff,
        couple_singleton_iff, coupleL_singleton_iff, coupleNE_singleton_iff,
        true_and, and_true, and_self, not_true_eq_false, not_false_eq_true,
        if_true, if_false, ite_true, ite_false, forall_eq, reduceCtorEq] $[$loc]?)

end RelOL
