# Sampling from a finite buffer

Kuno has two levels of syntax. A [sampling program](#sampling-programs) can ask for a uniform integer below a bound. An [executable word program](../Kuno/Lang/Syntax.lean) spells out how to obtain it from a tape. The [existing samplers](../Kuno/Samplers/Programs.lean) use the word language. Their structural interpretation into pRelOL gives each program a distribution under either finite or fresh input. The [correspondence theorem](../Kuno/Lang/Distributions.lean) relates these distributions at every buffer size.

Try the Lean examples with `lake env lean --stdin` after `lake build Kuno`.

```lean
import Kuno.Samplers.Programs
open Kuno.Lang.Programs

#guard (separate 4).run 64 [3,3] [2,2] == some ⟨.done "Pair" [0,0], #[], 2⟩
#guard (fused 4).run 64 [3,3] [2,2] == some ⟨.need "PairStart" [], #[], 2⟩
#guard (rank 4).run 64 [3,3] [1] == (fused 4).run 64 [3,3] [1]
```

The [compiler](compiler.md) lowers 64-bit entries to Kraken and proves that a caller can recover the same result from the returned registers and memory. The [three hand-written x86-64 proofs](samplers/bounded.md) remain independent cross-checks.

## Two bounded draws

Suppose a client wants two independent integers below positive bounds `a` and `b`. Their product fits in one word. Here are three ways to implement the same request. The word cursor is tracked automatically. A failed read returns a checkpoint with the indicated data.

```text
separate(a, b)
    x ← below(a) or need First()
    y ← below(b) or need Second(x)
    return Pair(x, y)

rank(a, b)
    z ← below(a * b) or need PairStart()
    (x, y) := divRem(z, b)
    return Pair(x, y)

fused(a, b)
    t := threshold(a * b)
    repeat
        u ← word or need PairStart()
        (x, r) := mulWide(u, a)
        (y, s) := mulWide(r, b)
    until s ≥ t
    return Pair(x, y)
```

**The first transformation depends on the client.** With unlimited independent refill and only the pair visible, `separate` and `rank` have the same joint distribution. The latter uses fewer words in expectation. For a fixed buffer, even the direction of the performance trade-off depends on capacity.

| Four-bit words, both bounds 3 | Separate draws | Batched draw |
|---|---:|---:|
| Expected words with hidden refill | 32/15 | 16/9 |
| Probability of exhausting one word | 16/16 | 7/16 |
| Probability of exhausting two words | 31/256 | 49/256 |

With one word, only the batch can succeed. With two words the batch fails **more often**. On `[2, 2]`, `separate` returns `Pair(0, 0)` and `rank` needs more input. The higher failure probability persists at every capacity of at least two words. See [batch_contract, four_bit and four_bit_worse](../Kuno/Samplers/Rejection.lean).

**The second transformation works on each tape.** For radix $M = 2^w$, write $ua = Mx + r$ and $rb = My + s$, with $r,s < M$. Then

$$
u(ab) = M(xb+y)+s.
$$

Since $y < b$, the rank splits back into exactly the pair $(x,y)$. Both trials test the same low word $s$. They retry at the same time and can use the same checkpoint. This is the arithmetic content of [batch_trial](../Kuno/Samplers/Primitives.lean). [Pair.rank_fused](../Kuno/Samplers/Integers.lean) lifts it to both programs for every tape. The proof covers all retries, the checkpoint, memory and the final cursor. The same file derives equality under both input policies.

The checkpoint `Second(x)` preserves a committed choice. Its [second](../Kuno/Samplers/Programs.lean) restart entry takes the saved `x` and draws only `y`. Restarting both draws would break agreement with uninterrupted execution. A caller that abandons the request on exhaustion can discard the checkpoint.

## Sampling programs

Import the [sampler notation](../Kuno/Sampling/Notation.lean) and open its scope. The following declaration describes the two draws in `separate`. It keeps both bounds visible and records which value to save if the second draw runs out of input.

```lean
import Kuno.Sampling.Notation
open scoped Kuno.Sampling

kuno sampler pair (a b : Word) given 64
  returns Pair(Word, Word)
  requests First(), Second(Word)
where
  var x y
  x ← uniform(a) or need First()
  y ← uniform(b) or need Second(x)
  return Pair(x, y)

example : pair.slots.x.val = 2 := rfl
#guard pair.toEntry?.isNone
```

Lean generates `pair.shape`, typed indices such as `pair.slots.x`, and `pair : Kuno.Sampling.Program 64 pair.shape`. The [existing checker](../Kuno/Sampling/Syntax.lean) validates the generated body. Use `#print pair` to see the constructors used in a proof.

An optional `scratch 2` before `where` reserves two anonymous local slots for [source scheduling](scheduling.md#scheduling-a-sampler). This keeps the original slot indices and argument count. The scheduler can also reuse named locals whose contents are dead at the edit.

### Loops and buffers

The prefix length in a shuffle changes after each successful draw. The checkpoint must preserve its value before the decrement.

```lean
import Kuno.Sampling.Notation
open scoped Kuno.Sampling

kuno sampler shuffle (n : Word) (xs : RWBuffer) given 64
  returns Complete(Word)
  requests Prefix(Word)
where
  var j x y
  while 1 < n do
    j ← uniform(n) or need Prefix(n)
    n := n - 1
    x ← xs[n]
    y ← xs[j]
    xs[n] := y
    xs[j] := x
  return Complete(n)

example : shuffle.shape.slots = 4 := rfl
example : shuffle.buffers.xs.val = 0 := rfl
```

The caller must establish that `n` fits in the buffer. This declaration uses four scalar slots. The [executable shuffle](../Kuno/Samplers/Programs.lean) uses six, including its retry temporaries. These are source frame sizes, independent of register allocation.

### Writing and checking a declaration

| Form | Meaning |
|---|---|
| `given 64` | Choose a positive, literal word width. Numeric literals must fit. Arithmetic is modular and comparisons are unsigned. |
| `(a b : Word)`, `var x y` | Arguments occupy the first slots in declaration order. Locals follow and require assignment on every path that reaches a read. |
| `(xs : ROBuffer)`, `(ys : RWBuffer)` | Buffers have their own numbering. Both support `len(xs)` and `x ← xs[i]`. Only writable buffers accept `ys[i] := x`. |
| `x ← uniform(n)`, `x ← word` | Draw below a positive word bound or request a full word. A literal bound must lie strictly between zero and $2^w$. Positivity of computed bounds remains a proof obligation. |
| `or need Save(x)` | Check the tag and its fields in the incoming frame. Omission leaves the refill policy unspecified. |
| `x := a + b` | Assign a word. Expressions also support subtraction, `&&&` and `>>>` with a literal shift below the word width. |
| `x := ctz(a)`, `(x,y) := mulWide(a,b)`, `(x,y) := divRem(a,b)` | Count trailing zeros, compute high and low halves, or compute quotient and remainder. Paired outputs must be distinct. |
| `if p then … else …`, `while p do …` | Indent each block. The else arm is optional. Tests use `=`, `!=`, `<`, `≤`, `>`, `≥`, `!` and `&&`. |
| `return Invalid()` | Finish with a declared result, including from inside a loop. Every path that reaches the end must return. |

### Fresh input semantics

The [semantics](../Kuno/Sampling/Semantics.lean) gives each live draw independent randomness. If the bound evaluates to $n > 0$ in state $s$, the law of a bounded draw is

$$
\llbracket x \gets U(n) \rrbracket(s)
= \frac{1}{n} \sum_{i=0}^{n-1} \delta_{\operatorname{accept}(s,x,i)}.
$$

`accept` writes the selected value and increments the source draw count once. A computed zero bound produces the same `divideZero` fault as the existing `below` entry, with the old count and memory intact. A program that needs an application-specific error can guard the draw and return a declared result instead.

`Cmd.run` keeps the full state for the next command. Returns and faults stop all subsequent updates. Loops use the increasing limit of finite unfoldings. A diverging computation contributes missing mass. Faults remain visible outcomes. `Program.law` exposes the result of a complete call, starting at cursor zero. With unlimited refill, a live draw never takes its `or need` exit.

The [proved examples](../Kuno/Sampling/Examples.lean) cover these cases.

| Sampler | Fresh law |
|---|---|
| `die` | Each integer from 0 to 5 has probability $1/6$. |
| `draws` | With positive 64-bit bounds $a,b$, every legal pair has probability $1/(ab)$ even if the product exceeds a word. |
| `packed` | If $0 < ab < 2^{64}$, one draw below $ab$ gives the same pair law by quotient and remainder. |
| `conditional` | Return `Skip` with probability $1/2$ or one of two `Pick` values with probability $1/4$ each. |
| `dependent` | Draw $x$ below 3 and $y$ below $x+1$. Every legal pair has probability $1/(3(x+1))$. |
| `shufflePrefix` | Starting with the entire array `[0,1,2]`, each permutation appears with probability $1/6$, after exactly two draws. |
| `zeros` | The full result law agrees with the existing geometric word sampler. |

### When does delaying a draw preserve the law?

Both `eager` and `conditional` flip a fair binary choice. On zero they return `Skip`. Otherwise they return a second fair choice. The eager program draws twice on every call. The conditional one waits until the second value is needed.

```lean
import Kuno.Sampling.Examples
open Kuno.Sampling Kuno.Sampling.Examples

example : (Contract.closed (fun s => s = initial)).Equivalent eager conditional :=
  delay_closed

example : ¬ (Contract.counting (fun s => s = initial)).Equivalent eager conditional :=
  delay_counting

example : conditional.expectedDraws initial = 3 / 2 := delay_cost.2.2.2
```

`Contract.closed` retains control and memory. `Contract.counting` also retains the source draw count. Both programs terminate with probability one. The expected count falls from 2 to 1.5. A bounded draw may require several physical words, so a word saving requires a separate implementation proof.

For a fragment inside a larger program, use `Relates` to couple states, including private slots used by the suffix. Its `seq`, `branch` and `loop` rules compose local proofs. The loop rule uses a synchronized invariant. Only at the end does `Relates.observe` project the coupled states to public results. The [sampling tests](../tests/SamplingGate.lean) use these rules to change checkpoint annotations inside a loop under fresh input.

### When one side already holds the next answer

Take bounds 2 and 3. After the first draw, `draws` knows only $x$. At the corresponding point, `packed` has drawn a rank $t$ below 6. Given $x=1$, the rank is uniform on $\{3,4,5\}$. The reference can draw a fresh $y$ below 3 while the replacement returns $t \bmod 3$. Fixing a particular $t$ too early would make that second answer deterministic.

A [`Boundary`](../Kuno/Sampling/Refinement.lean) gives each side a probability distribution on its live state for every shared index. In the example the index is $x$. A proof of `Refines I p q O k` shows that running either fragment from its input distribution gives the same law as taking the shared step `k` and reconstructing that side's output. Only `k` may lose probability mass through divergence. `Refines.seq` composes steps with the same intermediate boundary.

The [packing proof](../Kuno/Sampling/Examples.lean) first exposes the conditional rank, then verifies the division and closes the proof under the caller’s view. The result transfers to lowered code for fresh input.

```lean
import Kuno.Sampling.Examples
open Kuno.Sampling Kuno.Sampling.Examples

example : (Contract.closed (fun t => Lowering.trim t = arguments 2 3)).freshOnly.Equivalent
    draws.lower.body packed.lower.body :=
  (packed_closed 2 3 (by decide) (by decide) (by decide)).lower draws.lower_ok packed.lower_ok

#guard draws.lower.run 64 [2,3] [1] == some ⟨.need "Second" [0], #[], 1⟩
#guard packed.lower.run 64 [2,3] [1] == some ⟨.done "Pair" [0,0], #[], 1⟩
```

The short tape distinguishes the programs. A caller observing source draws can also tell them apart, since `packed_cursors` proves counts of two and one. The product bound matters even for positive inputs. With $a=b=2^{32}$, the low word of the product is zero and `packed` faults before reading input.

### Fusing draws when the second bound changes

In [`dependent`](../Kuno/Sampling/Examples.lean), $x$ is uniform below three and $y$ is uniform below $x+1$. A flat draw over the six legal pairs would give each pair probability $1/6$. The pair $(0,0)$ needs twice that much mass.

The replacement `fused` draws a rank below 15 and divides by five. The quotient is $x$. Given any $x$, the remainder $r$ is uniform below five. For $m=x+1$, let $c=5-(5 \bmod m)$. If $r<c$, return $r\bmod m$ as the second answer. Otherwise draw below $m$ afresh.

| $x$ | Direct ranks | Ranks needing another draw | Probability of each legal pair |
|---|---|---|---|
| 0 | 0–4 | none | $1/3$ |
| 1 | 0–3 | 4 | $1/6$ |
| 2 | 0–2 | 3, 4 | $1/9$ |

In general `fusedWith_closed` requires $n,k>0$ and $nk<2^w$ for first bound $n$, factor $k$ and word width $w$. The same [fusion script](scheduling.md#scheduling-a-sampler) generates both `fused` and the [adaptive loop](proofs.md#reusing-a-local-proof) that saves each answer in a buffer and stops on $y=0$.

**Finite input changes what the caller sees.** The [tests](../tests/SamplingGate.lean) enumerate every tape of one or two four-bit words after lowering. All runs either produce a legal pair or request more input.

| Tape length | Tapes | `dependent` requests | `fused` requests |
|---|---:|---:|---:|
| 1 | 16 | 16 | 4 |
| 2 | 256 | 21 | 6 |

The [64-bit proof](../Kuno/Sampling.lean) gives each valid Kraken plan the finite behavior of the optimized program. With independent refill the completed calls have the reference distribution on control and memory. The [cost proof](proofs.md#expected-word-savings) gives exact four-bit means of 94/45 for the original and 287/225 for factor five. With 64-bit words, factor six is also legal. It avoids every fallback because each possible second bound divides six.

### Recovering a weighted answer after rejection

Suppose a visible proposal leaves a private uniform rank below three. Recovery must select the first label with probability $2/5$. Divide 15 tickets into three consecutive blocks of five. Tickets 0–5 select the first label. The first and last blocks decide the answer immediately. In the middle block only one ticket selects the first label, so the fallback probability must be $1/5$. Repeating the original $2/5$ draw there would produce $7/15$ overall.

[`recover`](../Kuno/Sampling/Examples.lean) checks both halves of the products with `mulWide` because 10 and 15 overflow a three-bit word. Its proof assumes the rank is uniform **given the proposal**. The caller must establish that property. The code only needs fresh input on the middle rank.

### Retrying with a private phase

[`third` and `retryThird`](../Kuno/Sampling/Examples.lean) both produce a coin with probability $1/3$ of heads. The second program reads a three-bit word. Values 0–1 give heads, 2–6 give tails, and 7 reverses the meanings of heads and tails for the next visit. If $p$ is the initial probability of heads, then $p=2/8+(1-p)/8$. Without the reversal, $p=2/8+p/8$ would give $2/7$.

```lean
import Kuno.Sampling.Examples
open Kuno.Sampling Kuno.Sampling.Examples

example : (Contract.closed (fun s => s = initial)).Equivalent third retryThird :=
  third_closed

#guard third.lower.run 64 [] [7] == some ⟨.done "Coin" [0], #[], 1⟩
#guard retryThird.lower.run 64 [] [7] == some ⟨.need "More" [1], #[], 1⟩
#guard retryThird.lower.run 64 [] [7,0] == some ⟨.done "Coin" [0], #[], 2⟩
```

The original coin pays for a draw below three. Six of eight words succeed, so the mean cost is $8/6=4/3$. The alternating loop accepts seven of eight on every visit and pays $8/7$ words on average. [`third_improves`](../Kuno/Sampling/Examples.lean) proves the saving of $4/21$ words per call on the lowered entries.

The checkpoint saves the reversal flag. The [proof of progress](proofs.md#when-loop-iterations-do-not-line-up) covers independent fresh input. A finite caller can observe both the checkpoint and the different cursor.

### Lowering to words

Use [`Program.lower`](../Kuno/Sampling/Lowering.lean) to obtain a checked, executable word entry. For a program supplied at runtime, `lower?` returns an option. Every draw must have an exhaustion policy. An explicit `or need` keeps its tag and fields. Passing `some "Empty"` adds a new nullary request for any open sites. A duplicate request name fails the entry check.

```lean
import Kuno.Sampling.Examples
open Kuno.Sampling.Examples

-- A four-bit roll below six rejects zero and accepts fifteen.
#guard die.lower?.isNone
#guard (die.lower (some "Empty")).run 64 [] [0,15] ==
  some ⟨.done "Face" [5], #[], 2⟩

-- The first accepted value is saved if the second draw runs out.
#guard draws.lower.run 64 [3,3] [0,2^63,0] ==
  some ⟨.need "Second" [1], #[], 3⟩

-- An accepted swap stays committed while the next draw waits for input.
#guard shufflePrefix.lower.run 64 [3] [0,1] #[#[0,1,2]] ==
  some ⟨.need "Prefix" [2], #[#[2,1,0]], 2⟩
```

The [implementation](../Kuno/Sampling/Lowering.lean) adds three scalar slots shared by all draw sites. With $M = 2^w$, it computes $t = M \bmod n$, reads a word $u$ and splits $un$ into high and low halves. It retries while the low half is below $t$. Only acceptance copies the high half into the destination. Consequently `x ← uniform(x) or need Save(x)` retains the old `x` throughout retries. A computed zero faults before the first read.

| What the caller sees | What Lean proves |
|---|---|
| Finite tape | Each bounded draw agrees with [`scan`](../Kuno/Samplers/Primitives.lean), including the exact physical cursor and the checkpoint on exhaustion. |
| Fresh input, control and memory | `Program.lower_closed` preserves the law through sequences, branches and loops. `Contract.Equivalent.lower` transfers an optimization proof to the two word entries. |
| Fresh input, cursor included | `Program.lower_counting` applies when every positive bound divides $M$. The retry loop then consumes one word per successful draw. |
| Fresh input, expected physical reads | For a call that terminates with probability one, [`Program.lower_words`](../Kuno/Sampling/Lowering.lean) equates the mean lowered cursor with [`Program.words`](../Kuno/Sampling/Cost.lean), including retries. |

The expected number of words for one positive draw is $M/(M - (M \bmod n))$. A four-bit die costs $16/12 = 4/3$ words on average. Both choices in the delayed-draw example are binary, so [`delay_improves`](../Kuno/Sampling/Examples.lean) certifies the reduction from 2 to 1.5 **physical words** per fresh call. With the one-word tape `[0]`, the eager entry requests input while the delayed one returns `Skip`. The fresh optimization therefore needs a separate justification for finite callers.

For 64-bit entries, [`Program.compiled`](../Kuno/Sampling.lean) combines the fresh law with a finite execution specification and the [Kraken contract](compiler.md). [`draws_compiled`](../Kuno/Sampling.lean) proves that each machine reply follows the two scans on the given tape. Under independent refill every legal pair has probability $1/(ab)$, even when $ab$ exceeds a word. This theorem uses the limit of completed calls. It leaves the host's checkpoint resumption policy to the caller.

For an existing word entry, `Program.ofEntry` and `toEntry?` preserve its exact syntax and word cursor without adding slots. The projection accepts only checkpointed raw reads. The [tests](../tests/SamplingGate.lean) recover the geometric sampler `Programs.geo` exactly.

## Source language

An entry declares its word arguments, named buffers, result tags and checkpoint tags. Each tag has a fixed number of word fields. The entry also has a mathematical precondition on its arguments and memory. The precondition is a proof obligation on callers. It cannot run arbitrary Lean code during execution.

### Values and storage

| Entity | Meaning |
|---|---|
| Word | Unsigned $w$-bit integer. Fix $w > 0$ at elaboration. Use 64 for x86-64 and small widths for exhaustive examples. |
| Predicate | Boolean comparison or connective, used only in control flow. |
| Scalars | Arguments and local words in a finite frame. Arguments are copied into slots. Every read requires a definitely assigned slot. |
| Buffer | Fixed-length array of words with read-only or read-write permission. Length fits in a word. Distinct buffers and the input tape occupy disjoint regions in the first version. |
| Input tape | Read-only sequence of words with one forward cursor. Only a request for the next word can inspect it. |
| Persistent state | Explicit arguments, returned fields or owned buffers passed between calls. Local variables disappear at exit. |

### Core grammar

Here `x,y` name slots, `A` names a buffer, `d` is a static shift distance and `es` is a list of expressions. Indentation groups commands. Comparisons are unsigned.

```text
e  ::= literal | x | len(A) | e + e | e - e | e & e | e >> d
p  ::= e = e | e < e | ¬p | p ∧ p

c  ::= skip | x := e | c ; c
     | if p then c else c | while p do c
     | (x, y) := mulWide(e, e) | (x, y) := divRem(e, e)
     | x := ctz(e)
     | x := load(A, e) | store(A, e, e)
     | x ← word or need K(es)
     | return R(es)
```

- Expressions are pure. Addition and subtraction wrap modulo $M$. The mask is bitwise and the shift is logical with $0 \le d < w$. The Lean constructor accepts a `BitVec w`. Explicit conversion from a natural number wraps modulo the radix. Other comparisons are abbreviations.
- `mulWide(u,v)` returns the high and low words of the exact product, in that order. `divRem(u,v)` returns the unsigned quotient and remainder of a single-word dividend. Evaluate both operands before updating two distinct destinations. A destination may also be an operand.
- Division by zero, `ctz(0)` and indexing outside a buffer cause a fault. A store requires write permission. Source indexing is in words. The backend must establish that byte addresses fit, refer to the correct cells and respect the frame.
- A well-formed entry has declared tags with the right arities and cannot fall through. Check permissions, shift distances, definite assignment and exit shapes statically. Prove the absence of data-dependent faults under the entry precondition.

### Library notation

The examples use fresh local names and inline expansion. Capture arguments once before using a template. A product `a * b` in surface code selects the low result of `mulWide`. A proof that uses it as a mathematical product must establish $ab < M$. A remainder `%` selects the second result of `divRem`. A repeat loop runs its body once and then repeats while the test is false. An exit always leaves the whole entry.

```text
threshold(n) = (0 - n) % n                     for 0 < n < M

x ← below(n) or need K(args)  expands to
    t := threshold(n)
    repeat
        u ← word or need K(args)
        (h, l) := mulWide(u, n)
    until l ≥ t
    x := h
```

The subtraction wraps, so the threshold is $M \bmod n$. The caller can supply a precomputed threshold with that equality as a precondition, as in [kuno_mul](../Kuno/X64/Kernels.lean). Each rejected trial has already consumed its word. The first accepted trial writes the result. The checkpoint may reference live caller slots such as the first draw in `separate`.

There is a useful boundary between mathematical and machine bounds. [batch_contract](../Kuno/Samplers/Rejection.lean) allows $ab=M$. In that case the rank is just the next word. Computing `below(a * b)` would wrap its argument to zero and fault, so Section 1 assumes $ab<M$.

The only fresh input operation is `word`. A bit reader keeps a word and a count in ordinary slots. A table sampler may receive its ticket as an argument and make **zero** requests. This distinction prevents a proof from silently treating an existing ticket as a new independent draw.

## What a call means

### Execution on a tape

Let $s$ hold the input arguments and buffers. Start with cursor zero on a finite tape $t$. Write

$$
\langle P,s,t\rangle \Downarrow (o,H',i)
$$

when the call exits with outcome $o$, final buffer contents $H'$ and exactly $i$ words consumed. The caller retains the suffix `drop i t`. A program cannot inspect the tape length, rewind it or read a word twice through the tape interface. It can copy a word it has already read.

| Event | Effect |
|---|---|
| `word` with input available | Copy the next word to the destination and increment the cursor once. |
| `word` on empty input | Evaluate the checkpoint fields in the current frame and exit with `Need(K, fields)`. Keep previous writes. Leave the destination and cursor unchanged. |
| `return R(es)` | Exit with `Done(R, fields)`. A rejected reservoir interval can be a normal result with a useful offset. |
| Invalid operation | Exit with `Fault(reason)`. A valid compiled call must rule this out. |
| Divergence | There is no finite derivation. A test interpreter may report a step limit separately. |

Sequencing and loops propagate every exit immediately. A caller may stop at `Need`. A **resumable** interface needs a restart entry for each checkpoint. That entry gets the original immutable parameters, the checkpoint fields, the current buffers and the new chunk. There is no implicit saved stack.

**Required resumption law.** Run on `xs`. If it finishes, leave `ys` unread. If it requests input, call its restart entry on `ys`, adding the two cursor counts. The resulting outcome, memory and total cursor must match a single run on `xs ++ ys`, including when the second chunk also runs out. This compares final results after hiding the intermediate refill event. A client observing that event can also see intermediate progress. [scan_append](../Kuno/Samplers/Primitives.lean) is the existing single-draw case.

### Input policies and observations

For $k$ independent uniform words, give every tape the same weight. For a complete exit record $r$ define

$$
D_k(P,s)(r) = M^{-k}\,\#\{t \in W^k \mid \langle P,s,t\rangle \Downarrow r\},
\qquad W=\{0,\ldots,M-1\}.
$$

This is a subprobability distribution. `Need` and `Fault` carry actual mass. Discarding exhausted runs and normalizing the successes would change the experiment. A supplied ticket or reservoir requires its own input law, possibly conditional on earlier results.

| Contract | What a correct replacement must preserve |
|---|---|
| Replay | For each tape, the same specified exit, consumed prefix and buffer effects. |
| Fixed buffer | For each allowed capacity, the joint law of visible results, requests, public cursor and public memory. Include checkpoint data when the caller can inspect it. |
| Hidden fresh refill | The joint law of visible results and state over calls. The provider privately supplies independent words whenever a read is reached. |

The [finite_exact theorem](../Kuno/Lang/Distributions.lean) keeps the cursor as part of the record. For any record $r$ other than a request, including a fault, let $i$ be its cursor and let $F$ denote the fresh law. Then

$$
D_k(P,s)(r) = \begin{cases}
  F(P,s)(r) & i \le k, \\
  0 & i > k.
\end{cases}
$$

The proof averages a continuation over the unread suffix. A live read on a nonempty buffer removes one independent word. At the boundary the finite run requests input and a fresh run would exceed the budget. Discarding just those requests gives the same weights on both sides. The argument composes through sequencing and every finite unrolling of a loop, then passes to the supremum.

`completed_mono` proves that these restricted laws increase with capacity. `fresh_eq_iSup` identifies their supremum with the fresh law from any initial store that is not already requesting input. Divergence is allowed. To claim an exact sampler one must still prove total mass one, fault freedom and the target output law. A chunked implementation additionally needs the resumption law and a provider that makes progress.

[The observation contract](contracts.md) formalizes this replacement criterion for calls with independent random supplies. A client may randomize, stop early or choose the next store and capacity from its public history. `Contract.equivalent_iff_transcript` proves that equality of the projected laws on every permitted input is equivalent to equality of those history laws at every finite call bound.

A wrapper must enforce the projection. A client that reuses the unread suffix or carries private random state needs a separate argument about that state conditional on the visible history. The cursor is part of the full result even when a wrapper hides it and reports word consumption separately.

## Recycling and shuffling

### Recycle a private uniform integer

Assume $0 \le u < m < M$ and $0 < n < M$. This entry reads no words.

```text
split(u, m, n)
    (q, r) := divRem(m, n)
    cut := m - r
    if u < cut then
        (v, x) := divRem(u, n)
        return Hit(x, v, q)
    else
        return Tail(u - cut, r)
```

In `Hit(x,v,q)`, publish the sample `x` and keep `v` in a range of size `q`. In `Tail(v,r)`, keep `v` in a range of size `r`. At $m=14,n=4$, inputs 11 and 13 give `Hit(3,2,3)` and `Tail(1,2)` respectively. Even $m<n$ is valid and always takes the tail. A branch with width zero is unreachable.

The proof obligation for reuse is that, for each reachable visible history $h$, the private value is uniform on $[0,\mathrm{size}(h))$. The bound for the next call may depend on $h$. [UniformState.step](../Kuno/Samplers/Recycling.lean) already proves this for the mathematical split. If the wrapper hides the branch as well, it must justify merging histories whose widths may differ. A refill that forms $Bm$ or $Bu+d$ also needs a width proof or an explicit multiword representation.

### Shuffle a mutable prefix

Assume `k ≤ len(A)`. Each successful draw finalizes one position. The swap expands to two loads followed by two stores and works when the indices coincide.

```text
shuffle(A, k)
    while k > 1 do
        j ← below(k) or need Prefix(k)
        k := k - 1
        swap(A, k, j)
    return Complete(k)
```

Resume `Prefix(k)` by calling `shuffle(A,k)` on the current array. The following trace uses four-bit words.

| Chunk | Exit | Array at exit | Words consumed in call |
|---|---|---|---|
| `[1]` starting at `[A,B,C]` | `Need(Prefix, 2)` | `[C,B,A]` | 1 |
| `[0]` on restart | `Done(Complete, 1)` | `[B,C,A]` | 1 |
| `[1,0]` from the original state | `Done(Complete, 1)` | `[B,C,A]` | 2 |

The checkpoint needs only the active length because no write occurs between starting an index draw and accepting it. Moving a swap before acceptance would require a new argument about the intermediate array.

## Source examples

All ten kernels are [checked source entries](../Kuno/Samplers/Programs.lean). Their argument lists omit tape and memory pointers. Pass the tape and arrays separately to `Entry.run`. Arithmetic preconditions such as a positive bound or a correctly precomputed threshold remain caller obligations.

| Kernel | How to express it | Boundary case to preserve |
|---|---|---|
| `kuno_mod` | Read until `u ≥ threshold(n)`, then return `u % n`. | Every rejected word advances the cursor. An empty chunk requests another word. |
| `kuno_mul` | Inline `below` with the supplied threshold. | Even bound 1 consumes a word in this implementation. |
| `kuno_batch` | Use `fused` with the supplied product threshold. | Retry the whole pair. Both positive bounds must be below $2^{32}$ for the packed ABI. |
| `kuno_geo` | Count whole zero words, then add `ctz(u)` for the first nonzero word. | Track the count across refills. The bit count must fit and avoid the exhaustion sentinel. |
| `kuno_recycle` | Run `split` on a supplied value and width. | The tail returns reusable state even though no sample was produced. |
| `kuno_cdf` | Walk weights, subtracting each skipped width from the ticket. | Skip zero weights. A miss returns the excess ticket, including for an empty table. |
| `kuno_search` | Search nondecreasing cumulative weights for the first value strictly above the ticket. | Subtract the preceding prefix sum or zero. Prove midpoint arithmetic safe and match the linear miss case. |
| `kuno_alias` | Mask the supplied word to select a column. Compare its upper 32 bits to the cutoff. Store each table row in two adjacent words. | Check power-of-two size, at most $2^{32}$ columns, cutoff up to $2^{32}$ inclusive and valid aliases. Return the original column too. |
| `kuno_dice` | Shift a supplied word low bit first. Double the interval width and update the rank using the extracted bit. | Bound 1 uses zero bits. Restrict the bound to $2^{63}$ or less. After 64 unsuccessful bits return `Spent(64)`. This entry requests no fresh words. |
| `kuno_shuffle` | Inline `below` and `swap` in a loop. | Preserve committed writes and the unfinished length when a read fails. |

## Lean implementation and proof map

| File | Main entry points |
|---|---|
| [Sampler notation](../Kuno/Sampling/Notation.lean) | Generate named slots, buffers and a checked sampling program. |
| [Sampling syntax](../Kuno/Sampling/Syntax.lean) | `Program` checks abstract draws and `Program.toEntry?` recovers the exact word fragment. |
| [Fresh semantics](../Kuno/Sampling/Semantics.lean) | `Cmd.after` calculates a law under a continuation. `Relates` couples fragments. `Contract.Equivalent` compares observed laws. |
| [Distributional refinement](../Kuno/Sampling/Refinement.lean) | `Refines` relates fragments that carry private randomness across a shared boundary. |
| [Lowering](../Kuno/Sampling/Lowering.lean) | Turn `uniform` into a checked word entry and relate the two stores at every command boundary. |
| [Syntax](../Kuno/Lang/Syntax.lean) | `Shape` fixes argument and slot counts, permissions and tag arities. `Entry` contains a `Stmt` and evidence of `Stmt.valid`. |
| [Execution](../Kuno/Lang/Execution.lean) | `Exec` is the inductive relation. `exec_iff_runSteps`, `Exec.eventually`, `Exec.deterministic` and `Exec.consumes` connect it to evaluation and the consumed prefix. |
| [Interpretation](../Kuno/Lang/Distributions.lean) | `interpret` produces a normalized pRelOL command. `Exec.tape_sem` gives a point weight at the final state. `tape_sem_iff` and `tape_diverges` give the converse and the divergent case. |
| [Input laws](../Kuno/Lang/Distributions.lean) | `finiteLaw_of_exec` lifts a total operational specification to an iid tape law. `finite_completed`, `finite_exact` and `fresh_eq_iSup` relate that law to fresh sampling. |
| [Observation contracts](../Kuno/Lang/Distributions.lean) | `Supply.law` covers replay, finite and fresh input. `fresh_of_finite` transfers projected laws to fresh sampling. `Contract.equivalent_iff_transcript` covers adaptive clients. |
| [Pair proof](../Kuno/Samplers/Integers.lean) | `Pair.scan_spec`, `Pair.rank_fused`, `Pair.finite_rank_fused` and `Pair.fresh_rank_fused` verify a source rewrite. |

Slots and buffer indices are finite. The checker validates lists of result and checkpoint fields against their declared arities. A call initializes vectors of slots and buffers, the cursor and the unread tape. `Entry.run` returns `none` for invalid input shape or insufficient evaluation depth. Use `start` and `runSteps` separately to distinguish them. Input exhaustion, faults and ordinary returns all produce an explicit result.

For example, the `separate` entry has two argument slots, no buffers, one result tag `Pair` of arity two and checkpoint tags `First` and `Second` of arities zero and one. A `Second()` exit fails the arity check. A `Second(x)` exit before the first assignment to `x` fails the definite assignment check. Whether saving `x` is *sufficient* to restart is a semantic question.

**Connect to pRelOL by structural interpretation.** [Generic.Cmd](../Kuno/Core/Calculus.lean) accepts arbitrary Lean functions as actions and propositions as guards. Kuno needs inspectable expressions to generate instructions. The translation lives in the language layer and the probability core has no sampler dependencies.

| Construct | Interpretation |
|---|---|
| Assignment, arithmetic, memory and exits | Deterministic `assign` on the execution state. An exit changes control status. |
| Sequence, branch, loop | Use `seq`, `ite` and `while`. Stopped states pass through unchanged. A loop continues only while the state is running and its guard holds. |
| Finite input | Start with an explicit tape. A read is deterministic. Use [iid](../Kuno/Core/Probability.lean) outside the program when averaging over tapes. |
| Independent fresh input | At each live read use [`Cmd.draw` with `uniform`](../Kuno/Core/Probability.lean) and increment the cursor. Keep [retry reasoning](../Kuno/Core/Retry.lean) in the proof library. |

### Boundary with Kraken

The [generated convention](compiler.md) returns a status in RAX and a cursor in RDX. It writes every result or checkpoint field to a caller-supplied frame. [compile_decode](../Kuno/Compiler.lean) recovers the source result, including arrays, for each terminating call under the machine preconditions. [Compiler.rank_fused](../Kuno/Schedule.lean) applies that theorem to both versions of the batching example.

The [hand translations](../Kuno/X64/Contracts.lean) have smaller, specialized interfaces. For example, the recycler returns a sentinel or a sample in RAX and the residual in RDX. Its caller reconstructs the new width. The differential tests compare these shared observations separately from the full decoded result.

## Reproduce the checks

Run `./scripts/check.sh` from the repository root. After a successful build, use `lake env lean tests/SamplingGate.lean` for sampling syntax or `lake env lean --run tests/LanguageGate.lean` for executable source checks.

- [SamplingGate](../tests/SamplingGate.lean) checks bounds, checkpoints, early exits, frame errors, round trips through the word language, faults, divergence and relational loop proofs. It checks all 4,368 combinations of a four-bit self-dependent bound and a tape of length at most two, plus partial shuffles and short tapes.
- [CompilerGate](../tests/CompilerGate.lean) compares 240 compiled sampler calls in Kraken with four independently written word entries for bounded integers, pairs, shuffling and geometric sampling.
- [LanguageGate](../tests/LanguageGate.lean) checks all 273 four-bit tapes of lengths zero through two at bounds 3 and 3. It compares with [scan](../Kuno/Samplers/Primitives.lean), recovers the exhaustion counts in Section 1 and tests every split point for both separate draws and shuffling.
- The same script checks 1,800 reservoir inputs and the 14 adaptive two-decision outcomes from [fourteen](../Kuno/Samplers/Recycling.lean). It exercises invalid syntax, buffer and arithmetic faults, empty tables, zero weights, bit exhaustion and early return.
- [X64Gate](../tests/X64Gate.lean) checks the source interpreter and Kraken against the same independent mathematical answers for 154 tape calls and 2,316 reservoir calls. It also checks machine stack and memory behavior.
- [CompilerGate](../tests/CompilerGate.lean) checks 15 generated entries against the interpreter and hand routines, five [library sampling paths](samplers/library-ports.md) against the interpreter, six [hand optimizations](evaluation/kernels.md) against their references, and additional arithmetic, control-flow and memory edge cases. See [the compiler checks](compiler.md) for reproduction and the boundary of the proof.
