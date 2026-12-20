# Kuno Phase 10 — What may a sampler optimization change?

Can we get two independent uniform 32-bit samples from one uniform 64-bit draw? Yes. Replacing a two-draw sampler with that implementation depends on the caller’s input policy and which parts of each exit it can observe.

## One optimization, five experiments

[`Pack.original`](../Kuno/Schedule/Pack.lean) returns the low halves of two words. `Pack.packed` returns the two halves of one word. Transposing the middle two halves is a bijection on uniform word pairs. It matches the returned values while changing how many words the program consumes.

| Input | Original | Packed | Same law with the cursor hidden? |
|---|---|---|---|
| Empty tape | `Need(Restart)`, cursor 0 | Same | Yes, neither produces a sample |
| One uniform word | `Need(Restart)`, cursor 1 | Returns a pair, cursor 1 | **No**, exhaustion is visible |
| At least two independent uniform words | Returns a pair, cursor 2 | Returns a pair, cursor 1 | Yes |
| Fresh independent draws | Returns a pair, cursor 2 | Returns a pair, cursor 1 | Yes |
| Replay the specific tape `[0, 1]` | Returns `(0, 1)` | Returns `(0, 0)` | **No**, the samples differ |

Lean proves the finite classification for **every** capacity in `Pack.finite_closed_iff`. The optimization contract admits the two productive random cases. `Pack.word_saving` proves that both laws have mass one and the expected word count drops from two to one. `Pack.full_ne` proves that exposing the cursor distinguishes them. `Pack.replay_ne` checks the last row. These are consumption results. Elapsed time requires a separate measurement.

## The contract

[Observation.lean](../Kuno/Lang/Observation.lean) uses the existing [pRelOL interpretation](../Kuno/Lang/Semantics.lean). A `Contract` specifies which starting stores and supplies are allowed and a function `observe` on the exit record.

| Supply | Meaning of one call |
|---|---|
| `.replay xs` | Run on the specified tape, giving a point mass at the result or zero on divergence. |
| `.finite k` | Average over exactly `k` independent uniform words, retaining every exit on exhaustion. |
| `.fresh` | Draw an independent uniform word whenever execution reaches a live read. |

Use `id` to include the cursor. `Result.closed` hides just the cursor and keeps the full control value and all arrays. This includes request tags, checkpoint payloads, faults and committed writes. A custom projection specifies precisely what its caller sees. A projection preserves total mass. A divergent path contributes zero, and no law here renormalizes successes.

For a permitted request $q$ (store and supply), write $L_I(P,q)$ for the law of the visible reply. Write $H_I(P,C,n)$ for the law of the requests and replies through at most $n$ calls by client $C$. The theorem `Contract.equivalent_iff_transcript` gives a one-call proof obligation.

$$
\underbrace{\forall q \in I,\quad L_I(P,q)=L_I(Q,q)}_{\text{Contract.Equivalent}}
\quad\Longleftrightarrow\quad
\forall C,n,\quad H_I(P,C,n)=H_I(Q,C,n).
$$

Clients can randomize, stop early or choose later inputs and capacities using earlier replies. The forward proof follows each decision in the history. For the converse a client can make just the distinguishing call.

[Phase 11](kuno-logic.md) derives these contracts from pRelOL proofs and tracks expected word savings.

## Using a verified schedule

The example lifts the packing proof through **any** exact schedule on the packed entry, then applies the adaptive-client theorem.

```lean
import Kuno.Schedule.Pack
open Kuno.Schedule Kuno.Schedule.Pack

example (a : Artifact packed) (client : contract.Client) (n : Nat) :
    contract.transcript original.body client n [] =
    contract.transcript a.entry.body client n [] := by
  apply (contract.equivalent_iff_transcript _ _).mp _ client n
  exact (closedRule.schedule a).equivalent (fun y => y.1.needs) (fun _ => rfl)
```

- [`Pair.law_rank_fused`](../Kuno/Lang/Pair.lean) gives the stronger case. Removing the rank division preserves the complete result on each tape under the pair preconditions. `Supply.eq_of_replay` transfers that simulation to both random supplies.
- [`Rule.equivalent`](../Kuno/Schedule/Law.lean) lifts a finite rule when the observation can identify requests. For an initial store that is not already requesting input, `fresh_of_finite` only needs agreement at all sufficiently large capacities. It uses the [increasing limit of completed outcomes](../Kuno/Lang/Refill.lean), including faults.
- [`Rule.compiled`](../Kuno/Schedule/Law.lean) connects a finite rule to decoded machine answers under the [compiler assumptions](kuno-compiler.md). The machine still returns the optimized cursor. A wrapper must enforce any claim that it is private.

## Scope

Calls start at cursor zero. Random supplies are independent between calls. Public state can be fed back through the next store. A shared unread suffix or persistent private reservoir requires an additional argument about its distribution given the history. The [adaptive recycling proof](kuno-proof-interface.md) uses [conditional uniformity](../Kuno/Recycle.lean) to carry private randomness across requests. Fresh draws specify an ideal source. A concrete chunked implementation needs a resumption proof and a provider that makes progress.

Equality alone does not establish a target distribution, fault freedom or almost-sure termination. `exitWords` charges recorded exits, including requests and faults. Prove total mass one before interpreting it as the expected word consumption of a complete call.

Run `lake build Kuno.Schedule.Pack` for the proofs or `./scripts/check.sh` for the full checks. The [compiler backlog](kuno-compiler-backlog.md) records the deferred work on code generation.
