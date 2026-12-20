# Kuno Phase 12 — Compressing random draws

The same proof rule removes a recovery ticket in speculative decoding and shrinks an inverse table for weighted sampling. The key decision is what a client can observe. A public rejected proposal can expose the first change. A visible refill request can expose the second.

The [weighted choice and recovery study](kuno-choices.md) adds an exact integer alias implementation, recorded model inputs and costs for the caller and table construction.

## A reusable rule

Let $A$ be the original finite ticket space and $B$ the replacement. Exhibit a bijection $e : A \simeq B \times C$ for a nonempty finite space $C$. The first projection of a uniform pair is uniform on $B$. To preserve the public answer, prove

$$
\forall a \in A,\quad f(a) = g(\pi_1(e(a))).
$$

The replacement samples only $B$. The discarded coordinate exists in the proof. [`ticket_eq`](../Kuno/Rewrite.lean) gives the distribution equality directly. [`fuseTickets`](../Kuno/Logic/Compression.lean) derives the state-dependent rule from pRelOL coupling and bijection rules. `Draws.of_equiv` specializes it to public replies. [`Draws.divide`](../Kuno/Logic/Bounded.lean) uses quotient and remainder as the two coordinates. `bounded_of_law` and `Draws.bounded` lift either argument to finite rejection loops, including retries, when rejection probabilities match.

## Speculative decoding with several rejecting proposals

Take draft counts $q=[1,1,0,0]$ and target counts $p=[0,0,1,1]$. Both possible proposals reject. The local offset is always zero, so using it alone would return token 2 every time. The previous guarded optimization correctly refuses this case.

| Proposal | Local offset | Rank among all rejections | Recovered token |
|---|---:|---:|---:|
| 0 | 0 | 0 | 2 |
| 1 | 0 | 1 | 3 |

In general, sample a uniform pair $(x,u)$ with $0 \le u < q_x$. This samples $x$ proportionally to its draft count. Accept $x$ when $u < p_x$. Otherwise use the ticket

$$
r = \sum_{i<x} \max(q_i-p_i,0) + u-p_x.
$$

Return the first row whose inclusive cumulative target surplus exceeds $r$. Equal totals make this a bijection from rejected decisions to recovery tickets. The [coupling](../Kuno/Logic/Ranked.lean) swaps the independent recovery ticket with this rank on rejection and leaves accepted decisions alone. Swapping twice recovers the original input.

[`ranked_compiled`](../Kuno/Compiler/Ranked.lean) proves that the original scan and the [ranked implementation](../Kuno/Lang/Tuned.lean) preserve the joint law of **acceptance flag and returned token**. On a positive total $T$, the token has probability $p_y/T$. Each compiled call preserves its own arrays and returns cursor zero because the caller supplies the tickets. The theorem covers equal totals and valid 64-bit tables with length and total surplus below $2^{64}$, under the [Kraken call assumptions](kuno-compiler.md).

**The general contract keeps the proposal and decision private.** In the example the event “proposal 0, output 3” has probability $1/4$ under independent recovery and zero under ranking. [Lean checks this counterexample](../scripts/DerivationGate.lean). A caller that fixes the proposal, exposes it in a trace or reuses it for later decisions needs a different contract. [Phase 17a](kuno-proof-study.md) proves that the proposal can be revealed safely when at most one proposal value can reject. The two extra arrays take 16 bytes per row. They contain inclusive recovery weights and exclusive rejection offsets.

## Weighted sampling with a common factor

Suppose the total is $md$ and every cumulative count is divisible by $d$. Every block of $d$ consecutive tickets identifies a single label. Sample a ticket below $m$ and index a table of $m$ labels directly. The [search proof](../Kuno/Lang/UpperBound.lean) covers equal prefixes and the omitted final total. The [table proof](../Kuno/Lang/Weighted.lean) constructs the inverse and proves its correspondence with the original strict upper bound.

For weights $[2,0,6,4]$ the CDF is $[2,2,8]$ and the total is 12. The factor 2 gives the six-entry inverse below. Both thresholds are 4. On the fixed word 3074457345618258603 the original returns label 2 and the replacement requests more input. Under iid words the joint distributions agree.

```lean
import Kuno.Schedule.Weighted
open Kuno.Schedule.Weighted

def cdf : Array (BitVec 64) := #[2, 2, 8]

#guard common cdf 12 == 2
#guard (select cdf 12 2 6 .buffered [.pin 0]).toOption.map
  (fun p => p.store.mem[0]) == some #[0, 2, 2, 2, 3, 3]

-- Shrinking the threshold from four to zero changes the finite interface.
#guard (select #[3, 6] 12 3 4 .buffered []).toOption.isNone
#guard (select #[3, 6] 12 3 4 .freshIndex []).toOption.isSome
```

[`select`](../Kuno/Schedule/Weighted.lean) takes the CDF, total, proposed factor, maximum inverse entries, observation mode and schedule. It checks sortedness, divisibility, range and capacity before constructing an inverse. `common` suggests the greatest common divisor. A smaller divisor may be useful for finite buffers.

- **Buffered.** [`finite_iff`](../Kuno/Compiler/Weighted.lean) proves that equality at every iid capacity holds exactly when $2^{64} \bmod (md) = 2^{64} \bmod m$. A single word distinguishes different thresholds. `Selection.buffered` preserves the scheduled label, status and cursor law.
- **Fresh index.** Independent unlimited refill with a private cursor permits any valid reduction. [`fresh_cost`](../Kuno/Compiler/Weighted.lean) proves normalization and gives the expected exit cursor $2^{64}/(2^{64}-(2^{64}\bmod n))$ at total $n$. [`Selection.fresh`](../Kuno/Schedule/Weighted.lean) proves that cost never increases and strictly decreases when the threshold drops.
- **Machine.** `Selection.machine` proves the scheduled inverse answer on every representable tape. `Blocks.compiled` connects both compiled programs to the finite distribution theorem. A caller implementing fresh draws with finite chunks must still supply independent refill and handle requests. The private tables, caller code and random generator are outside the machine theorem.

## Measurement

The [driver](../bench/rewrites.c) runs all five Kuno entries with the same compiler plan and prefilled words. The 256-label weighted workloads repeat weights $[0,2,5,9]$ scaled by $2^{20}$ or $2^{53}+1$. Both compact inverses have 1,024 entries (8 KiB). The first workload has no retries. The second deliberately puts the original total just above $2^{63}$. The scaled CDF control separates the benefit of changing the range from replacing binary search.

The speculative workloads have 256 tokens and 128 rejecting rows. Each row in the first half has draft mass $w$ and target mass $w/2$. The remaining target counts alternate between 1 and $w-1$. Half of decisions reject. For $w=2$, disjoint bits of one word supply all three independent inputs. For $w=2^{55}$ the independent triple uses 123 bits. The delayed control supplies a recovery ticket only on rejection. Reported words include the caller’s logical random inputs. All speculative kernels read zero internal tape words.

### Apple M4 measurements

The [60 paired rounds](../bench/results/phase12-m4/rounds.csv.gz) use the experimental ARM64 translation of Kuno’s `fast` plan with register promotion disabled. The driver rotates variant order and measures 65,536 calls per round. Times are median nanoseconds per hot call. Speedups are medians of paired reference time divided by replacement time, with 95% bootstrap intervals over rounds. The [summary](../bench/results/phase12-m4/rounds.json) records the platform, assembly hash and individual controls.

| Workload | Reference | Replacement | Speedup | Words per call |
|---|---:|---:|---:|---:|
| Weighted, exact division | 40.40 | 1.50 | 27.13× [26.85, 27.48] | 1 → 1 |
| Weighted, retry-heavy | 46.86 | 1.50 | 31.32× [30.95, 31.67] | 2.00 → 1 |
| Speculative, small | 144.95 | 29.85 | 4.88× [4.80, 4.96] | 2 → 1 |
| Speculative, wide | 146.32 | 28.40 | 5.16× [5.11, 5.20] | 2 → 1 |

**Weighted.** Replacing the binary search accounts for most of the speedup. Keeping the search and reducing only the range gave 1.00× and 1.19× respectively. Building the compact inverse in C took about 212 ns. For these fixed inputs that cost amortized in roughly six and five draws. Building the unreduced inverse would require over $2^{63}$ entries in the retry-heavy case. The reference uses a CDF and needs no such allocation.

**Speculative.** The reference scans both arrays linearly. Switching to a prepared CDF with independent recovery already cut the small and wide cases to 28.41 and 26.93 ns. Delaying the independent ticket until rejection took 27.78 and 25.59 ns at about 1.5 words per call. Ranking used one word and was 7% and 10% slower than delayed recovery. In the small case the packed independent control also used one word and took 28.37 ns. The CDF and starting-rank arrays cost about 73 ns each to prepare. These workloads show a tradeoff between work and randomness.

The measurements compare generated Kuno kernels on synthetic tables. They exclude the generator, validation, schedule selection and table preparation from call times. The linear C builders are timed separately. The proofs specify the prepared data and cover the reference and replacement entries. The benchmark controls, C driver, assembly translation to ARM64 and physical execution are tested separately. These numbers do not estimate native x86-64, Clang-generated sampler performance or end-to-end inference latency.

## Reproduce

```sh
lake build
lake env lean --run scripts/CompilerGate.lean --rewrites
python3 bench/rewrites.py --check
python3 bench/rewrites.py --rounds 60
```

The [runner](../bench/rewrites.py) assembles the emitted x86-64, replays Kraken vectors and checks an independent oracle. It enumerates all positive equal-total pairs of four-token tables with counts from 0 to 2. Timing runs write raw CSV and a JSON summary under `.lake/build/rewrites/`. The full `./scripts/check.sh` includes the correctness checks and a timed-driver smoke test.
