# Verified guarantees

These names resolve after `import Kuno`. The [documentation check](../tests/DocGate.lean) checks the declaration and its source file in Lean.

## Sampling syntax

| Result | Guarantee |
|---|---|
| [`Kuno.Sampling.Cmd.check_uniform_iff`](../Kuno/Sampling/Syntax.lean) | Check the bound and every checkpoint field against the slots initialized before a draw. |
| [`Kuno.Sampling.Cmd.check_ofStmt`](../Kuno/Sampling/Syntax.lean) | Preserve the static check of any word fragment, including rejected ones. |
| [`Kuno.Sampling.Program.toEntry?_eq_some_iff`](../Kuno/Sampling/Syntax.lean) | Recover an executable entry exactly when the sampling program is its literal embedding. |

## Fresh sampling laws

| Result | Guarantee |
|---|---|
| [`Kuno.Sampling.Cmd.uniform_point`](../Kuno/Sampling/Semantics.lean) | Each legal successor of a live bounded draw has mass 1/n. |
| [`Kuno.Sampling.Program.law_ofEntry`](../Kuno/Sampling/Semantics.lean) | Embedding a word entry preserves its full fresh law, including its cursor. |
| [`Kuno.Sampling.Relates.loop`](../Kuno/Sampling/Semantics.lean) | Lift a body coupling through synchronized loops using an invariant. |
| [`Kuno.Sampling.Relates.observe`](../Kuno/Sampling/Semantics.lean) | Relate public results across different local frames. |
| [`Kuno.Sampling.Refines.exists_iff_quad`](../Kuno/Sampling/Refinement.lean) | Characterize transport of every common input mixture by a single abstract transition. |
| [`Kuno.Sampling.relates_iff_refines`](../Kuno/Sampling/Refinement.lean) | Recover state couplings exactly when the rows are point masses on related pairs. |
| [`Kuno.Sampling.Refines.reconstruct_iff`](../Kuno/Sampling/Refinement.lean) | Reduce a private reservoir on one side to a reconstruction equation. |
| [`Kuno.Sampling.Refines.reconstructOn`](../Kuno/Sampling/Refinement.lean) | Restrict that equation to legal inputs and prove that every reachable exit is legal. |
| [`Kuno.Sampling.Refines.seq`](../Kuno/Sampling/Refinement.lean) | Compose two steps that share the conditional laws at the intermediate boundary. |
| [`Kuno.Sampling.Refines.ofCases`](../Kuno/Sampling/Refinement.lean) | Combine only the reachable conditional cases with their original probabilities. |
| [`Kuno.Sampling.Refines.change`](../Kuno/Sampling/Refinement.lean) | Change the representation of both exit rows using the same random choice. |
| [`Kuno.Sampling.Refines.loop`](../Kuno/Sampling/Refinement.lean) | Carry private distributions around a loop whose guard is determined by the shared index. |
| [`Kuno.Sampling.Contract.Equivalent.ofRefines`](../Kuno/Sampling/Refinement.lean) | Close a proof by checking legal inputs and observable exits. |
| [`Kuno.Sampling.Examples.draws_point`](../Kuno/Sampling/Examples.lean) | Give each legal pair probability 1/(ab) for arbitrary positive 64-bit bounds. |
| [`Kuno.Sampling.Examples.packed_closed`](../Kuno/Sampling/Examples.lean) | Replace two positive draws by one when the product fits in a 64-bit bound. |
| [`Kuno.Sampling.Examples.packed_cursors`](../Kuno/Sampling/Examples.lean) | Establish the exact source draw counts of two and one for that replacement. |
| [`Kuno.Sampling.Examples.delay_closed`](../Kuno/Sampling/Examples.lean) | Preserve the reply and memory when the second draw is delayed. |
| [`Kuno.Sampling.Examples.delay_counting`](../Kuno/Sampling/Examples.lean) | Distinguish the same programs by observing the cursor. |
| [`Kuno.Sampling.Examples.delay_cost`](../Kuno/Sampling/Examples.lean) | Prove termination with probability one and compare expected source draws. |
| [`Kuno.Sampling.Examples.shuffle_permutation`](../Kuno/Sampling/Examples.lean) | Produce each permutation of the three-element input with probability 1/6. |

## Local replacement and draw rules

| Result | Guarantee |
|---|---|
| [`Kuno.Sampling.Cmd.liveIn`](../Kuno/Sampling/Context.lean) | Compute the input slots demanded by the rest of the program, including later loop visits. |
| [`Kuno.Sampling.Relates.frame`](../Kuno/Sampling/Context.lean) | Agreement on those inputs suffices to preserve control, buffers and live outputs. |
| [`Kuno.Sampling.Relates.atDemand`](../Kuno/Sampling/Schedule.lean) | Lift a local equivalence using the source's computed input demand. |
| [`Kuno.Sampling.Schedule.Rule`](../Kuno/Sampling/Schedule.lean) | Package a matcher with replacement syntax, proof obligations and a contextual proof. |
| [`Kuno.Sampling.Schedule.Rule.ofProof`](../Kuno/Sampling/Schedule.lean) | Turn a local theorem into an edit that checks the matched syntax and live outputs. |
| [`Kuno.Sampling.Schedule.bounds_sound`](../Kuno/Sampling/Schedule.lean) | Infer machine-word bounds safely, including when arithmetic could wrap. |
| [`Kuno.Sampling.Transform.drop`](../Kuno/Sampling/Transforms.lean) | Remove a positive draw whose value cannot be observed. |
| [`Kuno.Sampling.Transform.delay`](../Kuno/Sampling/Transforms.lean) | Postpone a draw across an independent guard and skip it on unused paths. |
| [`Kuno.Sampling.Transform.swap`](../Kuno/Sampling/Transforms.lean) | Exchange neighboring draws with independent, positive bounds. |
| [`Kuno.Sampling.Transform.compress`](../Kuno/Sampling/Transforms.lean) | Divide an aligned ticket tree by a common factor. |
| [`Kuno.Sampling.Transform.shift_correct`](../Kuno/Sampling/Transforms.lean) | Decode a power-of-two rank using a shift and mask. |
| [`Kuno.Sampling.Program.optimize`](../Kuno/Sampling/Schedule.lean) | Generate a checked replacement and its fresh-input correctness proof from a script. |
| [`Kuno.Sampling.Schedule.Plan.follow`](../Kuno/Sampling/Schedule.lean) | Compose two schedules under the same closed observation. |
| [`Kuno.Sampling.Relates.protect`](../Kuno/Sampling/Context.lean) | Preserve a relation on untouched slots or buffers through a local replacement. |
| [`Kuno.Sampling.Draw.factor`](../Kuno/Sampling/Rules.lean) | Equal preimage counts give a private uniform offset conditional on the public label. |
| [`Kuno.Sampling.Draw.label_mass`](../Kuno/Sampling/Rules.lean) | Recover each label’s probability from the same counts. |
| [`Kuno.Sampling.Draw.residual`](../Kuno/Sampling/Rules.lean) | Characterize all fallback distributions that complete a given prefix. |
| [`Kuno.Sampling.Draw.fallback_iff`](../Kuno/Sampling/Rules.lean) | Determine each required fallback probability and reject excess direct mass. |
| [`Kuno.Sampling.Draw.recycle`](../Kuno/Sampling/Rules.lean) | Use whole blocks of saved ranks and redraw only on the tail. |
| [`Kuno.Sampling.Draw.interval`](../Kuno/Sampling/Rules.lean) | Skip an independent draw when the two endpoints have the same monotone label. |
| [`Kuno.Sampling.Fusion.packed`](../Kuno/Sampling/Fusion.lean) | Pack independent draws inside an arbitrary live frame. |
| [`Kuno.Sampling.Fusion.dependentOn`](../Kuno/Sampling/Fusion.lean) | Fuse a pair under a precondition with a positive second bound on reachable states. |
| [`Kuno.Sampling.Examples.fusedWith_closed`](../Kuno/Sampling/Examples.lean) | Prove the dependent pair optimization for any width and fitting positive bounds. |
| [`Kuno.Sampling.Examples.collect_closed`](../Kuno/Sampling/Examples.lean) | Preserve the count and buffer together after an adaptive loop. |
| [`Kuno.Sampling.Examples.Table.compress`](../Kuno/Sampling/Examples.lean) | Halve a weighted table’s ticket range while preserving the label distribution. |
| [`Kuno.Sampling.Examples.recover_law`](../Kuno/Sampling/Examples.lean) | Use a three-bit wide multiply to recover a weighted answer while retaining the proposal. |

## Internal steps and loop transformations

| Result | Guarantee |
|---|---|
| [`Kuno.Sampling.Resolve.Round.finite`](../Kuno/Sampling/Loops.lean) | Identify the exact exit weights after any finite number of rounds. |
| [`Kuno.Sampling.Resolve.mass_exits`](../Kuno/Sampling/Loops.lean) | Account for both completed and pending mass after each round. |
| [`Kuno.Sampling.Resolve.Round.limit`](../Kuno/Sampling/Loops.lean) | Identify the unbounded loop law even when retries can continue forever. |
| [`Kuno.Sampling.Resolve.Round.resolve`](../Kuno/Sampling/Loops.lean) | Justify a proposed exit law from a recurrence and a progress proof. |
| [`Kuno.Sampling.Resolve.Progress.blocks`](../Kuno/Sampling/Loops.lean) | Establish progress when a block of steps has a uniform chance of finishing. |
| [`Kuno.Sampling.Refines.resolveRight`](../Kuno/Sampling/Loops.lean) | Replace one reference transition with a loop that may take private steps. |
| [`Kuno.Sampling.Cmd.run_group`](../Kuno/Sampling/Loops.lean) | Preserve the complete fresh state law when grouping two guarded iterations. |
| [`Kuno.Sampling.Prefetch.loop`](../Kuno/Sampling/Cache.lean) | Cache the second answer across a possibly randomized first visit. |
| [`Kuno.Sampling.Prefetch.recycle_loop`](../Kuno/Sampling/Cache.lean) | Save a rank across a visit and refill only on the incomplete block if the loop continues. |
| [`Kuno.Sampling.Examples.third_closed`](../Kuno/Sampling/Examples.lean) | Prove that a retry loop which complements the next coin gives the target one-third probability. |
| [`Kuno.Sampling.Examples.shuffleGrouped_law`](../Kuno/Sampling/Examples.lean) | Group successive in-place swaps for every initial store. |
| [`Kuno.Sampling.Digits.dependent`](../Kuno/Sampling/Digits.lean) | Match all six pair probabilities with a four-phase decoder. |
| [`Kuno.Sampling.Digits.prefix_mass`](../Kuno/Sampling/Digits.lean) | Calculate the exact pending probability at any depth. |

## Expected random words

| Result | Guarantee |
|---|---|
| [`Kuno.Sampling.Amortized.seq`](../Kuno/Sampling/Cost.lean) | Carry a finite expected credit into a continuation and add the expected savings. |
| [`Kuno.Sampling.Amortized.cases`](../Kuno/Sampling/Cost.lean) | Mix input rows, savings and credit with the same probabilities. |
| [`Kuno.Sampling.Amortized.branch`](../Kuno/Sampling/Cost.lean) | Use different transitions and savings under an observable test. |
| [`Kuno.Sampling.Amortized.loop`](../Kuno/Sampling/Cost.lean) | Charge every visited iteration, including unfinished paths. |
| [`Kuno.Sampling.Cmd.work_group`](../Kuno/Sampling/Cost.lean) | Preserve expected consumption when grouping two guarded iterations. |
| [`Kuno.Sampling.Prefetch.work`](../Kuno/Sampling/Cache.lean) | Bound expected words including a possible unmatched final visit. |
| [`Kuno.Sampling.Examples.bitRun_words`](../Kuno/Sampling/Examples.lean) | Instantiate the pair bound on a generated adaptive buffer loop. |
| [`Kuno.Sampling.Examples.fourBits_lower`](../Kuno/Sampling/Examples.lean) | Prove almost-sure termination and a four-bit batch bound on lowered word consumption. |
| [`Kuno.Sampling.Resolve.Round.work`](../Kuno/Sampling/Cost.lean) | Use the exit proof’s conditional state law to charge private rounds. |
| [`Kuno.Sampling.Resolve.Progress.work_eq`](../Kuno/Sampling/Cost.lean) | Verify a bounded solution of the expected cost recurrence. |
| [`Kuno.Sampling.Program.lower_words`](../Kuno/Sampling/Lowering.lean) | Identify expected physical reads with the lowered cursor for normalized calls. |
| [`Kuno.Sampling.Amortized.improves`](../Kuno/Sampling/Lowering.lean) | Deduct initial credit and certify the saving on the lowered entries. |
| [`Kuno.Sampling.Fusion.fuse_words`](../Kuno/Sampling/Fusion.lean) | Compute the exact cost of a fused pair with a state-dependent second bound. |
| [`Kuno.Sampling.Schedule.Plan.Saves.follow`](../Kuno/Sampling/Schedule.lean) | Add guaranteed word savings on a shared input domain. |
| [`Kuno.Sampling.Schedule.Plan.Saves.lower`](../Kuno/Sampling/Schedule.lean) | Transfer a schedule's cost certificate to checked word programs. |
| [`Kuno.Sampling.Examples.fused_improves`](../Kuno/Sampling/Examples.lean) | Save 61/75 of a four-bit word on the dependent pair. |
| [`Kuno.Sampling.Examples.third_improves`](../Kuno/Sampling/Examples.lean) | Save 4/21 of a three-bit word on the one-third coin. |
| [`Kuno.Sampling.Examples.shuffleGrouped_words`](../Kuno/Sampling/Examples.lean) | Show that grouping shuffle iterations on its own saves no words. |
| [`Kuno.Sampling.Digits.expected_words`](../Kuno/Sampling/Digits.lean) | Establish the exact mean of 1723/1365 four-bit words for the decoder. |
| [`Kuno.Sampling.Digits.prefix_optimal`](../Kuno/Sampling/Digits.lean) | Bound the unresolved mass of every deterministic prefix decision meeting the label quotas. |
| [`Kuno.Sampling.Digits.optimal`](../Kuno/Sampling/Digits.lean) | Sum the prefix bounds to obtain a lower bound on expected reads. |
| [`Kuno.Sampling.Cache.law`](../Kuno/Sampling/Cache.lean) | Preserve the client’s final state law when reusing bits across requests. |
| [`Kuno.Sampling.Cache.adaptive`](../Kuno/Sampling/Cache.lean) | Bound the cost of a client whose stopping decision depends on earlier bits. |
| [`Kuno.Sampling.Cache.empty_words`](../Kuno/Sampling/Cache.lean) | Charge exactly ceil(n/w) words for a fixed number of bits from an empty cache. |

## From bounded draws to assembly

| Result | Guarantee |
|---|---|
| [`Kuno.Lang.fresh_bind_of_exec`](../Kuno/Lang/Distributions.lean) | Pass a finite implementation's private store and physical cursor to a fresh continuation. |
| [`Kuno.Sampling.Lowering.bounded_exec`](../Kuno/Sampling/Lowering.lean) | Match the mathematical scan on every finite tape, including checkpoints and rejected words. |
| [`Kuno.Sampling.Lowering.bounded_words`](../Kuno/Sampling/Lowering.lean) | Compute the exact expected physical word count for one positive draw. |
| [`Kuno.Sampling.Program.lower_total`](../Kuno/Sampling/Lowering.lean) | Terminate on every finite tape when only lowering introduces loops. |
| [`Kuno.Sampling.Lowering.responsive_total`](../Kuno/Sampling/Lowering.lean) | Terminate on every finite tape when each continuing loop visit consumes input. |
| [`Kuno.Sampling.Program.lower_closed`](../Kuno/Sampling/Lowering.lean) | Preserve the fresh law of returns, faults and memory through lowering. |
| [`Kuno.Sampling.Program.lower_counting`](../Kuno/Sampling/Lowering.lean) | Preserve the counter as well when all positive bounds divide the word range. |
| [`Kuno.Sampling.Contract.Equivalent.lower`](../Kuno/Sampling/Lowering.lean) | Carry a closed equivalence proof over to both lowered programs. |
| [`Kuno.Sampling.Examples.delay_improves`](../Kuno/Sampling/Examples.lean) | Certify an expected saving of half a physical word per fresh call. |
| [`Kuno.Sampling.Program.compiled`](../Kuno/Sampling.lean) | Combine a finite-tape specification with Kraken decoding and the abstract fresh law. |
| [`Kuno.Sampling.Contract.Equivalent.compiled`](../Kuno/Sampling.lean) | Compile a loop-free optimized program against its reference law under independent refill. |
| [`Kuno.Sampling.Contract.Equivalent.compiled_words`](../Kuno/Sampling.lean) | Carry an exact expected word cost through a loop-free optimized program to completed Kraken replies. |
| [`Kuno.Sampling.Examples.six_compiled`](../Kuno/Sampling.lean) | Compile the factor-six dependent pair and account for its single bounded scan. |
| [`Kuno.Sampling.Examples.fused_compiled`](../Kuno/Sampling.lean) | Relate every valid Kraken plan for the 64-bit fused sampler to the two-draw source. |
| [`Kuno.Sampling.Examples.draws_compiled`](../Kuno/Sampling.lean) | Implement both scans exactly on every tape and return a uniform pair under independent refill. |
| [`Kuno.Sampling.Program.compile`](../Kuno/Sampling/Compilation.lean) | Build one checked artifact from sampling and machine schedules. |
| [`Kuno.Sampling.Artifact.correct`](../Kuno/Sampling/Compilation.lean) | Connect the selected Kraken code on each tape to the original fresh-input law. |
| [`Kuno.Sampling.Artifact.correctOfTotal`](../Kuno/Sampling/Compilation.lean) | Discharge finite-tape termination separately for loops with other progress measures. |
| [`Kuno.Sampling.Artifact.Correct.saves`](../Kuno/Sampling/Compilation.lean) | Transfer a proved saving to the expected cursor of completed machine calls. |
| [`Kuno.Sampling.Artifact.correctWithCost`](../Kuno/Sampling/Compilation.lean) | Check that a separately proved cost bound refers to the sampler actually generated. |
| [`Kuno.Sampling.Examples.pairKernel_correct`](../Kuno/Sampling.lean) | Fuse the pair and peel a retry loop while retaining the complete exit frame. |
| [`Kuno.Sampling.Examples.bitKernel_correct`](../Kuno/Sampling.lean) | Carry the four-bit bound through register allocation and private-cell reuse. |

## Replacing one sampler with another

| Result | What to use it for |
|---|---|
| [`Kuno.Lang.Contract.equivalent_iff_transcript`](../Kuno/Lang/Distributions.lean) | Lift one-call equality to every bounded adaptive client with independent supplies. |
| [`Kuno.Lang.Contract.Equivalent.bind`](../Kuno/Rewrite.lean) | Run a continuation that sees only the public reply. |
| [`Kuno.Logic.ticket_eq`](../Kuno/Rewrite.lean) | Drop an independent nonempty ticket coordinate. |
| [`Kuno.Logic.Improves.trans`](../Kuno/Rewrite.lean) | Add expected word savings under one fixed contract. |
| [`Kuno.Logic.Proves.sound`](../Kuno/Logic.lean) | Export a relational proof as an equality of observed laws. |
| [`Kuno.Logic.proves_iff_transcript`](../Kuno/Completeness.lean) | Characterize derivability for unrestricted assertions by client indistinguishability. |
| [`RelOL.Generic.Derives.sound`](../Kuno/Core/Calculus.lean) | Interpret a command derivation in the outcome semantics. |
| [`RelOL.Generic.Derives.complete`](../Kuno/Completeness.lean) | Derive a valid semantic specification using arbitrary outcome assertions. |

## Sampling algorithms

| Result | Guarantee and assumptions |
|---|---|
| [`Kuno.UniformState.step`](../Kuno/Samplers/Recycling.lean) | Preserve uniformity of the residual conditional on the public history, including rejection. |
| [`Kuno.redraw_eq_iff`](../Kuno/Samplers/Recycling.lean) | Characterize exactly when redrawing the private integer preserves the joint law. |
| [`Kuno.Schedule.Pack.compiled_saving`](../Kuno/Samplers/Packing.lean) | Save one word on every admitted packed call while hiding the cursor. |
| [`Kuno.Schedule.Pack.four_lanes`](../Kuno/Samplers/Packing.lean) | Using all four independent lanes preserves the joint decoded result under a uniform product law. |
| [`Kuno.Shuffle.compiled`](../Kuno/Samplers/Shuffle.lean) | Give each permutation of positions equal weight under independent refill. |
| [`Kuno.Subset.compiled`](../Kuno/Samplers/Subset.lean) | Return a uniform unordered subset with reservoir sampling or Floyd’s algorithm. |
| [`Kuno.Subset.Partial.execute`](../Kuno/Samplers/Selection.lean) | Relate the shuffle suffix and cursor to the complementary reservoir on every tape. |
| [`Kuno.Subset.selected_compiled`](../Kuno/Samplers/Selection.lean) | Bound the selected workspace and connect scheduled scratch returns to the uniform set law. |
| [`Kuno.Subset.Bits.compiled`](../Kuno/Samplers/Bitmap.lean) | Use bitmap membership under the workspace and size assumptions. |
| [`Kuno.Lang.Programs.Weighted.Blocks.compiled`](../Kuno/Samplers/Weighted.lean) | Compress the lookup table while preserving finite requests and cursor when thresholds agree. |
| [`Kuno.Alias.compiled`](../Kuno/Samplers/Alias.lean) | Relate integer alias construction and scheduled lookup to the weighted index law. |
| [`Kuno.Speculative.ranked_compiled`](../Kuno/Samplers/Recovery.lean) | Preserve acceptance and token jointly when the proposal is private. |

## Sampling table rows

| Result | Guarantee and assumptions |
|---|---|
| [`Kuno.Database.certify`](../Kuno/Applications/Database.lean) | Check coverage using the count and bounds when physical IDs are unique and payloads are stable. |
| [`Kuno.Database.keys_valid`](../Kuno/Applications/Database.lean) | Each successful buffer exposes exactly the sampled positions, once each, without scratch words. |
| [`Kuno.Database.equivalent`](../Kuno/Applications/Database.lean) | The scan and the ID join give the same distribution of unordered rows on a dense snapshot, including repeated values. |
| [`Kuno.Database.prefix_probability`](../Kuno/Applications/Database.lean) | Compute the exact probability that every sampled ID falls within a given prefix. |
| [`Kuno.Database.fixed_quota_ne`](../Kuno/Applications/Database.lean) | A fixed count from a suffix cannot be uniform when a nonempty sample can fit in the prefix. |
| [`Kuno.Database.compiled`](../Kuno/Applications/Database.lean) | Connect the scheduled Kraken returns to the mathematical join under fresh independent refill. |

## Sampling negative edges

| Result | Guarantee and assumptions |
|---|---|
| [`Kuno.Graph.skip_rank`](../Kuno/Applications/Graph.lean) | Recover a missing edge code by skipping sorted forbidden codes, including tied offsets. |
| [`Kuno.Graph.position_edge`](../Kuno/Applications/Graph.lean) | Each rank maps to an absent, directed, non-loop edge with the same rank. |
| [`Kuno.Graph.valid`](../Kuno/Applications/Graph.lean) | Every reply in the support has exactly the requested number of distinct eligible edges. |
| [`Kuno.Graph.uniform`](../Kuno/Applications/Graph.lean) | Every eligible unordered sample has probability one over the number of such samples. |
| [`Kuno.Graph.prefix_ne`](../Kuno/Applications/Graph.lean) | Taking a fixed nonempty proper prefix of the missing edges violates uniformity. |
| [`Kuno.Graph.compiled`](../Kuno/Applications/Graph.lean) | The scheduled Kraken position sampler followed by mathematical rank lookup implements the edge law under independent refill. |

## Distributed epochs

| Result | Guarantee and assumptions |
|---|---|
| [`Kuno.Distributed.share`](../Kuno/Applications/Distributed.lean) | Reading one published permutation gives exactly the rank streams of identical local replays, including padding or dropping. |
| [`Kuno.Distributed.synchronized`](../Kuno/Applications/Distributed.lean) | On one immutable snapshot of requests, every rank rejects disagreement or receives its requested stream. |
| [`Kuno.Distributed.balanced`](../Kuno/Applications/Distributed.lean) | Every rank receives the same number of positions. |
| [`Kuno.Distributed.multiplicity`](../Kuno/Applications/Distributed.lean) | Count all copies of a position even when padding cycles through the data multiple times. |
| [`Kuno.Distributed.drop_probability`](../Kuno/Applications/Distributed.lean) | Dropping the shuffled tail keeps a uniform subset of the required size. |
| [`Kuno.Distributed.pad_probability`](../Kuno/Applications/Distributed.lean) | The original IDs receiving an extra copy form a uniform subset. |
| [`Kuno.Distributed.compiled`](../Kuno/Applications/Distributed.lean) | With independent refill, the scheduled shuffle and mathematical rank lookup induce the joint law of all ordered streams. |

## Token sampling

| Result | Guarantee and assumptions |
|---|---|
| [`Kuno.Tokens.prune`](../Kuno/Applications/Tokens.lean) | Keeping all scores at or above a threshold witnessed by k positions preserves the first k under a fixed ranking. |
| [`Kuno.Tokens.nucleus`](../Kuno/Applications/Tokens.lean) | With exact real arithmetic, the shortest top-p prefix and the renormalized probabilities can use the same unnormalized prefix sums. |
| [`Kuno.Tokens.crossing`](../Kuno/Applications/Tokens.lean) | Compare a ticket with a rounded cut using the strict inverse-CDF test. |
| [`Kuno.Tokens.interval`](../Kuno/Applications/Tokens.lean) | Each row receives a half-open interval of tickets. Equal endpoints give an empty interval. |
| [`Kuno.Tokens.error`](../Kuno/Applications/Tokens.lean) | Rounding changes the probability of any cumulative interval by less than one part in 2⁵³. |
| [`Kuno.Tokens.valid`](../Kuno/Applications/Tokens.lean) | Build a valid weighted table from ordered cumulative probabilities in the unit interval. |
| [`Kuno.Tokens.compiled`](../Kuno/Applications/Tokens.lean) | The scheduled Kraken entry consumes one word and returns the grid index. Looking up its token ID gives the uniform-ticket law. |

## Compilation

| Result | Guarantee and assumptions |
|---|---|
| [`Kuno.Compiler.compileWith_decode`](../Kuno/Compiler.lean) | Decode each terminating source run under a valid layout, input and tag encoding. |
| [`Kuno.Schedule.Artifact.correct`](../Kuno/Schedule.lean) | Apply a checked schedule and keep the original calling convention. |
| [`Kuno.Schedule.Artifact.scratch_correct`](../Kuno/Schedule.lean) | Permit differences in private scalar slots while preserving decoded results. |
| [`Kuno.Schedule.Chain`](../Kuno/Schedule.lean) | Compose calls with different layouts and views under a common supply and budget. |
| [`Kuno.Schedule.Rule.compiled`](../Kuno/Schedule.lean) | Connect an observed finite-input law with the implementation of the replacement. |

The [compiler guide](compiler.md) describes the machine assumptions. A distributional rewrite can return different results on a fixed tape. Each compiled entry must still implement its own source for that tape.
