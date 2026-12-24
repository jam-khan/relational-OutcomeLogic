# Kuno · Verified sampler optimizations down to assembly

Kuno is a Lean library for changing how samplers consume randomness and compiling them to x86-64. A rewrite preserves the distribution a caller can observe. The compiler preserves the result of the chosen program on each input tape under [Kraken’s semantics](docs/compiler.md#preconditions-and-trust).

## Two 32-bit samples from one word

Take the low halves of two independent uniform words, or split a single uniform word into two halves. Both return the same distribution of pairs. For a finite buffer the contract requires at least two words, because a one-word buffer makes the first program request a refill. The caller must also hide the cursor.

```lean
import Kuno.Samplers.Packing
open Kuno.Schedule.Pack

example : Kuno.Logic.Improves contract original.body packed.body 1 :=
  improves
```

The [proof](Kuno/Samplers/Packing.lean) certifies one word saved per permitted call. It also shows how replaying a fixed tape distinguishes the programs.

## Build and check

Use Lean 4.37.0 through `elan`. Lake pins Mathlib and Kraken.

```sh
lake exe cache get
lake build
./scripts/check.sh
```

The [test guide](docs/evaluation/README.md) lists the dependencies and checks for each platform.

| Goal | Start here |
|---|---|
| Write a sampler | [Named draws and loops](docs/language.md#sampling-programs) · [Fresh-input laws](docs/language.md#fresh-input-semantics) · [Lowering to words](docs/language.md#lowering-to-words) |
| Review the research | [Worked example and reading plan](docs/guide.md) · [Evidence audit](docs/evaluation/audit.md) · [Roadmap](docs/roadmap.md) |
| Understand the system | [Architecture](docs/architecture.md) · [Language](docs/language.md) · [Theorem guide](docs/theorems.md) |
| Verify a rewrite | [Contracts](docs/contracts.md) · [Proof methods](docs/proofs.md) · [Relational rules](docs/logic.md) |
| Generate and check code | [Sampler to assembly](docs/scheduling.md#from-a-sampler-to-one-x86-64-procedure) · [Sampler rules](docs/scheduling.md#scheduling-a-sampler) · [Word schedules](docs/scheduling.md#try-a-schedule) · [Compiler and ABI](docs/compiler.md) |
| Study a sampler | [Bounded draws](docs/samplers/bounded.md) · [Shuffle](docs/samplers/shuffle.md) · [Subsets](docs/samplers/subsets.md) · [Weighted choice and recovery](docs/samplers/weighted-recovery.md) |
| Study an application | [DuckDB row sampling](docs/evaluation/database.md) · [PyTorch Geometric negative sampling](docs/evaluation/graph.md) · [PyTorch distributed sampling](docs/evaluation/distributed.md) · [llama.cpp tokens](docs/evaluation/llama.md) |
| Reproduce results | [Evaluation](docs/evaluation/README.md) · [CUDA multinomial study](docs/evaluation/multinomial.md) |
