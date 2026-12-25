# Kuno · Verified sampler optimizations down to assembly

Kuno is a Lean library for optimizing random samplers and compiling them to x86-64.
A sampling rewrite preserves the distribution the caller observes. The compiler implements the chosen sampler on each random tape under Kraken’s machine semantics.

## Try a dependent draw

Draw `x` uniformly from 0 to 2, then `y` from 0 to `x`. Fusion draws one rank below 15 and reuses its remainder for `y`, drawing again when needed.

```lean
import Kuno.Sampling
open Kuno.Sampling

kuno sampler pair given 64 returns Pair(Word, Word) scratch 2 where
  var x y
  x ← uniform(3)
  y ← uniform(x + 1)
  return Pair(x, y)

def fused := pair.optimize [.find "first" (.draw pair.slots.x), .fuse "first" 5]

example : (Contract.closed (fun _ => True)).Equivalent pair fused.target :=
  fused.correct

def kernel := fused.compile { fallback := some "Empty", machine := [.registers 3, .allocate] }
#check kernel.correct
```

The pair has the same law with independent refill. The two samplers can give different answers on the same tape. See the [worked proof](Kuno/Examples/Compilation.lean).

## Build and check

Install [elan](https://github.com/leanprover/elan), Bash and Python 3.9+. The project pins Lean 4.37.0, Mathlib and Kraken.

```sh
lake exe cache get
lake build
./scripts/check.sh
```

[Guide](GUIDE.md) · [Theorem index](GUIDE.md#theorem-index) · [Application results](GUIDE.md#application-results) · [Project notes](PROGRESS.md)
