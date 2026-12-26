# Helly numbers for line transversals to disjoint congruent balls

**MercuryOM · Research draft v0.2 · 27 December 2026**

**Proposed exact value: $H_d=4d-4$ for all integers $d \ge 3$.** In particular, the three-dimensional threshold is eight.

Three separate internal AI reviews examined the original arguments and reported no blocking gap. Lean formalization is in progress. The result has not undergone external peer review and priority is unconfirmed. [Review summary and shorter counting argument](Review.md) · [Original candidate](https://github.com/MercuryOM/helly-line-transversals-unit-balls/tree/v0.1-candidate)

> **研究稿 v0.2**　上下界已通过三路内部 AI 审查。Lean 形式化进行中，尚未经过外部同行评议。

Let $H_d$ be the least integer such that a finite family of pairwise disjoint congruent closed balls of positive radius in Euclidean $d$-space admits a common line transversal whenever every subfamily of at most $H_d$ balls does. No order is prescribed. The balls may not touch one another. The line may be tangent to a ball.

## Arguments in Chinese

- [Upper bound](Upper.md) — proposed small obstructions for prescribed orders, consistency of deletion orders and overlap of obstructions.
- [Topological assumptions and references](Reduction.md) — multinerves, components and the distinction between counting orders and finding a transversal.
- [Lower bound](Lower.md) — proposed rational configurations of size $4d-4$ with no transversal, although every single deletion admits one.

The earlier Lean proof for geometric permutations concerns a different theorem. It does not certify either bound here.

## Reproduce the finite checks

In a disposable copy, use Python 3.11 or later with assertions enabled and no third-party packages. Run from the repository root. The generators overwrite the example JSON files.

```sh
python orders.py
python eight.py
python rational.py 3 4 5 6
```

Compare stdout with [orders.log](orders.log), [eight.log](eight.log) and [rational.log](rational.log). The two three-dimensional examples use different parameters. The checks cover finite order comparisons, rational separations, deletion witnesses and selected arithmetic estimates. Missing a deleted ball with one particular line does not rule out another line through the full family. That exclusion relies on the analytic argument in Lower.md. The scripts do not prove the general theorem.

AI tools contributed substantially to the proposed proofs, code and writing. All rights reserved for original contributions.
