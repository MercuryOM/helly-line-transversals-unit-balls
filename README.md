# Candidate: Helly numbers for line transversals to disjoint congruent balls

**MercuryOM · Candidate v0.1 · 27 December 2026 · Unverified research draft**

> **候选答案，尚未通过独立审查。** 三份审查正在进行。本文未经过同行评议或 Lean 形式化，未确认优先权。请勿作为已证明定理引用。

Let $H_d$ be the least integer such that a finite family of pairwise disjoint congruent closed balls of positive radius in Euclidean $d$-space admits a common line transversal whenever every subfamily of at most $H_d$ balls does. No order is prescribed. The balls may not touch one another. The line may be tangent to a ball.

**Proposed answer:** $H_d=4d-4$ for every integer $d \ge 3$. This predicts 8, 12 and 16 in dimensions 3, 4 and 5. Both inequalities are under review. No priority claim is made.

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

AI tools contributed substantially to the proposed proofs, code and writing. This snapshot precedes independent review. All rights reserved for original contributions.
