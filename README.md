# Exact line-transversal Helly number 4d - 4 for disjoint congruent balls, d >= 3

[Ordered tests: Lean proof supplement](H03/). For d ≥ 3, when all local tests use the same prescribed order, the sharp threshold is 2d − 1 whether or not the final transversal must respect that order. These are two specializations of one formal theorem. Run H03/run.py from the H03 directory to check both. The frozen supplement retains its original review labels. This update concerns verification, with no claim of priority or external peer review. The original unordered result and its verification instructions follow.

**MercuryOM · v1.0 · Lean 4 proof**

For finite families of pairwise disjoint closed balls of a common positive radius in Euclidean dimension d ≥ 3, the exact Helly number for an unoriented line meeting every ball is **4d − 4**. Tangential hits count. See HellyBalls.lean. The formal argument uses tangential motion and convex Helly for the upper bound and a mirror construction with interpolation for sharpness. It supersedes the earlier proof outline below.

## Formal verification

[Proof directory](Lean-v1.0/) · 40 Lean files. The Lean sources match the audited snapshot byte for byte. The Windows build helper defaults to a local package directory. For replay use Windows, elan with the pinned toolchain, Python 3 with assertions enabled, and PowerShell from this directory:

    cd Lean-v1.0
    lake update
    lake exe cache get
    $env:HELLY_PACKAGES = (Resolve-Path .lake/packages).Path
    python -X utf8 -B audit.py

The project audit rebuilt local modules against cached mathlib, examined theorem statements and axiom dependencies, and replayed exports with leanchecker, con-leche and con-ron. Only the standard axioms propext, Classical.choice and Quot.sound were allowed. The bundled driver does not necessarily run every independent check. The audit does not establish novelty or constitute peer review.

AI systems assisted research, proof writing, implementation and checking. Original work © MercuryOM. All rights reserved. Third-party dependencies retain their own terms.

---

## Historical notes for the previous release

The status, scripts and checksums described below refer to the earlier version only.

Helly numbers for line transversals to disjoint congruent balls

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
