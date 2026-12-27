# Internal review of the v0.1 candidate

The three AI reviews assessed the same draft separately. No mandatory mathematical correction was identified. The proof arguments and computational examples are preserved here. This report summarizes the checks and records an optional simplification.

| Scope | Checks and limits |
| --- | --- |
| Upper bound | Multinerve homology, prescribed orders, the six- and seven-ball cases, and compatibility of deletion orders. A finite stress test covered 209,124 normalized nine-label tables. |
| Lower bound | Separation, exclusion of every common line, deletion witnesses and the choice of parameters in arbitrary dimension. The eight-ball example passed 28 separation, 56 hit and 8 miss checks. |
| Both bounds and literature | Rechecked the model, both arguments and all five original rational examples. No earlier independent exact solution was identified in the sources searched. Coverage of GitHub code search was limited. |

## Shorter conclusion to the upper bound

Use the notation and all preceding steps of [Upper.md, section 4](Upper.md). Let $n$ be the size of a minimal obstruction and $k=2d-1$. The majority order fails on a set $A$ of size at most $k$. As established there, every row deleting a label outside $A$ disagrees with the majority on a common pair $e$ in $A$. There are at least $n-k$ such rows. Exactly $n-2$ rows see the pair, so even with a tie at most $(n-2)/2$ can disagree with its majority orientation. Hence

$$
2(n-k)\le n-2,\qquad n\le 2k-2=4d-4.
$$

This avoids constructing a second obstruction. The original longer ending remains available for comparison.

## 审查边界

三路内部 AI 分别核对上界、下界、全稿与文献。第一个和第三个审查都指出，上界第 4 节在得到共同反对的标号对后即可计票收尾。本文保留原证明。有限算例仅作交叉检查。四球排列定理的 Lean 核验不涵盖本题。
