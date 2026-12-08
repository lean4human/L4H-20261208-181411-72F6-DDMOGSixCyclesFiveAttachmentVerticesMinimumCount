# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Minimum number of directed six-cycles for an ornament with five attachment vertices

## Original statement

    In Question 1.9, take the common cycle length $L=6$ and the number of attachment vertices $s=5$. Call a positive integer $p$ feasible if $p$ vertex-disjoint directed six-cycles form an ornament with exactly five attachment vertices on some finite difference distance magic oriented base. Prove that the least feasible count is $4$ by showing that $4$ is feasible and every feasible count $p$ satisfies $p\ge 4$.

## Source or original work

    Roza Aceska, McKailyn Lort, Allison Ripperger and Zach Wilcher (2026), Questions of minimality for DDMOGs and cycle ornaments, arXiv:2611.10196v1. §1.2, Question 1.9 at L = 6 and s = 5, PDF p. 4.

## Definitions and assumptions

    Use the weighted sum at shift zero in Definitions 1.4–1.5. The base has order $n$ and a specified bijective difference distance magic labeling by $1,\ldots,n$. The cycles are disjoint from the base and their vertices are labeled bijectively by $n+1,\ldots,n+6p$. The internal weight of a cycle vertex is its predecessor label minus its successor label. A vertex of internal weight $+a$ with $a>0$ sends an arc to the base vertex labeled $a$, and one of weight $-a$ receives an arc from that vertex. Every nonzero weight magnitude must be a base label. The join retains both internal arc sets and both labelings, is oriented, has a difference distance magic labeling, and has exactly five distinct base vertices incident to cross arcs. Equivalently, there are exactly five distinct positive weight magnitudes $a\le n$, and at each such $a$ the sums of the actual ornament labels in the classes of weights $+a$ and $-a$ agree. The base order may vary, and edgeless bases are allowed.
