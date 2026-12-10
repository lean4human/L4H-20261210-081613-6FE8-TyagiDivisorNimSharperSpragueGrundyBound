# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Tyagi’s sharper Sprague–Grundy bound for Divisor Nim

## Original statement

    Let $P$ be any nonempty Divisor Nim position, and let $h_{\min}(P)$ be its smallest heap size. Prove that its Sprague–Grundy value $g(P)$ satisfies
    $$g(P)\le 2h_{\min}(P).$$

## Source or original work

    Satyam Tyagi, “Removing m from m-pile Divisor Nim,” arXiv:2610.06925v1 (3 October 2026), DOI 10.48550/arXiv.2610.06925. §5, “Conclusions and open questions,” printed p. 23 (PDF p. 23), first conjecture row, “Sharper SG bound.”

## Definitions and assumptions

    A position is a finite multiset of positive integer heap sizes. A move chooses one occurrence of a heap of size $h$ and removes $d$ stones with $1\le d\le h$. The integer $d$ must divide the size of every other heap. If the chosen heap is emptied, omit it from the resulting position. In particular, for a single heap every $d$ in the stated range is legal. The empty position has Sprague–Grundy value $0$, and each other position has the least nonnegative integer absent from the values of its legal successors.
