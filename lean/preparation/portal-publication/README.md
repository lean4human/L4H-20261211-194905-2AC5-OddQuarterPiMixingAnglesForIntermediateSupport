# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Streif and Leib’s mixing angle conjecture for intermediate support

## Original statement

    For every $n\in\mathbb N$, every target set $S\subseteq B_n$ with $2<|S|<2^n$, and every real mixing angle $\beta$ with $\cos\beta\ne 0$, suppose there are amplitudes $(\alpha_t)_{t\in S}$ in $\mathbb C$ such that $\alpha_t\ne 0$ for every $t\in S$ and $\sum_{t\in S}|\alpha_t|^2=1$. Suppose also that for every $l\in B_n$,
    $$
    (\cos\beta)^n\left|\sum_{t\in S}(-i\tau)^{\Delta(t,l)}\alpha_t\right|
    =\frac{1}{\sqrt{2^n}}.
    $$
    Streif and Leib conjectured that $\beta$ is congruent modulo $2\pi$ to one of
    $$
    \frac{\pi}{4},\qquad \frac{3\pi}{4},\qquad \frac{5\pi}{4},\qquad \frac{7\pi}{4}.
    $$
    The cosine power is outside the absolute value in the printed Equation Twenty-Eight.

## Source or original work

    Michael Streif and Martin Leib, Forbidden subspaces for level-1 QAOA and IQP circuits, 2020. The conjecture appears on page seven of the arXiv preprint, in the second paragraph of Section Six, immediately after Equation Twenty-Eight.

## Definitions and assumptions

    For each $n\in\mathbb N$, let $B_n=\{0,1\}^n$ be the computational basis. For $t,l\in B_n$, let $\Delta(t,l)$ be the number of coordinates in which $t$ and $l$ differ. For a real mixing angle $\beta$ with $\cos\beta\ne 0$, set $\tau=\tan\beta$.
