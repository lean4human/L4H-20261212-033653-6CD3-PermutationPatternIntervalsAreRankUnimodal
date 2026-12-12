# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    McNamara and Steingrímsson’s rank-unimodality conjecture for permutation pattern intervals

## Original statement

    For any two finite permutations $\sigma$ and $\pi$ with $\sigma\le\pi$, let
    $$
    a_k=\#\{\tau\in[\sigma,\pi]: |\tau|=k\},
    \qquad |\sigma|\le k\le |\pi|.
    $$
    Each distinct permutation in the interval contributes once. The conjecture asserts that there is an integer $p$ with $|\sigma|\le p\le |\pi|$ such that
    $$
    a_{|\sigma|}\le\cdots\le a_p\ge\cdots\ge a_{|\pi|}.
    $$

## Source or original work

    Peter R. W. McNamara and Einar Steingrímsson, On the topology of the permutation pattern poset, Journal of Combinatorial Theory, Series A 134 (2015), 1–35. Conjecture Nine dot Four, restated as Conjecture Two dot Two on page four of Vatter’s second arXiv version.

## Definitions and assumptions

    Write $|\alpha|$ for the length of a finite permutation $\alpha$. Write $\alpha\le\beta$ if some subsequence of $\beta$ has the same relative order as $\alpha$. The chosen positions must be strictly increasing and may have gaps. The closed interval is $[\sigma,\pi]=\{\tau:\sigma\le\tau\le\pi\}$. The empty permutation is allowed, as in Vatter’s convention.
