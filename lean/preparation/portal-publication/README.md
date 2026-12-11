# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hiveley’s strict maximality conjecture for CSL in Permutation Wordle

## Original statement

    Is it true that for every $n\ge4$ and every other fixed inductive strategy $S$ of length $n$, $C_n(S)<C_n(\mathrm{CSL})$? Hiveley gives $4,35,244,1813,14740,\ldots$ as the initial counts for CSL, starting at length four.

## Source or original work

    Aurora Hiveley, “Repetition in Permutation Wordle,” Discrete Mathematics Letters 17 (2026), 93–100. DOI 10.47443/dml.2026.112. Section Four, printed page 100, second paragraph of the conclusion.

## Definitions and assumptions

    The secret and every guess are permutations of $[n]=\{1,\ldots,n\}$. Start from the identity. At each step permanently lock the correct positions and list the remaining positions in increasing order. When $k$ positions remain, move the entry at rank $j$ to rank $S[k](j)$ among those positions, using the same preselected component throughout the game. A fixed inductive strategy has the right cyclic shift $[2,3,\ldots,k,1]$ at every size $2\le k<n$ and an arbitrary derangement at size $n$. The game is finished when all positions are correct. A single incorrect position cannot occur for two permutations. CSL has the left cyclic shift $[n,1,2,\ldots,n-1]$ at size $n$. A secret is offending for $S$ if some position has the same incorrect entry on two distinct guesses. Let $C_n(S)$ be the number of offending secrets among all permutations of $[n]$.
