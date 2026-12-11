# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Can Every Interval of Thirty-Six Integers Be Reduced to Zero?

## Original statement

    For every integer $n$, can the multiset $\{n,n+1,\ldots,n+35\}$ be reduced to the singleton $\{0\}$?

## Source or original work

    Dean Hickerson and Michael Kleber, Reducing a Set by Subtracting Squares, Journal of Integer Sequences, volume 2, 1999, Article 99.1.4. Open Problem 1 at the end of Section 4, Translation invariant reductions. The reduction rule is defined in Section 0 and the integer interval notation in Lemma 4.

## Definitions and assumptions

    At each step, remove two occurrences with values $a$ and $b$ from the current multiset and insert one occurrence of $\lvert a^2-b^2\rvert$. The pair can be chosen anew at each step for each starting integer.
