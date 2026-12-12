# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Kimberling’s remainder bounds for the anti-Tribonacci sequences

## Original statement

    Clark Kimberling conjectured that the four inequalities below hold for every positive integer $n$. Theorem Twelve of the cited paper proves them.
    
    $$
    \begin{aligned}
    0 &\le 10n-6-3A_n \le 2,\\
    0 &\le 10n-2-3B_n \le 3,\\
    0 &\le 10n+1-3C_n \le 3,\\
    0 &\le 10n-3-D_n \le 2.
    \end{aligned}
    $$

## Source or original work

    Clark Kimberling’s conjecture as reported by Bosma, Bruin, Fokkink, Grube, Reuijl and Tromp in Using Walnut to Solve Problems from the OEIS, Section Four, printed page thirteen, Equation One. The proof is Theorem Twelve on printed page fourteen.

## Definitions and assumptions

    Construct four sequences of positive integers in order of increasing index, beginning at index one. At stage $n$ let $U_n=\{A_i,B_i,C_i,D_i\mid 1\le i<n\}$ be the set of entries from earlier stages. Let $A_n$ be the least positive integer outside $U_n$. Let $B_n$ be the least positive integer outside $U_n$ and different from $A_n$. Let $C_n$ be the least positive integer outside $U_n$ and different from both $A_n$ and $B_n$. Set $D_n=A_n+B_n+C_n$. The first row is $(A_1,B_1,C_1,D_1)=(1,2,3,6)$. The sequence $D$ is the anti-Tribonacci sequence. Subtraction in the inequalities is over the integers.
