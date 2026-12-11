# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Gallardo and Rahavandrainy’s 2025 Conjecture 3.2 on equal degrees in binary polynomial Collatz sequences

## Original statement

    Work in $\mathbb{F}_2[x]$ and let $M_1=x^2+x+1$. An odd polynomial is one coprime to $x(x+1)$. For nonzero $S$, let $v_x(S)$ and $v_{x+1}(S)$ denote the multiplicities of the respective linear factors and define
    $$
    \operatorname{odd}(S)=\frac{S}{x^{v_x(S)}(x+1)^{v_{x+1}(S)}}.
    $$
    For each $n\ge 4$ take $A_0=x^n+x+1$, set $A_1=\operatorname{odd}(A_0)$, and for each $k\ge 1$ put $A_{2k}=1+M_1A_{2k-1}$ and $A_{2k+1}=\operatorname{odd}(A_{2k})$. The finite odd subsequence starts at $A_1$ and includes its first occurrence of $1$ as the last term.
    
    Gallardo and Rahavandrainy conjectured that, if $s$ is the greatest positive integer with $2^{s+1}\le n$, then for every positive integer $t\le s-1$ the finite odd subsequence contains $2^t$ terms of the same degree $d_t$. When $t=1$ the specified terms are $A_5,A_7$. When $t=2$ they are $A_9,A_{11},A_{13},A_{15}$.
    
    The authors’ table on page 9 refutes the conjecture as stated. For $n=32$ it gives the degree list $[32,28,24,24,16,16,16,16,0]$. Here $s=4$ and $t=3$ is allowed, so the conjecture requires eight terms of one degree. The largest multiplicity of a degree in the list is four.

## Source or original work

    Luis H. Gallardo and Olivier Rahavandrainy, A variant of Collatz’s Conjecture over Binary Polynomials, arXiv:2510.07530v1 (2025). Section 3.2, Conjecture 3.2, page 10. The recurrence is defined on pages 3 and 4, and the counterexample is in the table on page 9.

## Definitions and assumptions

    Take $n\in\mathbb{N}$ with $n\ge 4$ and start from $A=x^n+x+1$ in $\mathbb{F}_2[x]$. Let $s$ be the greatest positive integer with $2^{s+1}\le n$. The conjecture ranges over every positive integer $t\le s-1$, equivalently every $t\ge 1$ with $2^{t+2}\le n$.
