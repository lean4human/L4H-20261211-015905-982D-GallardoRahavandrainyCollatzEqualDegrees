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

## Source attribution

Authors: Luis H. Gallardo, Olivier Rahavandrainy

Location: Section 3.2, Conjecture 3.2 on page 10 and the row for exponent thirty-two in the first odd degree table on page 9.

Registration kind: `written-result`

Luis H. Gallardo and Olivier Rahavandrainy posed Conjecture 3.2 on page 10. On page 9, their table lists the nine odd degrees for the trinomial with exponent thirty-two. The most frequent degree occurs four times, which supplies a counterexample to the conjecture's requirement of eight equal-degree terms at that exponent. The authors define the transformation in Section 1 and prove termination in Theorem 1.2 and monotonicity of odd degrees in Lemma 2.3.

Previous manuscript commit: `7d3e8e1dbc6929087f87a6fa5d6abb2f7dd59ab1`

## 中文题名

Gallardo 与 Rahavandrainy 的 2025 年猜想 3.2（二元多项式 Collatz 奇子序列中的等次数项）

## 中文题面

在 $\mathbb{F}_2[x]$ 中令 $M_1=x^2+x+1$。与 $x(x+1)$ 互素的多项式称为奇多项式。对非零多项式 $S$，令 $v_x(S)$ 和 $v_{x+1}(S)$ 分别为各自线性因子的重数，并定义
$$
\operatorname{odd}(S)=\frac{S}{x^{v_x(S)}(x+1)^{v_{x+1}(S)}}.
$$
对每个 $n\ge 4$，取 $A_0=x^n+x+1$，令 $A_1=\operatorname{odd}(A_0)$。对每个 $k\ge 1$，令 $A_{2k}=1+M_1A_{2k-1}$，并令 $A_{2k+1}=\operatorname{odd}(A_{2k})$。有限奇子序列从 $A_1$ 开始，以首次出现的 $1$ 为末项。

Gallardo 与 Rahavandrainy 猜测，若 $s$ 为满足 $2^{s+1}\le n$ 的最大正整数，则对每个满足 $t\le s-1$ 的正整数 $t$，有限奇子序列中都有 $2^t$ 项的次数同为 $d_t$。当 $t=1$ 时，原文指定 $A_5,A_7$。当 $t=2$ 时，原文指定 $A_9,A_{11},A_{13},A_{15}$。

原文第 9 页的表格给出了反例。取 $n=32$，表中次数依次为 $[32,28,24,24,16,16,16,16,0]$。此时 $s=4$，故允许取 $t=3$，猜想要求八个同次数项。表中同一次数最多出现四次。
