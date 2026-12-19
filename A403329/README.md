# The minimum permanent in OEIS A403329

[Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Lean proof](A403329.lean) · [Verification runs](https://github.com/txtxzx/1/actions/workflows/a403329.yml)

**中文摘要**　把 $1,2,\ldots,n+1$ 各用一次，分别填在一个上 Hessenberg–Toeplitz 矩阵的次对角线、主对角线及各条上对角线上，每条对角线上的数相同。令 $a_n$ 为所有这些矩阵中最小的积和式（permanent）。从二阶起，把 $1$ 放在次对角线上，首行按 $2,3,\ldots,n+1$ 排列，就能取得最小值。从三阶起，这一排法唯一。下面的递推式对所有 $n\ge4$ 都成立。

## Statement and scope

Let $a_n$ be the minimum permanent of an upper Hessenberg–Toeplitz matrix of order $n$ with the labels $1,\dots,n+1$ assigned bijectively to its subdiagonal, main diagonal and superdiagonals. We prove the recurrence proposed by Fatih Sik for Stefano Spezia's [A403329](https://oeis.org/A403329).

$$
a_0=a_1=1,\qquad a_2=7,\qquad a_3=24,\qquad
a_n=4a_{n-1}-2a_{n-2}\quad(n\ge4).
$$

The lower bound holds even for arbitrary distinct positive integer labels. The minimizer has subdiagonal $1$ and first row $(2,3,\ldots,n+1)$ for all $n\ge2$. It is unique for $n\ge3$. At order two, both $(b,t_0,t_1)=(1,2,3)$ and $(2,1,3)$ yield $t_0^2+bt_1=7$. At order one, the unused subdiagonal label allows $t_0=1$.

**Proof idea.** With subdiagonal one, the first entry that differs from the increasing row costs more than all later entries can save. For a larger subdiagonal, retaining just the first three terms of the permanent expansion gives the induction step from order five onward. Order four uses the fourth term as well.

## Reproduce the checks

From this directory with [Lean via elan](https://lean-lang.org/install/) installed, run

```sh
lean --version
lean -DwarningAsError=true A403329.lean
```

The toolchain is pinned to Lean 4.28.0. No Mathlib or other external packages are needed. The file defines the permanent on arbitrary square arrays by cofactor expansion without signs. It derives the expansion for these matrices before carrying out the optimization.

| Declaration in namespace `A403329` | What it verifies |
|---|---|
| `row_expansion` | Expansion specialized to the matrix family |
| `extremal` | Lower bound for distinct positive labels |
| `rigidity` | Uniqueness of the minimizing labels from order three |
| `is_minimum` | Attainment and a lower bound for every allowed matrix, including orders zero and one |
| `conjecture` | Recurrence for the actual minima, with the largest order indexed as `n+4` |

The three final `#print axioms` commands report only `propext` and `Quot.sound`. The closed form and generating function in Section 5 are paper-only corollaries.

To rebuild the paper, use pdfLaTeX with Latin Modern, running `pdflatex -halt-on-error paper.tex` twice.

## Sources and authorship

- [OEIS data, revision 22](https://github.com/oeis/oeisdata/blob/894645449351b10eb339283302d1c8a6c9609f47/seq/A403/A403329.seq) records the conjecture and the computations through order 16.
- [Fatih Sik's computational notes and code](https://github.com/FatihSik/oeis/tree/main/A403325-hessenberg-toeplitz) describe the search and the expansion.

This note and formalization were prepared with OpenAI ChatGPT at the repository owner's request. This is an independent proof of the statement in the cited revision. No priority or peer-review claim is made.
