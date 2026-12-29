# Jet Separation and Low-Rank Congruences for Kronecker Powers

[Paper (PDF)](paper/main.pdf) · [TeX source](paper/main.tex) · [Lean entry point](OsculatingCongruences.lean)

How much does a linear test for approximating an invariant matrix lose compared with approximation by a matrix of bounded rank? For words of length $N$ the answer on a fixed rational subspace is governed by its intersection with the span of invariant matrices of rank at most $T$.

At full-row-rank centres, let $K$ be the largest first-to-last row difference among the partitions of $N$ with at most $d$ rows and Specht dimension greater than $T$. When $N$ is sufficiently large and $\log(T)/N$ stays below $\log d$ by a fixed positive amount, arbitrary distinct projective centres admit simultaneous jet separation up to total length $K+1$. At one centre the first unbounded ratio occurs at order $K+1$. For $d\ge3$ and an interior positive limiting rate, the first failures at two or more centres occur precisely on rank-one square-zero shear lines.

For example, take $d=3,N=10,T=75$. At eight distinct points along $I+zE_{13}$, evaluation on the selected polynomial system has rank seven. The unique relation up to scale combines the eight independent powers into a matrix of rank 342. At eight distinct full-rank points along $\operatorname{diag}(1+z,1,1)$ the evaluations have rank eight. Both configurations are collinear.

The valuation formulas also give exact moduli for a family of integral centres. Suppose there is at least one high partition, that is, one with Specht dimension greater than $T$. Fix integers $0\le\beta_1\le\cdots\le\beta_d$. Let $r$ be the $(T+1)$-st smallest weight of a word of length $N$ with letter weights $\beta_i$, counting multiplicities, and let $g$ be the minimum of $\beta\cdot\lambda$ over high partitions. Then $r\le g$. For all positive integers $c,m$ and all integral $d\times b$ matrices with $b\ge d$ and Smith factors $c m^{\beta_i}$, the attainable modulus is $c^N m^r$ and the equation modulus is $c^N m^g$. This includes $m=1$ and bases sharing prime factors with $c$.

For $\beta=(0,1,\ldots,1)$ the example above gives $r=2$ and $g=3$. More generally, fix $0<t<\log d$ and put $T=\lfloor e^{Nt}\rfloor$. For each sufficiently large $N$, Theorem 12.3 gives a single nonnegative exponent $e_N=g-r$ for the ratio $m^{e_N}$ at all such centres, including $\operatorname{diag}(1,p^a,\ldots,p^a)$ for all primes $p$ and all integers $a\ge1$.

## Scope of the proofs

The intersection criterion, jet duality, two-row constructions and numerical optimization need no representation-theoretic hypotheses in Lean. In general dimension the results are implications from [Schur.SpechtTheorem](OsculatingCongruences/SchurModel.lean). This is the classical input stated in Section 3.1, with the precise abstract hypotheses in [Schur.Specht.Laws](OsculatingCongruences/SchurAbstract.lean). For each degree they specify rational modules for the partitions of length at most the row dimension, Schur’s lemma and the Frobenius dimensions on their complexifications, the rational Schur–Weyl decomposition by evaluation, and the highest-weight property for vectors. The classical theorems themselves are external.

From these facts the formalization transfers the dimensions and Schur’s lemma to the rational modules, derives the covector criterion by the trace pairing, constructs both rectangular and square matrix units, proves the flag-product description of the coefficient spaces, and derives multiplication by minors. For two rows the direct substitution proof covers the rectangular construction in Section 6 and the shear expansion (16) at any threshold and any upper bound $K$ on the high widths. The high indices need not extend to the middle partition for this expansion. The arithmetic applications of the general Smith valuation formulas use the classical input also for $d=2$.

Names below are relative to `OsculatingCongruences`. The links give starting points for each argument.

| Paper | Main Lean declarations | File |
|---|---|---|
| 2 | `Descent.criterion`, `Descent.divisibility` | [Descent](OsculatingCongruences/RepresentationDescent.lean) |
| 3 | `Schur.SpechtTheorem.model`, `Schur.SpechtTheorem.factors` | [Construction](OsculatingCongruences/SchurModel.lean), [flags](OsculatingCongruences/SchurLeading.lean), [multiplication](OsculatingCongruences/SchurPieri.lean) |
| 3, 7, 9 | `Binary.Line.width_iff`, `Binary.Line.line_of_width`, `Binary.Line.finite_shear` | [Binary shear](OsculatingCongruences/BinaryLine.lean) |
| 4–5 | `Jet.Multi.intersection`, `Jet.Multi.iff_onto` | [Separation](OsculatingCongruences/MultiJet.lean), [duality](OsculatingCongruences/MultiDual.lean), [polynomial identity](OsculatingCongruences/SchurExpansion.lean) |
| 6–7 | `Binary.realization`, `Two.Pieri.realization`, `Many.compression_words` | [Two-row proofs](OsculatingCongruences/BinaryConclusion.lean), [Young coordinates](OsculatingCongruences/BinaryYoung.lean), [words](OsculatingCongruences/WitnessBounds.lean) |
| 8–9 | `Schur.SpechtTheorem.uniform`, `Schur.SpechtTheorem.varying`, `Schur.SpechtTheorem.fixed` | [Cutoff and classification](OsculatingCongruences/SchurConclusion.lean), [minimal sets](OsculatingCongruences/CriticalMinimum.lean) |
| 10 | `Binary.finite_cutoff`, `Binary.critical_line`, `Binary.contrast` | [Binary cutoffs](OsculatingCongruences/BinaryConclusion.lean), [restriction](OsculatingCongruences/TwoFiniteRestriction.lean), [generating function](OsculatingCongruences/TwoFiniteSeries.lean) |
| 11 | `Arithmetic.chain_exists`, `Schur.SpechtTheorem.smith`, `Schur.SpechtTheorem.uniform_integral` | [Smith factors](OsculatingCongruences/ArithmeticSmithChain.lean), [applications](OsculatingCongruences/SchurArithmetic.lean) |
| 11.3, 11.1 (example), 12.3 | `Schur.SpechtTheorem.smith_powers`, `Schur.SpechtTheorem.powers_ten`, `Schur.SpechtTheorem.gap_powers`, `Schur.CommonGap.prime` | [Common base](OsculatingCongruences/SchurPowers.lean) |
| 12 | `Jet.Cost.Gibbs.cross_entropy`, `Jet.Cost.linear_cost`, `Jet.Cost.max_width`, `Schur.SpechtTheorem.gap`, `Schur.SpechtTheorem.no_bound` | [Cost comparison](OsculatingCongruences/AsymptoticLaw.lean), [optimization](OsculatingCongruences/AsymptoticCost.lean), [row lengths](OsculatingCongruences/AsymptoticRows.lean), [height](OsculatingCongruences/SchurArithmetic.lean) |

## Reproduction

The project uses Lean 4.35.0 and mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. The audit prints types, proof terms and transitive axiom dependencies of the public declarations.

```sh
lake build
lake env lean checks/Verify.lean
cd paper
SOURCE_DATE_EPOCH=1798588800 FORCE_SOURCE_DATE=1 latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```

ChatGPT suggested extensions and checks. OpenAI Codex assisted with proofs, formalization, verification, writing and typesetting.
