# Jet Separation and Low-Rank Congruences for Kronecker Powers

[Paper (PDF)](paper/main.pdf) · [TeX source](paper/main.tex) · [Lean entry point](OsculatingCongruences.lean)

How much does a linear test for approximating an invariant matrix lose compared with approximation by a matrix of bounded rank? For words of length $N$ the answer on a fixed rational subspace is governed by its intersection with the span of invariant matrices of rank at most $T$.

At full-row-rank centres, let $K$ be the largest first-to-last row difference among the partitions of $N$ with at most $d$ rows and Specht dimension greater than $T$. When $N$ is sufficiently large and $\log(T)/N$ stays below $\log d$ by a fixed positive amount, arbitrary distinct projective centres admit simultaneous jet separation up to total length $K+1$. At one centre the first unbounded ratio occurs at order $K+1$. For $d\ge3$ and an interior positive limiting rate, the first failures at two or more centres occur precisely on rank-one square-zero shear lines.

For example, take $d=3,N=10,T=75$. Eight powers along $I+zE_{13}$ give one relation of matrix rank 342. Eight full-rank points along $\operatorname{diag}(1+z,1,1)$ give none. Both configurations are collinear.

## Scope of the proofs

The paper derives the rational representation data from classical results in Sections 3 and 6. **The cutoff results in Lean are conditional on explicit representation data.** The development proves the intersection criterion, the jet duality and the numerical cost estimates without these data. It does not construct the general rational Schur–Weyl and Pieri models.

All names below are in the namespace `OsculatingCongruences`.

| Paper | Main Lean declarations | File |
|---|---|---|
| 2 | `Descent.criterion`, `Descent.divisibility` | [Descent](OsculatingCongruences/RepresentationDescent.lean) |
| 3 | `Representation.Model.support`, `Arithmetic.cauchy_of_model` | [Products](OsculatingCongruences/RepresentationColumns.lean), [trace](OsculatingCongruences/RepresentationTrace.lean) |
| 4–5 | `Jet.Multi.intersection`, `Jet.Multi.iff_onto` | [Separation](OsculatingCongruences/MultiJet.lean), [duality](OsculatingCongruences/MultiDual.lean) |
| 6–7 | `Mixed.maximum_obstruction`, `Mixed.binary_obstruction`, `Many.compression_words` | [Finite obstruction](OsculatingCongruences/MixedFinite.lean), [words](OsculatingCongruences/WitnessBounds.lean) |
| 8 | `Jet.Uniform.uniform_cutoff`, `Jet.Uniform.uniform_binary_cutoff` | [Uniform thresholds](OsculatingCongruences/UniformConclusion.lean) |
| 9 | `Critical.varying_classification`, `Critical.Classification.rank` | [Critical configurations](OsculatingCongruences/CriticalRate.lean), [rank](OsculatingCongruences/CriticalRank.lean) |
| 10 | `Binary.direct_finite_threshold`, `TwoFinite.direct_binary_line`, `TwoFinite.direct_all_bounded` | [One centre](OsculatingCongruences/BinarySquare.lean), [pencil](OsculatingCongruences/TwoFiniteChartDirect.lean), [ranks](OsculatingCongruences/TwoFiniteTheorem.lean) |
| 11 | `Arithmetic.chain`, `Arithmetic.full_valuations`, `Critical.evaluation_pair` | [Bounds](OsculatingCongruences/ArithmeticBound.lean), [valuations](OsculatingCongruences/ArithmeticValuations.lean), [example](OsculatingCongruences/CriticalExample.lean) |
| 12 | `Jet.Cost.linear_cost`, `Jet.Cost.max_width`, `Arithmetic.fixed_gap`, `Arithmetic.fixed_nonuniform` | [Optimization](OsculatingCongruences/AsymptoticCost.lean), [width](OsculatingCongruences/AsymptoticWidth.lean), [height](OsculatingCongruences/ArithmeticApplied.lean) |

[Representation.Model](OsculatingCongruences/RepresentationColumns.lean) uses one-way containment of flag products in compression coefficients of simple rational representations with scalar commutant, together with two one-step Pieri inclusions. The relevant dimensions are specified by the hook formula or the two-row differences. The converse needed for valuations is derived. [Witness.SimpleFactors](OsculatingCongruences/WitnessHighest.lean) uses rational square units and simple coefficient spaces containing their entries and highest-weight products. [Two.Coordinates](OsculatingCongruences/TwoBlock.lean) gives the binary assembly, ranks and curve formula at the required lengths. [Binary.Data](OsculatingCongruences/BinaryData.lean) adds invariance of units and the formula for all square powers. Multiplicativity follows in Lean.

For the two-row theorems in Section 10, the only representation input is `Binary.Data` at length `N`. [Binary.direct_tail](OsculatingCongruences/BinarySquareTail.lean) handles the determinant power times an arbitrary product of linear forms, including forms mixing both rows. [Binary.direct_fixed_rate](OsculatingCongruences/BinarySharp.lean) gives the one-centre result at fixed rates. [TwoFinite.chart_iff](OsculatingCongruences/TwoFiniteChart.lean) proves the equivalence of the rational pencil condition with collinearity and equality of row spaces. The alternative argument in Section 6 takes generation by the rational orbits in (14) as an input. Section 13 distinguishes the proofs.

## Reproduction

The project uses Lean 4.35.0 and mathlib revision `56a005855ea17e0b0958f73ec801ae140b0a1679`. The audit prints types, proof terms and transitive axiom dependencies of the public declarations.

```sh
lake build
lake env lean checks/Verify.lean
cd paper
SOURCE_DATE_EPOCH=1798502400 FORCE_SOURCE_DATE=1 latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```

ChatGPT suggested extensions and checks. OpenAI Codex assisted with proofs, formalization, verification, writing and typesetting.
