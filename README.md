# Jet Separation and Low-Rank Congruences for Kronecker Powers

[Paper (PDF)](paper/main.pdf) · [TeX source](paper/main.tex) · [Lean entry point](OsculatingCongruences.lean)

How much congruence precision can one lose by replacing a rank bound with all the linear equations it implies? At word length $10$ and rank bound $75$, consider the two lines of $3\times3$ matrices

$$
X(z)=I_3+zE_{13},\qquad Y(z)=\mathrm{diag}(1+z,1,1).
$$

Take eight distinct full-rank rational points on either line and form their tenth Kronecker powers. On the first line the eight powers are independent, yet **a unique combination up to scale passes every linear test and has rank $342$**. On the second line no nonzero combination passes. The paper determines which lines cause the first failure.

**Lean 4 formalization.** Every theorem, lemma, proposition and corollary in this paper has a Lean proof under its stated hypotheses. The proofs assume no unproved external theorems. The [axiom checks](checks/Verify.lean) report no transitive axiom dependencies beyond `propext`, `Classical.choice` and `Quot.sound`.

Rows and columns are words of length $N$ on $d$ and $b$ letters, with $2\le d\le b$. Matrices are invariant under simultaneous permutations of the word positions. Let $L_T$ be the rational span of invariant matrices of rank at most $T$. For integral inputs outside $L_T$, the equation modulus $G_T$ is the gcd of the values of all integral linear forms vanishing on $L_T$. The attainable modulus $F_T$ combines the best congruence precisions achieved at each prime $p$ by invariant matrices over $\mathbb Z_p$ of rank at most $T$.

On a rational invariant-matrix subspace $W$ containing a full-row-rank point and a point outside $L_T$, the ratio $G_T/F_T$ is bounded on full-row-rank integral inputs outside $L_T$ exactly when every matrix in $W\cap L_T$ has rank at most $T$.

**The order of contact.** Call a partition $\lambda$ of $N$ with at most $d$ rows high if its Specht dimension exceeds $T$. Pad with zeroes and put $K=\max_{\lambda\ \mathrm{high}}(\lambda_1-\lambda_d)$. Fix $d$ and $\varepsilon>0$. For all sufficiently large $N$ and $1\le T\le e^{N(\log d-\varepsilon)}$, the polynomials $Z\mapsto\ell(Z^{\otimes N})$ with $\ell$ vanishing on $L_T$ separate jets of total length at most $K+1$ at any projectively distinct rational full-row-rank centres. At one fixed centre the ratio on the osculating space is bounded exactly through order $K$. If $d\ge3$ and $(\log T)/N\to t\in(0,\log d)$, failure at total length $K+2$ at two or more centres occurs for large $N$ precisely on shear lines $[(I+zR)X_0]$ with $\mathrm{rank}(R)=1$ and $R^2=0$.

**Varying the centre.** Whenever a high partition exists, fix integers $0\le\beta_1\le\cdots\le\beta_d$. Let $r$ be the $(T+1)$-st smallest weight of a word with letter weights $\beta_i$, counting multiplicity, and $g$ the minimum of $\beta\cdot\lambda$ over high partitions. Then $r\le g$. For integral $d\times b$ centres $X$ with Smith factors $cm^{\beta_i}$ and any positive integers $c,m$, even if they share prime factors,

$$
F_T(X^{\otimes N})=c^N m^r,\qquad G_T(X^{\otimes N})=c^N m^g.
$$

The length-ten example with $\beta=(0,1,1)$ gives $r=2$ and $g=3$. Thus varying $m$ already gives unbounded loss for pure powers. More generally, for $\beta=(0,1,\ldots,1)$, fixed $0<t<\log d$ and $T=\lfloor e^{Nt}\rfloor$, Theorem 12.3 gives the logarithmic correction to the exponent $e_N=g-r$ in the ratio $m^{e_N}$, including for $X=\mathrm{diag}(1,p^a,\ldots,p^a)$ at every prime $p$ and integer $a\ge1$.

## Scope of the proofs

[Schur.spechtTheorem](OsculatingCongruences/SchurExistence.lean) constructs the rational modules and proves [Schur.Specht.Laws](OsculatingCongruences/SchurAbstract.lean) in every dimension and degree. Its proof uses highest-weight spaces of rational words, the first-letter filtration for the branching rule, and a Vandermonde identity for the dimensions. The decomposition by evaluation and the highest-weight criterion are transferred from words to arbitrary rational vector spaces of the given dimension. Schur’s lemma and the dimension identities also hold after complexification.

The general cutoff, classification and Smith valuation theorems use this construction, including the valuation formulas in two rows. The direct two-row substitution proof covers the rectangular construction in Section 6 and the shear expansion (16) at any threshold and any upper bound $K$ on the high widths. The high indices need not extend to the middle partition for this expansion.

Names below are relative to `OsculatingCongruences`. The links give starting points for each argument.

| Paper | Main Lean declarations | File |
|---|---|---|
| 2 | `Descent.criterion`, `Descent.divisibility` | [Descent](OsculatingCongruences/RepresentationDescent.lean) |
| 3, 13 | `Schur.spechtTheorem`, `Schur.Word.family_laws`, `Schur.Word.branching`, `Schur.Frobenius.formula` | [Word spaces](OsculatingCongruences/SchurWeights.lean), [simplicity](OsculatingCongruences/SchurSimplicity.lean), [branching](OsculatingCongruences/SchurBranch.lean), [dimensions](OsculatingCongruences/ModelProof/Frobenius.lean), [evaluation](OsculatingCongruences/ModelProof/SchurLift.lean) |
| 3 | `Schur.SpechtTheorem.model`, `Schur.SpechtTheorem.factors` | [Construction](OsculatingCongruences/SchurModel.lean), [flags](OsculatingCongruences/SchurLeading.lean), [multiplication](OsculatingCongruences/SchurPieri.lean) |
| 3, 7, 9 | `Binary.Line.width_iff`, `Binary.Line.line_of_width`, `Binary.Line.finite_shear` | [Binary shear](OsculatingCongruences/BinaryLine.lean) |
| 4–5 | `Jet.Multi.intersection`, `Jet.Multi.iff_onto` | [Separation](OsculatingCongruences/MultiJet.lean), [duality](OsculatingCongruences/MultiDual.lean), [polynomial identity](OsculatingCongruences/SchurExpansion.lean) |
| 5, 8, 12 | `Schur.SpechtTheorem.any_shape`, `Schur.SpechtTheorem.sparse_all`, `Schur.SpechtTheorem.diagram_cost`, `Schur.SpechtTheorem.diagram_width` | [Tests and optimization in terms of the diagrams](OsculatingCongruences/SchurDiagrams.lean) |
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
SOURCE_DATE_EPOCH=1798675200 FORCE_SOURCE_DATE=1 latexmk -pdf -interaction=nonstopmode -halt-on-error main.tex
```

ChatGPT suggested extensions and checks. OpenAI Codex assisted with proofs, formalization, verification, writing and typesetting.

## Palomar comparison

The [statement file](PalomarB2/Challenge.lean) uses only mathlib imports.
The [proof file](PalomarB2/Solution.lean) uses the existing development.
The [configuration](comparator.json) selects seven results from
[the paper](https://hexagonmath.org/abs/2612.11471v2) and its
[Lean proofs](https://github.com/ixixi/osculating-space-congruences/tree/ef8b8d693cc23b916c34a017de3877d3de4f8ba4).
All names in the table belong to `PalomarB2`.

| Declaration | Paper | Claim |
|---|---|---|
| `moduli` | Lemma 2.4, arithmetic part | On invariant integral inputs outside $L_T$, both moduli are attained and positive, and $F_T$ divides $G_T$. |
| `criterion` | Theorem 2.5 | Suppose a rational invariant-matrix space $W$ contains a full-row-rank point and a point outside $L_T$. On full-row-rank integral points of $W$ outside $L_T$, the ratio is bounded exactly when every matrix in the intersection has rank at most $T$. |
| `common_multiplier` | Theorem 2.5 | The rank condition on $W\cap L_T$ alone gives a single $D>0$ with $G_T(Y)\mid D F_T(Y)$ for all integral $Y$ in $W$ outside $L_T$, including those of deficient rank. |
| `effective_order` | Theorem 10.1 | For two rows and $T\ge1$, if there is a high index, the high indices form an interval $[m,r]$. The sharp order for every rational rank-two centre is $\min(N-2m,2(r-m+1)-1)$. |
| `uniform_binary` | Theorem 1.1, first two assertions for two rows | For every fixed $c<\log 2$, eventually for all $1\le T\le e^{Nc}$ the high indices reach the middle. With $K=N-2m$, separation holds up to total length $K+1$. At one centre the sharp order is $K$. |
| `uniform_separation` | Theorem 1.1, first two assertions for $d\ge3$ | For each fixed $d$ and $c<\log d$, eventually for every $1\le T\le e^{Nc}$ the maximum $K$ exists. Separation holds through total length $K+1$ and the sharp one-centre order is $K$. |
| `critical_failure` | Theorem 1.1, final assertion | For $d\ge3$ and $\log(T)/N$ tending to an interior rate, eventually at length $K+2$ with at least two centres, unbounded loss and nonzero intersection are each equivalent to the shear condition. On a shear the intersection is one-dimensional and each nonzero element has rank $\mathcal R_{d,N}(K+1)>T$ as in Section 9. |

In two rows, $i$ is high if $0\le 2i\le N$ and
$\binom Ni-\binom N{i-1}>T$, with the second term zero for $i=0$.
The one-centre results give a matrix of rank greater than $T$ in the
intersection at the first excluded order. The finite theorem also gives
the exact range of zero intersection. The bound on the ratio may depend
on the fixed space. For instance, neither result bounds that ratio across
all choices of the centre.

In both uniform results the starting length depends only on $d$ and $c$.
At projectively distinct rational full-row-rank centres $X_i$ the lengths
$s_i$ are positive. For $\sum_i s_i\le K+1$, the comparison gives zero
intersection with $L_T$, bounded ratio and dimension
$\sum_i\binom{db+s_i-2}{db-1}$ for the sum of the spaces $J_{s_i-1}(X_i)$.
These are the linear-algebraic conclusions. The passage to arbitrary
Taylor data uses the separate duality result
[`Jet.Multi.iff_onto`](OsculatingCongruences/MultiDual.lean) in the
original project, since $K+1\le N+1$.

The definitions use the largest attainable modulus and all ambient
integral coefficient matrices. The prime-by-prime interpretation follows
from [`localMaximum` and `F_product`](OsculatingCongruences/GeneralLocal.lean).
The ambient coefficients give every integral linear form on the invariant
lattice by [`integral_coefficients`](OsculatingCongruences/GeneralDual.lean).

For $d=n+3$, `Rows n` is an alphabet of size $d$. Each of the three
applications of `Option` adds one letter. The partition coordinates in
`shape` are $u_i=\lambda_i+d-1-i$ with indices starting at zero. The
definition of `width` removes that shift. In `critical_failure`, the rate
satisfies $0<t<\log d$. The rank formula sums over all binary indices
because natural subtraction sets the terms outside the active range to zero.
The block characterization in Lemma 2.4 and the results on Smith
valuations and asymptotic costs lie outside the comparison.
See [formalization.yaml](formalization.yaml) for provenance and review scope.

To build the two modules separately from the default library, run

```sh
lake build PalomarB2.Challenge PalomarB2.Solution
```

The seven proof placeholders occur only in the Challenge. The Solution
and the main library never import it. The allowed axioms are
`propext`, `Quot.sound` and `Classical.choice`.

## License

The project's own code is available under the [Apache License 2.0](LICENSE).
The [paper](paper/main.pdf) and [LaTeX source](paper/main.tex) retain
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
Third-party software retains its own licenses.
