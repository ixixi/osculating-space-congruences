module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import OsculatingCongruences.RepresentationDescent
public import OsculatingCongruences.SchurConclusion

/-!
# Jet separation and low-rank congruences for Kronecker powers

The first three results compare the modulus obtained by solving every
linear equation of a rank locus with the modulus attainable on that locus.
For jets we find the exact order through which their ratio is bounded.
The last result classifies the configurations causing the first failure
when the number of rows is at least three.
-/

@[expose] public section
noncomputable section
namespace PalomarB2
open Polynomial Filter Topology

variable {I A B : Type}

/-- Matrices with row and column words on alphabets A and B at positions I. -/
abbrev Words (I A B R : Type) := Matrix (I → A) (I → B) R

/-- The same permutation acts on the positions of both words. -/
def invariant {R : Type} (V : Words I A B R) : Prop :=
  ∀ x y u v, (∃ σ : Equiv.Perm I, u = x ∘ σ ∧ v = y ∘ σ) → V x y = V u v

/-- Embed an integral matrix in the rational matrix space. -/
def rational (Y : Words I A B ℤ) : Words I A B ℚ := Y.map (Int.castRingHom ℚ)

variable [Fintype I] [DecidableEq I] [Fintype A] [Fintype B]

/-- The rational span of the invariant matrices of rank at most T. -/
def low (I A B : Type) [Fintype I] [DecidableEq I] [Fintype A] [Fintype B]
    (T : ℕ) : Submodule ℚ (Words I A B ℚ) :=
  Submodule.span ℚ {V | invariant V ∧ V.rank ≤ T}

/-- Value of an integral linear form with coefficients C on all entries. -/
def value {R : Type} [CommRing R] (C : Words I A B ℤ) (V : Words I A B R) : R :=
  ∑ x, ∑ y, (C x y : R) * V x y

/-- Outside the low-rank span, the gcd of the values of all its integral equations. -/
def G (T : ℕ) (Y : Words I A B ℤ) : ℕ :=
  sSup {m : ℕ | ∀ C : Words I A B ℤ, (∀ V ∈ low I A B T, value C V = 0) →
    m ∣ (value C Y).natAbs}

/-- Each prime power dividing m admits its own invariant p-adic lift of rank at most T. -/
def attainable (T : ℕ) (Y : Words I A B ℤ) (m : ℕ) : Prop :=
  ∀ p : ℕ, [_hp : Fact p.Prime] → ∀ k : ℕ, p ^ k ∣ m →
    ∃ V : Words I A B ℤ_[p], invariant V ∧ (V.map (algebraMap ℤ_[p] ℚ_[p])).rank ≤ T ∧
      V.map (PadicInt.toZModPow k) = Y.map (Int.castRingHom (ZMod (p ^ k)))

/-- Outside the low-rank span, the largest attainable modulus for an invariant input. -/
def F (T : ℕ) (Y : Words I A B ℤ) : ℕ :=
  sSup {m : ℕ | attainable T Y m}

/-- One bound for G/F on the full-row-rank integral points of W outside the span. -/
def bounded (T : ℕ) (W : Submodule ℚ (Words I A B ℚ)) : Prop :=
  ∃ D : ℕ, ∀ Y : Words I A B ℤ, rational Y ∈ W →
    (rational Y).rank = Fintype.card (I → A) → rational Y ∉ low I A B T →
    G T Y ≤ D * F T Y

/-- The Kronecker power of X indexed by N positions. -/
def power {R : Type} [CommSemiring R] (N : ℕ) (X : Matrix A B R) : Words (Fin N) A B R :=
  Matrix.of fun x y => ∏ i, X (x i) (y i)

/-- Coefficient of degree j in the Kronecker power along the line through M with direction E. -/
def layer (N : ℕ) (M E : Matrix A B ℚ) (j : ℕ) : Words (Fin N) A B ℚ :=
  let P : Matrix A B ℚ[X] := Matrix.of fun a b => C (M a b) + C (E a b) * X
  (power N P).map fun p => p.coeff j

/-- The order-k osculating space, allowing all rational directions. -/
def jet (N : ℕ) (M : Matrix A B ℚ) (k : ℕ) : Submodule ℚ (Words (Fin N) A B ℚ) :=
  Submodule.span ℚ {V | ∃ j ≤ k, ∃ E, V = layer N M E j}

/-- The two-row Specht dimension at (N-i,i) for 2i ≤ N. -/
def mult (N : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 => N.choose (i+1) - N.choose i

/-- The effective cutoff for the nonempty interval m through r of high indices. -/
def cutoff (N m r : ℕ) : ℕ := min (N-2*m) (2*(r+1-m)-1)

variable {T N : ℕ}

/-- Lemma 2.4, arithmetic part. Both maxima are attained and positive, and F divides G. -/
theorem moduli (Y : Words I A B ℤ) (hf : invariant (rational Y))
    (ho : rational Y ∉ low I A B T) :
    0 < F T Y ∧ 0 < G T Y ∧ F T Y ∣ G T Y ∧ attainable T Y (F T Y) ∧
    ∀ C : Words I A B ℤ, (∀ V ∈ low I A B T, value C V = 0) →
      G T Y ∣ (value C Y).natAbs := by
  have hr := OsculatingCongruences.rank_gt_of_outside
    (R := OsculatingCongruences.Witness.Orbit) (T := T) hf ho
  exact ⟨OsculatingCongruences.F_pos OsculatingCongruences.Witness.Orbit hr,
    OsculatingCongruences.G_pos ho, OsculatingCongruences.Descent.divisibility hf ho,
    OsculatingCongruences.F_admissible OsculatingCongruences.Witness.Orbit hr,
    OsculatingCongruences.G_commonDivisor ho⟩

/-- Theorem 2.5. A bound exists exactly when the entire intersection has rank at most T. -/
theorem criterion (T : ℕ) (W : Submodule ℚ (Words I A B ℚ))
    (hw : ∀ V ∈ W, invariant V)
    (hfull : ∃ X ∈ W, X.rank = Fintype.card (I → A))
    (hout : ∃ X ∈ W, X ∉ low I A B T) :
    bounded T W ↔ ∀ V ∈ W, V ∈ low I A B T → V.rank ≤ T := by
  exact OsculatingCongruences.Descent.criterion T W (fun {V} h => hw V h) hfull hout

/-- Theorem 2.5. The rank condition alone gives a common positive multiplier D.
The conclusion covers all integral points in W outside the span. -/
theorem common_multiplier (T : ℕ) (W : Submodule ℚ (Words I A B ℚ))
    (hw : ∀ V ∈ W, invariant V)
    (hr : ∀ V ∈ W, V ∈ low I A B T → V.rank ≤ T) :
    ∃ D : ℕ, 0 < D ∧ ∀ Y : Words I A B ℤ, rational Y ∈ W →
      rational Y ∉ low I A B T → G T Y ∣ D * F T Y := by
  exact OsculatingCongruences.uniform_modulus
    (R := OsculatingCongruences.Witness.Orbit) (W := W) (T := T) (fun {V} h => hw V h) hr

/-- Theorem 10.1. The high indices form an interval. Its endpoints determine
the sharp order, including when the interval stops short of the middle.
A high-rank intersection witness appears one order later. -/
theorem effective_order (ht : 1 ≤ T) (h : ∃ i, 2*i ≤ N ∧ T < mult N i) :
    ∃ m r, (m ≤ r ∧ 2*r ≤ N ∧
      ∀ i, 2*i ≤ N → (T < mult N i ↔ m ≤ i ∧ i ≤ r)) ∧
      ∀ (B : Type) [Fintype B] (M : Matrix (Fin 2) B ℚ), M.rank = 2 →
        (∃ V ∈ jet N M (cutoff N m r + 1), V ∈ low (Fin N) (Fin 2) B T ∧ T < V.rank) ∧
        ∀ k, (bounded T (jet N M k) ↔ k ≤ cutoff N m r) ∧
          (jet N M k ⊓ low (Fin N) (Fin 2) B T = ⊥ ↔ k ≤ cutoff N m r) := by
  obtain ⟨m,r,hb,hc⟩ := OsculatingCongruences.Binary.finite_cutoff (N := N) ht h
  exact ⟨m,r,⟨hb.le,hb.bound,hb.high⟩,hc⟩

/-- Theorem 1.1, first two assertions for two rows. Eventually, uniformly for
all thresholds in the stated range, the high interval reaches the middle.
At total length at most K+1, separation is expressed by zero intersection
and the full dimension of the sum of the jet spaces. At a single centre the
first failure occurs exactly at order K+1. -/
theorem uniform_binary {c : ℝ} (hc : c < Real.log 2) :
    ∀ᶠ N : ℕ in atTop, ∀ T : ℕ, 1 ≤ T → (T : ℝ) ≤ Real.exp (N*c) →
      ∃ m, (0 < m ∧ 2*m ≤ N ∧ (∀ i, m ≤ i → 2*i ≤ N → T < mult N i) ∧
          (∀ i, i < m → mult N i ≤ T)) ∧
        ∀ (B : Type) [Fintype B] [DecidableEq B],
          let K := N-2*m
          let L := low (Fin N) (Fin 2) B T
          (∀ (ι : Type) [Fintype ι] (M : ι → Matrix (Fin 2) B ℚ) (s : ι → ℕ),
            (∀ i, (M i).rank = 2) → (∀ i j, i ≠ j → ∀ a : ℚ, M i ≠ a • M j) →
            (∑ i, s i) ≤ K+1 → (∀ i, 0 < s i) →
            let W := ⨆ i, jet N (M i) (s i - 1)
            (W ⊓ L = ⊥) ∧ bounded T W ∧
              Module.finrank ℚ W = ∑ i, (2 * Fintype.card B + s i - 2).choose
                (2 * Fintype.card B - 1)) ∧
          ∀ M : Matrix (Fin 2) B ℚ, M.rank = 2 →
            (∃ V ∈ jet N M (K+1), V ∈ L ∧ T < V.rank) ∧
            ∀ k, bounded T (jet N M k) ↔ k ≤ K := by
  filter_upwards [OsculatingCongruences.Binary.uniform hc] with N h
  intro T ht he
  obtain ⟨m,hm,hb⟩ := h T ht he
  refine ⟨m, hm, ?_⟩
  intro B _ _
  have H := hb B
  unfold OsculatingCongruences.Jet.Uniform.Complete at H
  simp only [OsculatingCongruences.Jet.Uniform.Separates, Fintype.card_fin] at H
  exact H

/-- All row counts d ≥ 3, written d = n + 3. The three added letters are distinct. -/
abbrev Rows (n : ℕ) := Option (Option (Option (Fin n)))

/-- Shifted rows uᵢ = λᵢ + d − 1 − i, with indices starting at zero.
Strict decrease recovers a partition after subtracting the staircase. -/
def shape {d : ℕ} (N : ℕ) (u : Fin d → ℕ) : Prop :=
  StrictAnti u ∧ (∑ i, u i) = N + ∑ i : Fin d, (d - 1 - i.val)

/-- Specht dimension of the partition given by the shifted rows u. -/
def dimension {d : ℕ} (N : ℕ) (u : Fin d → ℕ) : ℕ :=
  let pairs := Finset.univ.filter fun z : Fin d × Fin d => z.1 < z.2
  (N.factorial * ∏ z ∈ pairs, (u z.1 - u z.2)) / ∏ i, (u i).factorial

/-- Difference of the first and last unshifted rows. -/
def width {n : ℕ} (u : Fin (n+3) → ℕ) : ℕ :=
  let row := fun i : Fin (n+3) => u i - (n + 3 - 1 - i.val)
  row 0 - row (Fin.last (n+2))

/-- Some shape has dimension above T, and K is the maximum width of these shapes. -/
def threshold (n N T K : ℕ) : Prop :=
  (∃ u : Fin (n+3) → ℕ, shape N u ∧ T < dimension N u ∧ width u = K) ∧
  ∀ u : Fin (n+3) → ℕ, shape N u → T < dimension N u → width u ≤ K

/-- Jets of total length at most K+1 have the expected joint dimension, meet
the low-rank span trivially and have bounded loss. At one centre the last
bounded order is K, and the next intersection contains a point of rank above T. -/
def separation (N T K : ℕ) (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] : Prop :=
  let L := low (Fin N) A B T
  (∀ (ι : Type) [Fintype ι] (M : ι → Matrix A B ℚ) (s : ι → ℕ),
    (∀ i, (M i).rank = Fintype.card A) → (∀ i j, i ≠ j → ∀ a : ℚ, M i ≠ a • M j) →
    (∑ i, s i) ≤ K+1 → (∀ i, 0 < s i) →
    let W := ⨆ i, jet N (M i) (s i - 1)
    (W ⊓ L = ⊥) ∧ bounded T W ∧
      Module.finrank ℚ W = ∑ i, (Fintype.card A * Fintype.card B + s i - 2).choose
        (Fintype.card A * Fintype.card B - 1)) ∧
  ∀ M : Matrix A B ℚ, M.rank = Fintype.card A →
    (∃ V ∈ jet N M (K+1), V ∈ L ∧ T < V.rank) ∧
    ∀ k, bounded T (jet N M k) ↔ k ≤ K

/-- The projective centres lie at distinct parameters on a line generated
by a rank-one square-zero endomorphism of the row space. -/
def shear {ι : Type} [DecidableEq A] (Z : ι → Matrix A B ℚ) : Prop :=
  ∃ (R : Matrix A A ℚ) (M : Matrix A B ℚ) (z r : ι → ℚ),
    R.rank = 1 ∧ R * R = 0 ∧ M.rank = Fintype.card A ∧ Function.Injective z ∧
    (∀ i, r i ≠ 0) ∧ ∀ i, Z i = r i • ((1 + z i • R) * M)

/-- Rank of a shear coefficient of order u. Natural subtraction makes
summands with fewer than u active positions or n − 2j < u vanish. -/
def shearRank (d N u : ℕ) : ℕ :=
  ∑ n ∈ Finset.range (N+1), N.choose n * (d-2)^(N-n) *
    ∑ j : Fin (n/2+1), (n-2*j.val+1-u) * mult n j.val

/-- Theorem 1.1 for d = n + 3 rows. The starting length is uniform in
the column count, the centres, the threshold and the jet lengths. -/
theorem uniform_separation (n : ℕ) {c : ℝ} (hc : c < Real.log ((n+3:ℕ) : ℝ)) :
    ∀ᶠ N : ℕ in atTop, ∀ T : ℕ, 1 ≤ T → (T:ℝ) ≤ Real.exp (N*c) →
      ∃ K, threshold n N T K ∧
        ∀ (B : Type) [Fintype B] [DecidableEq B], Fintype.card (Rows n) ≤ Fintype.card B →
          separation N T K (Rows n) B := by
  exact OsculatingCongruences.Schur.SpechtTheorem.uniform (n := n) hc

/-- Theorem 1.1 at the first possible failure. When the limiting rate is
strictly between zero and log d, the exceptional configurations of two or
more centres at total length K+2 are exactly the shears. The intersection
then has dimension one, and its nonzero matrices all have the stated rank. -/
theorem critical_failure (n : ℕ) {t : ℝ} (ht : 0 < t) (ht' : t < Real.log ((n+3:ℕ):ℝ))
    {τ : ℕ → ℕ} (hτ : ∀ᶠ N in atTop, 1 ≤ τ N)
    (hl : Tendsto (fun N => Real.log (τ N)/N) atTop (𝓝 t)) :
    ∀ᶠ N : ℕ in atTop, ∃ K, threshold n N (τ N) K ∧
      ∀ (B : Type) [Fintype B] [DecidableEq B], Fintype.card (Rows n) ≤ Fintype.card B →
      ∀ (ι : Type) [Fintype ι] (Z : ι → Matrix (Rows n) B ℚ) (s : ι → ℕ),
        (∀ i, (Z i).rank = Fintype.card (Rows n)) → (∀ i j, i ≠ j → ∀ a : ℚ, Z i ≠ a • Z j) →
        (∀ i, 0 < s i) → (∑ i, s i = K+2) → (∃ i j : ι, i ≠ j) →
        let W := ⨆ i, jet N (Z i) (s i - 1)
        let H := W ⊓ low (Fin N) (Rows n) B (τ N)
        (¬ bounded (τ N) W ↔ shear Z) ∧ (H ≠ ⊥ ↔ shear Z) ∧
        (shear Z → Module.finrank ℚ H = 1) ∧
        ∀ V ∈ H, V ≠ 0 → τ N < V.rank ∧ V.rank = shearRank (n+3) N (K+1) := by
  filter_upwards [OsculatingCongruences.Schur.SpechtTheorem.varying (n := n) ht ht' hτ hl]
    with N h
  obtain ⟨K,hK,hb⟩ := h
  refine ⟨K,hK,?_⟩
  intro B _ _ hB ι _ Z s hr hd hp hs hi
  obtain ⟨hc, hv⟩ := (hb B hB).2.2 ι Z s hr hd hp hs hi
  exact ⟨hc.1, hc.2.1, fun h => (hc.2.2 h).1, hv⟩

end PalomarB2
