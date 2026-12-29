module
public import OsculatingCongruences.JetRect
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.Algebra.MvPolynomial.CommRing

/-! Turning homogeneous directional coefficients into affine jet functionals. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Jet.Chart
open PowerSeries Matrix

variable {A B α I E : Type} {n : ℕ}

abbrev Series := PowerSeries ℚ

def affine (x d : ℚ) : Series := C x + C d * X

def model (Z : Matrix A B (Poly α)) (U : Matrix A B ℚ) : Prop :=
  ∀ D : Matrix A B ℚ, ∃ (g : Series) (v : α → Series), (∀ x, constantCoeff (v x) = 0) ∧
    ∀ i j, g * MvPolynomial.aeval v (Z i j) = affine (U i j) (D i j)

open Rect

def standard (n : ℕ) (E : Type) : Matrix (Row n) (Row n ⊕ E) (P n E) :=
  of fun i j => Sum.elim (square i) (fun e => MvPolynomial.X (.inr (i, e))) j

def center (n : ℕ) (E : Type) : Matrix (Row n) (Row n ⊕ E) ℚ :=
  of fun i j => Sum.elim (fun a => if a = i then 1 else 0) (fun _ => 0) j

def coords (Z : Matrix (Row n) (Row n ⊕ E) Series) : Letter n E → Series
  | .inl (.inl a) => Z a.1 (.inl a.2.val)
  | .inl (.inr i) => Z i.val (.inl i.val) - Z i.val (.inl 0) +
      Z 0 (.inl i.val) - Z 0 (.inl 0)
  | .inr p => Z p.1 (.inr p.2)

theorem coords_zero (Z : Matrix (Row n) (Row n ⊕ E) Series)
    (h : ∀ i j, constantCoeff (Z i j) = center n E i j) (x : Letter n E) :
    constantCoeff (coords Z x) = 0 := by
  rcases x with (⟨i,j,hj⟩ | ⟨i,hi⟩) | ⟨i,e⟩
  · simp [coords, h, center, hj]
  · simp [coords, h, center, hi, hi.symm]
  · simp [coords, h, center]

theorem reconstruct (Z : Matrix (Row n) (Row n ⊕ E) Series)
    (h : Z 0 (.inl 0) = 1) (i : Row n) (j : Row n ⊕ E) :
    MvPolynomial.aeval (coords Z) (standard n E i j) = Z i j := by
  rcases j with j|e
  · by_cases he : j = i
    · subst j
      by_cases hi : i = 0
      · subst i
        simp [standard, square, h]
      · simp [standard, square, hi, off, coords, h]
        ring
    · simp [standard, square, he, off, coords]
  · simp [standard, coords]

theorem standard_model (n : ℕ) (E : Type) : model (standard n E) (center n E) := by
  intro D
  let g := affine 1 (D 0 (.inl 0))
  let Z := Matrix.of (fun i j => g⁻¹ * affine (center n E i j) (D i j))
  have hg : constantCoeff g = 1 := by simp [g, affine]
  have hi : g * g⁻¹ = 1 := PowerSeries.mul_inv_cancel g (by rw [hg]; exact one_ne_zero)
  have hi' : constantCoeff g⁻¹ = 1 := by
    simp [hg]
  have hz (i j) : constantCoeff (Z i j) = center n E i j := by
    simp [Z, affine, hi']
  have h00 : Z 0 (.inl 0) = 1 := by
    change g⁻¹ * affine (center n E 0 (.inl 0)) (D 0 (.inl 0)) = 1
    rw [mul_comm]
    exact hi
  refine ⟨g, coords Z, coords_zero Z hz, fun i j => ?_⟩
  rw [reconstruct Z h00]
  change g * (g⁻¹ * _) = _
  rw [← mul_assoc, hi, one_mul]

def readout (l N : ℕ) (g : Series) (v : α → Series) : Functional α :=
  (coeff l).comp ((LinearMap.mulLeft ℚ (g^N)).comp
    (MvPolynomial.aeval v).toLinearMap)

theorem vanishes (v : α → Series) (hv : ∀ x, constantCoeff (v x) = 0)
    (s : Multiset α) : X^s.card ∣ MvPolynomial.aeval v (mono s) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [mono_cons, map_mul, MvPolynomial.aeval_X, Multiset.card_cons, pow_succ']
    exact mul_dvd_mul (X_dvd_iff.mpr (hv x)) ih

theorem readout_order (l k N : ℕ) (hl : l ≤ k) (g : Series)
    (v : α → Series) (hv : ∀ x, constantCoeff (v x) = 0) :
    OrderLE k (readout l N g v) := by
  intro s hs
  exact X_pow_dvd_iff.mp (dvd_mul_of_dvd_right (vanishes v hv s) (g^N)) l (hl.trans_lt hs)

variable [Fintype I]

def represent (I : Type) [Fintype I] (Z : Matrix A B (Poly α)) (y : Functional α) :
    Matrix (I → A) (I → B) ℚ := of fun i j => y (∏ t, Z (i t) (j t))

theorem directional (Z : Matrix A B (Poly α)) (U D : Matrix A B ℚ)
    (hz : model Z U) {l k : ℕ} (hl : l ≤ k) :
    ∃ y : Functional α, OrderLE k y ∧ ∀ (i : I → A) (j : I → B),
      represent I Z y i j = (∏ t, (Polynomial.C (U (i t) (j t)) +
        Polynomial.C (D (i t) (j t)) * Polynomial.X)).coeff l := by
  obtain ⟨g, v, hv, he⟩ := hz D
  refine ⟨readout l (Fintype.card I) g v, readout_order l k _ hl g v hv, fun i j => ?_⟩
  change coeff l (g ^ Fintype.card I * MvPolynomial.aeval v (∏ t, Z (i t) (j t))) = _
  rw [← Polynomial.coeff_coe]
  congr 1
  change _ = Polynomial.coeToPowerSeries.ringHom _
  rw [map_prod, map_prod, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [he, Polynomial.coeToPowerSeries.ringHom_apply]
  simp [affine]

end OsculatingCongruences.Jet.Chart
