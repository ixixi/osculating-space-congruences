module
public import OsculatingCongruences.JetTests
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Initial forms of minors in an affine chart. -/

@[expose] public section
namespace OsculatingCongruences.Jet

open MvPolynomial Matrix
variable {α : Type}

theorem extended {k : ℕ} {y : Functional α} (hy : OrderLE k y) (p : Poly α) :
    ∀ s : Multiset α, k < s.card → y (p * mono s) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    intro s hs
    rw [← MvPolynomial.smul_eq_C_mul, map_smul, hy _ hs, smul_zero]
  | add p q hp hq =>
    intro s hs
    rw [add_mul, map_add, hp _ hs, hq _ hs, add_zero]
  | mul_X p i hp =>
    intro s hs
    rw [mul_assoc, ← mono_cons]
    exact hp _ (by simp only [Multiset.card_cons]; omega)

theorem const_value {y : Functional α} (hy : OrderLE 0 y) (p : Poly α) :
    y p = constantCoeff p * y 1 := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [constantCoeff_C]
    simpa [smul_eq_C_mul, smul_eq_mul] using map_smul y c 1
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, add_mul]
  | mul_X p i _ =>
    rw [map_mul constantCoeff, constantCoeff_X, mul_zero, zero_mul]
    simpa [mono] using extended hy p {i} (by simp)

theorem leads_one {p : Poly α} (hp : constantCoeff p = 1) : Leads 0 p := by
  intro y hy
  simpa [hp, mono] using const_value hy p

theorem first_order_mul {y : Functional α} (hy : OrderLE 1 y) {p : Poly α}
    (hp : constantCoeff p = 0) (q : Poly α) : y (p * q) = constantCoeff q * y p := by
  have hy' : OrderLE 0 (y.comp (LinearMap.mulLeft ℚ p)) := by
    intro s hs
    change y (p * mono s) = 0
    have hs' : OrderLE 0 (y.comp (LinearMap.mulRight ℚ (mono s))) := by
      intro t ht
      change y (mono t * mono s) = 0
      rw [← mono_add]
      exact hy _ (by rw [Multiset.card_add]; omega)
    simpa [hp] using const_value hs' p
  simpa using const_value hy' q

theorem principal {n : ℕ} (A : Matrix (Fin n) (Fin n) (Poly α))
    (h : constantCoeff.mapMatrix A = 1) : Leads 0 A.det := by
  exact leads_one (by rw [RingHom.map_det, h, det_one])

theorem corner {n : ℕ} (A : Matrix (Fin (n+1)) (Fin (n+1)) (Poly α)) (x : α)
    (h00 : A 0 0 = X x)
    (hrow : ∀ j, constantCoeff (A 0 j) = 0)
    (hcol : ∀ i, constantCoeff (A i 0) = 0)
    (hid : constantCoeff.mapMatrix (A.submatrix Fin.succ Fin.succ) = 1) :
    Leads {x} A.det := by
  intro y hy
  have hy' : OrderLE 1 y := by simpa using hy
  rw [det_succ_row_zero, map_sum, Finset.sum_eq_single 0]
  · simp only [Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero]
    rw [first_order_mul hy' (hrow 0), RingHom.map_det, hid, det_one, one_mul, h00]
    simp [mono]
  · intro j _ hj
    rw [first_order_mul hy' (by rw [map_mul, hrow, mul_zero]), RingHom.map_det]
    have : NeZero n := ⟨by
      intro hn
      subst n
      exact hj (Subsingleton.elim _ _)⟩
    rw [det_eq_zero_of_column_eq_zero (0 : Fin n) ?_, zero_mul]
    intro i
    change constantCoeff (A (Fin.succ i) (j.succAbove 0)) = 0
    rw [Fin.succAbove_ne_zero_zero hj, hcol]
  · simp

end OsculatingCongruences.Jet
