module
public import OsculatingCongruences.TwoFiniteTheorem
public import Mathlib.RingTheory.PowerSeries.Inverse

/-! The complete homogeneous functions as formal Taylor coefficients. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.TwoFinite
open PowerSeries
variable {F : Type} [Field F]

def series (l : List F) : PowerSeries F := mk (complete l)

theorem series_cons (y : F) (l : List F) :
    (1 - C y * X) * series (y::l) = series l := by
  rw [sub_mul, one_mul, mul_assoc]
  ext n
  cases n with
  | zero => simp only [series,map_sub,coeff_C_mul,coeff_zero_X_mul,mul_zero,sub_zero,
      coeff_mk,complete]
  | succ n =>
    rw [map_sub,coeff_C_mul,coeff_succ_X_mul]
    simp only [series,coeff_mk,complete,add_sub_cancel_right]

theorem generating_function (l : List F) :
    series l = (l.map fun y => (1 - C y * X : PowerSeries F)⁻¹).prod := by
  induction l with
  | nil =>
    rw [List.map_nil,List.prod_nil]
    ext j
    cases j <;> simp [series,complete,coeff_one]
  | cons y l ih =>
    rw [List.map_cons,List.prod_cons,← ih,← series_cons y l,← mul_assoc,mul_comm _ (1-C y*X),
      PowerSeries.mul_inv_cancel _ (by simp),one_mul]

theorem complete_coeff (l : List F) (j : ℕ) :
    complete l j = coeff j (l.map fun y => (1 - C y * X : PowerSeries F)⁻¹).prod := by
  rw [← generating_function,series,coeff_mk]

theorem complete_perm {l k : List F} (h : l.Perm k) (j : ℕ) :
    complete l j = complete k j := by
  rw [complete_coeff,complete_coeff,(h.map _).prod_eq]

theorem reciprocal_coeff {ι : Type} [Fintype ι] (s : ι → ℕ) (z : ι → ℚ)
    (α β : F) (j : ℕ) :
    complete (rootsList s z β α) j = coeff j
      ((rootsList s z α β).map fun y => (1 - C y⁻¹ * X : PowerSeries F)⁻¹).prod := by
  rw [complete_coeff,rootsList_swap,List.map_map]
  rfl

end OsculatingCongruences.TwoFinite
