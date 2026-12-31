module

public import Mathlib.LinearAlgebra.Vandermonde

/-! The Vandermonde recurrence used in the Frobenius dimension formula. -/

@[expose] public section
noncomputable section

namespace OsculatingCongruences.Schur.Frobenius

open Finset Matrix Polynomial

variable {d : ℕ}

/-- The orientation gives a positive product for strictly decreasing rows. -/
def delta (x : Fin d → ℤ) : ℤ := (vandermonde (fun i => -x i)).det

def reduce (x : Fin d → ℤ) (j i : Fin d) : ℤ :=
  if i = j then x i - 1 else x i

/-- In the rising factorial basis, a unit shift is diagonal after multiplication
by the row variable. -/
theorem shift (x : ℤ) (k : ℕ) :
    x * (ascPochhammer ℤ k).eval (-(x - 1)) =
    (x - k) * (ascPochhammer ℤ k).eval (-x) := by
  have he := ascPochhammer_succ_eval k (-x)
  rw [ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one] at he
  rw [show -(x - 1) = -x + 1 by ring]
  rw [neg_mul, show -x + k = -(x - k) by ring, mul_neg, neg_inj] at he
  rw [he, mul_comm]

theorem shift_product (x : Fin d → ℤ) (j : Fin d) (σ : Equiv.Perm (Fin d)) :
    x j * (∏ i, (ascPochhammer ℤ (σ i).val).eval (-reduce x j i)) =
    (x j - (σ j).val) * (∏ i, (ascPochhammer ℤ (σ i).val).eval (-x i)) := by
  rw [← mul_prod_erase _ _ (mem_univ j), ← mul_assoc,
    ← mul_prod_erase _ (fun i => (ascPochhammer ℤ (σ i).val).eval (-x i)) (mem_univ j),
    ← mul_assoc, show reduce x j j = x j - 1 by simp [reduce], shift]
  congr 1
  exact prod_congr rfl fun i hi => by simp [reduce, (mem_erase.mp hi).1]

/-- Use monic polynomials of degrees 0 through d-1 in the Vandermonde determinant. -/
theorem delta_eval (x : Fin d → ℤ) :
    delta x = (Matrix.of (fun i j : Fin d => (ascPochhammer ℤ j.val).eval (-x i)))ᵀ.det := by
  rw [det_transpose]
  exact det_eval_matrixOfPolynomials_eq_det_vandermonde (fun i => -x i)
    (fun j => ascPochhammer ℤ j.val) (fun j => ascPochhammer_natDegree ℤ j.val)
    (fun j => monic_ascPochhammer ℤ j.val)

/-- The sum of all single-row decrements has an eigenvalue given by the
total number of boxes after removing the staircase. -/
theorem delta_recurrence (x : Fin d → ℤ) :
    (∑ j, x j * delta (reduce x j)) =
      ((∑ i, x i) - ∑ i : Fin d, (i.val : ℤ)) * delta x := by
  simp only [delta_eval, det_apply', transpose_apply, of_apply, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  simp_rw [mul_left_comm (x _) _ (∏ _ : Fin d, _), shift_product]
  rw [← mul_sum, ← sum_mul, sum_sub_distrib, Equiv.sum_comp σ (fun i => (i.val : ℤ)),
    mul_left_comm]

end OsculatingCongruences.Schur.Frobenius
