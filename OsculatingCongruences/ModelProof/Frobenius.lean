module

public import OsculatingCongruences.ModelProof.FrobeniusBase
public import OsculatingCongruences.ModelProof.FrobeniusDet

/-! The Frobenius dimension formula from the branching rule, with zero padding. -/

@[expose] public section
noncomputable section

namespace OsculatingCongruences.Schur.Frobenius

open Finset Matrix Jet

variable {d N : ℕ}

/-- Padded row lengths after adding the staircase, in the coefficient ring. -/
def row (a : Label d N) (i : Fin d) : ℤ := a.rows i

theorem delta_rows (a : Label d N) :
    delta (row a) =
      ((∏ z ∈ Shape.pairs d, (a.rows z.1 - a.rows z.2) : ℕ) : ℤ) := by
  rw [delta, det_vandermonde, Nat.cast_prod, Shape.pairs, prod_filter,
    ← univ_product_univ, prod_product]
  refine prod_congr rfl fun i _ => ?_
  rw [← filter_lt_eq_Ioi, prod_filter]
  refine prod_congr rfl fun j _ => ?_
  by_cases h : i < j
  · simp [h, row, Nat.cast_sub (a.full.1 h).le]
    ring
  · simp [h]

theorem row_total (a : Label d N) :
    (∑ i, row a i) - ∑ i : Fin d, (i.val : ℤ) = N := by
  have he : Rate.offset d = ∑ i : Fin d, i.val := by
    refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
    change d - 1 - i.val = i.rev.val
    rw [Fin.val_rev]
    omega
  rw [show (∑ i, row a i) = ((N + Rate.offset d : ℕ) : ℤ) by
    rw [← a.full.2, Nat.cast_sum]; rfl, he, Nat.cast_add, Nat.cast_sum, add_sub_cancel_right]

theorem delta_zero (a : Label d 0) :
    delta (row a) = ((∏ i, (a.rows i).factorial : ℕ) : ℤ) := by
  have hz (i : Fin d) : a.val i = 0 := sum_eq_zero_iff.mp a.property.2 i (mem_univ i)
  have hp : (∏ i, (a.rows i).factorial) = ∏ i : Fin d, i.val.factorial := by
    refine Fintype.prod_equiv Fin.revPerm _ _ fun i => ?_
    change (a.rows i).factorial = i.rev.val.factorial
    rw [Label.rows, hz, Fin.val_rev]
    congr 1
    omega
  rw [hp, delta, ← det_vandermonde_add _ ((d-1 : ℕ) : ℤ)]
  have he : (fun i => -row a i + ((d-1 : ℕ) : ℤ)) = fun i : Fin d => (i.val : ℤ) := by
    ext i
    unfold row Label.rows
    rw [hz]
    omega
  rw [he]
  cases d with
  | zero => simp
  | succ e =>
    rw [det_vandermonde_id_eq_superFactorial, Fin.prod_univ_eq_prod_range Nat.factorial,
      Nat.prod_range_succ_factorial]

theorem removable_of_lt (a : Label d (N+1)) (j : Fin d) (hp : 0 < a.val j)
    (hlt : ∀ k : Fin d, j < k → a.val k < a.val j) : Removable a j := by
  refine ⟨hp, fun u v huv => ?_⟩
  have h := a.property.1 huv
  by_cases hu : u = j
  · subst u
    rcases huv.eq_or_lt with rfl | hv
    · exact le_rfl
    · have := hlt v hv
      simp only [lower, ite_true, hv.ne', ite_false]
      omega
  · simp only [lower, hu, ite_false]
    exact (Nat.sub_le _ _).trans h

/-- A non-removable row either has shifted length zero or collides with the
next row when decreased. -/
theorem conflict (a : Label d (N+1)) (j : Fin d) (h : ¬ Removable a j)
    (hp : 0 < a.rows j) : ∃ k, j < k ∧ a.rows j = a.rows k + 1 := by
  by_cases hs : j.val + 1 < d
  · let k : Fin d := ⟨j.val+1, hs⟩
    have hjk : j < k := Nat.lt_succ_self _
    have hke : k.val = j.val + 1 := rfl
    have he : a.val k = a.val j := by
      apply (a.property.1 hjk.le).eq_or_lt.resolve_right
      intro hk
      exact h (removable_of_lt a j (Nat.zero_lt_of_lt hk) (fun i hi =>
        lt_of_le_of_lt (a.property.1 (show k ≤ i from hi)) hk))
    refine ⟨k, hjk, ?_⟩
    unfold Label.rows
    omega
  · unfold Label.rows at hp
    exact (h (removable_of_lt a j (by omega) (fun k hk => by omega))).elim

theorem vanish (a : Label d (N+1)) (j : Fin d) (h : ¬ Removable a j) :
    row a j * delta (reduce (row a) j) = 0 := by
  by_cases he : a.rows j = 0
  · simp [row, he]
  obtain ⟨k,hk,hjk⟩ := conflict a j h (Nat.pos_of_ne_zero he)
  refine mul_eq_zero_of_right _ (det_vandermonde_eq_zero_iff.mpr ⟨j,k,?_,hk.ne⟩)
  simp [reduce, hk.ne', row, hjk]

theorem pred_rows (a : Label d (N+1)) (j : Fin d) (h : Removable a j) (i : Fin d) :
    (pred a j h).rows i + (if i = j then 1 else 0) = a.rows i := by
  have := h.1
  simp only [Label.rows, pred, lower]
  by_cases he : i = j
  · subst i
    simp only [ite_true]
    omega
  · simp [he]

theorem row_pred (a : Label d (N+1)) (j : Fin d) (h : Removable a j) :
    row (pred a j h) = reduce (row a) j := by
  ext i
  have he := pred_rows a j h i
  simp only [reduce, row]
  split_ifs at * <;> omega

theorem factorial_pred (a : Label d (N+1)) (j : Fin d) (h : Removable a j) :
    (∏ i, (a.rows i).factorial) = a.rows j * (∏ i, ((pred a j h).rows i).factorial) := by
  rw [← mul_prod_erase _ _ (mem_univ j),
    ← mul_prod_erase _ (fun i => ((pred a j h).rows i).factorial) (mem_univ j), ← mul_assoc]
  congr 1
  · have he := pred_rows a j h j
    simp only [ite_true] at he
    rw [← he, Nat.factorial_succ]
  · refine prod_congr rfl fun i hi => ?_
    have he := pred_rows a j h i
    simp only [(mem_erase.mp hi).1, ite_false, Nat.add_zero] at he
    rw [he]

open scoped Classical

/-- Each predecessor contributes its row length times the reduced determinant. -/
theorem contribution (f : Label d N → ℕ) (ih : ∀ a, (f a : ℤ) *
    ((∏ i, (a.rows i).factorial : ℕ) : ℤ) = N.factorial * delta (row a))
    (a : Label d (N+1)) (j : Fin d) :
    ((if h : Removable a j then f (pred a j h) else 0 : ℕ) : ℤ) *
      ((∏ i, (a.rows i).factorial : ℕ) : ℤ) =
    N.factorial * (row a j * delta (reduce (row a) j)) := by
  by_cases h : Removable a j
  · rw [dite_eq_left h, factorial_pred a j h, Nat.cast_mul, mul_left_comm, ih, row_pred]
    unfold row
    ring
  · rw [dite_eq_right h, vanish a j h, mul_zero, Nat.cast_zero, zero_mul]

theorem formula_int (f : ∀ N, Label d N → ℕ) (h0 : ∀ a : Label d 0, f 0 a = 1)
    (hs : ∀ (N : ℕ) (a : Label d (N+1)), f (N+1) a =
      ∑ j, if h : Removable a j then f N (pred a j h) else 0)
    (N : ℕ) (a : Label d N) :
    (f N a : ℤ) * ((∏ i, (a.rows i).factorial : ℕ) : ℤ) =
      N.factorial * delta (row a) := by
  induction N with
  | zero => simp [h0, delta_zero]
  | succ N ih =>
    rw [hs, Nat.cast_sum, sum_mul]
    simp_rw [contribution (f N) ih a]
    rw [← mul_sum, delta_recurrence, row_total, Nat.factorial_succ, Nat.cast_mul]
    ring

/-- Frobenius' formula, with denominators cleared over the natural numbers. -/
theorem formula (f : ∀ N, Label d N → ℕ) (h0 : ∀ a : Label d 0, f 0 a = 1)
    (hs : ∀ (N : ℕ) (a : Label d (N+1)), f (N+1) a =
      ∑ j, if h : Removable a j then f N (pred a j h) else 0)
    (N : ℕ) (a : Label d N) :
    f N a * (∏ i, (a.rows i).factorial) =
      N.factorial * (∏ z ∈ Shape.pairs d, (a.rows z.1 - a.rows z.2)) := by
  have he := formula_int f h0 hs N a
  rw [delta_rows, ← Nat.cast_mul, ← Nat.cast_mul] at he
  exact_mod_cast he

end OsculatingCongruences.Schur.Frobenius
