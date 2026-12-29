module
public import OsculatingCongruences.MultiJet
public import Mathlib.RingTheory.Polynomial.Pochhammer

/-! On a pair of normalized linear forms the column count is a polynomial
variable of degree at most the jet order. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Binary
open Jet Jet.Multi Finset Polynomial

variable {α : Type} {k c K : ℕ} {y : Functional α} {u v : Poly α}

theorem power_vanish (h : MvPolynomial.constantCoeff v = 0) (i : ℕ) : Vanish i (v^i) := by
  induction i with
  | zero => exact Vanish.zero _
  | succ i ih => rw [pow_succ]; exact ih.mul (Vanish.first h)

theorem pencil_series (D : Poly α) (hu : MvPolynomial.constantCoeff u = 1)
    (hv : MvPolynomial.constantCoeff v = 1) (hy : Below (k+1) y)
    (j : ℕ) (hj : j ≤ K) :
    y (D * u^(K-j) * v^j) =
      ∑ i ∈ range (k+1), y (D * u^(K-i) * (v-u)^i) * j.choose i := by
  let b (i : ℕ) := y (D * u^(K-i) * (v-u)^i) * j.choose i
  have hh (i) (hi : k+1 ≤ i) : y (D * u^(K-i) * (v-u)^i) = 0 := by
    have h := (Vanish.zero (D * u^(K-i))).mul
      (power_vanish (v := v-u) (by rw [map_sub,hv,hu,sub_self]) i)
    exact h _ (fun t ht => hy t (by omega))
  calc
    _ = ∑ i ∈ range (j+1), b i := by
      conv_lhs => rw [show v^j = (v-u+u)^j by rw [sub_add_cancel],add_pow,mul_sum,map_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [mem_range] at hi
      have he : D * u^(K-j) * ((v-u)^i * u^(j-i) * (j.choose i:Poly α)) =
          (j.choose i:ℚ) • (D * u^(K-i) * (v-u)^i) := by
        rw [show K-i = K-j + (j-i) by omega,pow_add,MvPolynomial.smul_eq_C_mul,map_natCast]
        ring
      rw [he,map_smul,smul_eq_mul]
      exact mul_comm _ _
    _ = ∑ i ∈ range (k+1), b i := by
      rcases le_total k j with h|h
      · symm
        apply sum_subset (range_mono (by omega))
        intro i _ hi
        rw [mem_range,not_lt] at hi
        exact mul_eq_zero_of_left (hh i hi) _
      · apply sum_subset (range_mono (by omega))
        intro i _ hi
        rw [mem_range,not_lt] at hi
        simp [b,Nat.choose_eq_zero_of_lt (show j < i by omega)]

theorem pencil_polynomial (D : Poly α) (hu : MvPolynomial.constantCoeff u = 1)
    (hv : MvPolynomial.constantCoeff v = 1) (hy : Below (k+1) y) :
    ∃ P : ℚ[X], P.natDegree ≤ k ∧
      ∀ j ≤ K, P.eval (j:ℚ) = y (D * u^(K-j) * v^j) := by
  let z (i) := y (D * u^(K-i) * (v-u)^i)
  refine ⟨∑ i ∈ range (k+1), C (z i/i.factorial) * descPochhammer ℚ i,?_,?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_C_mul_le _ _).trans ?_
    rw [descPochhammer_natDegree]
    exact Nat.le_of_lt_succ (mem_range.mp hi)
  · intro j hj
    rw [pencil_series D hu hv hy j hj,eval_finsetSum]
    refine sum_congr rfl fun i _ => ?_
    rw [eval_mul,eval_C,descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,← mul_assoc,
      div_mul_cancel₀ _ (show (i.factorial:ℚ) ≠ 0 by positivity)]

theorem both_ends (D : Poly α) (hu : MvPolynomial.constantCoeff u = 1)
    (hv : MvPolynomial.constantCoeff v = 1) (hy : Below (k+1) y) (hk : k < 2*c)
    (hh : ∀ j ≤ K, j < c ∨ K-j < c → y (D * u^(K-j) * v^j) = 0) :
    ∀ j ≤ K, y (D * u^(K-j) * v^j) = 0 := by
  by_cases he : K < 2*c
  · exact fun j hj => hh j hj (by omega)
  obtain ⟨P,hP,hv'⟩ := pencil_polynomial (K := K) D hu hv hy
  let S := range c ∪ Ico (K+1-c) (K+1)
  have hd : Disjoint (range c) (Ico (K+1-c) (K+1)) :=
    disjoint_left.mpr fun i hi h => by rw [mem_range] at hi; rw [mem_Ico] at h; omega
  have hz : P = 0 := by
    let f (i : S) := (i.val:ℚ)
    have hf : Function.Injective f := fun i j h => Subtype.ext (Nat.cast_injective h)
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hf
    · intro i
      have hi := i.property
      simp only [S,mem_union,mem_range,mem_Ico] at hi
      exact (hv' i.val (by omega)).trans (hh _ (by omega) (by omega))
    · rw [Fintype.card_coe,show S = _ from rfl,card_union_of_disjoint hd,card_range,Nat.card_Ico]
      omega
  intro j hj
  rw [← hv' j hj,hz,eval_zero]

end OsculatingCongruences.Binary
