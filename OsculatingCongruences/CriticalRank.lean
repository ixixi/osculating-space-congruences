module

public import OsculatingCongruences.CriticalTagRank

/-! The closed rank formula, with the inactive letters counted by their generating function. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Critical
open Matrix Finset Witness Polynomial Jet Jet.Rect
open scoped Pointwise


open Many
variable {D I : Type} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]

omit [DecidableEq D] in
theorem tag_polynomial :
    (∑ f : I → Option D, X ^ tagSize f) =
      (X + C (Fintype.card D)) ^ Fintype.card I := by
  let g (_ : I) (d : Option D) : ℕ[X] := if d = none then X else 1
  have he (f : I → Option D) : (∏ i, g i (f i)) = X ^ tagSize f := by
    simp [g,tagSize,Fintype.card_subtype,← Finset.prod_filter]
  have hf (i : I) : ∑ d, g i d = X + C (Fintype.card D) := by
    simp [g,Fintype.sum_option]
  simp_rw [← he]
  rw [← Fintype.prod_sum g]
  simp [hf]

omit [DecidableEq D] in
theorem tag_count (n : ℕ) :
    (∑ f : I → Option D, if n = tagSize f then 1 else 0) =
      (Fintype.card I).choose n * (Fintype.card D)^(Fintype.card I-n) := by
  have h := congrArg (fun p : ℕ[X] => p.coeff n) (tag_polynomial (I := I) (D := D))
  change (∑ f : I → Option D, (X : ℕ[X]) ^ tagSize f).coeff n =
    ((X + C (Fintype.card D)) ^ Fintype.card I).coeff n at h
  rw [coeff_X_add_C_pow] at h
  simpa [finsetSum_coeff,coeff_X_pow,mul_comm] using h

/-- The terms outside the active range vanish by natural subtraction. -/
def shearRank (d N u : ℕ) :=
  ∑ n ∈ Finset.range (N+1), N.choose n * (d-2)^(N-n) * binaryRank n u

theorem term_closed (D I : Type) [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
    (e : ∀ n, Two.Coordinates n) (u : ℕ) :
    (term D I u).rank = shearRank (Fintype.card D+2) (Fintype.card I) u := by
  rw [tag_rank e,shearRank,Nat.add_sub_cancel]
  simp_rw [← tag_count,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hs : tagSize f ≤ Fintype.card I := Fintype.card_subtype_le _
  simp [ite_mul,show tagSize f < Fintype.card I+1 by omega]

variable {n N m : ℕ} {t : ℝ} {B ι : Type} [Fintype B]
  {Z : ι → Mat (Alphabet n) B} {s : ι → ℕ} {T K : ℕ}

theorem Classification.rank (h : Classification (Fin N) Z s K T) (hz : Shear Z)
    (e : ∀ j, Two.Coordinates j) {V : Tensor (Fin N) (Alphabet n) B}
    (hv : V ∈ Multi.space (Fin N) Z s ⊓ lowSpan Orbit T) (hne : V ≠ 0) :
    V.rank = shearRank (n+3) N (K+1) := by
  rw [(h.2.2 hz).2 V hv hne,term_closed _ _ e,Fintype.card_fin,Fintype.card_option,
    Fintype.card_fin]

theorem Classification.large (h : Classification (Fin N) Z s K T) (hz : Shear Z)
    (e : ∀ j, Two.Coordinates j) {V : Tensor (Fin N) (Alphabet n) B}
    (hv : V ∈ Multi.space (Fin N) Z s ⊓ lowSpan Orbit T) (hne : V ≠ 0)
    (hc : T < Fintype.card (Weight (Option (Fin n)) (Fin N) (K+1))) :
    T < V.rank ∧ V.rank = shearRank (n+3) N (K+1) := by
  refine ⟨?_,h.rank hz e hv hne⟩
  rw [(h.2.2 hz).2 V hv hne]
  exact hc.trans_le (term_rank _ _ _)

theorem mult_sum (hm : 2*m ≤ N) :
    ∑ j ∈ Finset.range (m+1), Two.mult N j = N.choose m := by
  induction m with
  | zero => simp [Two.mult]
  | succ m ih =>
    rw [Finset.sum_range_succ,ih (by omega),Two.mult]
    exact Nat.add_sub_of_le (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem binary_step (hm : 2*(m+1) ≤ N) :
    binaryRank N (N-2*(m+1)+1) = binaryRank N (N-2*m+1) + 2*N.choose m := by
  have hs : ∑ i : Two.Shape N, (if i.val ≤ m then Two.mult N i.val else 0) = N.choose m := by
    rw [← mult_sum (by omega : 2*m ≤ N),← Finset.sum_filter]
    refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i hi
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hi).2)
    · exact fun _ _ _ _ h => Fin.ext h
    intro j hj
    have hh := mem_range.mp hj
    exact ⟨⟨j,by omega⟩,mem_filter.mpr ⟨mem_univ _,by simp;omega⟩,rfl⟩
  rw [binaryRank,binaryRank,← hs,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : i.val ≤ m
  · rw [ite_eq_left h,← add_mul]
    congr 1
    omega
  rw [ite_eq_right h,mul_zero,add_zero]
  congr 1
  omega

theorem binary_telescope (hm : 2*m ≤ N) :
    binaryRank N (N-2*m+1) = 2 * ∑ j ∈ Finset.range m, N.choose j := by
  induction m with
  | zero =>
    simp only [Nat.sub_zero,range_zero,sum_empty,mul_zero,binaryRank]
    exact Finset.sum_eq_zero fun j _ => by
      rw [Nat.sub_eq_zero_of_le (by omega : N - 2 * j.val + 1 ≤ N+1),zero_mul]
  | succ m ih => rw [binary_step hm,ih (by omega),Finset.sum_range_succ,mul_add]

theorem rank_example : shearRank 3 10 7 = 342 := by decide +kernel

theorem rank_binary_example : binaryRank 8 (8-2*1+1) = 2 := by
  rw [binary_telescope (by decide : 2*1 ≤ 8)]
  simp

end OsculatingCongruences.Critical
