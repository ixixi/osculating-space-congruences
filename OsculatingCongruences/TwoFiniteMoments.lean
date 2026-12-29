module

public import OsculatingCongruences.TwoFiniteRoots

/-! The diagonalized rank as a weighted count of nonzero moments. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.TwoFinite
open Matrix Finset Witness Polynomial Jet Jet.Rect
open scoped Pointwise


open Critical Binary
variable {F ι : Type} [Field F] [CharZero F] [Fintype ι] {s : ι → ℕ} {z : ι → ℚ}
  {m N T : ℕ} {R : Base} {α β : F}

def moment (L J : F[X]) (φ : F[X] →ₗ[F] F) (N i : ℕ) :=
  φ (L^(N-i)*J^i)

def ones (x : Two.Binary N) := #(univ.filter (fun i => x i = 1))

theorem count_ones (N n : ℕ) :
    (∑ x : Two.Binary N, if n = ones x then 1 else 0) = N.choose n := by
  let f (_ : Fin N) (i : Fin 2) : ℕ[X] := if i = 1 then X else 1
  have he (x : Two.Binary N) : ∏ i, f i (x i) = X^ones x := by
    simp [f,ones,← Finset.prod_filter]
  have hf (i : Fin N) : ∑ d, f i d = X + 1 := by
    simp [f,Fin.sum_univ_two,add_comm]
  have hg : (∑ x : Two.Binary N, (X : ℕ[X])^ones x) = (X+1)^N := by
    simp_rw [← he]
    rw [← Fintype.prod_sum f]
    simp [hf]
  have h := congrArg (fun p : ℕ[X] => p.coeff n) hg
  simpa [finsetSum_coeff,coeff_X_pow,coeff_X_add_one_pow] using h

omit [CharZero F] in
theorem diagonal_form (N : ℕ) (L J : F[X]) (φ : F[X] →ₗ[F] F) :
    matAct (power (Fin N) (Matrix.diagonal ![L,J])) φ =
      Matrix.diagonal (fun x => moment L J φ N (ones x)) := by
  ext x y
  rw [matAct,Matrix.map_apply,Matrix.diagonal_apply]
  by_cases h : x = y
  · subst y
    have he (i : Fin N) :
        Matrix.diagonal ![L,J] (x i) (x i) = if x i = 1 then J else L := by
      generalize x i = j
      fin_cases j <;> simp
    rw [ite_eq_left rfl,moment,power,Matrix.of_apply]
    congr 1
    simp_rw [he]
    rw [Finset.prod_ite,prod_const,prod_const,mul_comm]
    have hh := card_filter_add_card_filter_not (s := univ) (fun i => x i = 1)
    rw [card_univ,Fintype.card_fin] at hh
    unfold ones
    congr 2
    omega
  rw [ite_eq_right h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  rw [power,Matrix.of_apply,Finset.prod_eq_zero (mem_univ i) (by simp [hi]),map_zero]

omit [CharZero F] in
theorem diagonal_rank (N : ℕ) (L J : F[X]) (φ : F[X] →ₗ[F] F) [DecidableEq F] :
    (matAct (power (Fin N) (Matrix.diagonal ![L,J])) φ).rank =
      ∑ i ∈ range (N+1), if moment L J φ N i = 0 then 0 else N.choose i := by
  rw [diagonal_form,Matrix.rank_diagonal,Fintype.card_subtype]
  have he (i) : (if moment L J φ N i = 0 then 0 else N.choose i) =
      ∑ x : Two.Binary N, if moment L J φ N i = 0 then 0 else if i = ones x then 1 else 0 := by
    by_cases h : moment L J φ N i = 0 <;> simp only [h,↓reduceIte,sum_const_zero,count_ones]
  simp_rw [he]
  rw [Finset.sum_comm]
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hx : ones x < N+1 := Nat.lt_succ_of_le (by
    simpa [ones] using card_filter_le (univ : Finset (Fin N)) (fun i => x i = 1))
  rw [Finset.sum_eq_single (ones x)]
  · simp
  · intro b _ hb
    simp [hb]
  simp [hx]

theorem Roots.rank_formula [DecidableEq F] (hr : Roots R α β)
    (hn : ∀ t : ℚ, R ≠ t • (1 : Base))
    (h : Relation s z (N-2*m) ((pencil 1 R).det ^ m)) :
    (applyTo (power (Fin N) (pencil 1 R)) h.action).rank =
      ∑ i ∈ range (N+1), if moment (lin α) (lin β) (extend F h) N i = 0
        then 0 else N.choose i := by
  obtain ⟨U,hu,he⟩ := hr.diagonalize hn
  rw [rank_extend F,rank_switch _ _ hu he,diagonal_rank]

theorem Roots.middle (hr : Roots R α β)
    (h : Relation s z (N-2*m) ((pencil 1 R).det ^ m))
    {i : ℕ} (hi : m ≤ i) (hj : i+m ≤ N) :
    moment (lin α) (lin β) (extend F h) N i = 0 := by
  have hd (x : F) : (lin x).natDegree ≤ 1 :=
    natDegree_add_le _ _ |>.trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
  have hq : ((lin α)^(N-i-m)*(lin β)^(i-m)).natDegree ≤ N-2*m := by
    refine natDegree_mul_le.trans ?_
    rw [natDegree_pow,natDegree_pow]
    have h1 := Nat.mul_le_mul_left (N-i-m) (hd α)
    have h2 := Nat.mul_le_mul_left (i-m) (hd β)
    omega
  have hv := extend_vanishes h _ hq
  rw [Polynomial.map_pow,hr.det,mul_pow,mul_mul_mul_comm,← pow_add,← pow_add,
    Nat.add_sub_of_le (show m ≤ N-i by omega),Nat.add_sub_of_le hi] at hv
  exact hv

end OsculatingCongruences.TwoFinite
