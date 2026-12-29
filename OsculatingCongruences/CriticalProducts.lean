module

public import OsculatingCongruences.CriticalShear

/-! Divided powers along a shear. A Hermite witness has the rank of its first term. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Critical
open Polynomial Finset Matrix Witness Many

variable {I D : Type} [DecidableEq D] [Fintype D] [Fintype I] [DecidableEq I]

theorem raise_sq (D : Type) [Fintype D] [DecidableEq D] :
    raise (D := D) * raise = 0 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.zero_apply]
  exact sum_eq_zero fun x _ => by
    simp only [raise, of_apply]
    split_ifs <;> simp
    grind

theorem centre_add (z w : ℚ) :
    centre D (z + w) = centre D z * centre D w := by
  simp only [centre, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, raise_sq, smul_zero, add_zero, add_smul]
  abel

theorem sample_add (z w : ℚ) :
    sample D I (z + w) = sample D I z * sample D I w := by
  rw [sample_power, sample_power, sample_power, centre_add, power_mul]

theorem sample_term (z : ℚ) (k : ℕ) (x y : Words D I) :
    (sample D I z * term D I k) x y = eval z (hasseDeriv k (curve D I x y)) := by
  have hp : taylor z (curve D I x y) = ∑ j, C (sample D I z x j) * curve D I j y := by
    apply Polynomial.funext
    intro w
    rw [taylor_apply, eval_comp, eval_add, eval_X, eval_C, add_comm, eval_finsetSum]
    simp only [eval_mul, eval_C]
    exact congrArg (fun M : Matrix (Words D I) (Words D I) ℚ => M x y) (sample_add z w)
  rw [← taylor_coeff, hp, finsetSum_coeff, Matrix.mul_apply]
  simp [term]

theorem term_mul (D I : Type) [DecidableEq D] [Fintype D] [Fintype I] [DecidableEq I]
    (m k : ℕ) :
    term D I m * term D I k = ((m+k).choose k : ℚ) • term D I (m+k) := by
  ext x y
  have hp : (∑ j, curve D I x j * C (term D I k j y)) = hasseDeriv k (curve D I x y) := by
    apply Polynomial.funext
    intro z
    simp only [eval_finsetSum, eval_mul, eval_C]
    exact sample_term z k x y
  have hc := congrArg (fun p : ℚ[X] => p.coeff m) hp
  simp only [finsetSum_coeff, coeff_mul_C, hasseDeriv_coeff] at hc
  exact hc

omit [Fintype D] [DecidableEq I] in
theorem high_term_zero {n : ℕ} (h : Fintype.card I < n) :
    term D I n = 0 := by
  ext x y
  exact coeff_eq_zero_of_natDegree_lt ((curve_degree x y).trans_lt h)

theorem term_zero (D I : Type) [DecidableEq D] [Fintype D] [Fintype I] [DecidableEq I] :
    term D I 0 = 1 := by
  have h := sample_power D I 0
  simp only [centre, zero_smul, add_zero, power_one] at h
  rw [← h]
  ext
  simp [sample, term, coeff_zero_eq_eval_zero]

/-- A linear combination of positive divided powers is nilpotent. -/
theorem nilpotent_tail {J : Type} (s : Finset J) (c : J → ℚ) (k : J → ℕ)
    (hk : ∀ i ∈ s, 0 < k i) :
    IsNilpotent (∑ i ∈ s, c i • term D I (k i)) := by
  let U := ∑ i ∈ s, c i • term D I (k i)
  have hz (r n : ℕ) (h : Fintype.card I < r+n) : term D I n * U^r = 0 := by
    induction r generalizing n with
    | zero => rw [pow_zero, Matrix.mul_one, high_term_zero (by omega)]
    | succ r ih =>
      rw [pow_succ', ← Matrix.mul_assoc]
      unfold U
      rw [Matrix.mul_sum, Matrix.sum_mul]
      refine sum_eq_zero fun i hi => ?_
      have := hk i hi
      rw [Matrix.mul_smul, term_mul, Matrix.smul_mul, Matrix.smul_mul, ih _ (by omega)]
      simp
  refine ⟨Fintype.card I + 1, ?_⟩
  simpa only [term_zero, Matrix.one_mul] using hz (Fintype.card I+1) 0 (by omega)

/-- Factorization in the divided-power algebra. -/
theorem applyTo_factor (φ : ℚ[X] →ₗ[ℚ] ℚ) {u : ℕ} (hl : ∀ n < u, φ (X^n) = 0)
    (hu : φ (X^u) = 1) :
    ∃ V : Matrix (Words D I) (Words D I) ℚ, IsUnit V ∧
      applyTo (curve D I) φ = term D I u * V := by
  by_cases hb : Fintype.card I < u
  · refine ⟨1, isUnit_one, ?_⟩
    rw [high_term_zero hb, Matrix.zero_mul, applyTo_terms]
    exact sum_eq_zero fun n hn => by rw [hl _ (by have := mem_range.mp hn; omega), zero_smul]
  let S := (range (Fintype.card I + 1)).erase u
  let k (n : ℕ) := max 1 (n-u)
  let c (n : ℕ) := φ (X^n) / (n.choose u : ℚ)
  have hk (n : ℕ) (_ : n ∈ S) : 0 < k n := (Nat.zero_lt_one.trans_le (le_max_left _ _))
  refine ⟨_,(nilpotent_tail S c k hk).isUnit_one_add,?_⟩
  rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_sum, applyTo_terms,
    ← add_sum_erase _ _ (mem_range.mpr (show u < Fintype.card I + 1 by omega)), hu, one_smul]
  apply congrArg (term D I u + ·)
  refine sum_congr rfl fun n hn => ?_
  have hne := (mem_erase.mp hn).1
  rw [Matrix.mul_smul,term_mul,smul_smul]
  rcases lt_or_ge n u with h|h
  · simp [c, hl _ h]
  have hkn : u+k n = n := by unfold k; omega
  have hck : n.choose (k n) = n.choose u := by
    rw [show k n = n-u by unfold k; omega, Nat.choose_symm h]
  have hp : (n.choose u : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos h).ne'
  rw [hkn, hck]
  simp [c, div_mul_cancel₀ _ hp]

theorem applyTo_rank_eq (φ : ℚ[X] →ₗ[ℚ] ℚ) {u : ℕ} (hl : ∀ n < u, φ (X^n) = 0)
    (hu : φ (X^u) = 1) :
    (applyTo (curve D I) φ).rank = (term D I u).rank := by
  obtain ⟨V,hv,h⟩ := applyTo_factor (D := D) (I := I) φ hl hu
  rw [h, rank_mul_eq_left_of_isUnit_det _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hv)]

end OsculatingCongruences.Critical
