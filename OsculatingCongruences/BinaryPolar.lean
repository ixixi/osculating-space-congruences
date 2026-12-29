module
public import OsculatingCongruences.BinaryPencil

/-! Polarization of normalized row forms. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Binary
open Jet Jet.Multi Finset Polynomial

variable {α : Type} {k c K : ℕ} {y : Functional α} {u v D : Poly α}

/-- Coefficients on a line need no division other than by binomial numbers. -/
theorem polar_coeff (hz : ∀ t : ℚ, y (D * (t • u + v)^K) = 0)
    (j : ℕ) (hj : j ≤ K) : y (D * u^j * v^(K-j)) = 0 := by
  let d (i : ℕ) := y (D * u^i * v^(K-i)) * K.choose i
  let P := ∑ i ∈ range (K+1), C (d i) * (X:ℚ[X])^i
  have hP : P = 0 := by
    apply Polynomial.funext
    intro t
    rw [eval_zero,← hz t,add_pow,mul_sum,map_sum]
    unfold P
    rw [eval_finsetSum]
    refine sum_congr rfl fun i hi => ?_
    have he : D * ((t • u) ^ i * v^(K-i) * (K.choose i:Poly α)) =
        (t^i * K.choose i : ℚ) • (D * u^i * v^(K-i)) := by
      simp only [MvPolynomial.smul_eq_C_mul,map_mul,map_natCast,map_pow,mul_pow]
      ring
    rw [he,map_smul,smul_eq_mul,eval_mul,eval_pow,eval_X,eval_C]
    unfold d
    ring
  have hc := congrArg (fun p : ℚ[X] => p.coeff j) hP
  simp only [P,finsetSum_coeff,coeff_C_mul_X_pow,coeff_zero] at hc
  rw [sum_eq_single_of_mem j (mem_range.mpr (Nat.lt_succ_of_le hj))
    (fun i _ h => by simp [h.symm])] at hc
  simp only [↓reduceIte] at hc
  exact (mul_eq_zero.mp hc).resolve_right (by exact_mod_cast (Nat.choose_pos hj).ne')

theorem unnormalize {L : Submodule ℚ (Poly α)}
    (hL : ∃ v ∈ L, MvPolynomial.constantCoeff v = 1)
    (h : ∀ u ∈ L, MvPolynomial.constantCoeff u = 1 → y (D * u^K) = 0)
    (u : Poly α) (hu : u ∈ L) : y (D * u^K) = 0 := by
  by_cases he : MvPolynomial.constantCoeff u = 0
  · obtain ⟨v,hv,hv'⟩ := hL
    have hr (t : ℚ) := h (t • u + v) (L.add_mem (L.smul_mem t hu) hv)
      (by simp [MvPolynomial.smul_eq_C_mul,he,hv'])
    simpa using polar_coeff hr K le_rfl
  let z := (MvPolynomial.constantCoeff u)⁻¹
  have hz : MvPolynomial.constantCoeff (z • u) = 1 := by
    simp [z,MvPolynomial.smul_eq_C_mul,he]
  have h' := h _ (L.smul_mem z hu) hz
  rw [smul_pow,mul_smul_comm,map_smul,smul_eq_mul] at h'
  exact (mul_eq_zero.mp h').resolve_left (pow_ne_zero _ (inv_ne_zero he))

theorem combine_rows {U V : Submodule ℚ (Poly α)}
    (hU : ∃ u ∈ U, MvPolynomial.constantCoeff u = 1)
    (hV : ∃ v ∈ V, MvPolynomial.constantCoeff v = 1)
    (h : ∀ u ∈ U, MvPolynomial.constantCoeff u = 1 →
         ∀ v ∈ V, MvPolynomial.constantCoeff v = 1 →
         ∀ j ≤ K, y (D * u^(K-j) * v^j) = 0)
    (w : Poly α) (hw : w ∈ U ⊔ V) : y (D * w^K) = 0 := by
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hw
  rw [add_comm u v,add_pow,mul_sum,map_sum]
  apply sum_eq_zero
  intro j hj
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  have h' : y (D * u^(K-j) * v^j) = 0 := by
    apply unnormalize hV _ v hv
    intro w hw he
    rw [mul_right_comm D]
    apply unnormalize hU _ u hu
    exact fun x hx he' => by rw [mul_right_comm]; exact h x hx he' w hw he j hj'
  rw [show D * (v^j*u^(K-j)*(K.choose j:Poly α)) =
    (K.choose j:ℚ) • (D * u^(K-j) * v^j) by
      rw [MvPolynomial.smul_eq_C_mul,map_natCast];ring,map_smul,h',smul_zero]

theorem polar_mul {L : Submodule ℚ (Poly α)}
    (h : ∀ w ∈ L, y (D * w^(K+1)) = 0) (u : Poly α) (hu : u ∈ L) :
    ∀ w ∈ L, y (D*u * w^K) = 0 := by
  intro w hw
  simpa using polar_coeff (u := u) (v := w)
    (fun t => h _ (L.add_mem (L.smul_mem t hu) hw)) 1 (Nat.succ_pos K)

end OsculatingCongruences.Binary
