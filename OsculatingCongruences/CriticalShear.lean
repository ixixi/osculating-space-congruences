module

public import OsculatingCongruences.CriticalHermite

/-! Hermite witnesses for every multiplicity pattern along a shear. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Critical
open Polynomial Finset Matrix Witness Many

variable {ι A B I D Γ : Type} {s : ι → ℕ} {z : ι → ℚ} {u T K : ℕ}

section Actions

/-- Apply a polynomial functional entrywise. -/
def applyTo (P : Matrix A B ℚ[X]) : (ℚ[X] →ₗ[ℚ] ℚ) →ₗ[ℚ] Matrix A B ℚ where
  toFun φ := P.map φ
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

theorem applyTo_apply (P : Matrix A B ℚ[X]) (φ : ℚ[X] →ₗ[ℚ] ℚ) (x y) :
    applyTo P φ x y = φ (P x y) := rfl

theorem taylor_power [Fintype I] (M E : Matrix A B ℚ) (z : ℚ) (x : I → A) (y : I → B) :
    taylor z (power I (pencil M E) x y) = power I (pencil (M + z • E) E) x y := by
  apply Polynomial.funext
  intro r
  simp only [taylor_apply, eval_comp, eval_add, eval_X, eval_C, power, of_apply,
    pencil, eval_prod, eval_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact prod_congr rfl (fun _ _ => by ring)

theorem applyTo_weights [Fintype ι] [Fintype I] (M E : Matrix A B ℚ)
    (φ : ℚ[X] →ₗ[ℚ] ℚ) (w : Slot s → ℚ)
    (hw : ∀ p, φ p = ∑ t, w t * data z s p t) :
    applyTo (power I (pencil M E)) φ =
      ∑ t : Slot s, w t • layer I (M + z t.1 • E) E t.2.val := by
  ext x y
  rw [applyTo_apply, hw]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, data_apply, taylor_power,
    layer, Matrix.map_apply]

theorem applyTo_mem [Fintype ι] [Fintype I] (M E : Matrix A B ℚ)
    (hz : Function.Injective z) :
    applyTo (power I (pencil M E)) (leading s hz u) ∈
      ⨆ i, jet I (M + z i • E) (s i - 1) := by
  obtain ⟨w,hw⟩ := leading_weights s hz u
  rw [applyTo_weights M E _ _ hw]
  apply Submodule.sum_mem
  intro t _
  exact Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem t.1
    (layer_mem _ _ _ (Nat.le_sub_one_of_lt t.2.isLt)))

end Actions

variable [DecidableEq D] [Fintype I]

theorem curve_pencil (D I : Type) [DecidableEq D] [Fintype I] :
    curve D I = power I (pencil (1 : Matrix (Letter D) (Letter D) ℚ) raise) := by
  ext x y n
  exact congrArg (fun P : Matrix (Words D I) (Words D I) ℚ => P x y)
    (term_layer D I n)

theorem applyTo_terms (φ : ℚ[X] →ₗ[ℚ] ℚ) :
    applyTo (curve D I) φ =
      ∑ n ∈ range (Fintype.card I + 1), φ (X^n) • term D I n := by
  ext x y
  rw [applyTo_apply]
  conv =>
    lhs
    rw [(curve D I x y).as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le (curve_degree x y)),
      map_sum]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, term, Matrix.map_apply,
    ← Polynomial.smul_eq_C_mul, map_smul]
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

variable [Fintype D] [DecidableEq I]

theorem applyTo_low [Fintype Γ] (e : Expansion D I (lowSpan Orbit T) T K Γ)
    (φ : ℚ[X] →ₗ[ℚ] ℚ) (hφ : ∀ n ≤ K, φ (X^n) = 0) :
    applyTo (curve D I) φ ∈ lowSpan Orbit T := by
  rw [applyTo_terms]
  apply Submodule.sum_mem
  intro n _
  rcases le_or_gt n K with h|h
  · rw [hφ n h, zero_smul]
    exact Submodule.zero_mem _
  apply Submodule.smul_mem
  rw [← blend_eq_term D I (le_max_left (Fintype.card I) K)]
  exact blend_low e (le_max_right _ _) h

theorem applyTo_rank (φ : ℚ[X] →ₗ[ℚ] ℚ) (hφ : φ (X^u) = 1) :
    Fintype.card (Weight D I u) ≤ (applyTo (curve D I) φ).rank := by
  have he : (applyTo (curve D I) φ).submatrix outputWord inputWord =
      kernel (active (D := D) (I := I)) u := by
    ext x y
    simp [applyTo_apply, curve_entry, ← Polynomial.smul_eq_C_mul, hφ]
  rw [← kernel_rank (active (D := D) (I := I)) u, ← he]
  exact Matrix.rank_submatrix_le _ _ _

variable [Fintype ι]

theorem shear_witness [Fintype Γ] (e : Expansion D I (lowSpan Orbit T) T K Γ)
    (hz : Function.Injective z) (hs : K+2 ≤ ∑ i, s i) :
    let V := applyTo (curve D I) (leading s hz (K+1))
    V ∈ (⨆ i, jet I (centre D (z i)) (s i - 1)) ∧ V ∈ lowSpan Orbit T ∧
      Fintype.card (Weight D I (K+1)) ≤ V.rank := by
  refine ⟨?_, applyTo_low e _ ?_, applyTo_rank _ ?_⟩
  · rw [curve_pencil]
    exact applyTo_mem _ _ hz
  · intro n hn
    rw [leading_eq hz _ (by rw [natDegree_X_pow]; omega), coeff_X_pow]
    simp [show K+1 ≠ n by omega]
  · rw [leading_eq hz _ (by rw [natDegree_X_pow]; omega), coeff_X_pow]
    simp

end OsculatingCongruences.Critical
