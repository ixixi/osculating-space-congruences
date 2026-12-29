module
public import OsculatingCongruences.BinaryRealization

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Binary
open Matrix Finset Witness Jet Jet.Multi Jet.Rect Polynomial

variable {N : ℕ}

variable {B : Type} [Fintype B] {K T j m : ℕ}

/-- Only the indices compatible with both the order and the weight matter. -/
theorem weight_interval {φ : Mat (Fin N) (Fin 2) B →ₗ[ℚ] ℚ}
    (h : WeightTest m (m+j) φ)
    (ht : ∀ i, m ≤ i → i ≤ m + min j (N-2*m-j) → T < Two.mult N i)
    {Y : Mat (Fin N) (Fin 2) B} (hy : Y ∈ lowSpan Orbit T) : φ Y = 0 := by
  classical
  refine h.divisor.annihilates (realization N) ?_ hy
  intro Z hz p hp hlow a
  apply h.wrong_weight (realization N) hz p a
  intro ha
  have hb : a.val < N-2*p.val+1 := a.isLt
  have := p.isLt
  exact hlow.not_gt (ht p.val hp (by omega))

/-- A product with the prescribed row weight. No hypotheses on dimensions
outside the short interval are needed. -/
theorem product_interval (hN : K+2*m=N) (hj : j ≤ K)
    (ht : ∀ i, m ≤ i → i ≤ m + min j (K-j) → T < Two.mult N i)
    (V : Matrix B (Fin 2) ℚ) (f : Fin K → (Matrix (Fin 2) B ℚ →ₗ[ℚ] ℚ))
    (hw : ∀ (M : Matrix (Fin 2) B ℚ) t, (∏ i, f i (torus t * M)) = t^j * ∏ i, f i M) :
    High (Fin N) T (fun M => (M * V).det^m * ∏ i, f i M) := by
  classical
  have hf : WordForm K (fun M => ∏ i, f i M) :=
    ⟨Critical.productForm f,Critical.productForm_power f⟩
  have hd := hf.dets V m
  rw [hN] at hd
  obtain ⟨φ,hφ⟩ := hd
  simp only [Pi.mul_apply,Pi.pow_apply,major_eq] at hφ
  have h : WeightTest m (m+j) φ := by
    constructor
    · intro U M
      choose P hP using fun i => linear_regular U M (f i)
      refine ⟨C (U.det*(M*V).det)^m * ∏ i, P i,fun t => ?_⟩
      simp only [hφ,hP,eval_mul,eval_prod,eval_pow,eval_C,Matrix.mul_assoc,det_mul,
        torus_det,mul_pow]
      ring
    intro M t
    rw [hφ,hφ,hw,Matrix.mul_assoc,det_mul,torus_det,mul_pow,pow_add]
    ring
  refine ⟨φ,fun _ hy => weight_interval h ?_ hy,hφ⟩
  intro i hi hle
  exact ht i hi (by omega)

def rowLinear (a : Fin 2) (x : B → ℚ) : Matrix (Fin 2) B ℚ →ₗ[ℚ] ℚ where
  toFun := rowForm a x
  map_add' _ _ := by simp [rowForm,add_mulVec]
  map_smul' _ _ := by simp [rowForm,smul_mulVec]

theorem short_interval (hm : 2*m ≤ N) (hj : j ≤ N-2*m)
    (ht : ∀ i, m ≤ i → i ≤ m + min j (N-2*m-j) → T < Two.mult N i)
    (V : Matrix B (Fin 2) ℚ) (x z : B → ℚ) :
    High (Fin N) T (fun M => (M*V).det ^ m *
      (rowForm 0 x M ^ (N-2*m-j) * rowForm 1 z M ^ j)) := by
  let f := Fin.append (fun _ : Fin (N-2*m-j) => rowLinear 0 x) (fun _ : Fin j => rowLinear 1 z)
  have he (M : Matrix (Fin 2) B ℚ) :
      (∏ i, f i M) = rowForm 0 x M ^ (N-2*m-j) * rowForm 1 z M ^ j := by
    simp [f,Fin.prod_univ_add,rowLinear]
  have hw (M : Matrix (Fin 2) B ℚ) (t : ℚ) :
      (∏ i, f i (torus t * M)) = t^j * ∏ i, f i M := by
    rw [he,he,row_torus,row_torus]
    simp [mul_pow]
    ring
  simpa only [he] using product_interval (m := m) (by omega) (by omega)
    (fun i hi h => ht i hi (by omega)) V f hw

end OsculatingCongruences.Binary
