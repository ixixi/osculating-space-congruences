module
public import OsculatingCongruences.BinarySquareSupport
public import OsculatingCongruences.MultiHomogeneous
public import OsculatingCongruences.CriticalProjection

/-! When all indices above a given index are high, no weight condition is needed. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Binary
open Matrix Jet Jet.Multi Jet.Rect Representation Witness Finset Polynomial Two

variable {N T m : ℕ} {B : Type} [Fintype B]

/-- An arbitrary linear form, with no rank condition on the coefficient matrix. -/
theorem linear_regular (U : Base) (M : Matrix (Fin 2) B ℚ)
    (f : Matrix (Fin 2) B ℚ →ₗ[ℚ] ℚ) :
    ∃ Q : ℚ[X], ∀ t, f (U * (torus t * M)) = Q.eval t := by
  classical
  have hh (i : Fin 2) (j : B) :
      ∃ P : ℚ[X], ∀ t, (U * (torus t * M)) i j = P.eval t := by
    simpa [rowForm,mulVec_single] using row_regular U i (Pi.single j 1) M
  choose P hP using hh
  refine ⟨∑ i, ∑ j, C (f (Matrix.single i j 1)) * P i j,fun t => ?_⟩
  rw [Critical.form_apply]
  simp only [hP,eval_finsetSum,eval_mul,eval_C]

/-- The index condition is one-sided. The smaller indices can have any dimensions. -/
theorem direct_tail (e : Data N) (hm : 2*m ≤ N)
    (hh : ∀ i, m ≤ i → 2*i ≤ N → T < mult N i)
    (V : Matrix B (Fin 2) ℚ) (f : Fin (N-2*m) → (Matrix (Fin 2) B ℚ →ₗ[ℚ] ℚ)) :
    High (Fin N) T (fun M => (M*V).det ^ m * ∏ i, f i M) := by
  classical
  have hw : WordForm (N-2*m) (fun M => ∏ i, f i M) :=
    ⟨Critical.productForm f,Critical.productForm_power f⟩
  have hd := hw.dets V m
  rw [Nat.sub_add_cancel hm] at hd
  obtain ⟨φ,hφ⟩ := hd
  simp only [Pi.mul_apply,Pi.pow_apply,major_eq] at hφ
  refine ⟨φ,?_,hφ⟩
  have h : DivisorTest m φ := by
    intro U M
    choose P hP using fun i => linear_regular U M (f i)
    refine ⟨C (U.det*(M*V).det)^m * ∏ i, P i,fun t => ?_⟩
    simp only [hφ,hP,eval_mul,eval_prod,eval_pow,eval_C,Matrix.mul_assoc,det_mul,
      torus_det,mul_pow]
    ring
  intro Y hY
  refine h.annihilates e ?_ hY
  intro Z _ p hp ht _
  exact (ht.not_gt (hh _ hp (by have := p.isLt; omega))).elim

/-- Specialization to the rank-one factors of the rectangular interpolation system. -/
theorem tail_support (e : Data N) (hm : 2*m ≤ N)
    (hh : ∀ i, m ≤ i → 2*i ≤ N → T < mult N i) (e' : Fin 2 ≃ Row 0) :
    Support (Fin N) T e' m (free 0 (N-2*m) 0) [] B := by
  classical
  intro p hp
  obtain ⟨V,F,q,r,hq,hr,rfl⟩ := hp
  cases hq
  simp only [free,List.replicate_zero,List.append_nil] at hr
  obtain ⟨u,v,he⟩ := linear_slots hr
  let f (i : Fin (N-2*m)) : Matrix (Fin 2) B ℚ →ₗ[ℚ] ℚ :=
    { toFun := fun M => u i ⬝ᵥ (M *ᵥ v i)
      map_add' := fun _ _ => by simp [add_mulVec,dotProduct_add]
      map_smul' := fun _ _ => by simp [smul_mulVec,dotProduct_smul] }
  let W := V.submatrix id e'
  have hw (M : Matrix (Fin 2) B ℚ) : major e' V M = (M*W).det := by
    rw [← Matrix.det_submatrix_equiv_self e'.symm (M*W),major]
    congr 1
    ext
    simp [W,Matrix.mul_apply]
  obtain ⟨φ,hφ,hp⟩ := direct_tail e hm hh W f
  refine ⟨φ,hφ,fun M => ?_⟩
  rw [hp,one_mul,Pi.mul_apply,Pi.pow_apply,he,hw]
  rfl

end OsculatingCongruences.Binary
