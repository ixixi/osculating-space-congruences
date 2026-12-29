module

public import OsculatingCongruences.CriticalMinors

/-! The first three coefficients of the unrestricted codimension-one minors. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Critical
open Matrix Finset Witness Polynomial Jet Jet.Rect
open scoped Pointwise


variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] {n : ℕ}
  {R : Mat A A} {M : Mat A B}

def inverseLayer (R : Mat A A) (k : ℕ) :=
  (pencil 1 R).adjugate.map (fun p => p.coeff k)

theorem inverse_identity (R : Mat A A) (i j : A) :
    (pencil 1 R).adjugate i j +
      (∑ a, (pencil 1 R).adjugate i a * C (R a j)) * X =
        (pencil 1 R).det * C ((1 : Mat A A) i j) := by
  let Q := pencil 1 R
  have h := congrArg (fun Y : Matrix A A ℚ[X] => Y i j) (Matrix.adjugate_mul Q)
  change (Q.adjugate * Q) i j = (Q.det • (1 : Matrix A A ℚ[X])) i j at h
  have he (a) : Q a j = C ((1 : Mat A A) a j) + C (R a j) * X := rfl
  rw [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul] at h
  simp only [he,mul_add,← mul_assoc,Finset.sum_add_distrib,← Finset.sum_mul,one_apply,
    apply_ite C,map_one,map_zero,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',mem_univ,
    ite_true] at h
  simpa [one_apply,apply_ite C] using h

theorem inverse_zero (R : Mat A A) : inverseLayer R 0 = 1 := by
  ext i j
  have h := congrArg (Polynomial.eval 0) (inverse_identity R i j)
  rw [eval_add,eval_mul,eval_X,mul_zero,add_zero,eval_mul,eval_C,eval_det,zero_smul,add_zero,
    det_one,one_mul] at h
  rw [inverseLayer,Matrix.map_apply,coeff_zero_eq_eval_zero]
  exact h

theorem inverse_step (R : Mat A A) (k : ℕ) :
    inverseLayer R (k+1) + inverseLayer R k * R =
      (pencil 1 R).det.coeff (k+1) • (1 : Mat A A) := by
  ext i j
  have h := congrArg (fun p : ℚ[X] => p.coeff (k+1)) (inverse_identity R i j)
  simpa only [coeff_add,coeff_mul_X,coeff_mul_C,finsetSum_coeff,inverseLayer,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.map_apply] using h

theorem codim_mem (e : A ≃ Row n) (hm : M.rank = Fintype.card A) (R : Mat A A) (i j : A) :
    (pencil 1 R).adjugate i j ∈ flex M (R*M) n (Fin.last n) ∧
      ((pencil 1 R).adjugate i j).natDegree ≤ n+1 := by
  let r := e.symm ∘ (e j).succAbove
  let s := e.symm ∘ (e i).succAbove
  let F : Multi.Flag n A := fun k => Pi.single (r k) 1
  let W : Multi.Size (Fin.last n) → A → ℚ := fun k => Pi.single (s k) 1
  let p := ((pencil 1 R).submatrix r s).det
  have hp (z : ℚ) : p.eval z = (matrixAt F (Fin.last n) W (1 + z • R)).det := by
    change evalRingHom z ((pencil 1 R).submatrix r s).det = _
    rw [RingHom.map_det]
    congr 1
    ext k l
    change eval z (pencil 1 R (r k) (s l)) =
      Pi.single (r k) (1 : ℚ) ⬝ᵥ ((1+z • R) *ᵥ Pi.single (s l) 1)
    simp [pencil,single_dotProduct]
    ring
  obtain ⟨hm',hd⟩ := flag_lift hm _ hp
  have he : (pencil 1 R).adjugate i j = C ((-1 : ℚ)^((e j).val+(e i).val)) * p := by
    have h := Matrix.adjugate_fin_succ_eq_det_submatrix
      ((pencil 1 R).submatrix e.symm e.symm) (e i) (e j)
    rw [adjugate_submatrix_equiv_self,Matrix.submatrix_apply,Equiv.symm_apply_apply,
      Equiv.symm_apply_apply] at h
    rw [map_pow,map_neg,map_one]
    exact h
  rw [he]
  refine ⟨?_,natDegree_mul_le.trans (by rw [natDegree_C,zero_add];exact hd)⟩
  rw [← Polynomial.smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (flag_le F _ hm')

theorem codim_double (e : A ≃ Row n) (hm : M.rank = Fintype.card A)
    (hs : Simple (flex M (R*M) n (Fin.last n)) (n+1))
    (hq : R * R ∉ Submodule.span ℚ {(1 : Mat A A),R}) :
    Double (flex M (R*M) n (Fin.last n)) (n+1) := by
  obtain ⟨φ,hφ,hs'⟩ := Submodule.exists_le_ker_of_notMem hq
  have h1 : φ 1 = 0 := hs' (Submodule.subset_span (Set.mem_insert _ _))
  have hR : φ R = 0 := hs' (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
  have he : inverseLayer R 1 = (pencil 1 R).det.coeff 1 • (1 : Mat A A) - R := by
    have h := inverse_step R 0
    rw [inverse_zero,Matrix.one_mul] at h
    exact eq_sub_of_add_eq h
  refine ⟨hs,formPoly φ (pencil 1 R).adjugate,?_,?_,?_,?_,?_⟩
  · refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ => ?_
    rw [← Polynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (codim_mem e hm R i j).1
  · refine natDegree_sum_le_of_forall_le _ _ (fun i _ =>
      natDegree_sum_le_of_forall_le _ _ (fun j _ => natDegree_mul_le.trans ?_))
    rw [natDegree_C,zero_add]
    exact (codim_mem e hm R i j).2
  · rw [formPoly_coeff]
    change φ (inverseLayer R 0) = 0
    rw [inverse_zero,h1]
  · rw [formPoly_coeff]
    change φ (inverseLayer R 1) = 0
    rw [he,map_sub,map_smul,h1,hR,smul_zero,sub_zero]
  · rw [formPoly_coeff]
    change φ (inverseLayer R 2) ≠ 0
    rw [eq_sub_of_add_eq (inverse_step R 1),he,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul]
    simpa [h1,hR] using hφ

end OsculatingCongruences.Critical
