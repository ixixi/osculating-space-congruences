module
public import OsculatingCongruences.MultiJet
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The reverse inclusion from local functionals to the original directional jets. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Jet.Multi
open Matrix Rect Chart Witness MvPolynomial

variable {α : Type} {k n : ℕ}

def grade (α : Type) : Poly α →ₐ[ℚ] Polynomial (Poly α) :=
  aeval (fun i => Polynomial.C (X i) * Polynomial.X)

theorem grade_mono (s : Multiset α) :
    grade α (mono s) = Polynomial.C (mono s) * Polynomial.X ^ s.card := by
  induction s using Multiset.induction_on with
  | empty => simp [mono]
  | cons a s ih =>
    rw [mono_cons,map_mul,ih,Multiset.card_cons,map_mul,pow_succ]
    simp only [grade,aeval_X]
    ring

theorem by_degree (y : Functional α) (hy : Below k y) (p : Poly α) :
    y p = ∑ i ∈ Finset.range k, y ((grade α p).coeff i) := by
  let u : Functional α :=
    ∑ i ∈ Finset.range k, y.comp ((Polynomial.lcoeff (Poly α) i).restrictScalars ℚ
      |>.comp (grade α).toLinearMap)
  have he : y - u = 0 := by
    apply separated
    intro s
    simp only [LinearMap.sub_apply,u,LinearMap.sum_apply,LinearMap.comp_apply,
      LinearMap.restrictScalars_apply,AlgHom.toLinearMap_apply,Polynomial.lcoeff_apply,
      grade_mono,Polynomial.coeff_C_mul_X_pow,apply_ite y,map_zero,Finset.sum_ite_eq',
      Finset.mem_range]
    split
    · simp
    · rename_i h
      simp [hy s (le_of_not_gt h)]
  conv_lhs => rw [sub_eq_zero.mp he]
  simp [u]

def ray (x : α → ℚ) : Poly α →ₐ[ℚ] Polynomial ℚ :=
  aeval fun i => Polynomial.C (x i) * Polynomial.X

theorem eval_grade (x : α → ℚ) (p : Poly α) :
    (grade α p).map (eval x) = ray x p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    change Polynomial.map _ ((grade α) (C c)) = _
    simp [grade,ray,Polynomial.algebraMap_apply]
  | add p q hp hq => rw [map_add,map_add,Polynomial.map_add,hp,hq]
  | mul_X p i ih =>
    rw [map_mul,map_mul,Polynomial.map_mul,ih]
    simp [grade,ray]

theorem eval_ray_zero (x : α → ℚ) (p : Poly α) :
    (ray x p).coeff 0 = constantCoeff p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [ray]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i _ =>
    rw [map_mul,map_mul,constantCoeff_X,mul_zero]
    simp [ray,Polynomial.coeff_zero_eq_eval_zero]

variable {A B E I : Type} [Fintype B] [Fintype E] [DecidableEq B] [DecidableEq E]
variable {e : A ≃ Row n} {M : Matrix A B ℚ} (D : Change e M E)

omit [Fintype B] [Fintype E] [DecidableEq B] [DecidableEq E] in
theorem standard_ray (x : Letter n E → ℚ) :
    ∃ R : Matrix (Row n) (Col n E) ℚ,
      (standard n E).map (ray x) = pencil (center n E) R := by
  refine ⟨of fun i j => (ray x (standard n E i j)).coeff 1,?_⟩
  ext i j : 1
  rcases j with j|j
  · simp only [pencil,standard,map_apply,of_apply,Sum.elim_inl,square]
    split_ifs <;> simp [ray,center,off, Polynomial.coeff_one, *]
    ring
  · simp [standard,pencil,center,ray]

theorem Change.ray (x : Letter n E → ℚ) :
    ∃ R : Matrix A B ℚ, D.chart.map (Multi.ray x) = pencil M R := by
  obtain ⟨R,h⟩ := standard_ray x
  refine ⟨R.submatrix e id * D.V,?_⟩
  have hm : (center n E).submatrix e id * D.V = M := by
    rw [← D.norm,Matrix.mul_assoc,D.uv,Matrix.mul_one]
  have he := pencil_mul ((center n E).submatrix e id) (R.submatrix e id) D.V
  rw [hm] at he
  rw [he,chart,Matrix.map_mul]
  congr 1
  · ext i j : 1
    exact congrArg (fun Q : Matrix _ _ (Polynomial ℚ) => Q (e i) j) h
  · ext i j : 1
    simp [Multi.ray]

variable [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

theorem degree_pair (φ : Mat I A B →ₗ[ℚ] ℚ) (x : Letter n E → ℚ) :
    ∃ R : Matrix A B ℚ, ∀ j,
      eval x ((grade _ (applyPoly φ (power I D.chart))).coeff j) = φ (layer I M R j) := by
  obtain ⟨R,hr⟩ := D.ray x
  refine ⟨R,fun j => ?_⟩
  rw [← Polynomial.coeff_map,eval_grade,apply_matrix]
  have hp : ∀ i l, ray x (power I D.chart i l) = power I (pencil M R) i l := by
    intro i l
    rw [← hr]
    simp [power]
  simp only [applyPoly,map_sum,map_smul,hp,Polynomial.finsetSum_coeff,Polynomial.coeff_smul,
    smul_eq_mul,layer,map_apply]

theorem Change.mem_jet {y : Functional (Letter n E)} (ho : Below k y) :
    represent I D.chart y ∈ jet I M (k-1) := by
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := jet I M (k-1)),
    Submodule.mem_dualCoannihilator]
  intro φ hφ
  have he : φ (represent I D.chart y) = y (applyPoly φ (power I D.chart)) := by
    rw [apply_matrix]
    simp [represent,applyPoly,power]
  rw [he,by_degree y ho]
  refine Finset.sum_eq_zero fun j hj => ?_
  suffices hz : (grade _ (applyPoly φ (power I D.chart))).coeff j = 0 by rw [hz,map_zero]
  apply MvPolynomial.funext
  intro x
  obtain ⟨R,hr⟩ := degree_pair D φ x
  rw [hr,map_zero]
  exact (Submodule.mem_dualAnnihilator φ).mp hφ _ (layer_mem I M R
    (Nat.le_sub_one_of_lt (Finset.mem_range.mp hj)))

end OsculatingCongruences.Jet.Multi
