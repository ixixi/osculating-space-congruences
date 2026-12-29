module
public import OsculatingCongruences.SchurOrbit

/-! Linearization of the products on rectangular matrices. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Schur
open Matrix Finset Jet Jet.Multi Jet.Rect Witness Representation
variable {A B : Type} [Fintype A] [Fintype B] {n m k : ℕ} {p q : Multi.Fun A B}

omit [Fintype A] [Fintype B] in
theorem real_one : Realized 0 (1 : Multi.Fun A B) :=
  ⟨entryLinearMap ℚ ℚ Fin.elim0 Fin.elim0,by simp [power]⟩

theorem Realized.mul (hp : Realized n p) (hq : Realized m q) : Realized (n+m) (p*q) := by
  classical
  obtain ⟨φ,hφ⟩ := hp
  obtain ⟨ψ,hψ⟩ := hq
  let sub (i : Fin n → A) (j : Fin n → B) : Mat (Fin (n+m)) A B →ₗ[ℚ] Mat (Fin m) A B :=
    { toFun := fun M => M.submatrix (Fin.append i) (Fin.append j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he (i j) (X : Matrix A B ℚ) :
      sub i j (power (Fin (n+m)) X) = power (Fin n) X i j • power (Fin m) X := by
    ext a b
    change power (Fin (n+m)) X (Fin.append i a) (Fin.append j b) = _
    simp [power,Fin.prod_univ_add]
  refine ⟨∑ i, ∑ j, φ (Matrix.single i j 1) • ψ.comp (sub i j),fun X => ?_⟩
  rw [Pi.mul_apply,← hφ, Multi.apply_matrix φ]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,he,map_smul,
    smul_eq_mul,hψ,Finset.sum_mul,mul_assoc]

theorem real_det (U : Fin k → A → ℚ) (V : Fin k → B → ℚ) :
    Realized k (fun X => (Matrix.of fun i j => U i ⬝ᵥ (X *ᵥ V j)).det) := by
  choose φ hφ using fun σ : Equiv.Perm (Fin k) => tensor_form (fun i => U (σ i)) V
  refine ⟨∑ σ : Equiv.Perm (Fin k), ((Equiv.Perm.sign σ : ℤ) : ℚ) • φ σ,fun X => ?_⟩
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,hφ,smul_eq_mul,det_apply',of_apply]

theorem real_major (e : A ≃ Row n) (V : Matrix B (Row n) ℚ) :
    Realized (n+2) (major e V) := by
  classical
  convert real_det (fun i => Pi.single (e.symm i) (1:ℚ)) (fun j b => V b j) using 1
  funext X
  simp only [single_dotProduct,one_mul,major]; rfl

theorem strip_size (h : Height n) : ∑ i, strip h i = h.val+1 := by
  let j : Row n := h.castSucc
  have he : univ.filter (fun i : Row n => i.val ≤ h.val) = Iic j := by
    ext i; simp [j,Fin.le_def]
  rw [show ∑ i, strip h i = #(univ.filter (fun i : Row n => i.val ≤ h.val)) by
    simp only [strip,card_filter],he,Fin.card_Iic]
  rfl

theorem real_seed {e : A ≃ Row n} {F : Flag n A} {v : ShapeIndex n}
    (h : Seed e B F v p) : Realized (∑ i, v i) p := by
  induction h with
  | one => simpa using (real_one (A := A) (B := B))
  | major V =>
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
    exact real_major e V
  | minor r V =>
    rw [strip_size]
    exact real_det (fun i => F (pre r i)) V
  | mul _ _ ih jh =>
    simp only [Pi.add_apply,sum_add_distrib]
    exact ih.mul jh

theorem real_columns {e : A ≃ Row n} {v : ShapeIndex n}
    (h : p ∈ Columns e B v) : Realized (∑ i, v i) p := by
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨_,hf⟩ := hf
    exact real_seed hf
  | zero => exact ⟨0,by simp⟩
  | add _ _ _ _ ih jh =>
    obtain ⟨φ,hφ⟩ := ih
    obtain ⟨ψ,hψ⟩ := jh
    exact ⟨φ+ψ,by simp [hφ,hψ]⟩
  | smul a _ _ ih =>
    obtain ⟨φ,hφ⟩ := ih
    exact ⟨a • φ,by simp [hφ]⟩

end OsculatingCongruences.Schur
