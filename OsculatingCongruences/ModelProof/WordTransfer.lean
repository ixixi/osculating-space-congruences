module

public import OsculatingCongruences.SchurAbstract

/-! Transfer spanning and highest weights from words to arbitrary alphabets. -/

@[expose] public section
noncomputable section

namespace OsculatingCongruences.Schur.Specht

open Module Matrix Witness

variable {d N : ℕ} (s : Specht d N) {V : Type} [AddCommGroup V] [Module ℚ V]

def WordEvaluation : Prop :=
  ∀ v : (Fin N → Fin d) → ℚ, v ∈ Submodule.span ℚ {v |
    ∃ a, ∃ f : s.space a →ₗ[ℚ] ((Fin N → Fin d) → ℚ),
      (∀ g x y, f (s.act a g x) y = f x (y ∘ g)) ∧ ∃ t, v = f t}

def WordWeights : Prop :=
  ∀ (a : Label d N) (w : Fin d → ℕ) (f : s.space a →ₗ[ℚ] ((Fin N → Fin d) → ℚ)),
    (∀ g x y, f (s.act a g x) y = f x (y ∘ g)) → f ≠ 0 →
    (∀ M : Matrix (Fin d) (Fin d) ℚ, IsUnit M → (∀ i j, i < j → M j i = 0) →
      ∀ x, power (Fin N) M *ᵥ (f x) = (∏ i, M i i ^ w i) • f x) → w = a.val

def inWords (N : ℕ) (b : Basis (Fin d) ℚ V) :
    Tensors N V ≃ₗ[ℚ] ((Fin N → Fin d) → ℚ) :=
  (PiTensorProduct.congr (fun _ : Fin N => b.equivFun)).trans (wordEquiv N (Fin d))

theorem inWords_perm (b : Basis (Fin d) ℚ V) (g : Equiv.Perm (Fin N))
    (v : Tensors N V) (y : Fin N → Fin d) :
    inWords N b (PiTensorProduct.reindex ℚ (fun _ : Fin N => V) g v) y =
    inWords N b v (y ∘ g) := by
  have he := PiTensorProduct.map_reindex (fun _ : Fin N => b.equivFun.toLinearMap) g v
  exact (congrArg (fun u => wordEquiv N (Fin d) u y) he).trans (word_perm g _ y)

theorem inWords_map (b : Basis (Fin d) ℚ V) (u : Module.End ℚ V) (v : Tensors N V) :
    inWords N b (PiTensorProduct.map (fun _ => u) v) =
    power (Fin N) (LinearMap.toMatrixAlgEquiv b u) *ᵥ inWords N b v := by
  let L := b.equivFun.toLinearMap
  let M := LinearMap.toMatrixAlgEquiv b u
  have he : L ∘ₗ u = M.mulVecLin ∘ₗ L := by
    ext x i
    exact congrFun (LinearMap.toMatrix_mulVec_repr b b u x).symm i
  change wordEquiv N (Fin d) (PiTensorProduct.map (fun _ => L)
      (PiTensorProduct.map (fun _ => u) v)) =
    power (Fin N) M *ᵥ wordEquiv N (Fin d) (PiTensorProduct.map (fun _ => L) v)
  rw [← power_map, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    ← PiTensorProduct.map_comp, ← PiTensorProduct.map_comp]
  simp only [he]

theorem evaluation_of_words (h : s.WordEvaluation) : s.Evaluation := by
  intro V _ _ _ hd
  let b := Module.finBasisOfFinrankEq ℚ V hd
  let U := Submodule.span ℚ {x : Tensors N V | ∃ a, ∃ f : s.multiplicity a V, ∃ y, x = f.val y}
  apply top_unique
  rintro v -
  obtain ⟨z,rfl⟩ := (inWords N b).symm.surjective v
  change (inWords N b).symm z ∈ U
  induction h z using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a,f,hf,t,rfl⟩ := hz
    let F : s.multiplicity a V := ⟨(inWords N b).symm.toLinearMap ∘ₗ f, by
      intro g x
      apply (inWords N b).injective
      funext y
      rw [inWords_perm]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, hf]⟩
    exact Submodule.subset_span ⟨a,F,t,rfl⟩
  | zero => rw [map_zero]; exact U.zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact U.add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact U.smul_mem r hx

theorem weights_of_words (h : s.WordWeights) : s.HighestWeights := by
  intro V _ _ b a w f hf hw
  refine h a w ((inWords N b).toLinearMap ∘ₗ f.val) ?_ ?_ ?_
  · intro g x y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [← f.property g, inWords_perm]
  · intro hz
    apply hf
    apply Subtype.ext
    ext x
    apply (inWords N b).injective
    exact (LinearMap.congr_fun hz x).trans (map_zero (inWords N b)).symm
  · intro M hM ht x
    obtain ⟨u,rfl⟩ := (LinearMap.toMatrixAlgEquiv b).surjective M
    have hu : IsUnit u := by simpa using hM.map (LinearMap.toMatrixAlgEquiv b).symm
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    simp only [LinearMap.toMatrixAlgEquiv_apply] at ht
    rw [← inWords_map, hw u hu ht, map_smul]
    simp only [LinearMap.toMatrixAlgEquiv_apply]

end OsculatingCongruences.Schur.Specht
