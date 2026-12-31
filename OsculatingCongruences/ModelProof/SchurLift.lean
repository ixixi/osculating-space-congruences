module

public import Mathlib.RingTheory.TensorProduct.Finite
public import OsculatingCongruences.ModelProof.SchurComplex

/-! The evaluation decomposition from rational commutants and spanning. -/

@[expose] public section
noncomputable section

namespace OsculatingCongruences.Schur.Specht

open Module Matrix
open scoped TensorProduct

variable {d N : ℕ} (s : Specht d N) (h₁ : s.Split) (h₂ : s.Distinct)
  {V A : Type} [AddCommGroup V] [Module ℚ V] [Fintype A]

/-- Use just the two rational commutant properties to form the matrix system.
In particular, no decomposition is required for this construction. -/
def rationalSystem (h₁ : s.Split) (h₂ : s.Distinct) : System N (Label d N) where
  width a := finrank ℚ (s.space a)
  positive _ := Module.finrank_pos
  act a := (LinearMap.toMatrixAlgEquiv (s.basis a)).toMonoidHom.comp (s.act a)
  scalar a M hM := by
    let b := s.basis a
    obtain ⟨f,rfl⟩ := (LinearMap.toMatrix b b).surjective M
    have he (g) : s.act a g ∘ₗ f = f ∘ₗ s.act a g := by
      apply (LinearMap.toMatrix b b).injective
      rw [LinearMap.toMatrix_comp b b b,LinearMap.toMatrix_comp b b b]
      exact hM g
    obtain ⟨c,hc⟩ := h₁ a f he
    exact ⟨c,by rw [hc,map_smul,LinearMap.toMatrix_id]⟩
  orthogonal a b hn M hM := by
    obtain ⟨f,rfl⟩ := (LinearMap.toMatrix (s.basis b) (s.basis a)).surjective M
    have he (g) : s.act a g ∘ₗ f = f ∘ₗ s.act b g := by
      apply (LinearMap.toMatrix (s.basis b) (s.basis a)).injective
      rw [LinearMap.toMatrix_comp _ (s.basis a),LinearMap.toMatrix_comp _ (s.basis b)]
      exact hM g
    rw [h₂ a b hn f he,map_zero]

def rationalVec (a : Label d N) : s.space a ≃ₗ[ℚ] (Fin ((s.rationalSystem h₁ h₂).width a) → ℚ) :=
  (s.basis a).equivFun

theorem rationalCoordinates (a : Label d N) (g : Equiv.Perm (Fin N)) (x : s.space a) :
    (s.rationalSystem h₁ h₂).act a g *ᵥ (s.rationalVec h₁ h₂ a) x =
      (s.rationalVec h₁ h₂ a) (s.act a g x) :=
  LinearMap.toMatrix_mulVec_repr (s.basis a) (s.basis a) (s.act a g) x

/-- Using a basis of the alphabet transports intertwiners to the word model. -/
def toWordHom (e : V ≃ₗ[ℚ] (A → ℚ)) (a : Label d N) :
    s.multiplicity a V →ₗ[ℚ] (s.rationalSystem h₁ h₂).tensorHom a (A → ℚ) where
  toFun f := ⟨PiTensorProduct.map (fun _ : Fin N => e.toLinearMap) ∘ₗ
      f.val ∘ₗ (s.rationalVec h₁ h₂ a).symm.toLinearMap, by
    intro g y
    obtain ⟨x,rfl⟩ := (s.rationalVec h₁ h₂ a).surjective y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, s.rationalCoordinates,
      LinearEquiv.symm_apply_apply]
    rw [← PiTensorProduct.map_reindex, f.property g x]⟩
  map_add' := by intro f g; ext; simp
  map_smul' := by intro c f; ext; simp

omit [Fintype A] in
theorem toWordHom_injective (e : V ≃ₗ[ℚ] (A → ℚ)) (a : Label d N) :
    Function.Injective (s.toWordHom h₁ h₂ e a) := by
  intro f g h
  apply Subtype.ext
  ext x
  apply (PiTensorProduct.congr (fun _ : Fin N => e)).injective
  have he := LinearMap.congr_fun (congrArg Subtype.val h) (s.rationalVec h₁ h₂ a x)
  simp only [toWordHom,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply] at he
  exact he

theorem multiplicity_bound (e : V ≃ₗ[ℚ] (A → ℚ)) (a : Label d N) :
    finrank ℚ (s.multiplicity a V) ≤ (s.rationalSystem h₁ h₂).mult a A := by
  let u := (s.rationalSystem h₁ h₂).homEquiv a A
  exact LinearMap.finrank_le_finrank_of_injective (f :=
    u.toLinearMap ∘ₗ s.toWordHom h₁ h₂ e a) (u.injective.comp (s.toWordHom_injective h₁ h₂ e a))

include h₁ h₂ in
/-- The left inverse in word coordinates bounds the dimension of the source
of the evaluation map, even before imposing the spanning property. -/
theorem bound_source (e : V ≃ₗ[ℚ] (A → ℚ)) :
    finrank ℚ (∀ a, s.space a ⊗[ℚ] s.multiplicity a V) ≤ finrank ℚ (Tensors N V) := by
  let S := s.rationalSystem h₁ h₂
  let U : Tensors N V ≃ₗ[ℚ] ((Fin N → A) → ℚ) :=
    (PiTensorProduct.congr (fun _ : Fin N => e)).trans (wordEquiv N A)
  have : Module.Finite ℚ (Tensors N V) := Module.Finite.equiv U.symm
  rw [U.finrank_eq]
  have hsurj : Function.Surjective (S.readVec A) :=
    fun x => ⟨S.writeVec x, S.read_write x⟩
  apply le_trans _ (LinearMap.finrank_le_finrank_of_surjective hsurj)
  rw [finrank_pi_fintype, finrank_pi_fintype]
  refine Finset.sum_le_sum fun a _ => ?_
  have : Free ℚ (s.multiplicity a V) := Free.of_divisionRing ℚ (s.multiplicity a V)
  rw [finrank_tensorProduct,finrank_pi_fintype]
  simp only [finrank_pi,Fintype.card_fin,Finset.sum_const,Finset.card_univ,smul_eq_mul]
  exact Nat.mul_le_mul_left _ (s.multiplicity_bound h₁ h₂ e a)

def evaluationMap (V : Type) [AddCommGroup V] [Module ℚ V] :
    (∀ a, s.space a ⊗[ℚ] s.multiplicity a V) →ₗ[ℚ] Tensors N V :=
  LinearMap.lsum ℚ _ ℚ (fun a => TensorProduct.lift (s.multiplicity a V).subtype.flip)

theorem evaluationMap_single (a : Label d N) (x : s.space a) (f : s.multiplicity a V) :
    s.evaluationMap V (Pi.single a (x ⊗ₜ[ℚ] f)) = f.val x := by
  rw [evaluationMap, LinearMap.lsum_piSingle]
  rfl

theorem evaluationMap_surjective (h : s.Evaluation) [FiniteDimensional ℚ V]
    (hd : finrank ℚ V = d) : Function.Surjective (s.evaluationMap V) := by
  apply LinearMap.range_eq_top.mp
  apply top_unique
  rw [← h V hd]
  apply Submodule.span_le.mpr
  rintro _ ⟨a,f,x,rfl⟩
  exact ⟨_, s.evaluationMap_single a x f⟩

include h₁ h₂ in
theorem decomposition_of_evaluation (h : s.Evaluation) : s.Decomposition := by
  intro V _ _ _ hd
  let e := (finBasis ℚ V).equivFun
  let U := (PiTensorProduct.congr (fun _ : Fin N => e)).trans (wordEquiv N _)
  have : Module.Finite ℚ (Tensors N V) := Module.Finite.equiv U.symm
  have hsurj := s.evaluationMap_surjective h hd
  have he := (s.bound_source h₁ h₂ e).antisymm
    (LinearMap.finrank_le_finrank_of_surjective hsurj)
  have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr hsurj
  exact ⟨LinearEquiv.ofBijective _ ⟨hinj,hsurj⟩, fun a x f => s.evaluationMap_single a x f⟩

/-- It suffices to verify the commutants, dimensions, spanning and highest
weights over the rational numbers. -/
theorem laws_of_rational (h₁ : s.Split) (h₂ : s.Distinct) (h₃ : s.Dimensions)
    (h₄ : s.Evaluation) (h₅ : s.HighestWeights) : s.Laws :=
  ⟨s.split_complex h₁, s.distinct_complex h₂, s.dimensions_complex h₃,
    s.decomposition_of_evaluation h₁ h₂ h₄, h₅⟩

end OsculatingCongruences.Schur.Specht
