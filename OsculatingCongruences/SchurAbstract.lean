module
public import OsculatingCongruences.SchurPieri

/-! The abstract representation-theoretic inputs, before choosing any bases. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Schur
open Matrix Module Jet Jet.Rect
variable {n N : ℕ}

namespace System
open Witness
variable (s : System N (Label (n+2) N)) (a : Label (n+2) N) {A : Type} [Fintype A]

/-- The rational matrix pairing restricted to intertwiners. -/
def gram (A : Type) [Fintype A] : s.hom a A →ₗ[ℚ] Module.Dual ℚ (s.hom a A) where
  toFun Z :=
    { toFun Y := trace (Y.val * Z.valᵀ)
      map_add' := by intro X Y; simp [Matrix.add_mul]
      map_smul' := by intro r X; simp [Matrix.smul_mul] }
  map_add' := by intro Y Z; ext; simp [Matrix.mul_add]
  map_smul' := by intro r Y; ext; simp [Matrix.mul_smul]

theorem gram_bijective : Function.Bijective (s.gram a A) := by
  suffices hi : Function.Injective (s.gram a A) from
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Subspace.dual_finrank_eq]) (f := s.gram a A)).mp hi⟩
  intro X Y h
  have hz := map_sub (s.gram a A) X Y
  rw [h,sub_self] at hz
  apply sub_eq_zero.mp
  apply Subtype.ext
  exact Descent.trace_sq (X-Y).val (LinearMap.congr_fun hz (X-Y))

def acted (M : Matrix A A ℚ) (f : s.hom a A) : s.hom a A :=
  ⟨_, s.push a ⟨_,f.property⟩ _ (power_fixed (Fin N) M)⟩

theorem acted_apply (M : Matrix A A ℚ) (f : s.hom a A) (x : Fin (s.width a) → ℚ) :
    ((s.homEquiv a A).symm (s.acted a M f)).val x =
    PiTensorProduct.map (fun _ => M.mulVecLin) (((s.homEquiv a A).symm f).val x) := by
  apply (wordEquiv N A).injective
  rw [power_map,← s.homEquiv_apply,← s.homEquiv_apply,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,mulVec_mulVec]
  rfl

theorem adjoint (M : Matrix A A ℚ) (f g : s.hom a A) :
    s.gram a A (s.acted a M f) g = s.gram a A f (s.acted a Mᵀ g) := by
  change trace (g.val * (power (Fin N) M * f.val)ᵀ) =
    trace (power (Fin N) Mᵀ * g.val * f.valᵀ)
  rw [transpose_mul, ← Matrix.mul_assoc, trace_mul_comm]
  have he : (power (Fin N) M)ᵀ = power (Fin N) Mᵀ := by ext; rfl
  rw [he,Matrix.mul_assoc]

/-- Transfer from a lower triangular eigen-covector to a highest-weight vector. -/
theorem highest_vector [DecidableEq A] (e : A ≃ Row n) (w : Representation.ShapeIndex n)
    (l : Module.Dual ℚ (s.tensorHom a (A → ℚ))) (hl : l ≠ 0)
    (hw : ∀ L : Matrix A A ℚ, IsUnit L → lower e L →
      ∀ f g : s.tensorHom a (A → ℚ),
        (∀ x, g.val x = PiTensorProduct.map (fun _ => L.mulVecLin) (f.val x)) →
        l g = character e w L * l f) :
    ∃ f : s.tensorHom a (A → ℚ), f ≠ 0 ∧
      ∀ M : Matrix A A ℚ, IsUnit M → lower e Mᵀ → ∀ x,
        PiTensorProduct.map (fun _ => M.mulVecLin) (f.val x) = character e w M • f.val x := by
  let Φ := (s.homEquiv a A).symm
  obtain ⟨F,hF⟩ := (s.gram_bijective a).2 (l.comp Φ.toLinearMap)
  refine ⟨Φ F,?_,?_⟩
  · intro hz
    have h0 := Φ.injective (hz.trans (map_zero Φ).symm)
    rw [h0,map_zero] at hF
    apply hl
    ext u
    obtain ⟨g,rfl⟩ := Φ.surjective u
    exact LinearMap.congr_fun hF.symm g
  intro M hu ht x
  have he : s.acted a M F = character e w M • F := by
    apply (s.gram_bijective a).1
    rw [map_smul]
    ext g
    rw [LinearMap.smul_apply,s.adjoint,hF]
    exact hw Mᵀ (by rwa [Matrix.isUnit_transpose]) ht (Φ g) (Φ (s.acted a Mᵀ g))
      (s.acted_apply a Mᵀ g)
  change PiTensorProduct.map _ (((s.homEquiv a A).symm F).val x) = _
  rw [← s.acted_apply,he,map_smul]
  rfl

end System

/-- Rational modules indexed by partitions of one degree with at most d rows. -/
structure Specht (d N : ℕ) where
  space : Label d N → Type
  [additive : ∀ a, AddCommGroup (space a)]
  [module' : ∀ a, Module ℚ (space a)]
  [finite : ∀ a, Module.Finite ℚ (space a)]
  [nonzero : ∀ a, Nontrivial (space a)]
  act : ∀ a, Equiv.Perm (Fin N) →* Module.End ℚ (space a)

attribute [instance] Specht.additive Specht.module' Specht.finite Specht.nonzero

namespace Specht
variable {d : ℕ} (s : Specht d N) (a : Label d N) {V : Type}
  [AddCommGroup V] [Module ℚ V]

def Split : Prop := ∀ a (f : Module.End ℚ (s.space a)),
  (∀ g, s.act a g ∘ₗ f = f ∘ₗ s.act a g) → ∃ c : ℚ, f = c • LinearMap.id

def Distinct : Prop := ∀ a b, a ≠ b → ∀ f : s.space b →ₗ[ℚ] s.space a,
  (∀ g, s.act a g ∘ₗ f = f ∘ₗ s.act b g) → f = 0

def Dimensions : Prop := ∀ a : Label d N,
  finrank ℚ (s.space a) * (∏ i, (a.rows i).factorial) =
    N.factorial * (∏ z ∈ Shape.pairs d, (a.rows z.1 - a.rows z.2))

open scoped TensorProduct

/-- Schur's lemma and the Frobenius formula on the complexifications. -/
def SplitC : Prop := ∀ a (f : Module.End ℂ (ℂ ⊗[ℚ] s.space a)),
  (∀ g, (s.act a g).baseChange ℂ ∘ₗ f = f ∘ₗ (s.act a g).baseChange ℂ) →
    ∃ c : ℂ, f = c • LinearMap.id

def DistinctC : Prop := ∀ a b, a ≠ b → ∀ f : (ℂ ⊗[ℚ] s.space b) →ₗ[ℂ] (ℂ ⊗[ℚ] s.space a),
  (∀ g, (s.act a g).baseChange ℂ ∘ₗ f = f ∘ₗ (s.act b g).baseChange ℂ) → f = 0

def DimensionsC : Prop := ∀ a : Label d N,
  finrank ℂ (ℂ ⊗[ℚ] s.space a) * (∏ i, (a.rows i).factorial) =
    N.factorial * (∏ z ∈ Shape.pairs d, (a.rows z.1 - a.rows z.2))

theorem rational_retraction : ∃ p : ℂ →ₗ[ℚ] ℚ, p 1 = 1 := by
  obtain ⟨p,hp⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (FaithfulSMul.algebraMap_injective ℚ ℂ))
  exact ⟨p,by simpa using LinearMap.congr_fun hp 1⟩

theorem split_of_complex (h : s.SplitC) : s.Split := by
  intro a f hf
  obtain ⟨p,hp⟩ := rational_retraction
  obtain ⟨c,hc⟩ := h a (f.baseChange ℂ) (by
    intro g
    rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp,hf])
  refine ⟨p c,?_⟩
  ext x
  have he := LinearMap.congr_fun hc ((1 : ℂ) ⊗ₜ[ℚ] x)
  rw [LinearMap.baseChange_tmul,LinearMap.smul_apply,LinearMap.id_apply,
    TensorProduct.smul_tmul',smul_eq_mul,mul_one] at he
  have he' := congrArg (TensorProduct.map p (LinearMap.id (R := ℚ) (M := s.space a))) he
  simpa [hp] using congrArg (TensorProduct.lid ℚ (s.space a)) he'

theorem distinct_of_complex (h : s.DistinctC) : s.Distinct := by
  intro a b hab f hf
  obtain ⟨p,hp⟩ := rational_retraction
  have hc := h a b hab (f.baseChange ℂ) (by
    intro g
    rw [← LinearMap.baseChange_comp, ← LinearMap.baseChange_comp,hf])
  ext x
  have he := LinearMap.congr_fun hc ((1 : ℂ) ⊗ₜ[ℚ] x)
  have he' := congrArg (TensorProduct.map p (LinearMap.id (R := ℚ) (M := s.space a))) he
  simpa [hp] using congrArg (TensorProduct.lid ℚ (s.space a)) he'

theorem dimensions_of_complex (h : s.DimensionsC) : s.Dimensions := by
  intro a
  simpa only [Module.finrank_baseChange] using h a

def multiplicity (V : Type) [AddCommGroup V] [Module ℚ V] :
    Submodule ℚ (s.space a →ₗ[ℚ] Tensors N V) where
  carrier := {f | ∀ (g : Equiv.Perm (Fin N)) x,
    PiTensorProduct.reindex ℚ (fun _ : Fin N => V) g (f x) = f (s.act a g x)}
  zero_mem' := by simp
  add_mem' := by
    intro f k hf hk g x
    simp only [LinearMap.add_apply,map_add,hf g x,hk g x]
  smul_mem' := by
    intro c f hf g x
    simp only [LinearMap.smul_apply,_root_.map_smul,hf g x]

def Evaluation : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V], finrank ℚ V = d →
    Submodule.span ℚ {x : Tensors N V | ∃ a, ∃ f : s.multiplicity a V, ∃ y, x = f.val y} = ⊤

/-- The canonical Schur--Weyl evaluation isomorphism, stated on tensor products. -/
def Decomposition : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V], finrank ℚ V = d →
    ∃ E : (∀ a, s.space a ⊗[ℚ] s.multiplicity a V) ≃ₗ[ℚ] Tensors N V,
      ∀ a (x : s.space a) (f : s.multiplicity a V),
        E (Pi.single a (x ⊗ₜ[ℚ] f)) = f.val x

theorem eval_of_decomposition (h : s.Decomposition) : s.Evaluation := by
  intro W _ _ _ hd
  obtain ⟨E,hE⟩ := h W hd
  let U := Submodule.span ℚ {x : Tensors N W | ∃ a, ∃ f : s.multiplicity a W, ∃ y, x = f.val y}
  have hU (a : Label d N) (z : s.space a ⊗[ℚ] s.multiplicity a W) :
      E (Pi.single a z) ∈ U := by
    induction z using TensorProduct.inductionOn with
    | tmul x f =>
      rw [hE]
      exact Submodule.subset_span ⟨a,f,x,rfl⟩
    | add x y hx hy =>
      rw [Pi.single_add,map_add]
      exact U.add_mem hx hy
  apply top_unique
  rintro y _
  obtain ⟨z,rfl⟩ := E.surjective y
  have hz : ∑ a, Pi.single a (z a) = z := by
    ext a
    simp [Finset.sum_apply]
  rw [← hz,map_sum]
  exact U.sum_mem (fun a _ => hU a (z a))

def HighestWeights : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℚ V] (b : Basis (Fin d) ℚ V) (a : Label d N)
    (w : Fin d → ℕ) (f : s.multiplicity a V), f ≠ 0 →
    (∀ U : Module.End ℚ V, IsUnit U → (∀ i j, i < j → b.repr (U (b i)) j = 0) →
      ∀ x, PiTensorProduct.map (fun _ => U) (f.val x) =
        (∏ i, b.repr (U (b i)) i ^ w i) • f.val x) → w = a.val

def Laws : Prop := s.SplitC ∧ s.DistinctC ∧ s.DimensionsC ∧ s.Decomposition ∧ s.HighestWeights

def basis := Module.finBasis ℚ (s.space a)

def system (h : s.Laws) : System N (Label d N) where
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
    obtain ⟨c,hc⟩ := s.split_of_complex h.1 a f he
    exact ⟨c,by rw [hc,map_smul,LinearMap.toMatrix_id]⟩
  orthogonal a b hn M hM := by
    obtain ⟨f,rfl⟩ := (LinearMap.toMatrix (s.basis b) (s.basis a)).surjective M
    have he (g) : s.act a g ∘ₗ f = f ∘ₗ s.act b g := by
      apply (LinearMap.toMatrix (s.basis b) (s.basis a)).injective
      rw [LinearMap.toMatrix_comp _ (s.basis a),LinearMap.toMatrix_comp _ (s.basis b)]
      exact hM g
    rw [s.distinct_of_complex h.2.1 a b hn f he,map_zero]

variable (h : s.Laws)

theorem frobenius : (s.system h).Frobenius := s.dimensions_of_complex h.2.2.1

def vec : s.space a ≃ₗ[ℚ] (Fin ((s.system h).width a) → ℚ) := (s.basis a).equivFun

theorem coordinates (g : Equiv.Perm (Fin N)) (x : s.space a) :
    (s.system h).act a g *ᵥ (s.vec a h) x = (s.vec a h) (s.act a g x) :=
  LinearMap.toMatrix_mulVec_repr (s.basis a) (s.basis a) (s.act a g) x

def inBasis : s.multiplicity a V ≃ₗ[ℚ] (s.system h).tensorHom a V where
  toFun f := ⟨f.val.comp (s.vec a h).symm.toLinearMap,by
    intro g y
    obtain ⟨x,rfl⟩ := (s.vec a h).surjective y
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,s.coordinates a h,
      LinearEquiv.symm_apply_apply]
    exact f.property g x⟩
  invFun f := ⟨f.val.comp (s.vec a h).toLinearMap,by
    intro g y
    simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,← s.coordinates a h]
    exact f.property g _⟩
  left_inv f := by ext x; simp
  right_inv f := by ext x; simp
  map_add' f g := by ext x; simp
  map_smul' c f := by ext x; simp

theorem evaluation [FiniteDimensional ℚ V] (hd : finrank ℚ V = d) :
    (s.system h).Evaluation V := by
  unfold System.Evaluation
  apply top_unique
  rw [← s.eval_of_decomposition h.2.2.2.1 V hd]
  apply Submodule.span_mono
  rintro x ⟨p,f,y,rfl⟩
  exact ⟨p,s.inBasis p h f,(s.vec p h) y,by simp [inBasis]⟩

end Specht
namespace Specht
variable {A : Type} [Fintype A] (s : Specht (n+2) N) (h : s.Laws) (e : A ≃ Row n)

include e in
theorem complete : (s.system h).Complete A := by
  apply (s.system h).complete
  exact s.evaluation h (by rw [Module.finrank_pi,Fintype.card_congr e,Fintype.card_fin])

theorem weights [DecidableEq A] : (s.system h).Weights e := by
  intro a w l hl hw
  let b := (Pi.basisFun ℚ A).reindex e
  let Φ := s.inBasis a h (V := A → ℚ)
  obtain ⟨F,hF,hv⟩ := (s.system h).highest_vector a e w l hl hw
  obtain ⟨f,rfl⟩ := Φ.surjective F
  have hf : f ≠ 0 := fun hz => hF (by rw [hz,map_zero])
  refine h.2.2.2.2 (A → ℚ) b a w f hf ?_
  intro L hu ht x
  let M := LinearMap.toMatrix' L
  have hm : IsUnit M := hu.map LinearMap.toMatrixAlgEquiv'
  have he (i j) : b.repr (L (b j)) i = M (e.symm i) (e.symm j) := by
    simp [b,M,LinearMap.toMatrix'_apply]
  have hL : lower e Mᵀ := by
    intro i j hij
    simpa only [he,Equiv.symm_apply_apply,transpose_apply] using ht (e i) (e j) hij
  have hM : M.mulVecLin = L := Matrix.toLin'_toMatrix' _
  have hv' := hv M hm hL (s.vec a h x)
  have he' : (Φ f).val (s.vec a h x) = f.val x := by simp [Φ,inBasis]
  rw [he',hM] at hv'
  simp only [he]
  exact hv'
end Specht
end OsculatingCongruences.Schur
