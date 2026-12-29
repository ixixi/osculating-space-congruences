module
public import OsculatingCongruences.ClassicalRank
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-! From the tensor statement of Schur--Weyl evaluation to word matrices. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Schur
open Matrix Module Witness PiTensorProduct
variable {N : ℕ} {Λ A B V : Type} [Fintype A] [Fintype B]

abbrev Tensors (N : ℕ) (V : Type) [AddCommGroup V] [Module ℚ V] :=
  PiTensorProduct ℚ (fun _ : Fin N => V)

def wordBasis (N : ℕ) (A : Type) [Fintype A] :
    Basis (Fin N → A) ℚ (Tensors N (A → ℚ)) :=
  Basis.piTensorProduct (fun _ : Fin N => Pi.basisFun ℚ A)

def wordEquiv (N : ℕ) (A : Type) [Fintype A] :
    Tensors N (A → ℚ) ≃ₗ[ℚ] ((Fin N → A) → ℚ) := (wordBasis N A).equivFun

theorem word_pure (v : Fin N → A → ℚ) (x : Fin N → A) :
    wordEquiv N A (tprod ℚ v) x = ∏ i, v i (x i) := by
  simp [wordEquiv,wordBasis,Basis.equivFun_apply]

theorem word_perm (g : Equiv.Perm (Fin N)) (v : Tensors N (A → ℚ)) (x : Fin N → A) :
    wordEquiv N A (PiTensorProduct.reindex ℚ (fun _ : Fin N => A → ℚ) g v) x =
      wordEquiv N A v (x ∘ g) := by
  induction v using PiTensorProduct.induction_on with
  | smul_tprod a v =>
    rw [map_smul,map_smul,map_smul,Pi.smul_apply,Pi.smul_apply, reindex_tprod,word_pure,word_pure]
    rw [← Equiv.prod_comp g]
    simp
  | add x y hx hy => simp [hx,hy]

theorem power_map (Z : Matrix A B ℚ) (v : Tensors N (B → ℚ)) :
    wordEquiv N A (PiTensorProduct.map (fun _ => Z.mulVecLin) v) =
      power (Fin N) Z *ᵥ wordEquiv N B v := by
  induction v using PiTensorProduct.induction_on with
  | smul_tprod a v =>
    rw [_root_.map_smul,_root_.map_smul,_root_.map_smul,mulVec_smul,map_tprod]
    congr 1
    funext x
    simp only [word_pure,Matrix.mulVecLin_apply, mulVec,dotProduct,power, Matrix.of_apply,
      ← Finset.prod_mul_distrib]
    exact Fintype.prod_sum (fun i j => Z (x i) j * v i j)
  | add x y hx hy => simp [hx,hy,mulVec_add]

namespace System
variable (s : System N Λ) (p : Λ) [AddCommGroup V] [Module ℚ V]

def tensorHom (V : Type) [AddCommGroup V] [Module ℚ V] :
    Submodule ℚ ((Fin (s.width p) → ℚ) →ₗ[ℚ] Tensors N V) where
  carrier := {f | ∀ (g : Equiv.Perm (Fin N)) v,
    PiTensorProduct.reindex ℚ (fun _ : Fin N => V) g (f v) = f (s.act p g *ᵥ v)}
  zero_mem' := by simp
  add_mem' := by
    intro f k hf hk g v
    simp only [LinearMap.add_apply,map_add,hf g v,hk g v]
  smul_mem' := by
    intro a f hf g v
    simp only [LinearMap.smul_apply,_root_.map_smul,hf g v]

def matrices (A : Type) [Fintype A] :
    ((Fin (s.width p) → ℚ) →ₗ[ℚ] Tensors N (A → ℚ)) ≃ₗ[ℚ]
      Matrix (Fin N → A) (Fin (s.width p)) ℚ :=
  (LinearEquiv.arrowCongr (LinearEquiv.refl _ _) (wordEquiv N A)).trans Matrix.toLin'.symm

theorem matrices_apply (f : (Fin (s.width p) → ℚ) →ₗ[ℚ] Tensors N (A → ℚ))
    (v : Fin (s.width p) → ℚ) : s.matrices p A f *ᵥ v = wordEquiv N A (f v) := by
  change Matrix.toLin' (s.matrices p A f) _ = _
  rw [matrices,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
  rfl

theorem matrices_iff (f : (Fin (s.width p) → ℚ) →ₗ[ℚ] Tensors N (A → ℚ)) :
    s.matrices p A f ∈ s.hom p A ↔ f ∈ s.tensorHom p (A → ℚ) := by
  constructor
  · intro h g v
    apply (wordEquiv N A).injective
    funext x
    rw [word_perm,← s.matrices_apply,← s.matrices_apply,mulVec_mulVec]
    simp only [Matrix.mulVec,dotProduct]
    exact Finset.sum_congr rfl (fun j _ => congrArg (· * v j) (h g x j))
  · intro h g x j
    have he := congrArg (fun y => wordEquiv N A y x) (h g (Pi.single j 1))
    simp only [word_perm,← s.matrices_apply] at he
    rw [mulVec_mulVec,mulVec_single_one,mulVec_single_one] at he
    exact he

def homEquiv (A : Type) [Fintype A] :
    s.tensorHom p (A → ℚ) ≃ₗ[ℚ] s.hom p A where
  toFun f := ⟨s.matrices p A f.val,(s.matrices_iff p f.val).mpr f.property⟩
  invFun M := ⟨(s.matrices p A).symm M.val,by
    rw [← s.matrices_iff p,LinearEquiv.apply_symm_apply]
    exact M.property⟩
  left_inv := by intro f; apply Subtype.ext; simp
  right_inv := by intro M; apply Subtype.ext; simp
  map_add' := by intro f k; apply Subtype.ext; simp
  map_smul' := by intro a f; apply Subtype.ext; simp

theorem homEquiv_apply (f : s.tensorHom p (A → ℚ)) (v : Fin (s.width p) → ℚ) :
    (s.homEquiv p A f).val *ᵥ v = wordEquiv N A (f.val v) :=
  s.matrices_apply p f.val v

def Evaluation (V : Type) [AddCommGroup V] [Module ℚ V] : Prop :=
  Submodule.span ℚ {x : Tensors N V | ∃ p, ∃ f : s.tensorHom p V, ∃ v, x = f.val v} = ⊤

theorem complete (h : s.Evaluation (A → ℚ)) : s.Complete A := by
  intro M hM
  have hz (v : Tensors N (A → ℚ)) : M *ᵥ wordEquiv N A v = 0 := by
    have hv : v ∈ Submodule.span ℚ {x : Tensors N (A → ℚ) |
        ∃ p, ∃ f : s.tensorHom p (A → ℚ), ∃ z, x = f.val z} := by
      rw [show _ = ⊤ from h]
      trivial
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p,f,z,rfl⟩ := hx
      have he := hM p ⟨_, (s.homEquiv p A f).property⟩
      rw [← s.homEquiv_apply,mulVec_mulVec,show M * (s.homEquiv p A f).val = 0 from he,
        zero_mulVec]
    | zero => simp
    | add x y _ _ hx hy => simp [mulVec_add,hx,hy]
    | smul r x _ hx => simp [mulVec_smul,hx]
  classical
  ext x y
  have he := congrFun (hz ((wordEquiv N A).symm (Pi.single y 1))) x
  simpa using he

end System
end OsculatingCongruences.Schur
