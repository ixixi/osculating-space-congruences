module

public import OsculatingCongruences.SchurAbstract

/-! Commutants of the rational actions after extension of scalars. -/

@[expose] public section
noncomputable section

namespace OsculatingCongruences.Schur.Specht

open Module
open scoped TensorProduct

variable {d N : ℕ} {V W : Type} [AddCommGroup V] [Module ℚ V]
  [AddCommGroup W] [Module ℚ W]

/-- Apply a rational linear functional to the scalar factor. -/
def slice (p : ℂ →ₗ[ℚ] ℚ) : (ℂ ⊗[ℚ] V) →ₗ[ℚ] V :=
  (TensorProduct.lid ℚ V).toLinearMap ∘ₗ TensorProduct.map p LinearMap.id

theorem slice_tmul (p : ℂ →ₗ[ℚ] ℚ) (c : ℂ) (x : V) :
    slice p (c ⊗ₜ[ℚ] x) = p c • x := by
  simp [slice]

theorem slice_baseChange (p : ℂ →ₗ[ℚ] ℚ) (f : V →ₗ[ℚ] W) (z : ℂ ⊗[ℚ] V) :
    slice p (f.baseChange ℂ z) = f (slice p z) := by
  induction z using TensorProduct.inductionOn with
  | tmul c x => simp [LinearMap.baseChange_tmul, slice_tmul]
  | add x y hx hy => simp [hx,hy]

/-- Read one coordinate of a complexified vector. -/
def readScalar (q : V →ₗ[ℚ] ℚ) : (ℂ ⊗[ℚ] V) →ₗ[ℚ] ℂ :=
  (TensorProduct.rid ℚ ℂ).toLinearMap ∘ₗ TensorProduct.map LinearMap.id q

theorem readScalar_tmul (q : V →ₗ[ℚ] ℚ) (c : ℂ) (x : V) :
    readScalar q (c ⊗ₜ[ℚ] x) = q x • c := by
  simp [readScalar]

theorem slice_readScalar (p : ℂ →ₗ[ℚ] ℚ) (q : V →ₗ[ℚ] ℚ) (z : ℂ ⊗[ℚ] V) :
    p (readScalar q z) = q (slice p z) := by
  induction z using TensorProduct.inductionOn with
  | tmul c x => simp [readScalar_tmul, slice_tmul, mul_comm]
  | add x y hx hy => simp [hx,hy]

theorem sum_readScalar [FiniteDimensional ℚ V] (z : ℂ ⊗[ℚ] V) :
    ∑ i, readScalar ((finBasis ℚ V).coord i) z ⊗ₜ[ℚ] (finBasis ℚ V) i = z := by
  induction z using TensorProduct.inductionOn with
  | tmul c x =>
    simp only [readScalar_tmul, Basis.coord_apply, TensorProduct.smul_tmul,
      ← TensorProduct.tmul_sum, Basis.sum_repr]
  | add x y hx hy => simp [TensorProduct.add_tmul, Finset.sum_add_distrib, hx, hy]

/-- Rational slices separate complexified vectors, without any continuity
restriction on the linear functionals. -/
theorem slice_ext [FiniteDimensional ℚ V] {x y : ℂ ⊗[ℚ] V}
    (h : ∀ p : ℂ →ₗ[ℚ] ℚ, slice p x = slice p y) : x = y := by
  have he (q : V →ₗ[ℚ] ℚ) : readScalar q x = readScalar q y := by
    let b := Free.chooseBasis ℚ ℂ
    apply b.repr.injective
    ext i
    change b.coord i (readScalar q x) = b.coord i (readScalar q y)
    rw [slice_readScalar, slice_readScalar, h]
  rw [← sum_readScalar x, ← sum_readScalar y]
  simp only [he]

/-- Restrict to rational inputs and take a rational slice of the output. -/
def rationalPart (f : (ℂ ⊗[ℚ] V) →ₗ[ℂ] (ℂ ⊗[ℚ] W)) (p : ℂ →ₗ[ℚ] ℚ) : V →ₗ[ℚ] W :=
  slice p ∘ₗ (f.restrictScalars ℚ) ∘ₗ TensorProduct.mk ℚ ℂ V 1

theorem rationalPart_apply (f : (ℂ ⊗[ℚ] V) →ₗ[ℂ] (ℂ ⊗[ℚ] W)) (p : ℂ →ₗ[ℚ] ℚ) (x : V) :
    rationalPart f p x = slice p (f (1 ⊗ₜ[ℚ] x)) := rfl

theorem rationalPart_intertwines (f : (ℂ ⊗[ℚ] V) →ₗ[ℂ] (ℂ ⊗[ℚ] W))
    (u : Module.End ℚ W) (v : Module.End ℚ V)
    (h : u.baseChange ℂ ∘ₗ f = f ∘ₗ v.baseChange ℂ) (p : ℂ →ₗ[ℚ] ℚ) :
    u ∘ₗ rationalPart f p = rationalPart f p ∘ₗ v := by
  ext x
  have he := LinearMap.congr_fun h ((1 : ℂ) ⊗ₜ[ℚ] x)
  simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul] at he
  rw [LinearMap.comp_apply, rationalPart_apply, ← slice_baseChange, he]
  rfl

theorem complex_map_ext {f g : (ℂ ⊗[ℚ] V) →ₗ[ℂ] (ℂ ⊗[ℚ] W)}
    (h : ∀ x, f (1 ⊗ₜ[ℚ] x) = g (1 ⊗ₜ[ℚ] x)) : f = g := by
  apply (LinearMap.liftBaseChangeEquiv ℂ).symm.injective
  ext x
  exact h x

variable (s : Specht d N)

theorem split_complex (h : s.Split) : s.SplitC := by
  intro a f hf
  let i : Fin (finrank ℚ (s.space a)) := ⟨0, finrank_pos⟩
  let x := s.basis a i
  let q := (s.basis a).coord i
  have hq : q x = 1 := by simp [q,x]
  refine ⟨readScalar q (f (1 ⊗ₜ[ℚ] x)), complex_map_ext (fun y => slice_ext fun p => ?_)⟩
  obtain ⟨c,hc⟩ := h a (rationalPart f p) (fun g => rationalPart_intertwines f _ _ (hf g) p)
  rw [LinearMap.smul_apply, LinearMap.id_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
    slice_tmul, slice_readScalar, ← rationalPart_apply, ← rationalPart_apply, hc]
  simp [hq]

theorem distinct_complex (h : s.Distinct) : s.DistinctC := by
  intro a b hab f hf
  refine complex_map_ext (fun x => slice_ext fun p => ?_)
  have he := h a b hab (rationalPart f p) (fun g => rationalPart_intertwines f _ _ (hf g) p)
  rw [← rationalPart_apply, he, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

theorem dimensions_complex (h : s.Dimensions) : s.DimensionsC := by
  intro a
  simpa only [Module.finrank_baseChange] using h a

end OsculatingCongruences.Schur.Specht
