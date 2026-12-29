module

public import OsculatingCongruences.CriticalTransport
public import OsculatingCongruences.MultiReduction

/-! The rational normal form of a rank-one square-zero pencil. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Critical
open Matrix Finset Witness Many
open Jet

variable {D A B I ι : Type} [Fintype A] [Fintype B] [Fintype D]
  {T K n c : ℕ} {s : ι → ℕ}

/-- The two factors of a rank-one map, over the original field. -/
theorem rank_one_factors (R : Mat A A) (hr : R.rank = 1) :
    ∃ (v : A → ℚ) (f : (A → ℚ) →ₗ[ℚ] ℚ), v ≠ 0 ∧ f ≠ 0 ∧
      ∀ w, R *ᵥ w = f w • v := by
  have h : Module.finrank ℚ (LinearMap.range R.mulVecLin) = 1 := hr
  have hn : R.mulVecLin ≠ 0 := by
    intro he
    rw [he,LinearMap.range_zero,finrank_bot] at h
    omega
  obtain ⟨x,hx⟩ : ∃ x, R *ᵥ x ≠ 0 := by
    by_contra! h0
    exact hn (LinearMap.ext h0)
  let v := R *ᵥ x
  have hs : Submodule.span ℚ {v} = LinearMap.range R.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_le.mpr (by simpa using (show v ∈ LinearMap.range R.mulVecLin from
        ⟨x,rfl⟩))
    rw [finrank_span_singleton hx,h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  change v i ≠ 0 at hi
  let f := (v i)⁻¹ • (LinearMap.proj i).comp R.mulVecLin
  have hf (y : A → ℚ) : f y = (v i)⁻¹ * (R *ᵥ y) i := rfl
  refine ⟨v,f,hx,?_,fun w => ?_⟩
  · intro h0
    have h1 : f x = 1 := inv_mul_cancel₀ hi
    simp [h0] at h1
  · have hw : R *ᵥ w ∈ Submodule.span ℚ {v} := hs.symm ▸
      (show R *ᵥ w ∈ LinearMap.range R.mulVecLin from ⟨w,rfl⟩)
    obtain ⟨d,hd⟩ := Submodule.mem_span_singleton.mp hw
    rw [hf, ← hd, Pi.smul_apply, smul_eq_mul,mul_comm d,inv_mul_cancel_left₀ hi]

variable [DecidableEq D]

/-- Rational conjugacy needs no Jordan form over an algebraic closure. -/
theorem conjugate_raise (R : Mat (Letter D) (Letter D))
    (hr : R.rank = 1) (hs : R * R = 0) :
    ∃ U : Mat (Letter D) (Letter D), IsUnit U ∧ R * U = U * raise := by
  obtain ⟨v,f,hv,hf,h⟩ := rank_one_factors R hr
  obtain ⟨x,hx⟩ : ∃ x, f x ≠ 0 := by
    by_contra! h0
    exact hf (LinearMap.ext h0)
  have hfv : f v = 0 := by
    have he : R *ᵥ (R *ᵥ x) = 0 := by rw [mulVec_mulVec,hs,zero_mulVec]
    rw [h x,mulVec_smul,h v,smul_eq_zero] at he
    exact (smul_eq_zero.mp (he.resolve_left hx)).resolve_right hv
  obtain ⟨J,b,i,j,hij,rfl,rfl⟩ := exists_basis_of_pairing_eq_zero hfv hf hv
  classical
  let e := b.indexEquiv (Pi.basisFun ℚ (Letter D))
  let e' := e.trans (Equiv.swap (e i) none)
  have hi : e' i = none := Equiv.swap_apply_left _ _
  have hj : e' j ≠ none := hi ▸ e'.injective.ne hij.symm
  let q := e'.trans (Equiv.swap (e' j) (some none))
  have qi : q i = none := by
    rw [show q i = Equiv.swap _ _ (e' i) from rfl,hi]
    exact Equiv.swap_apply_of_ne_of_ne hj.symm (by simp)
  have qj : q j = some none := Equiv.swap_apply_left _ _
  let U : Mat (Letter D) (Letter D) := Matrix.of fun x y => b (q.symm y) x
  refine ⟨U,mulVec_injective_iff_isUnit.mp (mulVec_injective_iff.mpr ?_),?_⟩
  · exact b.linearIndependent.comp _ q.symm.injective
  ext a d
  change (R *ᵥ b (q.symm d)) a = _
  rw [h, Module.Basis.coord_apply,Module.Basis.repr_self]
  have hd : q.symm d = j ↔ d = some none := by rw [Equiv.symm_apply_eq,qj]
  have hi' : q.symm none = i := (Equiv.symm_apply_eq q).mpr qi.symm
  by_cases hd' : d = some none
  · subst d
    simp [Matrix.mul_apply,raise,U,hi',hd.mpr rfl]
  simp [Matrix.mul_apply,raise,U,hd',Finsupp.single_eq_of_ne' (mt hd.mp hd')]

/-- Projective shear configurations in the original rational coordinates. -/
def Shear [DecidableEq A] (Z : ι → Mat A B) : Prop :=
  ∃ (R : Mat A A) (M : Mat A B) (z r : ι → ℚ),
    R.rank = 1 ∧ R * R = 0 ∧ M.rank = Fintype.card A ∧ Function.Injective z ∧
    (∀ i, r i ≠ 0) ∧ ∀ i, Z i = r i • ((1 + z i • R) * M)

theorem Shear.normal {Z : ι → Mat (Letter D) B} (h : Shear Z) : NormalShear Z := by
  obtain ⟨R,M,z,r,hr,hs,hm,hz,ht,he⟩ := h
  obtain ⟨U,hu,h⟩ := conjugate_raise R hr hs
  refine ⟨U,U⁻¹ * M,z,r,hu,?_,hz,ht,fun i => ?_⟩
  · rw [rank_mul_eq_right_of_isUnit_det _ _
      ((isUnit_iff_isUnit_det _).mp (isUnit_nonsing_inv_iff.mpr hu)),hm]
  have hc : U * centre D (z i) = (1 + z i • R) * U := by
    simp [centre,Matrix.mul_add,Matrix.add_mul,h]
  rw [he,hc,Matrix.mul_assoc, ← Matrix.mul_assoc U, Matrix.mul_nonsing_inv _
    ((isUnit_iff_isUnit_det _).mp hu), Matrix.one_mul]

variable [DecidableEq A] [DecidableEq B] [Fintype I] [DecidableEq I] [Fintype ι]

theorem boundary_of_support {Z : ι → Mat A B} {e : A ≃ Jet.Rect.Row n}
    {free mid : List (Multi.Height n)}
    (hr : ∀ i, (Z i).rank = Fintype.card A) (hd : Multi.Distinct Z)
    (hpos : ∀ i, 0 < s i) (hs : ∑ i, s i = K+2)
    (hk : free.length + mid.length + 1 = K) (hg : Multi.Gap free mid)
    (hp : Multi.Support I T e c (0::free) mid B) :
    Boundary I Z s K T := by
  refine ⟨hpos,hs,?_,?_⟩
  · intro t _ ht Y hy hl
    have hg' : Multi.Gap (0::free) mid := by
      unfold Multi.Gap at *
      rw [List.length_cons]
      omega
    have hsum : ∑ i, t i ≤ (0::free).length + mid.length + 1 := by
      rw [List.length_cons]
      omega
    exact sum_eq_zero fun i _ =>
      Multi.independent_jets hr hd hsum hg' hp hy.1 hy.2 hl i
  intro Y hy hl i a b hab f φ hφ hj
  obtain ⟨j,hj⟩ := hj
  exact Multi.reduction hr hd (by omega) hg hp hpos hy.1 hl f φ hφ
    ⟨a,b,j,hab,hj _ (Submodule.subset_span (by simp)),hj _ (Submodule.subset_span (by simp))⟩ i

end OsculatingCongruences.Critical
