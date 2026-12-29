module

public import OsculatingCongruences.CriticalColumns
public import Mathlib.LinearAlgebra.Center

/-! Rational dichotomy for quadratic endomorphisms in dimension at least three. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Critical
open Matrix Finset Witness Polynomial Jet Jet.Rect
open scoped Pointwise


variable {V : Type} [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V]
  {A : Type} [Fintype A] [DecidableEq A] {R : Mat A A}

theorem nonscalar_pair (hr : ∀ c : ℚ, R ≠ c • (1 : Mat A A)) :
    ∃ x, LinearIndependent ℚ ![x,x ᵥ* R] := by
  by_contra! h
  obtain ⟨c,hc⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent
    (f := R.vecMulLinear) h
  apply hr c
  ext i j
  have he : (Pi.single i (1 : ℚ)) ᵥ* R = (Pi.single i (1 : ℚ)) ᵥ* (c • (1 : Mat A A)) := by
    rw [← Matrix.vecMulLinear_apply,hc,vecMul_smul,vecMul_one]
    rfl
  rw [single_vecMul,single_vecMul,one_smul,one_smul] at he
  exact congrFun he j

theorem quadratic_alternative (T : V →ₗ[ℚ] V)
    (hd : 3 ≤ Module.finrank ℚ V)
    {p q : ℚ} (ht : ∀ x, T (T x) = p • x + q • T x)
    {x : V} (hx : LinearIndependent ℚ ![x,T x]) :
    (∃ α : ℚ, Module.finrank ℚ (LinearMap.range (T - α • (1 : V →ₗ[ℚ] V))) = 1) ∨
    ∃ y, LinearIndependent ℚ ![x,y,T x,T y] := by
  have hn : T x ∉ Submodule.span ℚ {x} := by
    intro h
    obtain ⟨a,ha⟩ := Submodule.mem_span_singleton.mp h
    have h1 := (LinearIndependent.pair_iff.mp hx a (-1) (by simp [ha])).2
    norm_num at h1
  obtain ⟨f,hf,hs⟩ := Submodule.exists_le_ker_of_notMem hn
  let l := (f (T x))⁻¹ • f
  have lx : l x = 0 := by
    have h : f x = 0 := hs (Submodule.subset_span (Set.mem_singleton x))
    simp [l,h]
  have lt : l (T x) = 1 := inv_mul_cancel₀ hf
  let P := l.prod (l.comp T)
  let U := LinearMap.ker P
  have uh (v : V) : v ∈ U ↔ l v = 0 ∧ l (T v) = 0 := by
    simp [U,P,LinearMap.mem_ker]
  have hi (v) (hv : v ∈ U) : T v ∈ U := by
    obtain ⟨h,h'⟩ := (uh v).mp hv
    exact (uh _).mpr ⟨h',by simp [ht,h,h']⟩
  let S := T.restrict hi
  by_cases he : ∃ y, LinearIndependent ℚ ![y,S y]
  · right
    obtain ⟨y,hy⟩ := he
    obtain ⟨ly,lu⟩ := (uh y).mp y.2
    refine ⟨y,Fintype.linearIndependent_iff.mpr fun g hg => ?_⟩
    simp only [Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
      Fin.succ_zero_eq_one] at hg
    have h2 : g 2 = 0 := by
      simpa [lx,lt,ly,lu] using congrArg l hg
    have h0 : g 0 = 0 := by
      simpa [lx,lt,ly,lu,ht,h2] using congrArg l (congrArg T hg)
    have hy' : g 1 • y + g 3 • S y = 0 := by
      apply Subtype.ext
      simpa [S,h0,h2] using hg
    obtain ⟨h1,h3⟩ := LinearIndependent.pair_iff.mp hy _ _ hy'
    intro i
    fin_cases i <;> assumption
  left
  push Not at he
  obtain ⟨α,ha⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent he
  have hu (v) (hv : v ∈ U) : T v = α • v := by
    exact congrArg Subtype.val (LinearMap.congr_fun ha (⟨v,hv⟩ : U))
  have hpos : 0 < Module.finrank ℚ U := by
    have hr := Submodule.finrank_le (LinearMap.range P)
    rw [Module.finrank_prod,Module.finrank_self] at hr
    have hk := LinearMap.finrank_range_add_finrank_ker P
    unfold U
    omega
  obtain ⟨v,hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hpos
  have hv' : (v : V) ≠ 0 := fun h => hv (Subtype.ext h)
  have hp : α*α = p+q*α := by
    apply smul_left_injective ℚ hv'
    change (α*α) • (v : V) = (p+q*α) • (v : V)
    rw [mul_smul,add_smul,mul_smul,← hu v v.2,← ht]
    rw [hu v v.2, map_smul,hu v v.2]
  let w := T x - α • x
  have hw : w ≠ 0 := fun h => hn (Submodule.mem_span_singleton.mpr
    ⟨α,(sub_eq_zero.mp h).symm⟩)
  refine ⟨α,?_⟩
  let D := T - α • (1 : V →ₗ[ℚ] V)
  have hD (y) : D y = T y - α • y := rfl
  have hw' : D (T x) = (q-α) • w := by
    rw [hD,ht,show p = α*α-q*α by linarith]
    unfold w
    module
  have hs' : LinearMap.range D = Submodule.span ℚ {w} := by
    apply le_antisymm
    · rintro _ ⟨y,rfl⟩
      let b := l y
      let a := l (T y) - b * l (T (T x))
      have h : y - a • x - b • T x ∈ U := by
        rw [uh]
        simp [lx,lt,a,b]
      have hu' := sub_eq_zero.mpr (hu _ h)
      rw [← hD,map_sub,map_sub,map_smul,map_smul,hw',show D x = w from rfl] at hu'
      rw [sub_eq_zero.mp hu' |> sub_eq_iff_eq_add.mp]
      have hsw : w ∈ Submodule.span ℚ {w} := Submodule.subset_span (Set.mem_singleton w)
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hsw))
        (Submodule.smul_mem _ _ hsw)
    · exact Submodule.span_le.mpr (by simpa using (show w ∈ LinearMap.range D from ⟨x,rfl⟩))
  change Module.finrank ℚ (LinearMap.range D) = 1
  rw [hs',finrank_span_singleton hw]

theorem quadratic_shift (hd : 3 ≤ Fintype.card A)
    (hr : ∀ c : ℚ, R ≠ c • (1 : Mat A A))
    (hq : R * R ∈ Submodule.span ℚ {(1 : Mat A A),R}) :
    (∃ α : ℚ, (R - α • (1 : Mat A A)).rank = 1) ∨
    ∃ x y, LinearIndependent ℚ ![x,y,x ᵥ* R,y ᵥ* R] := by
  obtain ⟨x,hx⟩ := nonscalar_pair hr
  obtain ⟨p,q,h⟩ := Submodule.mem_span_pair.mp hq
  have ht (z) : R.vecMulLinear (R.vecMulLinear z) =
      p • z + q • R.vecMulLinear z := by
    simp [vecMul_vecMul,← h,vecMul_add,vecMul_smul]
  rcases quadratic_alternative R.vecMulLinear (by rwa [Module.finrank_pi]) ht hx with h|h
  · obtain ⟨α,hα⟩ := h
    refine Or.inl ⟨α,?_⟩
    rw [← rank_transpose]
    have he : (R - α • (1 : Mat A A))ᵀ.mulVecLin =
        R.vecMulLinear - α • (1 : (A → ℚ) →ₗ[ℚ] A → ℚ) := by
      apply LinearMap.ext
      intro z
      simp
    unfold Matrix.rank
    rwa [he]
  exact Or.inr ⟨x,h⟩

end OsculatingCongruences.Critical
