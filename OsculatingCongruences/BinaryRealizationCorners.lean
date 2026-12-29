module
public import OsculatingCongruences.BinaryRealization

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Binary.Construction
open Matrix Polynomial Finset Two Witness

variable {N : ℕ}

abbrev Spot (N : ℕ) := (p : Shape N) × Index N p

def E (s : Spot N) : Square N := units N s.1 s.2 s.2

def width (s : Spot N) := Two.mult N s.1.val

theorem E_rank (s : Spot N) : (E s).rank = width s := units_rank _ _ _

theorem E_trace (s : Spot N) : trace (E s) = (width s : ℚ) := by
  rw [E,units,trace_unit,ite_eq_left rfl,trace_value]
  rfl

theorem E_fixed (s : Spot N) : Fixed Orbit (E s) := write_fixed _

theorem E_pos (s : Spot N) : 0 < width s := by
  have h : 2*s.1.val ≤ N := by have := s.1.isLt; omega
  by_contra! hz
  have he := Two.mult_formula h
  rw [width] at hz
  rw [Nat.eq_zero_of_le_zero hz,mul_zero] at he
  exact (Nat.mul_pos (Nat.succ_pos _) (Nat.choose_pos (show s.1.val ≤ N by omega))).ne he

theorem E_idem (s : Spot N) : E s * E s = E s := by
  rw [E,units,← write_mul,unit_same]

theorem E_disjoint {s t : Spot N} (h : s ≠ t) : E s * E t = 0 := by
  obtain ⟨p,a⟩ := s
  obtain ⟨q,b⟩ := t
  change write N (unitAt p a a) * write N (unitAt q b b) = _
  rw [← write_mul]
  by_cases hp : q = p
  · subst q
    rw [unit_other p a a b b (by intro e; subst b; contradiction),map_zero]
  suffices unitAt p a a * unitAt q b b = 0 by rw [this,map_zero]
  funext r
  by_cases hr : r = p
  · subst r
    simp [unitAt,Ne.symm hp]
  simp [unitAt,hr]

theorem E_sum (N : ℕ) : ∑ s : Spot N, E s = 1 := by
  rw [Fintype.sum_sigma]
  have h := unit_assemble (realization N)
  rw [assemble] at h
  simpa [E,realization,Matrix.one_apply,ite_smul] using h.symm

theorem E_corner (s : Spot N) {Y : Square N} (hy : Fixed Orbit Y) :
    ∃ q : ℚ, E s * Y * E s = q • E s := by
  obtain ⟨p,a⟩ := s
  let F := read N Y
  have hf : Y = write N F := (write_read _ hy).symm
  refine ⟨F p a a,?_⟩
  rw [hf]
  change write N (unitAt p a a) * write N F * write N (unitAt p a a) = _ • write N (unitAt p a a)
  rw [← write_mul,← write_mul,← map_smul]
  congr 1
  funext q
  by_cases h : q = p
  · subst q
    simp [unitAt,Matrix.single_mul_mul_single,smul_single]
  simp [unitAt,h]

theorem E_factor (s : Spot N) :
    ∃ (C : Matrix (Binary N) (Fin (width s)) ℚ) (D : Matrix (Fin (width s)) (Binary N) ℚ),
      C*D = E s ∧ D*C = 1 := by
  let f := Matrix.toLin' (E s)
  let e : (Fin (width s) → ℚ) ≃ₗ[ℚ] LinearMap.range f :=
    LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_pi,Fintype.card_fin]; exact (E_rank s).symm)
  let g := e.symm.toLinearMap.comp f.rangeRestrict
  let h := f.range.subtype.comp e.toLinearMap
  refine ⟨LinearMap.toMatrix' h,LinearMap.toMatrix' g,?_,?_⟩
  · apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,Matrix.toLin'_toMatrix',Matrix.toLin'_toMatrix']
    apply LinearMap.ext
    intro x
    exact congrArg Subtype.val (e.apply_symm_apply (f.rangeRestrict x))
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul,Matrix.toLin'_toMatrix',Matrix.toLin'_toMatrix',Matrix.toLin'_one]
  have hid : IsIdempotentElem f := by
    change (toLin' (E s)).comp (toLin' (E s)) = _
    rw [← Matrix.toLin'_mul,E_idem]
  have hi := LinearMap.IsIdempotentElem.isProj_range _ hid
  apply LinearMap.ext
  intro x
  change e.symm (f.rangeRestrict (e x).val) = x
  rw [show f.rangeRestrict (e x).val = e x by exact Subtype.ext (hi.2 _ (e x).property)]
  exact e.symm_apply_apply x

end OsculatingCongruences.Binary.Construction
