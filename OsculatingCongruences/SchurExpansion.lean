module
public import OsculatingCongruences.GeneralBlocks
public import OsculatingCongruences.MultiLift

/-! Global support by compressed matrix coefficients, with the same
linear forms on every chart and at every order. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.SplitBlocks
open Matrix Finset Jet Jet.Multi Jet.Chart Witness
variable {A B I ι α : Type} [Fintype A] [Fintype B] [Fintype I] [DecidableEq I]
  {T : ℕ} {p : Multi.Fun A B}

variable (s : SplitBlocks (Orbit (I := I) (A := A) (B := B)))

abbrev Forms := (a : Fin s.count) →
  Matrix (Fin (s.width a)) (Fin (s.width a)) ℚ →ₗ[ℚ] ℚ

def compress (a : Fin s.count) :
    Mat I A B →ₗ[ℚ] Matrix (Fin (s.width a)) (Fin (s.width a)) ℚ where
  toFun Y := s.left a * Y * s.right a
  map_add' _ _ := by rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' _ _ := by rw [Matrix.mul_smul,Matrix.smul_mul]; rfl

def selected (T : ℕ) (c : s.Forms) : Mat I A B →ₗ[ℚ] ℚ :=
  ∑ a ∈ univ.filter (fun a => T < s.width a), (c a).comp (s.compress a)

theorem selected_apply (T : ℕ) (c : s.Forms) (Y : Mat I A B) :
    s.selected T c Y = ∑ a ∈ univ.filter (fun a => T < s.width a),
      c a (s.left a * Y * s.right a) := by
  simp only [selected,LinearMap.sum_apply,LinearMap.comp_apply,compress,
    LinearMap.coe_mk,AddHom.coe_mk]

theorem selected_low (c : s.Forms) {Y : Mat I A B} (hy : Y ∈ lowSpan Orbit T) :
    s.selected T c Y = 0 := by
  rw [s.selected_apply]
  exact sum_eq_zero fun a ha => by rw [s.high_zero hy _ (mem_filter.mp ha).2,map_zero]

theorem select_forms (φ : Mat I A B →ₗ[ℚ] ℚ) (hφ : ∀ Y ∈ lowSpan Orbit T, φ Y = 0) :
    ∃ c : s.Forms, ∀ Y, Fixed Orbit Y → s.selected T c Y = φ Y := by
  let c : s.Forms := fun a =>
    if h : T < s.width a then φ (s.unit a) • entryLinearMap ℚ ℚ ⟨T,h⟩ ⟨T,h⟩ else 0
  refine ⟨c,fun Y hY => ?_⟩
  obtain ⟨w,rfl⟩ := s.expand Y hY
  rw [s.selected_apply, sum_filter,map_sum]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : T < s.width a
  · simp [s.extractRational,ha,c,mul_comm]
  have h0 := hφ (s.unit a) (Submodule.subset_span ⟨s.fixed a,
    (s.rank_unit_le a).trans (le_of_not_gt ha)⟩)
  simp [ha,h0]

theorem high_iff :
    High I T p ↔ ∃ c : s.Forms, ∀ X, p X =
      ∑ a ∈ univ.filter (fun a => T < s.width a), c a (s.left a * power I X * s.right a) := by
  constructor
  · rintro ⟨φ,hφ,h⟩
    obtain ⟨c,hc⟩ := s.select_forms φ hφ
    refine ⟨c,fun X => ?_⟩
    rw [← s.selected_apply,hc _ (power_fixed _ _),h]
  rintro ⟨c,hc⟩
  exact ⟨s.selected T c,fun _ => s.selected_low c,fun X => (s.selected_apply ..).trans (hc X).symm⟩

variable [DecidableEq A] [DecidableEq B]

theorem all_charts (hp : High I T p) :
    ∃ c : s.Forms, (∀ X, s.selected T c (power I X) = p X) ∧
    ∀ {ι α : Type} (Z : ι → Matrix A B (Poly α)) (u : ι → Poly α), Lift Z p u →
      ∀ (y : ι → Functional α) (i : ι),
        u i = applyPoly (s.selected T c) (power I (Z i)) ∧
        y i (u i) = ∑ a ∈ univ.filter (fun a => T < s.width a),
          c a (s.left a * represent I (Z i) (y i) * s.right a) := by
  obtain ⟨c,hc⟩ := s.high_iff.mp hp
  have he (X) := (s.selected_apply T c (power I X)).trans (hc X).symm
  refine ⟨c,he,fun {ι α} Z u hu y i => ⟨?_,?_⟩⟩
  · apply MvPolynomial.funext
    intro x
    rw [hu i x,← he, Lift.apply_matrix (Z := fun j => power I (Z j))]
    congr 1
    ext a b
    simp [power]
  rw [← s.selected_apply,hu.pairing _ he]

end OsculatingCongruences.SplitBlocks
