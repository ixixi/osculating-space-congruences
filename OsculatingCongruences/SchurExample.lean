module
public import OsculatingCongruences.SchurArithmetic
public import OsculatingCongruences.CriticalExample
public import OsculatingCongruences.ArithmeticExample

/-! Exact values and specialization to the configurations of degree ten. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Schur
open Matrix Jet Jet.Rect Jet.Rate Jet.Uniform Critical Finset Arithmetic Representation Witness Jet.Multi

def diagrams : List (ShapeIndex 1) :=
  [![7,2,1], ![6,4,0], ![6,3,1], ![6,2,2], ![5,4,1], ![5,3,2], ![4,4,2], ![4,3,3]]

theorem table_values :
    diagrams.map (fun v => (degree 10 (shifted v), v 0 - v 2)) =
      [(160,6), (90,6), (315,5), (225,4), (288,4), (450,3), (252,2), (210,1)] := by
  decide

namespace SpechtTheorem

theorem all_diagrams (v : ShapeIndex 1) (hv : Antitone v) (ht : ∑ i, v i = 10) :
    75 < degree 10 (shifted v) ↔ v ∈ diagrams := by
  let m := SpechtTheorem.model (n := 1) (Equiv.refl (Row 1)) (B := Row 1) le_rfl 10
  have hm : m.HookSizes := SpechtTheorem.model_hook _ _ _
  rw [← SpechtTheorem.formula _ (shift_valid hv ht),unshift]
  change 75 < m.size v ↔ _
  rw [example_high m hm hv ht]
  have h0 : v 0 + v 1 + v 2 = 10 := by simpa [Fin.sum_univ_succ,add_assoc] using ht
  have h1 := hv (by decide : (0 : Row 1) ≤ 1)
  have h2 := hv (by decide : (1 : Row 1) ≤ 2)
  have eq (x y : ShapeIndex 1) : x = y ↔ x 0 = y 0 ∧ x 1 = y 1 ∧ x 2 = y 2 := by
    refine ⟨fun e => by simp [e],fun e => ?_⟩
    ext i
    fin_cases i
    · exact e.1
    · exact e.2.1
    · exact e.2.2
  simp only [diagrams,List.mem_cons,List.not_mem_nil,or_false,eq v]
  simp
  have cases : ∀ a b : Fin 11, ∀ c : Fin 4,
      a.val + b.val + c.val = 10 → b.val ≤ a.val → c.val ≤ b.val →
      (((a.val ≤ 7 ∧ 1 ≤ c.val) ∨ a.val = 6 ∧ b.val = 4 ∧ c.val = 0) ↔
        (a.val = 7 ∧ b.val = 2 ∧ c.val = 1) ∨ (a.val = 6 ∧ b.val = 4 ∧ c.val = 0) ∨
        (a.val = 6 ∧ b.val = 3 ∧ c.val = 1) ∨ (a.val = 6 ∧ b.val = 2 ∧ c.val = 2) ∨
        (a.val = 5 ∧ b.val = 4 ∧ c.val = 1) ∨ (a.val = 5 ∧ b.val = 3 ∧ c.val = 2) ∨
        (a.val = 4 ∧ b.val = 4 ∧ c.val = 2) ∨ (a.val = 4 ∧ b.val = 3 ∧ c.val = 3)) := by decide
  exact cases ⟨v 0,by omega⟩ ⟨v 1,by omega⟩ ⟨v 2,by omega⟩ h0 h1 h2

theorem examples {z : Fin 8 → ℚ} (hz : Function.Injective z) (hp : ∀ i, 1 + z i ≠ 0) :
    let S := fun i => centre (Option (Fin 0)) (z i)
    let D := fun i => 1 + z i • projector
    let W := Multi.space (Fin 10) S unitLengths
    ¬ BoundedRatio Orbit 75 W ∧ evaluationRank S = 7 ∧
      (∀ V ∈ W ⊓ lowSpan Orbit 75, V ≠ 0 → V.rank = 342) ∧
      evaluationRank D = 8 ∧ Multi.space (Fin 10) D unitLengths ⊓ lowSpan Orbit 75 = ⊥ := by
  let m := SpechtTheorem.model (n := 1) (Rate.reindex 0) (B := Three) le_rfl 10
  have hm : m.HookSizes := SpechtTheorem.model_hook _ _ _
  obtain ⟨h₁,h₂,h₃⟩ := arbitrary_shear m hm (SpechtTheorem.factors 0 10)
    (fun j => (Binary.realization j).toCoordinates) hz
  exact ⟨h₁,h₂,h₃,(arbitrary_dilation m hm hz hp).2⟩

theorem height_ten (p a : ℕ) [Fact p.Prime] :
    let Y := power (Fin 10) (heightMatrix 1 p a)
    ratMat Y ∉ lowSpan Orbit 75 ∧ F Orbit 75 Y = p^(2*a) ∧
    G (lowSpan Orbit 75) Y = p^(3*a) ∧ G (lowSpan Orbit 75) Y / F Orbit 75 Y = p^a :=
  small_example (SpechtTheorem.square_hook 1 10) p a

end SpechtTheorem
end OsculatingCongruences.Schur
