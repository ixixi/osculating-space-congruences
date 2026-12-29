module
public import OsculatingCongruences.ArithmeticHeight
public import OsculatingCongruences.JetFinite

/-! A finite example where the quotient already depends on the centre. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Arithmetic
open Matrix Jet Jet.Multi Jet.Rect Jet.Rate Representation Witness Finset

variable {m : SquareModel 1 10}

/-- The comparison is made directly with the hook formula. -/
theorem size_three (hh : m.HookSizes) {u : ShapeIndex 1} (hu : Antitone u)
    (hs : (∑ i, u i) = 10) :
    (m.size u:ℝ) = (3628800 : ℝ) * ((u 0+2:ℝ)-(u 1+1:ℝ)) *
      ((u 0+2:ℝ)-u 2) * ((u 1+1:ℝ)-u 2) /
      ((u 0+2).factorial * ((u 1+1).factorial:ℝ) * (u 2).factorial) := by
  have hf := shift_valid hu hs
  obtain ⟨hp,hq⟩ := hh _ hf
  rw [unshift] at hp hq
  rw [← Real.exp_log (Nat.cast_pos.mpr hp),hq,exp_score hf,hookValue]
  have he : Shape.pairs 3 = {(0,1),(0,2),(1,2)} := by decide
  rw [he]
  norm_num [shifted,Fin.prod_univ_succ,Nat.factorial]
  ring

theorem high_three (hh : m.HookSizes) :
    ∃ v : ShapeIndex 1, Antitone v ∧ (∑ i, v i) = 10 ∧ m.size v = 160 ∧ v 0 = 7 := by
  let v : ShapeIndex 1 := ![7,2,1]
  have hv : Antitone v := by
    intro i j h
    fin_cases i <;> fin_cases j <;> revert h <;> decide
  have hs : (∑ i, v i) = 10 := by decide
  refine ⟨v,hv,hs,?_,rfl⟩
  have he := size_three hh hv hs
  norm_num [v,Nat.factorial] at he
  exact_mod_cast he

theorem first_three (hh : m.HookSizes) {u : ShapeIndex 1} (hu : Antitone u)
    (hs : (∑ i, u i) = 10) (ht : 75 < m.size u) : u 0 ≤ 7 := by
  have he := size_three hh hu hs
  have hx : (75:ℝ) < m.size u := by exact_mod_cast ht
  rw [he] at hx
  have h : u 0 + u 1 + u 2 = 10 := by simpa [Fin.sum_univ_succ,add_assoc] using hs
  have h₂ : u 2 ≤ u 1 := hu (by decide : (1 : Row 1) ≤ 2)
  by_contra! hb
  have hcases : (u 0 = 10 ∧ u 1 = 0 ∧ u 2 = 0) ∨ (u 0 = 9 ∧ u 1 = 1 ∧ u 2 = 0) ∨
      (u 0 = 8 ∧ u 1 = 2 ∧ u 2 = 0) ∨ (u 0 = 8 ∧ u 1 = 1 ∧ u 2 = 1) := by omega
  rcases hcases with ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩ <;>
    norm_num [ha,hb,hc,Nat.factorial] at hx

theorem small_example (hh : m.HookSizes) (p a : ℕ) [Fact p.Prime] :
    let Y := power (Fin 10) (heightMatrix 1 p a)
    ratMat Y ∉ lowSpan Orbit 75 ∧ F Orbit 75 Y = p^(2*a) ∧
    G (lowSpan Orbit 75) Y = p^(3*a) ∧ G (lowSpan Orbit 75) Y / F Orbit 75 Y = p^a := by
  obtain ⟨v,hv,hs,ht,h0⟩ := high_three hh
  have hm u (hu : Antitone u) (hsu : (∑ i, u i) = 10) (htu : 75 < m.size u) :
      10-v 0 ≤ 10-u 0 := by have := first_three hh hu hsu htu; omega
  have ht' : 75 < m.size v := by omega
  have hx := height (r := 2) p a (by decide) (by decide) hv hs ht' hm
  simpa [h0,mul_comm] using hx

end OsculatingCongruences.Arithmetic
