module
public import OsculatingCongruences.UniformSeparation
public import OsculatingCongruences.JetFinite

/-! The two supports and exact width for three rows of size ten. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Jet.Uniform
open Rect Multi Rate Filter Real Finset Representation Witness Many

variable {A B : Type} [Fintype A] [Fintype B] {e : A ≃ Row 1}
  (m : Model e B 10) (he : m.HookSizes)

include he

theorem example_high {v : ShapeIndex 1} (hv : Antitone v) (ht : ∑ i, v i = 10) :
    75 < m.size v ↔ (v 0 ≤ 7 ∧ 1 ≤ v 2) ∨ (v 0 = 6 ∧ v 1 = 4 ∧ v 2 = 0) := by
  have hf := shift_valid hv ht
  obtain ⟨hp,hq⟩ := he _ hf
  rw [unshift] at hp hq
  have hd : (75:ℝ) < m.size v ↔ 75 < m.size v := by exact_mod_cast Iff.rfl
  have hform : (m.size v:ℝ) = (3628800 : ℝ) * ((v 0+2:ℝ)-(v 1+1:ℝ)) *
      ((v 0+2:ℝ)-v 2) * ((v 1+1:ℝ)-v 2) /
      ((v 0+2).factorial * ((v 1+1).factorial:ℝ) * (v 2).factorial) := by
    rw [←exp_log (Nat.cast_pos.mpr hp),hq,exp_score hf,hookValue]
    have he' : Shape.pairs 3 = {(0,1),(0,2),(1,2)} := by decide
    rw [he']
    norm_num [shifted,Fin.prod_univ_succ,Nat.factorial]
    ring
  rw [←hd,hform,lt_div_iff₀ (by positivity)]
  have h : v 0 + v 1 + v 2 = 10 := by simpa [Fin.sum_univ_succ,add_assoc] using ht
  have h₁ : v 1 ≤ v 0 := hv (by decide : (0 : Row 1) ≤ 1)
  have h₂ : v 2 ≤ v 1 := hv (by decide : (1 : Row 1) ≤ 2)
  have h₃ : v 0 + 2 ≥ v 1 + 1 := by omega
  have h₄ : v 0 + 2 ≥ v 2 := by omega
  have h₅ : v 1 + 1 ≥ v 2 := by omega
  have hiff : (75:ℝ) * ((v 0+2).factorial * ((v 1+1).factorial:ℝ) * (v 2).factorial) <
       3628800 * ((v 0+2:ℝ)-(v 1+1:ℝ)) * ((v 0+2:ℝ)-v 2) * ((v 1+1:ℝ)-v 2) ↔
       75*((v 0+2).factorial * (v 1+1).factorial * (v 2).factorial) <
       3628800*((v 0+2)-(v 1+1))*((v 0+2)-v 2)*((v 1+1)-v 2) := by
    rw [←Nat.cast_lt (α := ℝ) (m := 75 * _)]
    push_cast [Nat.cast_sub h₄,Nat.cast_sub h₅]
    rw [Nat.cast_sub (by omega : v 1 ≤ v 0+1), Nat.cast_add,Nat.cast_one]
    ring_nf
  rw [hiff]
  have cases : ∀ a b : Fin 11, ∀ c : Fin 4,
      a.val + b.val + c.val = 10 → b.val ≤ a.val → c.val ≤ b.val →
      (75*((a.val+2).factorial*(b.val+1).factorial*c.val.factorial) <
        3628800*((a.val+2)-(b.val+1))*((a.val+2)-c.val)*((b.val+1)-c.val) ↔
        (a.val ≤ 7 ∧ 1 ≤ c.val) ∨ (a.val = 6 ∧ b.val = 4 ∧ c.val = 0)) := by decide
  exact cases ⟨v 0,by omega⟩ ⟨v 1,by omega⟩ ⟨v 2,by omega⟩ h h₁ h₂

theorem example_main :
    Support (Fin 10) 75 e 1 (Representation.free 1 5 1) [] B := by
  have hs (v : ShapeIndex 1) (hv : Reach (fun i => boxes [] i + 1) 5 1 v) :
      (∑ i, v i) = 10 ∧ v 0 ≤ 7 ∧ 1 ≤ v 2 := by
    obtain ⟨x,y,hx,hy,h⟩ := hv
    simp [Fin.sum_univ_succ,boxes] at hx hy h ⊢
    have := h 0
    have := h 1
    have := h 2
    omega
  exact m.support (fun v hv => (hs v hv).1) fun v ha hv =>
    (example_high m he ha (hs v hv).1).mpr (Or.inl (hs v hv).2)

theorem example_alt :
    Support (Fin 10) 75 e 0 [] [0,0,1,1,1,1] B := by
  intro p hp
  obtain ⟨V,F,q,w,hq,hw,rfl⟩ := hp
  cases hw
  rw [pow_zero,one_mul,mul_one]
  have h := seed_shared (e := e) hq
  have ha := seed_anti h
  apply valid_seed m ha (by decide)
  · apply (example_high m he ha (by decide)).mpr
    exact Or.inr (by decide)
  exact Submodule.subset_span ⟨F,h⟩

theorem example_max : IsMaximum 0 10 75 6 (fun u => m.size (part u)) := by
  constructor
  · let v : ShapeIndex 1 := ![7,2,1]
    have hv : Antitone v := by
      intro i j h
      fin_cases i <;> fin_cases j <;> revert h <;> decide
    refine ⟨shifted v,shift_valid hv (by decide),?_,by decide⟩
    dsimp only
    rw [unshift]
    exact (example_high m he hv (by decide)).mpr (by decide)
  intro u hu ht
  have h := (example_high m he (part_anti hu.1) hu.total).mp ht
  change part u 0 - part u 2 ≤ 6
  omega

end OsculatingCongruences.Jet.Uniform
