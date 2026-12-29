module
public import OsculatingCongruences.ArithmeticExample
public import OsculatingCongruences.ArithmeticValuations
public import OsculatingCongruences.ArithmeticNonuniform
public import OsculatingCongruences.AsymptoticSpecial

/-! Consequences of the counting laws at a fixed positive rate. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Arithmetic
open Jet.Rate Real Filter

variable {n : ℕ} {t : ℝ}

theorem fixed_gap (n : ℕ) (ht : 0 < t) (ht' : t < log ((n+2:ℕ):ℝ)) :
    ∃ ρ θ : ℝ, 0 < ρ ∧ ρ < 1 ∧ θ = log (((n:ℝ)+1)*(1-ρ)/ρ) ∧ 0 < θ ∧
    t = -(1-ρ)*log (1-ρ)-ρ*log ρ+ρ*log ((n:ℝ)+1) ∧
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ∀ m : SquareModel n N, m.HookSizes →
      ∃ e : ℕ, |(e:ℝ) - gapCoeff n θ * log N| ≤ C ∧ ExactGap n N (cutoffT t N) e := by
  obtain ⟨ρ,hp,hs,hθ,he,hlaw⟩ := Jet.Cost.height_law n ht ht'
  exact ⟨ρ,_,hp,hs,rfl,hθ,he,gap_law hp hs rfl hθ he hlaw⟩

theorem fixed_nonuniform (hn : 0 < n) (ht : 0 < t) (ht' : t < log ((n+2:ℕ):ℝ)) :
    ∀ᶠ N : ℕ in atTop, ∀ m : SquareModel n N, m.HookSizes → NoBound n N (cutoffT t N) := by
  obtain ⟨ρ,hp,hs,hθ,he,hlaw⟩ := Jet.Cost.height_law n ht ht'
  exact nonuniform hn hp hs rfl hθ he hlaw

end OsculatingCongruences.Arithmetic
