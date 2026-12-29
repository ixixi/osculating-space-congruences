module
public import OsculatingCongruences.RepresentationColumns

/-! The counting input for the nonuniformity statement. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Jet.Cost
open Real Finset Filter Topology Rate Representation

def HeightLaw (n : ℕ) (t ρ θ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ N in atTop, ∃ v : ShapeIndex n, Antitone v ∧ (∑ i, v i) = N ∧
    N*t < score N (shifted v) ∧
    (∀ u : ShapeIndex n, Antitone u → (∑ i, u i) = N → N*t < score N (shifted u) →
      N-v 0 ≤ N-u 0) ∧
    |((N-v 0:ℕ):ℝ) - N*ρ - ((n+2:ℝ)*(n+1)/(4*θ))*log N| ≤ C

end OsculatingCongruences.Jet.Cost
