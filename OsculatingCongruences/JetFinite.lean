module
public import OsculatingCongruences.WitnessFinite

/-! The finite specialization depends only on the real hook formula, even at shapes
    for which no block has been supplied. -/
@[expose] public section
noncomputable section

namespace OsculatingCongruences.Jet.Rate
open Finset Real

variable {d n N T K : ℕ}

/-- The real expression in (3), on shifted row lengths. -/
def hookValue (N : ℕ) (v : Fin d → ℕ) : ℝ :=
  (N.factorial : ℝ) *
    (∏ p ∈ Shape.pairs d, ((v p.1 : ℝ) - v p.2)) / ∏ i, ((v i).factorial : ℝ)

theorem exp_score {v : Fin d → ℕ} (h : FullSize N v) :
    exp (score N v) = hookValue N v := by
  have hp : ∀ p ∈ Shape.pairs d, 0 < ((v p.1 : ℝ) - v p.2) := by
    intro p hmem
    exact sub_pos.mpr (Nat.cast_lt.mpr (h.1 (mem_filter.mp hmem).2))
  have hf : ∀ m : ℕ, (0:ℝ) < m.factorial := fun m => Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [score, Hook.logHook, exp_add, exp_sub, exp_log (hf _), exp_sum, exp_sum]
  rw [prod_congr rfl (fun p hmem => exp_log (hp p hmem))]
  simp only [exp_log (hf _), hookValue, mul_div_assoc]

/-- No integrality assumption is needed for partitions outside the given split. -/
theorem width_of_hook_bound (e : Witness.SimpleFactors n N)
    (hu : ∀ v : Fin (n+3) → ℕ, FullSize N v → (T:ℝ) < hookValue N v →
      width (first n) (last n) v ≤ K) :
    ∀ b, T < e.split.width b → width (first n) (last n) (e.shape b) ≤ K := by
  intro b hb
  apply hu _ (e.size b)
  rw [← exp_score (e.size b), ← e.hook b, exp_log (Nat.cast_pos.mpr (e.positive b))]
  exact Nat.cast_lt.mpr hb

open Witness

theorem line_of_hook_bound (e : SimpleFactors n N)
    (hu : ∀ v : Fin (n+3) → ℕ, FullSize N v → (T:ℝ) < hookValue N v →
      width (first n) (last n) v ≤ K) :
    ∃ (m : ℕ) (E : Fin m → Matrix (Fin N → Alphabet n) (Fin N → Alphabet n) ℚ)
        (w : Fin m → ℚ → ℚ),
      (∀ j, Fixed Orbit (E j)) ∧
      (∀ z : ℚ, power (Fin N) (centre (Option (Fin n)) z) = ∑ j, w j z • E j) ∧
      ∀ j, T < (E j).rank → ∃ (c : ℚ) (x y : Fin K → ℚ),
        ∀ z : ℚ, w j z = c * ∏ i, (x i + y i * z) :=
  e.line_of_width (width_of_hook_bound e hu)

end OsculatingCongruences.Jet.Rate
