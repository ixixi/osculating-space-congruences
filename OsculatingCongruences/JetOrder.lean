module
public import OsculatingCongruences.WitnessBounds
public import OsculatingCongruences.WitnessHighest
public import OsculatingCongruences.Pieri

/-! Identify all row and frequency conventions in the many-letter theorem. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Jet.Rate
open Many Witness Matrix

variable {n : ℕ}

theorem raise_order (i j : Fin (n+3)) :
    raise ((reindex n).symm i) ((reindex n).symm j) =
      if i = first n ∧ j = last n then 1 else 0 := by
  simp [raise,Equiv.symm_apply_eq,reindex_none,reindex_terminal]

theorem centre_order (z : ℚ) (i j : Fin (n+3)) :
    centre (Option (Fin n)) z ((reindex n).symm i) ((reindex n).symm j) =
      (if i = j then 1 else 0) + z * (if i = first n ∧ j = last n then 1 else 0) := by
  simp [centre,one_apply,raise_order]

theorem leading_order (u : Fin (n+3) → ℕ) (j : Fin (width (first n) (last n) u))
    (i : Fin (height u j)) :
    reindex n (initialRows u j i) = Fin.castLE (height_le u j) i := by
  simp [initialRows]

theorem chart_order (B : Type) (i : Fin (n+3)) :
    Pieri.chart n B ((reindex n).symm i) = Chart.standard (n+1) B i := by
  funext j
  simp [Pieri.chart]

theorem word_order (n N u : ℕ) :
    Fintype.card (Weight (Option (Fin n)) (Fin N) u) =
      Fintype.card (Excess (Fin N) (first n) (last n) u) :=
  weight_card_of_equiv (Fin N) (reindex n) (reindex_none n) (reindex_terminal n) u

theorem histogram_order (v : Fin (n+3) → ℕ) :
    ∃ w : Fin n → ℕ, histogram (v (first n)) (v (second n)) (v (last n)) w =
      v ∘ Equiv.swap (first n) (last n) ∘ reindex n := by
  obtain ⟨w,hw⟩ := hist_reindex v
  exact ⟨w,by rw [hw,frequency_eq]; rfl⟩

end OsculatingCongruences.Jet.Rate
