module
public import OsculatingCongruences.JetFixedRate

/-! Recover the maximum unshifted width in the fixed-rate theorem. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Jet.Rate
open Finset Real

variable {d n N : ℕ} {t : ℝ} {u : Fin d → ℕ}

theorem part_anti (h : StrictAnti u) : Antitone (part u) := by
  intro i j hij
  have hh : #(Ioc i j) ≤ #(Ico (u j) (u i)) := card_le_card_of_injOn u
    (fun _ hk => mem_Ico.mpr ⟨h.antitone (mem_Ioc.mp hk).2,h (mem_Ioc.mp hk).1⟩)
    h.injective.injOn
  rw [Fin.card_Ioc,Nat.card_Ico] at hh
  have := h.antitone hij
  unfold part
  omega

theorem shifted_width (h : StrictAnti u) {i j : Fin d} (hij : i ≤ j) :
    u i - u j = width i j u + (j.val - i.val) := by
  have := part_anti h hij
  have := part_eq h i
  have := part_eq h j
  unfold width
  omega

theorem Certificate.bound (a : Certificate n N t) {v : Fin (n+3) → ℕ} (h : FullSize N v)
    (ht : (N:ℝ)*t < score N v) : width (first n) (last n) v ≤ a.K := by
  have he : first n ≤ last n := by simp [first,last]
  have hh := a.optimal.2.2 v h ht
  rw [shifted_width h.1 he,shifted_width a.optimal.1.1 he] at hh
  exact Nat.le_of_add_le_add_right hh

theorem Certificate.maximum (a : Certificate n N t)
    (f : (Fin (n+3) → ℕ) → ℕ)
    (hf : ∀ v, FullSize N v → 0 < f v ∧ log (f v) = score N v) :
    cutoffT t N < f a.s.row ∧
    ∀ v, FullSize N v → cutoffT t N < f v → width (first n) (last n) v ≤ a.K := by
  have h v (hv : FullSize N v) := high_iff (t := t) (hf v hv).1 (hf v hv).2
  exact ⟨(h _ a.optimal.1).mpr a.optimal.2.1, fun v hv ht => a.bound hv ((h v hv).mp ht)⟩

end OsculatingCongruences.Jet.Rate
