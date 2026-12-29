module

public import OsculatingCongruences.WitnessHighest

/-! Finite line expansion from a width bound on the high indices. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Witness.SimpleFactors

open Many Jet.Rate Translate

variable {n N T K : ℕ} (e : SimpleFactors n N)

/-- To apply the finite result at a maximum over all shapes, only its
upper-bound property is needed. -/
theorem width_of_shape_bound (f : (Fin (n+3) → ℕ) → ℕ)
    (hf : ∀ v, FullSize N v → 0 < f v ∧ Real.log (f v) = score N v)
    (hu : ∀ v, FullSize N v → T < f v → width (first n) (last n) v ≤ K) :
    ∀ b, T < e.split.width b → width (first n) (last n) (e.shape b) ≤ K := by
  intro b hb
  obtain ⟨hp,he⟩ := hf _ (e.size b)
  have h : (e.split.width b : ℝ) = f (e.shape b) :=
    Real.log_injOn_pos (Set.mem_Ioi.mpr (Nat.cast_pos.mpr (e.positive b)))
      (Set.mem_Ioi.mpr (Nat.cast_pos.mpr hp)) ((e.hook b).trans he.symm)
  exact hu _ (e.size b) (lt_of_lt_of_eq hb (Nat.cast_injective h))

theorem component_of_width (b : Fin e.split.count)
    (hb : width (first n) (last n) (e.shape b) ≤ K) :
    component e.split e.positive b ∈ space (Alphabet n) K := by
  suffices translates (e.shape b) ≤ space (Alphabet n) K from this (e.generated b (e.entry b))
  apply Submodule.span_le.mpr
  rintro _ ⟨P,Q,rfl⟩
  exact Translate.translate P Q _ _ _ _ hb

variable (hw : ∀ b, T < e.split.width b → width (first n) (last n) (e.shape b) ≤ K)

def minors_of_width : MinorExpansion (Fin N) (Option (Fin n)) T K :=
  MinorExpansion.ofSpan e.split e.positive (fun b hb => e.component_of_width b (hw b hb))

def expansion_of_width : Expansion (Option (Fin n)) (Fin N) (lowSpan Orbit T) T K
    (Σ b, Fin ((e.minors_of_width hw).terms b)) :=
  (e.minors_of_width hw).specialize

include e hw in
/-- The finite family consists entirely of invariant matrices, including the
low-rank terms whose coefficient functions need not be factored. -/
theorem line_of_width :
    ∃ (m : ℕ) (E : Fin m → Matrix (Fin N → Alphabet n) (Fin N → Alphabet n) ℚ)
        (w : Fin m → ℚ → ℚ),
      (∀ j, Fixed Orbit (E j)) ∧
      (∀ z : ℚ, power (Fin N) (centre (Option (Fin n)) z) = ∑ j, w j z • E j) ∧
      ∀ j, T < (E j).rank → ∃ (c : ℚ) (x y : Fin K → ℚ),
        ∀ z : ℚ, w j z = c * ∏ i, (x i + y i * z) := by
  let Γ := Σ b, Fin ((e.minors_of_width hw).terms b)
  let f := (Fintype.equivFin Γ).symm
  let L := e.expansion_of_width hw
  refine ⟨Fintype.card Γ,fun j => L.block (f j),fun j => L.weight (f j),?_,?_,?_⟩
  · intro j
    exact (e.minors_of_width hw).split.fixed (f j).1
  · intro z
    rw [← sample_power, L.expand]
    exact (f.sum_comp (fun i => L.weight i z • L.block i)).symm
  · exact fun j hj => L.high (f j) hj

end OsculatingCongruences.Witness.SimpleFactors
