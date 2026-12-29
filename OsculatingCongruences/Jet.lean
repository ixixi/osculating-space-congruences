module
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Movement of the rows allowed by the two Pieri rules. -/

@[expose] public section
namespace OsculatingCongruences
namespace Jet

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Relative to the original shape, the horizontal boxes are drawn from row
`p` and the missing boxes in the long columns are moved away from row `q`. -/
def Moves (p q : ι) (a b l m : ι → ℤ) : Prop :=
  ∀ i, m i - l i = a i - (if i = p then ∑ j, a j else 0) +
                    (if i = q then ∑ j, b j else 0) - b i

omit [DecidableEq ι] in
theorem source_le (p : ι) (a : ι → ℤ) (ha : ∀ i, 0 ≤ a i) : a p ≤ ∑ i, a i :=
  Finset.single_le_sum (f := a) (fun i _ => ha i) (Finset.mem_univ p)

theorem moved_cost (p : ι) (a : ι → ℤ) (ha : ∀ i, 0 ≤ a i) :
    ∑ i, |a i - (if i = p then ∑ j, a j else 0)| = 2 * ((∑ i, a i) - a p) := by
  have h (i : ι) :
      |a i - (if i = p then ∑ j, a j else 0)| =
        a i + (if i = p then (∑ j, a j) - 2 * a p else 0) := by
    by_cases hi : i = p
    · subst i
      rw [ite_eq_left rfl, ite_eq_left rfl, abs_of_nonpos (sub_nonpos.mpr (source_le p a ha))]
      ring
    · simp [hi, abs_of_nonneg (ha i)]
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true]
  ring

theorem movement {p q : ι} (hpq : p ≠ q) {a b l m : ι → ℤ}
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (h : Moves p q a b l m) :
    0 ≤ l p - m p ∧ 0 ≤ m q - l q ∧
    (∑ i, |m i - l i|) ≤ 2 * ((l p - m p) + (m q - l q)) ∧
    ((l p - m p) + (m q - l q) = 0 → m = l) := by
  have hp := h p
  have hq := h q
  simp [hpq, hpq.symm] at hp hq
  have hap := source_le p a ha
  have hbq := source_le q b hb
  have hbp := hb p
  have haq := ha q
  have bound : ∑ i, |m i - l i| ≤ 2 * ((l p - m p) + (m q - l q)) := by
    calc
      _ ≤ ∑ i, (|a i - (if i = p then ∑ j, a j else 0)| +
                 |b i - (if i = q then ∑ j, b j else 0)|) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [h i, add_sub_assoc, ← neg_sub (b i), ← sub_eq_add_neg]
        exact abs_sub _ _
      _ ≤ _ := by rw [Finset.sum_add_distrib, moved_cost p a ha, moved_cost q b hb]; omega
  refine ⟨by omega, by omega, bound, fun hz => ?_⟩
  ext i
  have hle := source_le i (fun j => |m j - l j|) (fun j => abs_nonneg _)
  have hzero : |m i - l i| = 0 := le_antisymm (by omega) (abs_nonneg _)
  exact sub_eq_zero.mp (abs_eq_zero.mp hzero)

end Jet
end OsculatingCongruences
