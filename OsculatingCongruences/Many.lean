module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Tactic.Ring

/-! A full-rank compression of a coefficient of a tensor power. -/

@[expose] public section

noncomputable section
namespace OsculatingCongruences.Many

open Matrix Finset Polynomial

section Fibres

variable {I G : Type} [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G]
  {U : G → Finset I} {u : ℕ}

/-- The tag g records all inactive letters. A subset s records the positions
    of the less frequent letter among the active positions. -/
abbrev Slice (U : G → Finset I) (u : ℕ) :=
  {x : G × Finset I // x.2 ⊆ U x.1 ∧ (U x.1).card = 2 * x.2.card + u}

/-- On each fibre this matrix records disjointness of equicardinal subsets. -/
def kernel (U : G → Finset I) (u : ℕ) : Matrix (Slice U u) (Slice U u) ℚ :=
  of fun x y => if x.val.1 = y.val.1 ∧ Disjoint x.val.2 y.val.2 then 1 else 0

private def pattern (v : Slice U u → ℚ) (g : G) (s t : Finset I) : ℚ :=
  ∑ y, if g = y.val.1 ∧ s ⊆ y.val.2 ∧ Disjoint t y.val.2 then v y else 0

omit [Fintype I] [DecidableEq I] [Fintype G] [DecidableEq G] in
private theorem fibre_card (x y : Slice U u) (he : x.val.1 = y.val.1) :
    x.val.2.card = y.val.2.card := by
  have h := x.property.2
  rw [he, y.property.2] at h
  omega

private theorem lower_degree (v : Slice U u → ℚ) (x : Slice U u) (t : Finset I)
    (ht : t ⊆ U x.val.1) :
    (∑ i ∈ U x.val.1 \ t, pattern v x.val.1 ∅ (insert i t)) =
      (((U x.val.1).card - (t.card + x.val.2.card) : ℕ) : ℚ) * pattern v x.val.1 ∅ t := by
  unfold pattern
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  by_cases hg : x.val.1 = y.val.1
  · by_cases hd : Disjoint t y.val.2
    · have hy : y.val.2 ⊆ U x.val.1 := by rw [hg]; exact y.property.1
      have he : ((U x.val.1 \ t).filter (fun i => i ∉ y.val.2)) =
          U x.val.1 \ (t ∪ y.val.2) := by
        ext i
        simp [and_assoc]
      simp only [hg, true_and, empty_subset, disjoint_insert_left, hd, and_true, ↓reduceIte,
        ← sum_filter, sum_const, nsmul_eq_mul]
      rw [← hg, he, card_sdiff_of_subset (union_subset ht hy), card_union_of_disjoint hd,
        fibre_card x y hg]
    simp [hg, disjoint_insert_left, hd]
  simp [hg]

private theorem avoiding {v : Slice U u → ℚ} (hv : kernel U u *ᵥ v = 0)
    (x : Slice U u) (t : Finset I) (ht : t ⊆ U x.val.1) (hk : t.card ≤ x.val.2.card) :
    pattern v x.val.1 ∅ t = 0 := by
  by_cases he : t.card = x.val.2.card
  · let y : Slice U u := ⟨(x.val.1,t), ht, by simp only [he, x.property.2]⟩
    have hy := congrFun hv y
    simpa [kernel, mulVec, dotProduct, y, pattern, ite_mul] using hy
  have hz : ∑ i ∈ U x.val.1 \ t, pattern v x.val.1 ∅ (insert i t) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    obtain ⟨hi₁,hi₂⟩ := mem_sdiff.mp hi
    exact avoiding hv x _ (insert_subset hi₁ ht) (by rw [card_insert_of_notMem hi₂]; omega)
  rw [lower_degree v x t ht] at hz
  refine (mul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr ?_)
  have := x.property.2
  omega
termination_by x.val.2.card - t.card
decreasing_by rw [card_insert_of_notMem hi₂]; omega

private theorem pattern_zero {v : Slice U u → ℚ} (hv : kernel U u *ᵥ v = 0)
    (x : Slice U u) (s t : Finset I) (ht : t ⊆ U x.val.1) (hs : s ⊆ U x.val.1)
    (hk : s.card + t.card ≤ x.val.2.card) : pattern v x.val.1 s t = 0 := by
  induction s using Finset.induction_on generalizing t with
  | empty => exact avoiding hv x _ ht (by simpa using hk)
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi] at hk
    obtain ⟨hi',hs'⟩ := insert_subset_iff.mp hs
    have he : pattern v x.val.1 (insert i s) t =
        pattern v x.val.1 s t - pattern v x.val.1 s (insert i t) := by
      unfold pattern
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun y _ => ?_
      by_cases h : i ∈ y.val.2
      · simp [insert_subset_iff, disjoint_insert_left, h]
      simp [insert_subset_iff, disjoint_insert_left, h]
    rw [he, ih t ht hs' (by omega),
        ih _ (insert_subset hi' ht) hs' (by have := card_insert_le i t; omega), sub_self]

/-- The full-rank assertion holds for every fibre, including weight zero. -/
theorem kernel_rank (U : G → Finset I) (u : ℕ) :
    (kernel U u).rank = Fintype.card (Slice U u) := by
  apply Matrix.rank_of_isUnit
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro v w hvw
  have hv : kernel U u *ᵥ (v-w) = 0 := by rw [mulVec_sub, hvw, sub_self]
  apply sub_eq_zero.mp
  ext x
  have hp := pattern_zero hv x x.val.2 ∅ (empty_subset _) x.property.1 (by simp)
  have he (y : Slice U u) :
      (x.val.1 = y.val.1 ∧ x.val.2 ⊆ y.val.2) ↔ x = y := by
    constructor
    · rintro ⟨he,hs⟩
      exact Subtype.ext (Prod.ext he (eq_of_subset_of_card_le hs (fibre_card x y he).ge))
    · rintro rfl
      simp
  simpa [pattern, he] using hp
end Fibres

section Letters

variable {D I : Type} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I] {u : ℕ}

/-- The active letters are none and some none, in that order. -/
abbrev Letter (D : Type) := Option (Option D)
abbrev Words (D I : Type) := I → Letter D

def active (g : I → Option D) : Finset I := univ.filter (fun i => g i = none)

abbrev Weight (D I : Type) [Fintype I] [DecidableEq I] [DecidableEq D] (u : ℕ) :=
  Slice (active (I := I) (D := D)) u

/-- A word with u more copies of the last active letter than of the first. -/
def inputWord (x : Weight D I u) : Words D I :=
  fun i => if i ∈ x.val.2 then none else some (x.val.1 i)

/-- The first and last active letters have exchanged roles. -/
def outputWord (x : Weight D I u) : Words D I :=
  fun i => if i ∈ x.val.2 ∨ x.val.1 i ≠ none then some (x.val.1 i) else none

/-- The entries of I + z E, where E takes the last active letter to the first. -/
def line (a b : Letter D) : ℚ[X] :=
  if a = b then 1 else if a = none ∧ b = some none then X else 0

/-- Tensor power of the line, in word coordinates. -/
def curve (D I : Type) [DecidableEq D] [Fintype I] :
    Matrix (Words D I) (Words D I) ℚ[X] :=
  of fun x y => ∏ i, line (x i) (y i)

omit [Fintype D] in
private theorem active_mem {x : Weight D I u} {i : I} (hi : i ∈ x.val.2) :
    x.val.1 i = none :=
  (Finset.mem_filter.mp (x.property.1 hi)).2

omit [Fintype D] in
private theorem line_equal (x y : Weight D I u) (hg : x.val.1 = y.val.1)
    (hd : Disjoint x.val.2 y.val.2) (i : I) :
    line (outputWord x i) (inputWord y i) =
      if i ∈ (active x.val.1 \ (x.val.2 ∪ y.val.2)) then X else 1 := by
  by_cases hx : i ∈ x.val.2
  · have hy : i ∉ y.val.2 := disjoint_left.mp hd hx
    simp [outputWord, inputWord, line, hx, hy, hg]
  by_cases hy : i ∈ y.val.2
  · simp [outputWord, inputWord, line, hx, hy, hg, active_mem (x := y) hy]
  by_cases h : y.val.1 i = none
  · simp [outputWord, inputWord, line, hx, hy, hg, h, active]
  simp [outputWord, inputWord, line, hx, hy, hg, h, active]

omit [Fintype D] in
private theorem line_zero (x y : Weight D I u) (i : I) (h : x.val.1 i ≠ y.val.1 i) :
    line (outputWord x i) (inputWord y i) = 0 := by
  by_cases hx : i ∈ x.val.2
  · have he := active_mem (x := x) hx
    simp [outputWord, inputWord, line, hx, h]
  by_cases hy : i ∈ y.val.2
  · have he := active_mem (x := y) hy
    rw [he] at h
    simp [outputWord, inputWord, line, h, hy]
  by_cases hz : x.val.1 i = none
  · rw [hz] at h
    simp [outputWord, inputWord, line, hz, hx, hy, Ne.symm h]
  simp [outputWord, inputWord, line, hz, hy, h]

omit [Fintype D] in
/-- This entire compression is a single monomial times a nonsingular matrix. -/
theorem curve_entry (x y : Weight D I u) :
    curve D I (outputWord x) (inputWord y) =
      C (kernel active u x y) * X^u := by
  simp only [curve, kernel, of_apply]
  by_cases hg : x.val.1 = y.val.1
  · by_cases hd : Disjoint x.val.2 y.val.2
    · have hy : y.val.2 ⊆ active x.val.1 := by rw [hg]; exact y.property.1
      have hc : (active x.val.1 \ (x.val.2 ∪ y.val.2)).card = u := by
        rw [card_sdiff_of_subset (union_subset x.property.1 hy), card_union_of_disjoint hd,
          x.property.2, fibre_card x y hg]
        omega
      simp_rw [line_equal x y hg hd]
      rw [Finset.prod_ite_mem, univ_inter, prod_const, hc]
      simp [hg,hd]
    obtain ⟨i,hx,hy⟩ := not_disjoint_iff.mp hd
    have hz : line (outputWord x i) (inputWord y i) = 0 := by
      simp [outputWord, inputWord, hx, hy, line]
    rw [prod_eq_zero (mem_univ i) hz]
    simp [hd]
  obtain ⟨i,h⟩ := Function.ne_iff.mp hg
  rw [prod_eq_zero (mem_univ i) (line_zero x y i h)]
  simp [hg]

/-- Coefficient matrix of the tensor power. -/
def term (D I : Type) [DecidableEq D] [Fintype I] (u : ℕ) :
    Matrix (Words D I) (Words D I) ℚ :=
  (curve D I).map fun p => p.coeff u

theorem term_rank (D I : Type) [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I] (u : ℕ) :
    Fintype.card (Weight D I u) ≤ (term D I u).rank := by
  have he : (term D I u).submatrix outputWord inputWord =
      kernel (active (D := D) (I := I)) u := by
    ext i j
    simp [term, curve_entry]
  rw [← kernel_rank (active (D := D) (I := I)) u, ← he]
  exact Matrix.rank_submatrix_le _ _ _

end Letters
end OsculatingCongruences.Many
