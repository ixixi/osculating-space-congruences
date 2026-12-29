module

public import OsculatingCongruences.GeneralFinite

/-! Rational matrix units suffice for the local annihilator property. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences

open Matrix

variable {I J : Type}

variable [Fintype I] [Fintype J] {R : I → J → I → J → Prop}

/-- Rational matrix units for the whole fixed space, independent of the cutoff.
The index of a unit records a simple type and a pair of multiplicity indices.
The width is the dimension of that simple type. -/
structure SplitBlocks (R : I → J → I → J → Prop) where
  count : ℕ
  width : Fin count → ℕ
  unit : Fin count → Matrix I J ℚ
  left : ∀ a, Matrix (Fin (width a)) I ℚ
  right : ∀ a, Matrix J (Fin (width a)) ℚ
  fixed : ∀ a, Fixed R (unit a)
  expand : ∀ B : Matrix I J ℚ, Fixed R B →
    ∃ c : Fin count → ℚ, B = ∑ a, c a • unit a
  factor : ∀ a, ∃ (C : Matrix I (Fin (width a)) ℚ) (D : Matrix (Fin (width a)) J ℚ),
    unit a = C * D
  extract : ∀ a b, left a * unit b * right a = if a = b then 1 else 0

namespace SplitBlocks

variable (S : SplitBlocks R)

theorem rank_unit_le (a : Fin S.count) : (S.unit a).rank ≤ S.width a := by
  obtain ⟨C, D, h⟩ := S.factor a
  rw [h]
  exact (rank_mul_le_right C D).trans (by simpa using rank_le_card_height D)

variable {K : Type} [Field K] [CharZero K]

/-- Expand by splitting into indicator matrices of the finitely many entry values. -/
theorem expandField (B : Matrix I J K) (hb : Fixed R B) :
    ∃ c : Fin S.count → K, B = ∑ a, c a • (S.unit a).map (Rat.castHom K) := by
  classical
  let s := Finset.univ.image (fun x : I × J => B x.1 x.2)
  let E (x : K) : Matrix I J ℚ := of fun i j => if B i j = x then 1 else 0
  have he (x : K) : Fixed R (E x) := by
    intro i j u v h
    simp only [E, of_apply, hb i j u v h]
  choose g hg using (fun x : K => S.expand (E x) (he x))
  have h (i : I) (j : J) : B i j = ∑ x ∈ s, x * (Rat.castHom K) (E x i j) := by
    have hm : B i j ∈ s := Finset.mem_image.mpr ⟨(i,j), Finset.mem_univ _, rfl⟩
    rw [Finset.sum_eq_single_of_mem (B i j) hm]
    · simp [E]
    · intro y _ hy
      simp [E, Ne.symm hy]
  refine ⟨fun a => ∑ x ∈ s, x * (Rat.castHom K) (g x a), ?_⟩
  ext i j
  rw [h i j]
  simp only [hg, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul,
    Matrix.map_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

theorem extractField (a b : Fin S.count) :
    (S.left a).map (Rat.castHom K) * (S.unit b).map (Rat.castHom K) *
      (S.right a).map (Rat.castHom K) =
    if a = b then (1 : Matrix (Fin (S.width a)) (Fin (S.width a)) K) else 0 := by
  rw [← Matrix.map_mul, ← Matrix.map_mul, S.extract]
  split
  · exact Matrix.map_one _ (map_zero _) (map_one _)
  · exact Matrix.map_zero _ (map_zero _)

theorem extractCoefficient (c : Fin S.count → K) (a : Fin S.count) :
    (S.left a).map (Rat.castHom K) * (∑ b, c b • (S.unit b).map (Rat.castHom K)) *
      (S.right a).map (Rat.castHom K) =
    c a • (1 : Matrix (Fin (S.width a)) (Fin (S.width a)) K) := by
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, S.extractField]
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]

theorem width_le_rank (B : Matrix I J K) (c : Fin S.count → K)
    (h : B = ∑ a, c a • (S.unit a).map (Rat.castHom K))
    (a : Fin S.count) (ha : c a ≠ 0) : S.width a ≤ B.rank := by
  let L := (S.left a).map (Rat.castHom K)
  let U := (S.right a).map (Rat.castHom K)
  have he : L * B * U = c a • (1 : Matrix (Fin (S.width a)) (Fin (S.width a)) K) :=
    h.symm ▸ S.extractCoefficient c a
  have hl := (rank_mul_le_left (L * B) U).trans (rank_mul_le_right L B)
  rwa [he, rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero ha),
    rank_one, Fintype.card_fin] at hl

include S in
theorem pairing_of_lowRank {T : ℕ} (B : Matrix I J K) (hb : Fixed R B) (hr : B.rank ≤ T)
    (C : Matrix I J ℤ) (hc : Annihilates (lowSpan R T) C) :
    pairing C B = 0 := by
  obtain ⟨c, he⟩ := S.expandField B hb
  have hz (a : Fin S.count) :
      c a * pairing C ((S.unit a).map (Rat.castHom K)) = 0 := by
    by_cases ha : c a = 0
    · rw [ha, zero_mul]
    have ht := (S.rank_unit_le a).trans ((S.width_le_rank B c he a ha).trans hr)
    have hmem : S.unit a ∈ lowSpan R T := Submodule.subset_span ⟨S.fixed a, ht⟩
    rw [← pairing_map, hc _ hmem, map_zero, mul_zero]
  calc
    pairing C B = ∑ a, c a * pairing C ((S.unit a).map (Rat.castHom K)) := by
      rw [he]
      simp only [pairing, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm (f := fun a i =>
        ∑ j, c a * ((C i j : K) * (S.unit a).map (Rat.castHom K) i j))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    _ = 0 := Finset.sum_eq_zero fun a _ => hz a

include S in
theorem localSpan (T : ℕ) : LocalSpan R T := by
  intro p hp B hb hr C hc
  have hb' : Fixed R (B.map (algebraMap ℤ_[p] ℚ_[p])) := by
    intro i j u v h
    simp only [Matrix.map_apply, hb i j u v h]
  have he := S.pairing_of_lowRank _ hb' hr C hc
  rw [← pairing_map, PadicInt.algebraMap_apply] at he
  exact PadicInt.coe_eq_zero.mp he


theorem extractRational (c : Fin S.count → ℚ) (a : Fin S.count) :
    S.left a * (∑ b, c b • S.unit b) * S.right a =
      c a • (1 : Matrix (Fin (S.width a)) (Fin (S.width a)) ℚ) := by
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, S.extract]
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]

theorem high_zero_of_lowRank (T : ℕ) (B : Matrix I J ℚ) (hb : Fixed R B)
    (hr : B.rank ≤ T) (a : Fin S.count) (ha : T < S.width a) :
    S.left a * B * S.right a = 0 := by
  obtain ⟨c, h⟩ := S.expand B hb
  have he : S.left a * B * S.right a =
      c a • (1 : Matrix (Fin (S.width a)) (Fin (S.width a)) ℚ) := h.symm ▸ S.extractRational c a
  rw [he]
  by_cases hc : c a = 0
  · rw [hc, zero_smul]
  have hl := (rank_mul_le_left (S.left a * B) (S.right a)).trans
    ((rank_mul_le_right (S.left a) B).trans hr)
  rw [he, rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hc),
    rank_one, Fintype.card_fin] at hl
  exact (ha.not_ge hl).elim

theorem high_zero {T : ℕ} {B : Matrix I J ℚ} (hb : B ∈ lowSpan R T)
    (a : Fin S.count) (ha : T < S.width a) : S.left a * B * S.right a = 0 := by
  induction hb using Submodule.span_induction with
  | mem B hb => exact S.high_zero_of_lowRank T B hb.1 hb.2 a ha
  | zero => rw [Matrix.mul_zero, Matrix.zero_mul]
  | add B C _ _ ih jh => rw [Matrix.mul_add, Matrix.add_mul, ih, jh, zero_add]
  | smul x B _ ih => rw [Matrix.mul_smul, Matrix.smul_mul, ih, smul_zero]

theorem mem_lowSpan_iff (T : ℕ) (B : Matrix I J ℚ) (hb : Fixed R B) :
    B ∈ lowSpan R T ↔ ∀ a, T < S.width a → S.left a * B * S.right a = 0 := by
  refine ⟨S.high_zero, fun h => ?_⟩
  obtain ⟨c, he⟩ := S.expand B hb
  rw [he]
  refine Submodule.sum_mem _ fun a _ => ?_
  rcases le_or_gt (S.width a) T with ha | ha
  · exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨S.fixed a, (S.rank_unit_le a).trans ha⟩)
  have hz := h a ha
  rw [he, S.extractRational] at hz
  let i : Fin (S.width a) := ⟨T, ha⟩
  have h0 : c a = 0 := by
    simpa using congrArg (fun X : Matrix (Fin (S.width a)) (Fin (S.width a)) ℚ => X i i) hz
  rw [h0, zero_smul]
  exact Submodule.zero_mem _

end SplitBlocks
end OsculatingCongruences
