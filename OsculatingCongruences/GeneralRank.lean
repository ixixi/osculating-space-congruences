module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Tactic.Ring

/-! Rank certificates over the integers and their behaviour under reduction. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences

open Matrix

variable {I J : Type}

/-- Entrywise inclusion of the ambient lattice. -/
def ratMat (Y : Matrix I J ℤ) : Matrix I J ℚ := Y.map (Int.castRingHom ℚ)

@[simp] theorem ratMat_apply (Y : Matrix I J ℤ) (i : I) (j : J) :
    ratMat Y i j = (Y i j : ℚ) := rfl

@[simp] theorem ratMat_add (Y Z : Matrix I J ℤ) :
    ratMat (Y + Z) = ratMat Y + ratMat Z := by ext; simp

@[simp] theorem ratMat_sub (Y Z : Matrix I J ℤ) :
    ratMat (Y - Z) = ratMat Y - ratMat Z := by ext; simp

@[simp] theorem ratMat_smul (a : ℤ) (Y : Matrix I J ℤ) :
    ratMat (a • Y) = (a : ℚ) • ratMat Y := by ext; simp

theorem commonDenominator {α : Type} [Fintype α] (f : α → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∀ i, ∃ z : ℤ, (z : ℚ) = (D : ℚ) * f i := by
  let D := ∏ i, (f i).den
  refine ⟨D, Finset.prod_pos (fun i _ => (f i).den_pos), fun i => ?_⟩
  obtain ⟨k, hk⟩ := show (f i).den ∣ D from
    Finset.dvd_prod_of_mem (fun j => (f j).den) (Finset.mem_univ i)
  exact ⟨(f i).num * (k : ℤ), by
    rw [hk, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, ← Rat.den_mul_eq_num]
    ring⟩

variable [Fintype I] [Fintype J]

theorem integerMultiple (X : Matrix I J ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∃ Y : Matrix I J ℤ, ratMat Y = (D : ℚ) • X := by
  obtain ⟨D, hD, h⟩ := commonDenominator (fun a : I × J => X a.1 a.2)
  choose g hg using h
  exact ⟨D, hD, of (fun i j => g (i,j)), by ext i j; exact hg (i,j)⟩

section Minors
variable {K : Type} [Field K]

omit [Fintype I] in
theorem selectColumns (A : Matrix I J K) :
    ∃ c : Fin A.rank → J, (A.submatrix id c).rank = A.rank := by
  obtain ⟨κ, c, hc, hs, hi⟩ := exists_linearIndependent' K A.col
  let := Fintype.ofInjective c hc
  have h : Fintype.card κ = A.rank := by
    rw [← finrank_span_eq_card hi, hs, rank_eq_finrank_span_cols]
  let e := (Fintype.equivFinOfCardEq h).symm
  refine ⟨c ∘ e, ?_⟩
  rw [rank_eq_finrank_span_cols]
  change Module.finrank K (Submodule.span K (Set.range ((A.col ∘ c) ∘ e))) = _
  rw [e.surjective.range_comp, hs, ← rank_eq_finrank_span_cols]

theorem existsRankMinor (A : Matrix I J K) :
    ∃ (r : Fin A.rank → I) (c : Fin A.rank → J), (A.submatrix r c).det ≠ 0 := by
  obtain ⟨c, hc⟩ := selectColumns A
  let B := (A.submatrix id c)ᵀ
  have hB : B.rank = A.rank := (rank_transpose _).trans hc
  have hex := selectColumns B
  rw [hB] at hex
  obtain ⟨r, hr⟩ := hex
  refine ⟨r, c, ?_⟩
  have hh : (A.submatrix r c).rank = Fintype.card (Fin A.rank) := by
    rw [Fintype.card_fin, ← rank_transpose]
    exact hr
  exact (isUnit_iff_isUnit_det _ |>.mp
    (mulVec_surjective_iff_isUnit.mp (mulVec_surjective_iff_rank_eq_card.mpr hh))).ne_zero

omit [Fintype I] in
theorem minorLeRank {n : ℕ} (A : Matrix I J K)
    {r : Fin n → I} {c : Fin n → J} (h : (A.submatrix r c).det ≠ 0) : n ≤ A.rank := by
  have hr := rank_submatrix_le A r c
  rwa [rank_of_det_ne_zero h, Fintype.card_fin] at hr

omit [Fintype I] [Fintype J] in
theorem intMinor {n : ℕ} (Y : Matrix I J ℤ) (r : Fin n → I) (c : Fin n → J)
    (R : Type) [CommRing R] :
    ((Y.map (Int.castRingHom R)).submatrix r c).det = ((Y.submatrix r c).det : R) := by
  rw [submatrix_map]
  exact ((Int.castRingHom R).map_det _).symm

theorem integerRankMinor (Y : Matrix I J ℤ) :
    ∃ (r : Fin (ratMat Y).rank → I) (c : Fin (ratMat Y).rank → J),
      (Y.submatrix r c).det ≠ 0 := by
  obtain ⟨r, c, h⟩ := existsRankMinor (ratMat Y)
  change ((Y.map (Int.castRingHom ℚ)).submatrix r c).det ≠ 0 at h
  rw [intMinor] at h
  exact ⟨r, c, by exact_mod_cast h⟩

theorem rank_intCast_le [CharZero K] (Y : Matrix I J ℤ) :
    (Y.map (Int.castRingHom K)).rank ≤ (ratMat Y).rank := by
  obtain ⟨r, c, h⟩ := existsRankMinor (Y.map (Int.castRingHom K))
  rw [intMinor] at h
  refine minorLeRank (ratMat Y) (r := r) (c := c) ?_
  rw [ratMat, intMinor]
  exact_mod_cast h

omit [Fintype I] in
theorem rank_mod_prime {n p : ℕ} (Y : Matrix I J ℤ)
    {r : Fin n → I} {c : Fin n → J}
    (h : ((Y.map (Int.castRingHom (ZMod p))).submatrix r c).det ≠ 0) :
    n ≤ (ratMat Y).rank := by
  rw [intMinor] at h
  refine minorLeRank (ratMat Y) (r := r) (c := c) ?_
  rw [ratMat, intMinor]
  intro hz
  have hz' : (Y.submatrix r c).det = 0 := by exact_mod_cast hz
  exact h (by rw [hz', Int.cast_zero])

theorem goodReduction (Y : Matrix I J ℤ) (n : ℕ) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧
      ∃ (r : Fin (ratMat Y).rank → I) (c : Fin (ratMat Y).rank → J),
        ((Y.map (Int.castRingHom (ZMod p))).submatrix r c).det ≠ 0 := by
  obtain ⟨r, c, h⟩ := integerRankMinor Y
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (n + (Y.submatrix r c).det.natAbs + 1)
  refine ⟨p, hpp, by omega, r, c, ?_⟩
  rw [intMinor, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd]
  intro hd
  have := Nat.le_of_dvd (Int.natAbs_pos.mpr h) hd
  omega

end Minors
end OsculatingCongruences
