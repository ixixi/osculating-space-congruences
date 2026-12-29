module

public import OsculatingCongruences.GeneralBlocks
public import OsculatingCongruences.GeneralDual

/-! The subspace criterion. Only necessity uses the local annihilator input. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences

open Matrix

variable {I J : Type}

/-- Adding a multiple of the residual prime preserves a good minor. -/
theorem perturbed_minor {p a n : ℕ} [Fact p.Prime] (ha : ¬p ∣ a)
    (X Z : Matrix I J ℤ) {r : Fin n → I} {c : Fin n → J}
    (h : ((X.map (Int.castRingHom (ZMod p))).submatrix r c).det ≠ 0) :
    ((((a : ℤ) • X + (p : ℤ) • Z).map (Int.castRingHom (ZMod p))).submatrix r c).det ≠ 0 := by
  have he : ((((a : ℤ) • X + (p : ℤ) • Z).map (Int.castRingHom (ZMod p))).submatrix r c) =
      (a : ZMod p) • ((X.map (Int.castRingHom (ZMod p))).submatrix r c) := by
    ext i j
    simp
  rw [he, det_smul]
  exact mul_ne_zero (pow_ne_zero _ (mt (ZMod.natCast_eq_zero_iff a p).mp ha)) h

variable [Fintype I] [Fintype J]
variable {R : I → J → I → J → Prop} {T : ℕ} {W L : Submodule ℚ (Matrix I J ℚ)}

omit [Fintype I] in
theorem prime_not_dvd_F {p n : ℕ} [Fact p.Prime] {Y : Matrix I J ℤ} (hn : T < n)
    {r : Fin n → I} {c : Fin n → J}
    (h : ((Y.map (Int.castRingHom (ZMod p))).submatrix r c).det ≠ 0)
    (ha : Admissible R T Y (F R T Y)) : ¬p ∣ F R T Y := by
  intro hd
  have hx := minor_dvd_of_lift (ha p 1 (by simpa using hd)) r c hn
  rw [intMinor, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_dvd] at h
  exact h (by simpa using hx)

theorem integerFullOutside (hfull : ∃ X ∈ W, X.rank = Fintype.card I)
    (hout : ∃ X ∈ W, X ∉ L) :
    ∃ Y : Matrix I J ℤ, ratMat Y ∈ W ∧ (ratMat Y).rank = Fintype.card I ∧ ratMat Y ∉ L := by
  obtain ⟨A, ha, hr⟩ := hfull
  obtain ⟨B, hb, hbo⟩ := hout
  obtain ⟨D, hd, X, hx⟩ := integerMultiple A
  have hd0 : (D : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have hxw : ratMat X ∈ W := by rw [hx]; exact W.smul_mem _ ha
  have hxr : (ratMat X).rank = Fintype.card I := by
    rw [hx, rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hd0), hr]
  by_cases hxl : ratMat X ∈ L
  · obtain ⟨d, hd', Z, hz⟩ := integerMultiple B
    obtain ⟨p, hp, _, r, c, hm⟩ := goodReduction X 0
    let : Fact p.Prime := ⟨hp⟩
    have hm' := perturbed_minor (a := 1) (by simp [hp.not_dvd_one]) X Z hm
    simp only [Nat.cast_one, one_smul] at hm'
    refine ⟨X + (p : ℤ) • Z, ?_, ?_, ?_⟩
    · rw [ratMat_add, ratMat_smul, hz]
      exact W.add_mem hxw (W.smul_mem _ (W.smul_mem _ hb))
    · exact (rank_le_card_height _).antisymm (hxr ▸ rank_mod_prime _ hm')
    · rw [ratMat_add, L.add_mem_iff_right hxl, ratMat_smul, hz, Int.cast_natCast,
        L.smul_mem_iff (Nat.cast_ne_zero.mpr hp.ne_zero),
        L.smul_mem_iff (Nat.cast_ne_zero.mpr hd'.ne')]
      exact hbo
  · exact ⟨X, hxw, hxr, hxl⟩

theorem integerIntersection {T : ℕ}
    (h : ∃ B ∈ W, B ∈ L ∧ T < B.rank) :
    ∃ Y : Matrix I J ℤ, ratMat Y ∈ W ∧ ratMat Y ∈ L ∧ T < (ratMat Y).rank := by
  obtain ⟨B, hw, hl, hr⟩ := h
  obtain ⟨D, hd, Y, hy⟩ := integerMultiple B
  have hd0 : (D : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  refine ⟨Y, ?_⟩
  rw [hy, rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hd0)]
  exact ⟨W.smul_mem _ hw, L.smul_mem _ hl, hr⟩

theorem prime_dvd_G_of_perturbation {B X : Matrix I J ℤ} {p q : ℕ}
    (hb : ratMat B ∈ L)
    (hy : ratMat ((q : ℤ) • B + (p : ℤ) • X) ∉ L) :
    p ∣ G L ((q : ℤ) • B + (p : ℤ) • X) := by
  apply dvd_G hy
  intro C hc
  have h0 : pairing C B = 0 := by
    have hh := hc _ hb
    rw [pairing_ratMat, Int.cast_eq_zero] at hh
    exact hh
  rw [← Int.natCast_dvd]
  refine ⟨pairing C X, ?_⟩
  calc
    _ = (q : ℤ) * pairing C B + (p : ℤ) * pairing C X := by
      simp only [pairing, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    _ = _ := by rw [h0, mul_zero, zero_add]

/-- Each prescribed lower cutoff admits a larger prime dividing G but not F. -/
theorem prime_obstruction (R : I → J → I → J → Prop) (T : ℕ)
    (hfull : ∃ X ∈ W, X.rank = Fintype.card I)
    (hout : ∃ X ∈ W, X ∉ lowSpan R T)
    (hbad : ∃ B ∈ W, B ∈ lowSpan R T ∧ T < B.rank) (D : ℕ) :
    ∃ (p : ℕ) (Y : Matrix I J ℤ), p.Prime ∧ D < p ∧ ratMat Y ∈ W ∧
      (ratMat Y).rank = Fintype.card I ∧ ratMat Y ∉ lowSpan R T ∧
      p ∣ G (lowSpan R T) Y ∧ ¬p ∣ F R T Y := by
  obtain ⟨X, hxw, hxr, hx⟩ := integerFullOutside hfull hout
  obtain ⟨B, hbw, hb, hbr⟩ := integerIntersection hbad
  obtain ⟨q, hq, _, r, c, hm⟩ := goodReduction X 0
  obtain ⟨p, hp, hdp, u, v, hn⟩ := goodReduction B (D + q)
  let : Fact q.Prime := ⟨hq⟩
  let : Fact p.Prime := ⟨hp⟩
  have hq' : ¬q ∣ p := by rw [Nat.prime_dvd_prime_iff_eq hq hp]; omega
  have hp' : ¬p ∣ q := by rw [Nat.prime_dvd_prime_iff_eq hp hq]; omega
  let Y := (q : ℤ) • B + (p : ℤ) • X
  have hyl : ratMat Y ∉ lowSpan R T := by
    rw [show Y = _ from rfl, ratMat_add, ratMat_smul, ratMat_smul,
      (lowSpan R T).add_mem_iff_right ((lowSpan R T).smul_mem _ hb), Int.cast_natCast,
      (lowSpan R T).smul_mem_iff (Nat.cast_ne_zero.mpr hp.ne_zero)]
    exact hx
  have hmd := perturbed_minor hq' X B hm
  rw [add_comm] at hmd
  have hnd := perturbed_minor hp' B X hn
  have hry : T < (ratMat Y).rank := hbr.trans_le (rank_mod_prime Y hnd)
  refine ⟨p, Y, hp, by omega, ?_, ?_, hyl, prime_dvd_G_of_perturbation hb hyl,
    prime_not_dvd_F hbr hnd (F_admissible R hry)⟩
  · rw [show Y = _ from rfl, ratMat_add, ratMat_smul, ratMat_smul]
    exact W.add_mem (W.smul_mem _ hbw) (W.smul_mem _ hxw)
  · exact (rank_le_card_height _).antisymm (hxr ▸ rank_mod_prime Y hmd)

theorem intersection_of_bounded (hw : W ≤ fixedSpace R)
    (hfull : ∃ X ∈ W, X.rank = Fintype.card I)
    (hout : ∃ X ∈ W, X ∉ lowSpan R T) (hl : LocalSpan R T)
    (h : BoundedRatio R T W) : ∀ B ∈ W, B ∈ lowSpan R T → B.rank ≤ T := by
  obtain ⟨D, hd⟩ := h
  intro B hb hb'
  by_contra! hbad
  obtain ⟨p, Y, hp, hdp, hyw, hyr, hyl, hpg, hpf⟩ :=
    prime_obstruction R T hfull hout ⟨B, hb, hb', hbad⟩ D
  have hr := rank_gt_of_outside (hw hyw) hyl
  have hdiv := (hp.coprime_iff_not_dvd.mpr hpf).mul_dvd_of_dvd_of_dvd hpg (F_dvd_G hl hyl hr)
  have hbnd := (Nat.le_of_dvd (G_pos hyl) hdiv).trans (hd Y hyw hyr hyl)
  exact (Nat.mul_lt_mul_of_pos_right hdp (F_pos R hr)).not_ge hbnd

theorem bounded_iff (R : I → J → I → J → Prop) (T : ℕ)
    (W : Submodule ℚ (Matrix I J ℚ)) (hw : W ≤ fixedSpace R)
    (hfull : ∃ X ∈ W, X.rank = Fintype.card I)
    (hout : ∃ X ∈ W, X ∉ lowSpan R T) (hl : LocalSpan R T) :
    BoundedRatio R T W ↔ ∀ B ∈ W, B ∈ lowSpan R T → B.rank ≤ T :=
  ⟨intersection_of_bounded hw hfull hout hl, bounded_of_intersection hw⟩

/-- The criterion from a rational block decomposition of the entire invariant space. -/
theorem bounded_iff_of_blocks (S : SplitBlocks R) (T : ℕ)
    (W : Submodule ℚ (Matrix I J ℚ)) (hw : W ≤ fixedSpace R)
    (hfull : ∃ X ∈ W, X.rank = Fintype.card I)
    (hout : ∃ X ∈ W, X ∉ lowSpan R T) :
    BoundedRatio R T W ↔ ∀ B ∈ W, B ∈ lowSpan R T → B.rank ≤ T :=
  bounded_iff R T W hw hfull hout (S.localSpan T)

end OsculatingCongruences
