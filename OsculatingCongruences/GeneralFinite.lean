module

public import OsculatingCongruences.GeneralProjection

/-! A single integral approximant from the common denominator of a projection. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences

open Matrix

variable {I J : Type}



/-- Given dY − nE in K, with d coprime to n, scale it by an inverse of d modulo n. -/
theorem bezout_approximation {K : Submodule ℚ (Matrix I J ℚ)} {d n : ℕ}
    (hc : d.Coprime n) (Y E : Matrix I J ℤ)
    (h : (d : ℚ) • ratMat Y - (n : ℚ) • ratMat E ∈ K) :
    ∃ A : Matrix I J ℤ, ratMat A ∈ K ∧ ∀ i j, (n : ℤ) ∣ Y i j - A i j := by
  let a := Nat.gcdA d n
  let b := Nat.gcdB d n
  have he : (1 : ℤ) = (d : ℤ) * a + n * b := by
    simpa only [hc.gcd_eq_one, Nat.cast_one] using Nat.gcd_eq_gcd_ab d n
  refine ⟨a • ((d : ℤ) • Y - (n : ℤ) • E), ?_, fun i j => ?_⟩
  · rw [ratMat_smul, ratMat_sub, ratMat_smul, ratMat_smul, Int.cast_natCast, Int.cast_natCast]
    exact K.smul_mem _ h
  · refine ⟨b * Y i j + a * E i j, ?_⟩
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    calc
      _ = ((d : ℤ) * a + n * b) * Y i j - a * (d * Y i j - n * E i j) := by rw [← he, one_mul]
      _ = _ := by ring

variable [Fintype I] [Fintype J]

/-- The denominator D is fixed before Y. No base-change hypothesis is used. -/
theorem uniform_approximation (W L : Submodule ℚ (Matrix I J ℚ)) :
    ∃ D : ℕ, 0 < D ∧ ∀ Y : Matrix I J ℤ, ratMat Y ∈ W → ratMat Y ∉ L →
      ∃ A : Matrix I J ℤ, ratMat A ∈ W ⊓ L ∧
        ∀ i j, ((G L Y / D.gcd (G L Y) : ℕ) : ℤ) ∣ Y i j - A i j := by
  obtain ⟨P, hp, hw⟩ := compatibleProjection W L
  obtain ⟨D, hd, C, hc⟩ := integerCoordinates P
  refine ⟨D, hd, fun Y hy hout => ?_⟩
  let m := G L Y
  let g := D.gcd m
  let d := D / g
  let n := m / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right D (G_pos hout)
  have hd' : g * d = D := Nat.mul_div_cancel' (Nat.gcd_dvd_left D m)
  have hn' : g * n = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right D m)
  have he (i : I) (j : J) : (m : ℤ) ∣ pairing (C i j) Y := by
    rw [Int.natCast_dvd]
    exact G_commonDivisor hout _ (fun B hb => by rw [hc, hp B hb]; simp)
  choose e he' using he
  let E := of e
  have hes : (m : ℚ) • ratMat E = (D : ℚ) • P (ratMat Y) := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, ← hc, pairing_ratMat, he', Int.cast_mul,
      Int.cast_natCast, E, ratMat_apply, of_apply]
  apply bezout_approximation (d := d) (n := n) (Nat.coprime_div_gcd_div_gcd hg) Y E
  rw [← (W ⊓ L).smul_mem_iff (s := (g : ℚ)) (by exact_mod_cast hg.ne'), smul_sub,
    ← mul_smul, ← mul_smul, ← Nat.cast_mul, ← Nat.cast_mul, hd', hn', hes, ← smul_sub]
  exact (W ⊓ L).smul_mem _ (hw _ hy)

variable {R : I → J → I → J → Prop} {T : ℕ} {W : Submodule ℚ (Matrix I J ℚ)}

omit [Fintype I] in
theorem rank_gt_of_outside {B : Matrix I J ℚ} (hb : Fixed R B)
    (hout : B ∉ lowSpan R T) : T < B.rank :=
  lt_of_not_ge fun h => hout (Submodule.subset_span (show Fixed R B ∧ B.rank ≤ T from ⟨hb, h⟩))

theorem uniform_modulus (hw : W ≤ fixedSpace R)
    (h : ∀ B ∈ W, B ∈ lowSpan R T → B.rank ≤ T) :
    ∃ D : ℕ, 0 < D ∧ ∀ Y : Matrix I J ℤ, ratMat Y ∈ W → ratMat Y ∉ lowSpan R T →
      G (lowSpan R T) Y ∣ D * F R T Y := by
  obtain ⟨D, hd, he⟩ := uniform_approximation W (lowSpan R T)
  refine ⟨D, hd, fun Y hy hout => ?_⟩
  obtain ⟨A, ha, hm⟩ := he Y hy hout
  let m := G (lowSpan R T) Y
  have hg : D.gcd m ∣ m := Nat.gcd_dvd_right _ _
  have hn : 0 < m / D.gcd m := Nat.div_pos (Nat.le_of_dvd (G_pos hout) hg)
    (Nat.gcd_pos_of_pos_right D (G_pos hout))
  have hdiv := dvd_F (integer_approximation (hw ha.1) (h _ ha.1 ha.2) hm) hn
    (rank_gt_of_outside (hw hy) hout)
  have hmul := Nat.mul_dvd_mul (Nat.gcd_dvd_left D m) hdiv
  rwa [Nat.mul_div_cancel' hg] at hmul

theorem bounded_of_intersection (hw : W ≤ fixedSpace R)
    (h : ∀ B ∈ W, B ∈ lowSpan R T → B.rank ≤ T) : BoundedRatio R T W := by
  obtain ⟨D, hd, he⟩ := uniform_modulus hw h
  exact ⟨D, fun Y hy _ hout =>
    Nat.le_of_dvd (Nat.mul_pos hd (F_pos R (rank_gt_of_outside (hw hy) hout))) (he Y hy hout)⟩

end OsculatingCongruences
