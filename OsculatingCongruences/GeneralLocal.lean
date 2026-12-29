module

public import OsculatingCongruences.GeneralRank

/-! The two moduli on a space of invariant matrices. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences

open Matrix

variable {I J : Type}

/-- The relation may identify the entries along each simultaneous permutation orbit. -/
def Fixed (R : I → J → I → J → Prop) {K : Type} (A : Matrix I J K) : Prop :=
  ∀ i j k l, R i j k l → A i j = A k l

def fixedSpace (R : I → J → I → J → Prop) : Submodule ℚ (Matrix I J ℚ) where
  carrier := {A | Fixed R A}
  zero_mem' := by intro i j k l h; rfl
  add_mem' := by
    intro A B ha hb i j k l h
    simp only [Matrix.add_apply, ha i j k l h, hb i j k l h]
  smul_mem' := by
    intro a A ha i j k l h
    simp only [Matrix.smul_apply, ha i j k l h]

variable [Fintype I] [Fintype J]

def lowSpan (R : I → J → I → J → Prop) (T : ℕ) : Submodule ℚ (Matrix I J ℚ) :=
  Submodule.span ℚ {B | Fixed R B ∧ B.rank ≤ T}

/-- No orbit-size factors are used. A coefficient may be assigned to a single
representative of each orbit. -/
def pairing {K : Type} [CommRing K] (C : Matrix I J ℤ) (Y : Matrix I J K) : K :=
  ∑ i, ∑ j, (C i j : K) * Y i j

def Annihilates (L : Submodule ℚ (Matrix I J ℚ)) (C : Matrix I J ℤ) : Prop :=
  ∀ B ∈ L, pairing C B = 0

def CommonDivisor (L : Submodule ℚ (Matrix I J ℚ)) (Y : Matrix I J ℤ) (m : ℕ) : Prop :=
  ∀ C, Annihilates L C → m ∣ (pairing C Y).natAbs

/-- The gcd, used outside the rational span. -/
def G (L : Submodule ℚ (Matrix I J ℚ)) (Y : Matrix I J ℤ) : ℕ :=
  sSup {m : ℕ | CommonDivisor L Y m}

/-- One local lift at precision p^k. -/
def LocalLift (R : I → J → I → J → Prop) (T : ℕ) (Y : Matrix I J ℤ)
    (p : ℕ) [Fact p.Prime] (k : ℕ) : Prop :=
  ∃ B : Matrix I J ℤ_[p], Fixed R B ∧
    (B.map (algebraMap ℤ_[p] ℚ_[p])).rank ≤ T ∧
    B.map (PadicInt.toZModPow k) = Y.map (Int.castRingHom (ZMod (p ^ k)))

def Admissible (R : I → J → I → J → Prop) (T : ℕ) (Y : Matrix I J ℤ) (m : ℕ) : Prop :=
  ∀ p : ℕ, [_hp : Fact p.Prime] → ∀ k : ℕ, p ^ k ∣ m → LocalLift R T Y p k

/-- Largest modulus admitting all the prime-power lifts separately. -/
def F (R : I → J → I → J → Prop) (T : ℕ) (Y : Matrix I J ℤ) : ℕ :=
  sSup {m : ℕ | Admissible R T Y m}

/-- The scalar-extension input, in annihilator form. -/
def LocalSpan (R : I → J → I → J → Prop) (T : ℕ) : Prop :=
  ∀ p : ℕ, [_hp : Fact p.Prime] → ∀ B : Matrix I J ℤ_[p], Fixed R B →
    (B.map (algebraMap ℤ_[p] ℚ_[p])).rank ≤ T →
    ∀ C, Annihilates (lowSpan R T) C → pairing C B = 0

/-- Integral bounds suffice. Cross multiplication avoids rounding the quotient. -/
def BoundedRatio (R : I → J → I → J → Prop) (T : ℕ) (W : Submodule ℚ (Matrix I J ℚ)) : Prop :=
  ∃ D : ℕ, ∀ Y : Matrix I J ℤ, ratMat Y ∈ W → (ratMat Y).rank = Fintype.card I →
    ratMat Y ∉ lowSpan R T → G (lowSpan R T) Y ≤ D * F R T Y

variable {R : I → J → I → J → Prop} {T : ℕ} {Y : Matrix I J ℤ}

theorem pairing_map {K K' : Type} [CommRing K] [CommRing K']
    (C : Matrix I J ℤ) (A : Matrix I J K) (f : K →+* K') :
    f (pairing C A) = pairing C (A.map f) := by
  simp [pairing]

theorem integer_approximation {A : Matrix I J ℤ} (ha : Fixed R (ratMat A))
    (hr : (ratMat A).rank ≤ T) {m : ℕ} (hm : ∀ i j, (m : ℤ) ∣ Y i j - A i j) :
    Admissible R T Y m := by
  intro p hp k hk
  refine ⟨A.map (Int.castRingHom ℤ_[p]), ?_, ?_, ?_⟩
  · intro i j a b h
    have h' := ha i j a b h
    simp only [ratMat_apply, Int.cast_inj] at h'
    simp [h']
  · have he : (A.map (Int.castRingHom ℤ_[p])).map (algebraMap ℤ_[p] ℚ_[p]) =
        A.map (Int.castRingHom ℚ_[p]) := by ext; simp
    rw [he]
    exact (rank_intCast_le A).trans hr
  · ext i j
    have hd : ((p ^ k : ℕ) : ℤ) ∣ Y i j - A i j :=
      dvd_trans (Int.natCast_dvd_natCast.mpr hk) (hm i j)
    have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
    simpa [sub_eq_zero] using (sub_eq_zero.mp (by rw [← Int.cast_sub]; exact he) :
      (Y i j : ZMod (p ^ k)) = (A i j : ZMod (p ^ k))).symm

theorem one_admissible (R : I → J → I → J → Prop) (T : ℕ) (Y : Matrix I J ℤ) :
    Admissible R T Y 1 := by
  apply integer_approximation (A := 0)
  · intro i j k l h; rfl
  · rw [show ratMat (0 : Matrix I J ℤ) = 0 by ext; simp, rank_zero]
    exact Nat.zero_le _
  · simp

omit [Fintype I] in
theorem minor_dvd_of_lift {p k n : ℕ} [Fact p.Prime] (hl : LocalLift R T Y p k)
    (r : Fin n → I) (c : Fin n → J) (ht : T < n) :
    (p ^ k : ℕ) ∣ (Y.submatrix r c).det.natAbs := by
  obtain ⟨B, _, hr, he⟩ := hl
  have hd : (((B.map (algebraMap ℤ_[p] ℚ_[p])).submatrix r c).det) = 0 :=
    by_contra fun h => (ht.not_ge ((minorLeRank _ h).trans hr))
  have hdz : (B.submatrix r c).det = 0 := by
    apply PadicInt.coe_eq_zero.mp
    rw [← PadicInt.algebraMap_apply, RingHom.map_det]
    rw [submatrix_map] at hd
    exact hd
  rw [← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← intMinor, ← he, submatrix_map]
  change (PadicInt.toZModPow k |>.mapMatrix (B.submatrix r c)).det = 0
  rw [← RingHom.map_det, hdz, map_zero]

theorem admissible_bounded (R : I → J → I → J → Prop) (hr : T < (ratMat Y).rank) :
    BddAbove {n : ℕ | Admissible R T Y n} := by
  obtain ⟨r, c, h⟩ := integerRankMinor Y
  refine ⟨(Y.submatrix r c).det.natAbs, fun n hn => Nat.le_of_dvd (Int.natAbs_pos.mpr h) ?_⟩
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hk
  let : Fact p.Prime := ⟨hp⟩
  exact minor_dvd_of_lift (hn p k hk) r c hr

theorem F_admissible (R : I → J → I → J → Prop) (hr : T < (ratMat Y).rank) :
    Admissible R T Y (F R T Y) :=
  Nat.sSup_mem (s := {n : ℕ | Admissible R T Y n})
    ⟨1, one_admissible R T Y⟩ (admissible_bounded R hr)

theorem le_F {n : ℕ} (hn : Admissible R T Y n) (hr : T < (ratMat Y).rank) :
    n ≤ F R T Y := le_csSup (admissible_bounded R hr) hn

theorem F_pos (R : I → J → I → J → Prop) (hr : T < (ratMat Y).rank) : 0 < F R T Y :=
  le_F (one_admissible R T Y) hr

theorem lift_dvd_of_localSpan (hl : LocalSpan R T) {p k : ℕ} [Fact p.Prime]
    (ha : LocalLift R T Y p k) : CommonDivisor (lowSpan R T) Y (p ^ k) := by
  obtain ⟨B, hb, hr, he⟩ := ha
  intro C hc
  rw [← Int.natCast_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change Int.castRingHom _ (pairing C Y) = 0
  rw [pairing_map, ← he, ← pairing_map, hl p B hb hr C hc, map_zero]

theorem F_commonDivisor (hl : LocalSpan R T) (hr : T < (ratMat Y).rank) :
    CommonDivisor (lowSpan R T) Y (F R T Y) := by
  intro C hc
  rw [Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp hk
  let : Fact p.Prime := ⟨hp⟩
  exact lift_dvd_of_localSpan hl (F_admissible R hr p k hk) C hc


theorem dvd_F {n : ℕ} (hn : Admissible R T Y n) (hn0 : 0 < n) (hr : T < (ratMat Y).rank) :
    n ∣ F R T Y := by
  have hf := F_pos R hr
  have hl : Admissible R T Y (n.lcm (F R T Y)) := by
    intro p hp k hk
    rw [hp.out.pow_dvd_iff_le_factorization (Nat.lcm_pos hn0 hf).ne',
      Nat.factorization_lcm hn0.ne' hf.ne', Finsupp.sup_apply, le_sup_iff,
      ← hp.out.pow_dvd_iff_le_factorization hn0.ne',
      ← hp.out.pow_dvd_iff_le_factorization hf.ne'] at hk
    exact hk.elim (hn p k) (F_admissible R hr p k)
  have he := (le_F hl hr).antisymm (Nat.le_of_dvd (Nat.lcm_pos hn0 hf) (Nat.dvd_lcm_right _ _))
  exact he ▸ Nat.dvd_lcm_left _ _

omit [Fintype I] in
theorem lift_mono {p m n : ℕ} [Fact p.Prime] (hl : LocalLift R T Y p n) (hm : m ≤ n) :
    LocalLift R T Y p m := by
  obtain ⟨B, hb, hr, he⟩ := hl
  refine ⟨B, hb, hr, ?_⟩
  ext i j
  have he' : PadicInt.toZModPow n (B i j) = (Y i j : ZMod (p ^ n)) :=
    congrArg (fun X : Matrix I J (ZMod (p ^ n)) => X i j) he
  change PadicInt.toZModPow m (B i j) = (Y i j : ZMod (p ^ m))
  rw [← PadicInt.cast_toZModPow m n hm, he', ZMod.cast_intCast (Nat.pow_dvd_pow p hm)]

theorem lift_iff_dvd_F {p k : ℕ} [hp : Fact p.Prime] (hr : T < (ratMat Y).rank) :
    LocalLift R T Y p k ↔ p ^ k ∣ F R T Y := by
  refine ⟨fun h => dvd_F ?_ (pow_pos hp.out.pos k) hr, F_admissible R hr p k⟩
  intro q hq j hj
  by_cases hz : j = 0
  · exact one_admissible R T Y q j (by simp [hz])
  have hd : q ∣ p ^ k := dvd_trans (dvd_pow_self q hz) hj
  have he := (Nat.prime_dvd_prime_iff_eq hq.out hp.out).mp (hq.out.dvd_of_dvd_pow hd)
  subst q
  exact lift_mono h ((Nat.pow_le_pow_iff_right hp.out.one_lt).mp
    (Nat.le_of_dvd (pow_pos hp.out.pos k) hj))

theorem localMaximum {p : ℕ} [hp : Fact p.Prime] (hr : T < (ratMat Y).rank)
    (k : ℕ) : LocalLift R T Y p k ↔ k ≤ (F R T Y).factorization p := by
  rw [lift_iff_dvd_F hr, hp.out.pow_dvd_iff_le_factorization (F_pos R hr).ne']

theorem F_product (R : I → J → I → J → Prop) (hr : T < (ratMat Y).rank) :
    F R T Y = ∏ p ∈ (F R T Y).primeFactors, p ^ (F R T Y).factorization p :=
  Nat.prod_primeFactors_pow_factorization (F_pos R hr).ne'

end OsculatingCongruences
