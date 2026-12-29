module
public import OsculatingCongruences.ArithmeticBound

/-! Precision of approximation to a diagonal matrix. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Arithmetic
open Matrix Witness Finset

variable {D I A : Type} [Fintype D] [DecidableEq D] {T p r : ℕ} [hp : Fact p.Prime]

/-- The entries with valuation strictly below the requested precision
give a nonsingular minor for every lift. -/
theorem rank_lift {a : D → ℕ} {q : D → ℤ} {B : Matrix D D ℤ_[p]}
    (hq : ∀ i, (q i : ZMod p) ≠ 0)
    (he : B.map (PadicInt.toZModPow (r+1)) =
      (diagonal fun i => (p:ℤ) ^ a i * q i).map (Int.castRingHom (ZMod (p^(r+1))))) :
    (univ.filter fun i => a i ≤ r).card ≤ (B.map (algebraMap ℤ_[p] ℚ_[p])).rank := by
  let S := {i // a i ≤ r}
  let f : S → D := Subtype.val
  have hd (i j : S) : (p:ℤ_[p])^(r+1) ∣
      B (f i) (f j) - (p:ℤ_[p]) ^ a (f i) * (diagonal fun k : S => (q (f k):ℤ_[p])) i j := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
      sub_eq_zero]
    have h := congrArg (fun M => M (f i) (f j)) he
    by_cases hij : i = j
    · subst j
      simpa using h
    · have hn : f i ≠ f j := fun h => hij (Subtype.ext h)
      simpa [diagonal_apply_ne _ hn,diagonal_apply_ne _ hij] using h
  choose R hR using hd
  let C : Matrix S S ℤ_[p] := of fun i j =>
    (diagonal fun k : S => (q (f k):ℤ_[p])) i j + p * (p:ℤ_[p]) ^ (r - a (f i)) * R i j
  have hc : (PadicInt.toZMod (p := p)).mapMatrix C = diagonal fun k : S => (q (f k):ZMod p) := by
    ext i j
    by_cases hij : i = j
    · simp [C,hij]
    · simp [C,diagonal_apply_ne _ hij]
  have hdet : C.det ≠ 0 := by
    intro h
    have h' := congrArg (PadicInt.toZMod (p := p)) h
    rw [RingHom.map_det,hc,det_diagonal,map_zero] at h'
    exact (prod_ne_zero_iff.mpr fun i _ => hq (f i)) h'
  have hb : B.submatrix f f = diagonal (fun i : S => (p:ℤ_[p]) ^ a (f i)) * C := by
    ext i j
    have ha : a (f i) ≤ r := i.property
    simp only [submatrix_apply,diagonal_mul,C,of_apply,mul_add]
    rw [sub_eq_iff_eq_add'.mp (hR i j)]
    rw [show r+1 = a (f i) + (1 + (r-a (f i))) by omega, pow_add,pow_add,pow_one]
    simp only [mul_assoc]
  have hr : ((B.map (algebraMap ℤ_[p] ℚ_[p])).submatrix f f).det ≠ 0 := by
    rw [submatrix_map]
    change ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix (B.submatrix f f)).det ≠ 0
    rw [← RingHom.map_det,PadicInt.algebraMap_apply,Ne,
      PadicInt.coe_eq_zero,hb,det_mul,det_diagonal]
    have hpn : (p : ℤ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
    exact mul_ne_zero (prod_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ hpn) hdet
  have h := rank_submatrix_le (B.map (algebraMap ℤ_[p] ℚ_[p])) f f
  rw [rank_of_det_ne_zero hr,Fintype.card_subtype] at h
  exact h

theorem factor_eq {m a : ℕ} (hm : m ≠ 0) (hd : p^a ∣ m) (hn : ¬ p^(a+1) ∣ m) :
    m.factorization p = a := by
  rw [hp.out.pow_dvd_iff_le_factorization hm] at hd hn
  omega

omit [Fintype D] in
theorem diagonal_rat (d : D → ℤ) :
    ratMat (diagonal d) = diagonal (fun i => (d i:ℚ)) := by
  ext i j
  by_cases h : i = j <;> simp [h]

theorem diagonal_rank {d : D → ℤ} (h : ∀ i, d i ≠ 0) :
    (ratMat (diagonal d)).rank = Fintype.card D := by
  rw [diagonal_rat]
  apply rank_of_det_ne_zero
  rw [det_diagonal]
  exact prod_ne_zero_iff.mpr fun i _ => Int.cast_ne_zero.mpr (h i)

variable [Fintype I] [Fintype A] [DecidableEq A] [DecidableEq I]

omit [Fintype A] [DecidableEq I] in
theorem power_diag {R : Type} [CommSemiring R] (d : A → R) :
    power I (diagonal d) = diagonal fun w : I → A => ∏ i, d (w i) := by
  ext x y
  by_cases he : x = y
  · subst y
    simp [power]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp he
  rw [power,of_apply,diagonal_apply_ne _ he]
  exact prod_eq_zero (mem_univ i) (diagonal_apply_ne _ hi)

omit [Fintype A] [DecidableEq A] [DecidableEq I] in
theorem power_rat {B : Type} (M : Matrix A B ℤ) : ratMat (power I M) = power I (ratMat M) := by
  ext x y
  simp [power]

open Descent

/-- Cutting along permutation-stable levels realizes the exact precision. -/
theorem exact_precision {a : I → A → ℕ} {q : (I → A) → ℤ}
    (hs : ∀ (x : I → A) (σ : Equiv.Perm I), (∑ i, a i ((x ∘ σ) i)) = ∑ i, a i (x i))
    (hq : ∀ (x : I → A) (σ : Equiv.Perm I), q (x ∘ σ) = q x)
    (hu : ∀ i, (q i : ZMod p) ≠ 0)
    (hl : (univ.filter fun x : I → A => (∑ i, a i (x i)) < r).card ≤ T)
    (hr : T < (univ.filter fun x : I → A => (∑ i, a i (x i)) ≤ r).card) :
    (F Orbit T (diagonal fun x : I → A => (p:ℤ)^(∑ i, a i (x i)) * q x)).factorization p = r := by
  let b (x : I → A) := ∑ i, a i (x i)
  let d (x : I → A) := (p:ℤ)^b x * q x
  have hn (x) : d x ≠ 0 := mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero))
    (fun h => hu x (by simp [h]))
  have ht : T < (ratMat (diagonal d)).rank := by
    rw [diagonal_rank hn]
    exact lt_of_lt_of_le hr (card_filter_le _ _)
  apply factor_eq (F_pos Orbit ht).ne'
  · let v (x : I → A) := if b x < r then d x else 0
    apply dvd_F _ (pow_pos hp.out.pos _) ht
    apply integer_approximation (A := diagonal v)
    · rw [fixed_ratMat_iff]
      rintro x y _ _ ⟨σ,rfl,rfl⟩
      by_cases h : x = y
      · subst y
        simp only [diagonal_apply_eq,v,d,b,hs,hq]
      have hh : x ∘ σ ≠ y ∘ σ := fun e => h (funext fun i => by
        simpa using congrFun e (σ.symm i))
      simp [diagonal_apply_ne _ hh,diagonal_apply_ne _ h]
    · rw [diagonal_rat,rank_diagonal,Fintype.card_subtype]
      refine (card_le_card ?_).trans hl
      intro x hx
      rw [mem_filter_univ] at hx ⊢
      by_contra hh
      simp [v,b,hh] at hx
    · intro x y
      by_cases h : x = y
      · subst y
        rw [diagonal_apply_eq,diagonal_apply_eq,Nat.cast_pow]
        by_cases hb : b x < r
        · simp [v,hb]
        have hx : v x = 0 := by simp [v,hb]
        rw [hx,sub_zero]
        exact dvd_mul_of_dvd_left (pow_dvd_pow _ (le_of_not_gt hb)) _
      simp [diagonal_apply_ne _ h]
  · intro hd
    obtain ⟨B,_,hB,he⟩ := (lift_iff_dvd_F ht).mpr hd
    exact hr.not_ge ((rank_lift (a := b) hu he).trans hB)

omit [Fintype A] [DecidableEq A] [DecidableEq I] in
theorem split_exponent {d : A → ℤ} (hd : ∀ i, d i ≠ 0) (p : ℕ) [hp : Fact p.Prime] :
    ∃ q : A → ℤ, (∀ i, d i = (p:ℤ)^((d i).natAbs.factorization p) * q i) ∧
      ∀ i, (q i : ZMod p) ≠ 0 := by
  have he (i) (k : ℕ) := hp.out.pow_dvd_iff_le_factorization (k := k) (Int.natAbs_ne_zero.mpr (hd i))
  have hd' (i) : (p:ℤ)^((d i).natAbs.factorization p) ∣ d i := by
    rw [← Nat.cast_pow,Int.natCast_dvd,he]
  choose q hq using hd'
  refine ⟨q,hq,fun i h => ?_⟩
  have hu := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
  have hm : (p:ℤ)^((d i).natAbs.factorization p+1) ∣ d i := by
    rw [pow_succ]
    exact dvd_trans (mul_dvd_mul_left _ hu) (dvd_of_eq (hq i).symm)
  rw [← Nat.cast_pow,Int.natCast_dvd,he] at hm
  omega

theorem pure_precision {d q : A → ℤ} {a : A → ℕ}
    (he : ∀ i, d i = (p:ℤ)^a i * q i) (hu : ∀ i, (q i : ZMod p) ≠ 0)
    (hl : (univ.filter fun x : I → A => mass a x < r).card ≤ T)
    (hr : T < (univ.filter fun x : I → A => mass a x ≤ r).card) :
    (F Orbit T (power I (diagonal d))).factorization p = r := by
  have h (x : I → A) : ∏ i, d (x i) = (p:ℤ)^(∑ i, a (x i)) * ∏ i, q (x i) := by
    simp [he,prod_mul_distrib,prod_pow_eq_pow_sum]
  rw [power_diag]
  simp_rw [h]
  apply exact_precision (a := fun _ => a) _ _ _ hl hr
  · exact fun x σ => Equiv.sum_comp σ (fun i => a (x i))
  · exact fun x σ => Equiv.prod_comp σ (fun i => q (x i))
  · intro x
    rw [Int.cast_prod]
    exact prod_ne_zero_iff.mpr fun i _ => hu _

end OsculatingCongruences.Arithmetic
