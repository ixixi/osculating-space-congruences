module
public import OsculatingCongruences.SchurExample

/-! Simultaneous formulas for a family of rectangular Smith diagonals. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Schur
open Matrix Finset Jet Jet.Rect Jet.Multi Jet.Rate Representation Witness Filter Arithmetic

variable {n N T r g c m : ℕ} {β : ShapeIndex n} {t : ℝ}
  {d : Row n → ℤ}

/-- Both exponents depend only on the profile and the two cutoffs. -/
def Exponents (N T : ℕ) (β : ShapeIndex n) (r g : ℕ) : Prop :=
  (univ.filter fun x : Fin N → Row n => Descent.mass β x < r).card ≤ T ∧
  T < (univ.filter fun x : Fin N → Row n => Descent.mass β x ≤ r).card ∧
  IsLeast {z | ∃ a : Label (n+2) N, T < degree N a.rows ∧ cost β a.val = z} g

theorem Exponents.affine (h : Exponents N T β r g) (u v : ℕ) :
    Exponents N T (fun i => u + v * β i) (N*u + v*r) (N*u + v*g) := by
  obtain ⟨hl,hr,⟨a,ha,he⟩,hm⟩ := h
  have hw (x : Fin N → Row n) :
      Descent.mass (fun i => u + v * β i) x = N*u + v*Descent.mass β x := by
    simp [Descent.mass,sum_add_distrib,mul_sum]
  have hs (b : Label (n+2) N) :
      cost (fun i => u + v * β i) b.val = N*u + v*cost β b.val := by
    simp only [cost,add_mul,mul_assoc,sum_add_distrib,← mul_sum,b.property.2,mul_comm u N]
  refine ⟨le_trans (card_le_card ?_) hl,lt_of_lt_of_le hr (card_le_card ?_),
    ⟨a,ha,by rw [hs,he]⟩,?_⟩
  · intro x hx
    simp only [mem_filter_univ,hw,add_lt_add_iff_left] at hx ⊢
    exact lt_of_not_ge fun he' => hx.not_ge (Nat.mul_le_mul_left _ he')
  · intro x hx
    simp only [mem_filter_univ,hw,add_le_add_iff_left] at hx ⊢
    exact Nat.mul_le_mul_left _ hx
  rintro _ ⟨b,hb,rfl⟩
  rw [hs]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (hm ⟨b,hb,rfl⟩)) _

theorem Exponents.unique (h : Exponents N T β r g) {r' g' : ℕ}
    (h' : Exponents N T β r' g') : r = r' ∧ g = g' := by
  have le {i j k l : ℕ} (a : Exponents N T β i k) (b : Exponents N T β j l) : i ≤ j := by
    by_contra! he
    apply b.2.1.not_ge
    refine le_trans (card_le_card ?_) a.1
    intro x hx
    simp only [mem_filter_univ] at hx ⊢
    exact lt_of_le_of_lt hx he
  exact ⟨le_antisymm (le h h') (le h' h), h.2.2.unique h'.2.2⟩

theorem powers_chain (hβ : Monotone β) (hd : ∀ i, (d i).natAbs = c*m^β i) :
    Chain d := by
  intro i j hij
  rw [← Int.natAbs_dvd_natAbs,hd,hd]
  exact Nat.mul_dvd_mul_left _ (Nat.pow_dvd_pow _ (hβ hij))

def powers_diagonal (m : ℕ) (hm : 0 < m) (β : ShapeIndex n) :
    Decomposition (diagonal fun i => (m:ℤ)^β i) (fun i => (m:ℤ)^β i) where
  P := 1
  U := 1
  R := 1
  V := 1
  pu := one_mul _
  up := one_mul _
  rv := one_mul _
  eq := by simp
  nonzero := fun i => pow_ne_zero _ (by positivity)

theorem powers_valuation (hc : 0 < c) (hm : 0 < m) (k p : ℕ) :
    (c^N*m^k).factorization p = N * c.factorization p + m.factorization p * k := by
  rw [Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
    Nat.factorization_pow,Nat.factorization_pow,Finsupp.smul_apply,Finsupp.smul_apply,
    smul_eq_mul,smul_eq_mul,mul_comm k]

theorem powers_eq {x : ℕ} (hx : 0 < x) (hc : 0 < c) (hm : 0 < m) (k : ℕ)
    (h : ∀ p : ℕ, ∀ [Fact p.Prime],
      x.factorization p = N * c.factorization p + m.factorization p * k) :
    x = c^N*m^k := by
  apply Nat.eq_of_factorization_eq hx.ne' (by positivity)
  intro p
  by_cases hp : p.Prime
  · have := Fact.mk hp
    rw [powers_valuation hc hm,h p]
  rw [Nat.factorization_eq_zero_of_not_prime _ hp,Nat.factorization_eq_zero_of_not_prime _ hp]

namespace SpechtTheorem
variable (H : SpechtTheorem (n+2))
include H

theorem exponents (hβ : Monotone β) (ht : ∃ a : Label (n+2) N, T < degree N a.rows) :
    ∃ r g, r ≤ g ∧ Exponents N T β r g := by
  let d (i : Row n) := (2:ℤ)^β i
  have hd (i) : (d i).natAbs = 1 * 2^β i := by simp [d]
  have h := H.smith_fixed (powers_diagonal 2 (by decide) β) (powers_chain hβ hd) ht 2
  have hv : (fun i => (d i).natAbs.factorization 2) = β := by
    ext i
    rw [hd,one_mul,Nat.factorization_pow_self Nat.prime_two]
  rw [show (fun i => (((2:ℕ):ℤ)^β i).natAbs.factorization 2) = β from hv] at h
  obtain ⟨ho,hstat⟩ := h
  have hf := (fixed_ratMat_iff _).mpr (power_fixed (Fin N) (diagonal d))
  have hdiv := Descent.divisibility hf ho
  have hp := F_pos Orbit (rank_gt_of_outside hf ho)
  exact ⟨_,_,(Nat.factorization_le_iff_dvd hp.ne' (G_pos ho).ne').mpr hdiv 2,hstat⟩

theorem smith_powers (hβ : Monotone β) (ht : ∃ a : Label (n+2) N, T < degree N a.rows) :
    ∃ r g, r ≤ g ∧ Exponents N T β r g ∧
      ∀ c m : ℕ, 0 < c → 0 < m →
        ∀ {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
          {X : Matrix A B ℤ} {d : Row n → ℤ}, Decomposition X d →
          (∀ i, (d i).natAbs = c*m^β i) →
          let Y := power (Fin N) X
          ratMat Y ∉ lowSpan Orbit T ∧ F Orbit T Y = c^N*m^r ∧
          G (lowSpan Orbit T) Y = c^N*m^g ∧ G (lowSpan Orbit T) Y / F Orbit T Y = m^(g-r) := by
  obtain ⟨r,g,hr,hstat⟩ := H.exponents hβ ht
  refine ⟨r,g,hr,hstat,?_⟩
  intro c m hc hm A B _ _ _ X d h hd Y
  have hs (p : ℕ) [Fact p.Prime] := H.smith_fixed h (powers_chain hβ hd) ht p
  have he (p : ℕ) [Fact p.Prime] :
      (F Orbit T Y).factorization p = N*c.factorization p + m.factorization p*r ∧
      (G (lowSpan Orbit T) Y).factorization p = N*c.factorization p + m.factorization p*g := by
    have h' := hs p
    have hv : (fun i => (d i).natAbs.factorization p) =
        fun i => c.factorization p + m.factorization p * β i := by
      ext i
      rw [hd]
      simpa using powers_valuation (N := 1) hc hm (β i) p
    rw [hv] at h'
    exact Exponents.unique h'.2 (hstat.affine _ _)
  have ho : ratMat Y ∉ lowSpan Orbit T := (hs 2).1
  have hp : 0 < F Orbit T Y :=
    F_pos Orbit (rank_gt_of_outside ((fixed_ratMat_iff _).mpr (power_fixed _ _)) ho)
  have hf := powers_eq (N := N) hp hc hm r (fun p _ => (he p).1)
  have hg := powers_eq (N := N) (G_pos ho) hc hm g (fun p _ => (he p).2)
  refine ⟨ho,hf,hg,Nat.div_eq_of_eq_mul_right hp ?_⟩
  rw [hf,hg,mul_assoc,← pow_add,Nat.add_sub_of_le hr]

end SpechtTheorem

def CommonGap (n N T e : ℕ) : Prop :=
  ∀ c m : ℕ, 0 < c → 0 < m →
    ∀ {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
      {X : Matrix A B ℤ} {d : Row n → ℤ}, Decomposition X d →
      (∀ i, (d i).natAbs = c*m^heightCost n 1 i) →
      let Y := power (Fin N) X
      ratMat Y ∉ lowSpan Orbit T ∧ G (lowSpan Orbit T) Y / F Orbit T Y = m^e

theorem CommonGap.prime {e : ℕ} (h : CommonGap n N T e) : ExactGap n N T e := by
  intro p a hp
  have hm : 0 < p^a := pow_pos hp.out.pos _
  have hd : heightMatrix n p a = diagonal (fun i => ((p^a:ℕ):ℤ)^heightCost n 1 i) := by
    unfold heightMatrix
    congr 1
    ext i
    simp only [heightCost]
    split <;> simp
  rw [hd]
  obtain ⟨ho,hq⟩ := h 1 _ (by decide) hm (powers_diagonal _ hm (heightCost n 1))
    (fun i => by simp)
  rw [← pow_mul] at hq
  exact ⟨ho,hq,by rw [hq,Nat.factorization_pow_self hp.out]⟩

theorem height_mono (n : ℕ) : Monotone (heightCost n 1) := by
  intro i j hij
  by_cases h : j = 0
  · subst j
    rw [le_antisymm hij (Fin.zero_le i)]
  simp [heightCost,h]
  split <;> decide

theorem SpechtTheorem.common_gap (H : SpechtTheorem (n+2)) {e : ℕ}
    (ht : ∃ a : Label (n+2) N, T < degree N a.rows)
    (hg : ExactGap n N T e) : CommonGap n N T e := by
  obtain ⟨r,g,_,_,h⟩ := H.smith_powers (height_mono n) ht
  have hx : CommonGap n N T (g-r) := by
    intro c m hc hm A B _ _ _ X d hX hd
    obtain ⟨ho,_,_,hq⟩ := h c m hc hm hX hd
    exact ⟨ho,hq⟩
  have he : g-r = e := by
    have h2 := (hx.prime 2 1).2.2.symm.trans (hg 2 1).2.2
    simpa using h2
  rwa [← he]

open Real in
theorem SpechtTheorem.gap_powers (H : SpechtTheorem (n+2))
    (ht : 0 < t) (ht' : t < log ((n+2:ℕ):ℝ)) :
    ∃ ρ θ : ℝ, 0 < ρ ∧ ρ < 1 ∧ θ = log (((n:ℝ)+1)*(1-ρ)/ρ) ∧ 0 < θ ∧
    t = -(1-ρ)*log (1-ρ)-ρ*log ρ+ρ*log ((n:ℝ)+1) ∧
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, (∃ a : Label (n+2) N, cutoffT t N < degree N a.rows) ∧
      ∃ e : ℕ, |(e:ℝ) - gapCoeff n θ * log N| ≤ C ∧
        CommonGap n N (cutoffT t N) e ∧ ExactGap n N (cutoffT t N) e := by
  obtain ⟨ρ,θ,h1,h2,h3,h4,h5,C,h⟩ := H.gap ht ht'
  obtain ⟨_,_,_,_,_,D,hD⟩ := Jet.Cost.height_law n ht ht'
  refine ⟨ρ,θ,h1,h2,h3,h4,h5,C,?_⟩
  filter_upwards [h,hD] with N hN hN'
  obtain ⟨e,he,hg⟩ := hN
  obtain ⟨v,hv,hs,hh,_⟩ := hN'
  let a : Label (n+2) N := ⟨v,hv,hs⟩
  have hhigh : ∃ b : Label (n+2) N, cutoffT t N < degree N b.rows := by
    refine ⟨a,?_⟩
    have hf := H.hook _ (shift_valid hv hs)
    change cutoffT t N < degree N (shifted v)
    rw [cutoffT,Nat.floor_lt (exp_pos _).le,← lt_log_iff_exp_lt (Nat.cast_pos.mpr hf.1),hf.2]
    exact hh
  exact ⟨hhigh,e,he,H.common_gap hhigh hg,hg⟩

theorem SpechtTheorem.powers_ten (H : SpechtTheorem 3) (hc : 0 < c) (hm : 0 < m)
    {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
    {X : Matrix A B ℤ} {d : Row 1 → ℤ} (hX : Decomposition X d)
    (hd : ∀ i, (d i).natAbs = c*m^heightCost 1 1 i) :
    let Y := power (Fin 10) X
    ratMat Y ∉ lowSpan Orbit 75 ∧ F Orbit 75 Y = c^10*m^2 ∧
    G (lowSpan Orbit 75) Y = c^10*m^3 ∧ G (lowSpan Orbit 75) Y / F Orbit 75 Y = m := by
  have hhigh : ∃ a : Label 3 10, 75 < degree 10 a.rows := by
    have ha : Antitone (![7,2,1] : Fin 3 → ℕ) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> first | decide | exact absurd hij (by decide)
    exact ⟨⟨![7,2,1],ha,by decide⟩,by change 75 < degree 10 (shifted (![7,2,1] : ShapeIndex 1)); decide⟩
  obtain ⟨r,g,_,_,h⟩ := H.smith_powers (height_mono 1) hhigh
  have hp := h 1 2 (by decide) (by decide) (powers_diagonal 2 (by decide) (heightCost 1 1))
    (fun i => by simp)
  have h2 := H.height_ten 2 1
  have hr : r = 2 := (Nat.pow_right_inj (by decide : 1 < 2)).mp
    (by simpa [heightMatrix] using hp.2.1.symm.trans h2.2.1)
  have hg : g = 3 := (Nat.pow_right_inj (by decide : 1 < 2)).mp
    (by simpa [heightMatrix] using hp.2.2.1.symm.trans h2.2.2.1)
  simpa [hr,hg] using h c m hc hm hX hd

end OsculatingCongruences.Schur
