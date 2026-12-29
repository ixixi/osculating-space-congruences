module
public import OsculatingCongruences.Jet
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

/-! A finite hook comparison. No asymptotic spacing estimate is used. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Jet.Hook

open Real

def corr (H : ℝ) (n : ℕ) := 2*H*log n.factorial - (n : ℝ)^2
def slopeAt (H : ℝ) (n : ℕ) := 2*H*log ((n : ℝ)+1) - (2*n+1)

theorem increment (H : ℝ) (n : ℕ) : corr H (n+1) - corr H n = slopeAt H n := by
  have h : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  unfold corr slopeAt
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      log_mul (by positivity) h.ne']
  ring

theorem slope_step (H : ℝ) (n : ℕ) (hn : (n : ℝ)+2 ≤ H) :
    slopeAt H n ≤ slopeAt H (n+1) := by
  have hn' : 0 < (n : ℝ)+2 := by positivity
  have h := log_le_sub_one_of_pos (x := ((n : ℝ)+1)/(n+2)) (by positivity)
  rw [log_div (by positivity) hn'.ne'] at h
  have h' : 1 ≤ ((n : ℝ)+2) * (log (n+2) - log (n+1)) := by
    field_simp at h
    linarith
  have hlog := log_le_log (x := (n : ℝ)+1) (y := n+2) (by positivity) (by linarith)
  have h'' := mul_le_mul_of_nonneg_right hn (sub_nonneg.mpr hlog)
  unfold slopeAt
  rw [Nat.cast_succ, show (n : ℝ) + 1 + 1 = n+2 by ring]
  linarith

theorem slope_mono {H : ℝ} {a b : ℕ} (hab : a ≤ b) (hb : (b : ℝ)+1 ≤ H) :
    slopeAt H a ≤ slopeAt H b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    rw [Nat.cast_succ] at hb
    exact (ih (by linarith)).trans (slope_step H b (by linarith))

theorem tangent {H : ℝ} {a b : ℕ} (ha : (a : ℝ)+1 ≤ H) (hb : (b : ℝ)+1 ≤ H) :
    slopeAt H b * ((a : ℝ)-b) ≤ corr H a - corr H b := by
  rcases le_total b a with he|he
  · induction a, he using Nat.le_induction with
    | base => simp
    | succ a h ih =>
      have h' : (a : ℝ)+1 ≤ H := by rw [Nat.cast_succ] at ha; linarith
      rw [Nat.cast_succ]
      linarith [ih h', slope_mono h h', increment H a]
  · induction he using Nat.decreasingInduction with
    | self => simp
    | of_succ a h ih =>
      have h' : (↑(a+1 : ℕ) : ℝ)+1 ≤ H :=
        (add_le_add_left (Nat.cast_le.mpr h : (↑(a+1 : ℕ) : ℝ) ≤ b) _).trans hb
      specialize ih h'
      rw [Nat.cast_succ] at ih
      linarith [slope_mono h.le hb, increment H a]

theorem loss {D x y s : ℝ} (hd : 1 < D) (hx : D ≤ x) (hy : 1 ≤ y)
    (hs : 0 ≤ s) (hxy : x - y ≤ s) :
    log x - log y ≤ log D / (D-1) * s := by
  have h1 : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := by simp
  have hxp : x ∈ Set.Ioi (0 : ℝ) := by rw [Set.mem_Ioi]; linarith
  have hlog := div_nonneg (log_nonneg hd.le) (sub_nonneg.mpr hd.le)
  by_cases h : y < x
  · have hc := strictConcaveOn_log_Ioi.concaveOn
    have h2 := hc.antitoneOn_slope_lt hxp (show (1 : ℝ) ∈ {z ∈ Set.Ioi 0 | z < x}
      from ⟨h1, hd.trans_le hx⟩) ⟨lt_of_lt_of_le zero_lt_one hy, h⟩ hy
    have h3 := hc.antitoneOn_slope_gt h1 (show D ∈ {z ∈ Set.Ioi 0 | 1 < z}
      from ⟨lt_trans zero_lt_one hd, hd⟩) ⟨hxp, hd.trans_le hx⟩ hx
    rw [slope_comm log x y, slope_comm log x 1] at h2
    have h4 := h2.trans h3
    rw [slope_def_field, slope_def_field, log_one, sub_zero] at h4
    exact ((div_le_iff₀ (sub_pos.mpr h)).mp h4).trans (mul_le_mul_of_nonneg_left hxy hlog)
  · exact (sub_nonpos.mpr (log_le_log hxp (le_of_not_gt h))).trans (mul_nonneg hlog hs)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p q : ι}
  {l m : ι → ℕ} {a b : ι → ℤ}
  {H D R : ℝ}

def distance (p q : ι) (l m : ι → ℕ) : ℝ := (l p : ℝ) - m p + (m q - l q)

theorem weighted (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hm : Moves p q a b (fun i => ↑(l i)) (fun i => ↑(m i)))
    (w : ι → ℝ) (hhi : ∀ i, w i ≤ w p) (hlo : ∀ i, w q ≤ w i) :
    0 ≤ ∑ i, w i * ((l i : ℝ) - m i) := by
  have ht (i : ι) : (l i : ℝ) - m i =
      (if i = p then ∑ j, (a j : ℝ) else 0) - a i + b i -
      (if i = q then ∑ j, (b j : ℝ) else 0) := by
    have he := congrArg (Int.cast (R := ℝ)) (hm i)
    push_cast at he
    linarith
  simp_rw [ht, mul_sub, mul_add, mul_sub, mul_ite, mul_zero]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
  have h1 : ∑ i, w i * (a i : ℝ) ≤ ∑ i, w p * (a i : ℝ) :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hhi i) (by exact_mod_cast ha i))
  have h2 : ∑ i, w q * (b i : ℝ) ≤ ∑ i, w i * (b i : ℝ) :=
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hlo i) (by exact_mod_cast hb i))
  linarith

def inward (p q : ι) (l : ι → ℕ) (R : ℝ) (i : ι) : ℝ :=
  l i - (if i = p then R else 0) + (if i = q then R else 0)

theorem factorial_gain (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hm : Moves p q a b (fun i => ↑(l i)) (fun i => ↑(m i)))
    (hl : ∀ i, (l i : ℝ)+1 ≤ H) (hm' : ∀ i, (m i : ℝ)+1 ≤ H)
    (hedge : ∀ i, inward p q l R q ≤ inward p q l R i ∧ inward p q l R i ≤ inward p q l R p)
    (hord : ∀ i, m q ≤ m i ∧ m i ≤ m p) :
    R * distance p q l m ≤ 2 * H * ((∑ i, log (l i).factorial) - ∑ i, log (m i).factorial) := by
  have hw := weighted ha hb hm (fun i => slopeAt H (m i))
    (fun i => slope_mono (hord i).2 (hm' p)) (fun i => slope_mono (hord i).1 (hm' i))
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => tangent (hl i) (hm' i))
  have hc := hw.trans ht
  have hx := weighted ha hb hm (inward p q l R) (fun i => (hedge i).2) (fun i => (hedge i).1)
  have hy := weighted ha hb hm (fun i => (m i : ℝ))
    (fun i => Nat.cast_le.mpr (hord i).2) (fun i => Nat.cast_le.mpr (hord i).1)
  have hz : R * distance p q l m ≤ ∑ i, ((l i : ℝ)^2 - (m i : ℝ)^2) := by
    have hpt (i : ι) : ((l i : ℝ)^2 - (m i : ℝ)^2) =
        inward p q l R i * ((l i : ℝ) - m i) + m i * ((l i : ℝ) - m i) +
        (if i = p then R * ((l i : ℝ) - m i) else 0) -
        (if i = q then R * ((l i : ℝ) - m i) else 0) := by
      unfold inward
      split_ifs <;> ring
    simp_rw [hpt]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, distance]
    linarith
  simp only [corr, Finset.sum_sub_distrib, ← Finset.mul_sum] at hc hz
  linarith

def logHook (pairs : Finset (ι × ι)) (u : ι → ℕ) : ℝ :=
  (∑ z ∈ pairs, log ((u z.1 : ℝ) - u z.2)) - ∑ i, log (u i).factorial

theorem comparison (pairs : Finset (ι × ι)) (hpq : p ≠ q)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hm : Moves p q a b (fun i => ↑(l i)) (fun i => ↑(m i)))
    (hl : ∀ i, (l i : ℝ)+1 ≤ H) (hm' : ∀ i, (m i : ℝ)+1 ≤ H)
    (hedge : ∀ i, inward p q l R q ≤ inward p q l R i ∧ inward p q l R i ≤ inward p q l R p)
    (hord : ∀ i, m q ≤ m i ∧ m i ≤ m p)
    (hd : 1 < D)
    (hsep : ∀ z ∈ pairs, D ≤ (l z.1 : ℝ) - l z.2)
    (hsorted : ∀ z ∈ pairs, 1 ≤ (m z.1 : ℝ) - m z.2)
    (hsize : 4 * H * pairs.card * (log D / (D-1)) ≤ R) :
    logHook pairs l ≤ logHook pairs m := by
  have hH : 0 < 2 * H := by linarith [hl p, Nat.cast_nonneg (α := ℝ) (l p)]
  have hgain := factorial_gain ha hb hm hl hm' hedge hord
  obtain ⟨hx, hy, hsum, _⟩ := movement hpq ha hb hm
  have hS : 0 ≤ distance p q l m := by
    unfold distance
    exact_mod_cast add_nonneg hx hy
  have hv (z : ι × ι) (hz : z ∈ pairs) :
      log ((l z.1 : ℝ) - l z.2) - log ((m z.1 : ℝ) - m z.2) ≤
        log D / (D-1) * (2 * distance p q l m) := by
    apply loss hd (hsep z hz) (hsorted z hz) (by positivity)
    have hi : z.1 ≠ z.2 := by
      have h := hsep z hz
      intro he
      rw [he] at h
      linarith
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun i => |(m i : ℤ) - l i|) (Finset.subset_univ {z.1, z.2})
      (fun i _ _ => abs_nonneg _)
    rw [Finset.sum_pair hi] at hle
    have hle' := hle.trans hsum
    have hdiff : |(m z.1 : ℝ)-l z.1| + |(m z.2 : ℝ)-l z.2| ≤ 2 * distance p q l m := by
      unfold distance
      exact_mod_cast hle'
    linarith [le_abs_self ((m z.2 : ℝ)-l z.2), neg_le_abs ((m z.1 : ℝ)-l z.1)]
  have htotal := Finset.sum_le_sum hv
  rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_sub_distrib] at htotal
  have hfinal := (mul_le_mul_of_nonneg_right hsize hS).trans hgain
  unfold logHook
  apply le_of_mul_le_mul_left _ hH
  linarith [mul_le_mul_of_nonneg_left htotal hH.le]

end OsculatingCongruences.Jet.Hook
