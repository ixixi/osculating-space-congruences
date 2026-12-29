module

public import OsculatingCongruences.JetHook

/-! A finite improvement of the hook quotient by separating two interior rows. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Jet.Shape

open Real

variable {d : ℕ} {i j : Fin d} {u : Fin d → ℕ} {C D : ℝ}

def pairs (d : ℕ) : Finset (Fin d × Fin d) :=
  Finset.univ.filter fun z => z.1 < z.2

def Maximal (p q : Fin d) (v : Fin d → ℕ) : Prop :=
  ∀ w : Fin d → ℕ, StrictAnti w → (∑ k, w k) = (∑ k, v k) →
    w p - w q = v p - v q → Hook.logHook (pairs d) w ≤ Hook.logHook (pairs d) v

def separate (i j : Fin d) (u : Fin d → ℕ) (k : Fin d) : ℕ :=
  if k = i then u k + 1 else if k = j then u k - 1 else u k

def gap (v : Fin d → ℕ) (a b : Fin d) : ℝ := (v a : ℝ) - v b

theorem gap_pos (hu : StrictAnti u) (hij : i < j) : 0 < gap u i j :=
  sub_pos.mpr (Nat.cast_lt.mpr (hu hij))

theorem separate_sum (hij : i < j) (hj : 0 < u j) :
    (∑ k, separate i j u k) = ∑ k, u k := by
  have he (k : Fin d) : separate i j u k + (if k = j then 1 else 0) =
      u k + (if k = i then 1 else 0) := by
    unfold separate
    split_ifs <;> subst_vars <;> omega
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun k _ => he k)
  simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, add_left_inj] using h

theorem separate_gap (hij : i < j) (hj : 0 < u j) :
    gap (separate i j u) i j = gap u i j + 2 := by
  simp only [gap, separate, ite_true, ite_eq_right hij.ne', Nat.cast_add, Nat.cast_one,
    Nat.cast_pred hj]
  ring

theorem gap_alternative (hij : i < j) (hj : 0 < u j)
    (hL : ∀ k, k < i → D + 1 ≤ gap u k i)
    (hR : ∀ k, j < k → D + 1 ≤ gap u j k)
    {a b : Fin d} (hab : a < b) :
    gap u a b ≤ gap (separate i j u) a b ∨
    (D ≤ gap (separate i j u) a b ∧ gap u a b = gap (separate i j u) a b + 1) := by
  by_cases haj : a = j
  · subst a
    have he : gap u j b = gap (separate i j u) j b + 1 := by
      simp only [gap, separate, ite_true, ite_eq_right hij.ne', ite_eq_right (hij.trans hab).ne',
        ite_eq_right hab.ne', Nat.cast_pred hj]
      ring
    exact Or.inr ⟨by linarith [hR b hab], he⟩
  by_cases hbi : b = i
  · subst b
    have he : gap u a i = gap (separate i j u) a i + 1 := by
      simp only [gap, separate, ite_true, ite_eq_right hab.ne, ite_eq_right haj, Nat.cast_add, Nat.cast_one]
      ring
    exact Or.inr ⟨by linarith [hL a hab], he⟩
  left
  have ha : u a ≤ separate i j u a := by unfold separate; split_ifs <;> omega
  have hb : separate i j u b ≤ u b := by unfold separate; split_ifs <;> omega
  exact sub_le_sub (Nat.cast_le.mpr ha) (Nat.cast_le.mpr hb)

theorem strictAnti_separate (hu : StrictAnti u) (hij : i < j) (hj : 0 < u j) (hd : 0 < D)
    (hL : ∀ k, k < i → D + 1 ≤ gap u k i)
    (hR : ∀ k, j < k → D + 1 ≤ gap u j k) :
    StrictAnti (separate i j u) := by
  intro a b hab
  have he : 0 < gap (separate i j u) a b := by
    rcases gap_alternative hij hj hL hR hab with h | h
    · exact lt_of_lt_of_le (gap_pos hu hab) h
    · exact hd.trans_le h.1
  exact Nat.cast_lt.mp (sub_pos.mp he)

theorem log_ratio_bound {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hd : 0 < D) (h : D * (x - y) ≤ y) :
    log x - log y ≤ 1 / D := by
  have hl := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at hl
  refine hl.trans ?_
  field_simp
  linarith

theorem log_growth {x : ℝ} (hx : 0 < x) (hc : x ≤ C) :
    2 / (C + 2) ≤ log (x + 2) - log x := by
  have hxp : 0 < x + 2 := by positivity
  have hl := log_le_sub_one_of_pos (div_pos hx hxp)
  rw [log_div hx.ne' hxp.ne'] at hl
  refine (div_le_div_of_nonneg_left (by norm_num) hxp (add_le_add_left hc 2)).trans ?_
  have he : x / (x + 2) + 2 / (x + 2) = 1 := by
    rw [← add_div, div_self hxp.ne']
  linarith

theorem log_gap_bound (hu : StrictAnti u) (hij : i < j) (hj : 0 < u j) (hd : 0 < D)
    (hL : ∀ k, k < i → D + 1 ≤ gap u k i)
    (hR : ∀ k, j < k → D + 1 ≤ gap u j k)
    {a b : Fin d} (hab : a < b) :
    log (gap u a b) - log (gap (separate i j u) a b) ≤ 1 / D := by
  have hx := gap_pos hu hab
  have hy := gap_pos (strictAnti_separate hu hij hj hd hL hR) hab
  rcases gap_alternative hij hj hL hR hab with h | ⟨hy', he⟩
  · exact (sub_nonpos.mpr (log_le_log hx h)).trans (by positivity)
  · apply log_ratio_bound hx hy hd
    rw [he]
    linarith


theorem factorial_increment (n : ℕ) :
    log ((n + 1).factorial) = log ((n : ℝ) + 1) + log n.factorial := by
  have h : 0 < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, log_mul (by positivity) h.ne']

theorem factorial_change (hij : i < j) (hj : 0 < u j) :
    (∑ k, log (separate i j u k).factorial) - ∑ k, log (u k).factorial =
      log ((u i : ℝ) + 1) - log (u j) := by
  have he (k : Fin d) :
      log (separate i j u k).factorial - log (u k).factorial =
        (if k = i then log ((u i : ℝ) + 1) else 0) -
        (if k = j then log (u j) else 0) := by
    by_cases hki : k = i
    · subst k
      simp [separate, hij.ne, factorial_increment]
    by_cases hkj : k = j
    · subst k
      have h := factorial_increment (u j - 1)
      rw [Nat.sub_add_cancel hj, Nat.cast_pred hj, sub_add_cancel] at h
      simp only [separate, ite_eq_right hij.ne', ite_true]
      linarith
    simp [separate, hki, hkj]
  rw [← Finset.sum_sub_distrib]
  simp only [he, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem pair_sum_gain (hu : StrictAnti u) (hij : i < j) (hj : 0 < u j) (hd : 0 < D)
    (hc : gap u i j ≤ C)
    (hL : ∀ k, k < i → D + 1 ≤ gap u k i)
    (hR : ∀ k, j < k → D + 1 ≤ gap u j k) :
    2 / (C + 2) ≤ (∑ z ∈ pairs d, log (gap (separate i j u) z.1 z.2)) -
      (∑ z ∈ pairs d, log (gap u z.1 z.2)) + (pairs d).card * (1 / D) := by
  let f (z : Fin d × Fin d) :=
    log (gap (separate i j u) z.1 z.2) - log (gap u z.1 z.2) + 1 / D
  have hn (z : Fin d × Fin d) (hz : z ∈ pairs d) : 0 ≤ f z := by
    have h := log_gap_bound hu hij hj hd hL hR (Finset.mem_filter.mp hz).2
    unfold f
    linarith
  have hg : 2 / (C + 2) ≤ f (i,j) := by
    have hg' := log_growth (gap_pos hu hij) hc
    change _ ≤ log (gap (separate i j u) i j) - log (gap u i j) + 1 / D
    rw [separate_gap hij hj]
    exact hg'.trans (le_add_of_nonneg_right (by positivity))
  have hl := hg.trans (Finset.single_le_sum hn
    (show (i,j) ∈ pairs d from Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩))
  simpa only [f, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul] using hl

/-- Isolating a bounded interval from the exterior makes a one-box move profitable. -/
theorem improvement (hu : StrictAnti u) (hij : i < j)
    (hd : 0 < D) (hc : gap u i j ≤ C) (hj : D * (C + 1) ≤ (u j : ℝ))
    (hL : ∀ k, k < i → D + 1 ≤ gap u k i)
    (hR : ∀ k, j < k → D + 1 ≤ gap u j k)
    (hsize : ((pairs d).card + 1 : ℝ) * (1 / D) < 2 / (C + 2)) :
    StrictAnti (separate i j u) ∧ (∑ k, separate i j u k) = (∑ k, u k) ∧
      Hook.logHook (pairs d) u < Hook.logHook (pairs d) (separate i j u) := by
  have hcp := (gap_pos hu hij).trans_le hc
  have hjp : 0 < (u j : ℝ) := lt_of_lt_of_le (by positivity) hj
  have hj' : 0 < u j := by exact_mod_cast hjp
  refine ⟨strictAnti_separate hu hij hj' hd hL hR, separate_sum hij hj', ?_⟩
  have hf := factorial_change hij hj'
  have hs := pair_sum_gain hu hij hj' hd hc hL hR
  have he : D * ((u i : ℝ) + 1 - u j) ≤ u j := by
    exact (mul_le_mul_of_nonneg_left (by unfold gap at hc; linarith : (u i : ℝ) + 1 - u j ≤ C + 1)
      hd.le).trans hj
  have hlog := log_ratio_bound (by positivity) hjp hd he
  unfold Hook.logHook
  unfold gap at hs
  linarith

end OsculatingCongruences.Jet.Shape
