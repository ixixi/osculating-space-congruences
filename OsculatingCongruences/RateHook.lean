module

public import OsculatingCongruences.RateEntropy

/-! Elementary logarithmic factorial bounds and the hook exponent along a subsequence. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Jet.Rate

open Filter Topology Real

variable {d : ℕ} {p q : Fin d} {t x : ℝ}

def offset (d : ℕ) : ℕ := ∑ i : Fin d, (d - 1 - i.val)

def FullSize (N : ℕ) (u : Fin d → ℕ) : Prop :=
  StrictAnti u ∧ (∑ i, u i) = N + offset d

def score (N : ℕ) (u : Fin d → ℕ) : ℝ :=
  log N.factorial + Hook.logHook (Shape.pairs d) u

def Optimal (N : ℕ) (p q : Fin d) (t : ℝ) (u : Fin d → ℕ) : Prop :=
  FullSize N u ∧ (N : ℝ) * t < score N u ∧
    ∀ v, FullSize N v → (N : ℝ) * t < score N v → v p - v q ≤ u p - u q

theorem FullSize.le {N : ℕ} {u : Fin d → ℕ} (h : FullSize N u) (i : Fin d) :
    u i ≤ N + offset d :=
  (Finset.single_le_sum (f := u) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h.2.le

def errorTerm (n : ℕ) : ℝ := log n.factorial - n * log n + n

theorem error_bound (n : ℕ) : 0 ≤ errorTerm n ∧ errorTerm n ≤ 1 + log n := by
  induction n with
  | zero => simp [errorTerm]
  | succ n ih =>
    by_cases hn : n = 0
    · simp [hn, errorTerm]
    have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have h1 := log_le_sub_one_of_pos (x := (n + 1 : ℝ) / n) (by positivity)
    have h2 := log_le_sub_one_of_pos (x := (n : ℝ) / (n + 1)) (by positivity)
    rw [log_div (by positivity) hn'.ne'] at h1
    rw [log_div hn'.ne' (by positivity)] at h2
    field_simp at h1 h2
    unfold errorTerm at *
    rw [Shape.factorial_increment, Nat.cast_succ]
    constructor <;> linarith

def centered (N n : ℕ) : ℝ := (log n.factorial - n * log N) / N

theorem centered_eq {N : ℕ} (hN : 0 < N) (n : ℕ) :
    centered N n = (n : ℝ) / N * log ((n : ℝ) / N) - (n : ℝ) / N + errorTerm n / N := by
  by_cases hn : n = 0
  · simp [hn, centered, errorTerm]
  rw [log_div (by positivity) (by positivity)]
  unfold centered errorTerm
  ring

variable {N : ℕ → ℕ} {u : ℕ → Fin d → ℕ} {r : Fin d → ℝ}

theorem log_offset (hN : Tendsto N atTop atTop) (C : ℕ) :
    Tendsto (fun k => log ((N k : ℝ) + C) / N k) atTop (𝓝 0) := by
  have h : Tendsto (fun k => (N k : ℝ) + C) atTop atTop :=
    tendsto_atTop_mono (f := fun k => (N k : ℝ)) (fun k => by simp)
      (tendsto_natCast_atTop_atTop.comp hN)
  simpa [Function.comp_def] using
    (tendsto_pow_log_div_mul_add_atTop 1 (-(C : ℝ)) 1 one_ne_zero).comp h

theorem error_limit (hN : Tendsto N atTop atTop) (C : ℕ) (f : ℕ → ℕ)
    (hf : ∀ᶠ k in atTop, f k ≤ N k + C) :
    Tendsto (fun k => errorTerm (f k) / N k) atTop (𝓝 0) := by
  have hu : Tendsto (fun k => (1 + log ((N k : ℝ) + C)) / N k) atTop (𝓝 0) := by
    simpa only [add_div, zero_add, Function.comp_def] using
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.comp hN)).add (log_offset hN C)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall fun k => div_nonneg (error_bound _).1 (Nat.cast_nonneg _)
  filter_upwards [hf, hN.eventually (eventually_gt_atTop 0)] with k hk hk'
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (error_bound _).2.trans (add_le_add_right ?_ _)
  by_cases hz : f k = 0
  · rw [hz, Nat.cast_zero, log_zero]
    exact log_nonneg (by exact_mod_cast (show 1 ≤ N k + C by omega))
  · apply log_le_log (by positivity)
    exact_mod_cast hk

theorem centered_limit (hN : Tendsto N atTop atTop) (C : ℕ) (f : ℕ → ℕ)
    (hf : ∀ᶠ k in atTop, f k ≤ N k + C)
    (hr : Tendsto (fun k => (f k : ℝ) / N k) atTop (𝓝 x)) :
    Tendsto (fun k => centered (N k) (f k)) atTop (𝓝 (x * log x - x)) := by
  have ht := (((continuous_mul_log.tendsto x).comp hr).sub hr).add (error_limit hN C f hf)
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards [hN.eventually (eventually_gt_atTop 0)] with k hk
  exact (centered_eq hk _).symm

theorem log_gap_limit (hN : Tendsto N atTop atTop)
    (hu : ∀ᶠ k in atTop, FullSize (N k) (u k)) (i j : Fin d) (hij : i < j) :
    Tendsto (fun k => log ((u k i : ℝ) - u k j) / N k) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (log_offset hN (offset d))
  · filter_upwards [hu] with k hk
    refine div_nonneg (log_nonneg ?_) (Nat.cast_nonneg _)
    rw [le_sub_iff_add_le]
    exact_mod_cast (show 1 + u k j ≤ u k i by have := hk.1 hij; omega)
  · filter_upwards [hu] with k hk
    refine div_le_div_of_nonneg_right (log_le_log (Shape.gap_pos hk.1 hij) ?_) (Nat.cast_nonneg _)
    exact (sub_le_self _ (Nat.cast_nonneg _)).trans (by exact_mod_cast hk.le i)


theorem score_eq {M : ℕ} {v : Fin d → ℕ} (h : FullSize M v) :
    score M v / M = centered M M +
      (∑ z ∈ Shape.pairs d, log ((v z.1 : ℝ) - v z.2) / M) -
      (∑ i, centered M (v i)) - offset d * (log M / M) := by
  simp only [score, Hook.logHook, centered, div_eq_mul_inv, ← Finset.sum_mul,
    Finset.sum_sub_distrib, ← Nat.cast_sum, h.2, Nat.cast_add]
  ring

theorem normalized_sum (hN : Tendsto N atTop atTop)
    (hu : ∀ᶠ k in atTop, FullSize (N k) (u k))
    (hr : ∀ i, Tendsto (fun k => (u k i : ℝ) / N k) atTop (𝓝 (r i))) :
    (∑ i, r i) = 1 := by
  have hs := tendsto_finsetSum Finset.univ (fun i _ => hr i)
  have he := tendsto_const_nhds (x := (1 : ℝ)) (f := atTop (α := ℕ)) |>.add
    ((tendsto_const_nhds (x := (offset d : ℝ))).div_atTop (tendsto_natCast_atTop_atTop.comp hN))
  rw [add_zero] at he
  apply tendsto_nhds_unique hs
  apply he.congr'
  filter_upwards [hu, hN.eventually (eventually_gt_atTop 0)] with k hk hn
  simp only [Function.comp_apply, div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, hk.2,
    Nat.cast_add]
  field_simp

theorem score_limit (hN : Tendsto N atTop atTop)
    (hu : ∀ᶠ k in atTop, FullSize (N k) (u k))
    (hr : ∀ i, Tendsto (fun k => (u k i : ℝ) / N k) atTop (𝓝 (r i))) :
    Tendsto (fun k => score (N k) (u k) / N k) atTop (𝓝 (entropy r)) := by
  have h1 : Tendsto (fun k => (N k : ℝ) / N k) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hN.eventually (eventually_gt_atTop 0)] with k hk
    exact (div_self (by positivity : (N k : ℝ) ≠ 0)).symm
  have hn := centered_limit hN 0 N (Eventually.of_forall fun k => by simp) h1
  have hv := tendsto_finsetSum (Shape.pairs d) (fun z hz =>
    log_gap_limit hN hu z.1 z.2 (Finset.mem_filter.mp hz).2)
  have hi := tendsto_finsetSum Finset.univ (fun i _ =>
    centered_limit hN (offset d) (fun k => u k i) (hu.mono fun _ h => h.le i) (hr i))
  have hlog : Tendsto (fun k => (offset d : ℝ) * (log (N k) / N k)) atTop (𝓝 0) := by
    simpa only [Nat.cast_zero, add_zero, mul_zero] using (log_offset hN 0).const_mul (offset d : ℝ)
  have ht := ((hn.add hv).sub hi).sub hlog
  have he : 1 * log 1 - 1 + (∑ _ ∈ Shape.pairs d, (0 : ℝ)) -
      (∑ i, (r i * log (r i) - r i)) - 0 = entropy r := by
    rw [Finset.sum_sub_distrib, normalized_sum hN hu hr]
    simp [entropy]
    ring
  rw [he] at ht
  exact ht.congr' (hu.mono fun _ h => (score_eq h).symm)

end OsculatingCongruences.Jet.Rate
