module

public import OsculatingCongruences.RateHook

/-! Ordered rounding by placing the leftover mass in the first row. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Jet.Rate

open Filter Topology Real

variable {d : ℕ} {p q : Fin d} {t x : ℝ}

variable {r : Fin d → ℝ}

def rowFloor (N : ℕ) (r : Fin d → ℝ) (i : Fin d) : ℕ := ⌊(N : ℝ) * r i⌋₊

def rounded (N : ℕ) (p : Fin d) (r : Fin d → ℝ) (i : Fin d) : ℕ :=
  rowFloor N r i + (if i = p then N - ∑ j, rowFloor N r j else 0) + (d - 1 - i.val)

theorem floor_total (N : ℕ) (hr : ∀ i, 0 ≤ r i) (h1 : ∑ i, r i = 1) :
    (∑ i, rowFloor N r i) ≤ N ∧ N ≤ (∑ i, rowFloor N r i) + d := by
  have hlo (i : Fin d) : (rowFloor N r i : ℝ) ≤ (N : ℝ) * r i :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hr i))
  have hhi (i : Fin d) : (N : ℝ) * r i ≤ (rowFloor N r i : ℝ) + 1 :=
    (Nat.lt_floor_add_one _).le
  have hl := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hlo i)
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hhi i)
  simp only [← Finset.mul_sum, h1, mul_one, ← Nat.cast_sum, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hl hu
  constructor <;> [exact_mod_cast hl; exact_mod_cast hu]

theorem rounded_full (N : ℕ) (hp : p.val = 0) (hr : ∀ i, 0 ≤ r i)
    (h1 : ∑ i, r i = 1) (ha : Antitone r) : FullSize N (rounded N p r) := by
  constructor
  · intro i j hij
    have hj : j ≠ p := by omega
    have hf : rowFloor N r j ≤ rowFloor N r i :=
      Nat.floor_mono (mul_le_mul_of_nonneg_left (ha hij.le) (Nat.cast_nonneg _))
    simp only [rounded, ite_eq_right hj]
    split_ifs <;> omega
  · have hl := (floor_total N hr h1).1
    simp only [rounded, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
      offset]
    rw [Nat.add_sub_of_le hl]

theorem rounded_limit (p : Fin d) (hr : ∀ i, 0 ≤ r i) (h1 : ∑ i, r i = 1) (i : Fin d) :
    Tendsto (fun N : ℕ => (rounded N p r i : ℝ) / N) atTop (𝓝 (r i)) := by
  have htr : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := (tendsto_const_nhds (x := r i)).sub
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop htr)
  have hu := (tendsto_const_nhds (x := r i)).add
    ((tendsto_const_nhds (x := (d : ℝ) + d)).div_atTop htr)
  rw [sub_zero] at hl
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [eventually_gt_atTop 0] with N hn
    have hn' : 0 < (N : ℝ) := by positivity
    have hfloor : (N : ℝ) * r i < (rowFloor N r i : ℝ) + 1 := Nat.lt_floor_add_one _
    have hle : (rowFloor N r i : ℝ) ≤ rounded N p r i :=
      Nat.cast_le.mpr (by unfold rounded; omega)
    rw [le_div_iff₀ hn', sub_mul, div_mul_cancel₀ _ hn'.ne']
    linarith
  · filter_upwards [eventually_gt_atTop 0] with N hn
    have hn' : 0 < (N : ℝ) := by positivity
    have ht := (floor_total N hr h1).2
    have hfloor : (rowFloor N r i : ℝ) ≤ (N : ℝ) * r i :=
      Nat.floor_le (mul_nonneg hn'.le (hr i))
    have hle : (rounded N p r i : ℝ) ≤ (rowFloor N r i : ℝ) + d + d := by
      exact_mod_cast (show rounded N p r i ≤ rowFloor N r i + d + d by
        unfold rounded
        split_ifs <;> omega)
    rw [div_le_iff₀ hn', add_mul, div_mul_cancel₀ _ hn'.ne']
    linarith

theorem rounded_above (hp : p.val = 0) (hr : ∀ i, 0 ≤ r i) (h1 : ∑ i, r i = 1)
    (ha : Antitone r) (ht : t < entropy r) :
    ∀ᶠ N : ℕ in atTop, (N : ℝ) * t < score N (rounded N p r) := by
  have hc := score_limit (N := id) (u := fun N => rounded N p r) tendsto_id
    (Eventually.of_forall fun N => rounded_full N hp hr h1 ha) (rounded_limit p hr h1)
  filter_upwards [hc.eventually_const_lt ht, eventually_gt_atTop 0] with N hn hN
  rw [mul_comm]
  exact (lt_div_iff₀ (by positivity : 0 < (N : ℝ))).mp hn

theorem rounded_comparison (hp : p.val = 0) (hpq : p < q)
    (hr : ∀ i, 0 ≤ r i) (h1 : ∑ i, r i = 1)
    (ha : Antitone r) (ht : t < entropy r)
    {u : ℕ → Fin d → ℕ} (hu : ∀ᶠ N in atTop, Optimal N p q t (u N)) :
    ∀ᶠ N : ℕ in atTop, (rounded N p r p : ℝ) / N - (rounded N p r q : ℝ) / N ≤
      (u N p : ℝ) / N - (u N q : ℝ) / N := by
  filter_upwards [hu, rounded_above hp hr h1 ha ht] with N hN hscore
  have hv := rounded_full N hp hr h1 ha
  have hw := hN.2.2 _ hv hscore
  have h1' := hv.1 hpq
  have h2' := hN.1.1 hpq
  rw [← sub_div, ← sub_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [← Nat.cast_sub h1'.le, ← Nat.cast_sub h2'.le]
  exact Nat.cast_le.mpr hw

end OsculatingCongruences.Jet.Rate
