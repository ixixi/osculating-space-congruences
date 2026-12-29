module

public import OsculatingCongruences.RateRound
public import Mathlib.Topology.Sequences

/-! Fixed-rate maximizers and their limiting profile. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Jet.Rate

open Filter Topology Real

variable {d : ℕ} {p q : Fin d} {t x : ℝ}

variable {u : ℕ → Fin d → ℕ} {r : Fin d → ℝ}

theorem finite_rows (d N : ℕ) : {v : Fin d → ℕ | FullSize N v}.Finite := by
  let f := fun a : Fin d → Fin (N + offset d + 1) => fun i => (a i).val
  exact (Set.finite_range f).subset fun v hv =>
    ⟨fun i => ⟨v i, Nat.lt_succ_of_le (FullSize.le hv i)⟩, rfl⟩

theorem best_at_size (p q : Fin d) {N : ℕ}
    (hne : ∃ v : Fin d → ℕ, FullSize N v ∧ (N : ℝ) * t < score N v) :
    ∃ v, Optimal N p q t v ∧ Shape.Maximal p q v := by
  classical
  let P := fun v : Fin d → ℕ => (N : ℝ) * t < score N v
  let w := fun v : Fin d → ℕ => v p - v q
  let S := (finite_rows d N).toFinset
  have hs (v : Fin d → ℕ) : v ∈ S ↔ FullSize N v := Set.Finite.mem_toFinset _
  obtain ⟨a, ha, ha'⟩ := hne
  obtain ⟨b, hb, hwidth⟩ := Finset.exists_max_image (S.filter P) w
    ⟨a, Finset.mem_filter.mpr ⟨(hs a).mpr ha, ha'⟩⟩
  obtain ⟨hb, hb'⟩ := Finset.mem_filter.mp hb
  obtain ⟨c, hc, hbest⟩ := Finset.exists_max_image (S.filter (fun v => w v = w b)) (score N)
    ⟨b, Finset.mem_filter.mpr ⟨hb, rfl⟩⟩
  obtain ⟨hc, hw⟩ := Finset.mem_filter.mp hc
  have hfull := (hs c).mp hc
  have hbc := hbest b (Finset.mem_filter.mpr ⟨hb, rfl⟩)
  refine ⟨c, ⟨hfull, lt_of_lt_of_le hb' hbc, ?_⟩, ?_⟩
  · intro v hv hv'
    exact (hwidth v (Finset.mem_filter.mpr ⟨(hs v).mpr hv, hv'⟩)).trans hw.ge
  · intro v hv he hv'
    have hm : FullSize N v := ⟨hv, he.trans hfull.2⟩
    have hi := hbest v (Finset.mem_filter.mpr ⟨(hs v).mpr hm, hv'.trans hw⟩)
    simpa only [score, add_le_add_iff_left] using hi

theorem exists_optimal (hp : p.val = 0) (hq : q.val + 1 = d) (_ht : 0 < t) (ht' : t < log d) :
    ∃ u : ℕ → Fin d → ℕ, ∀ᶠ N in atTop, Optimal N p q t (u N) ∧ Shape.Maximal p q (u N) := by
  classical
  have hr (i : Fin d) : 0 ≤ tilt p q 1 i := (tilt_pos p q one_pos i).le
  have ha := tilt_anti hp hq (x := 1) zero_le_one le_rfl
  have hh : t < entropy (tilt p q 1) := by rwa [entropy_one]
  have he : ∀ᶠ N in atTop, ∃ v, Optimal N p q t v ∧ Shape.Maximal p q v := by
    filter_upwards [rounded_above hp hr (tilt_sum p q zero_le_one) ha hh] with N hN
    exact best_at_size p q ⟨_, rounded_full N hp hr (tilt_sum p q zero_le_one) ha, hN⟩
  let u := fun N : ℕ =>
    if h : ∃ v, Optimal N p q t v ∧ Shape.Maximal p q v then h.choose else 0
  refine ⟨u, ?_⟩
  filter_upwards [he] with N hN
  simpa only [u, dite_eq_left hN] using hN.choose_spec

theorem endpoints (hp : p.val = 0) (hq : q.val + 1 = d) (ht : 0 < t) (ht' : t < log d) :
    p < q := by
  by_contra! h
  have hd : d = 1 := by omega
  rw [hd, Nat.cast_one, log_one] at ht'
  exact ht.not_ge ht'.le

theorem width_at_limit (hp : p.val = 0) (hq : q.val + 1 = d) (hpq : p < q)
    (hu : ∀ᶠ N in atTop, Optimal N p q t (u N)) (hx : 0 < x) (hx' : x < 1)
    (he : ∀ y, x < y → y ≤ 1 → t < entropy (tilt p q y))
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hr : ∀ i, Tendsto (fun k => (u (N k) i : ℝ) / N k) atTop (𝓝 (r i))) :
    tilt p q x p - tilt p q x q ≤ r p - r q := by
  have hc (i : Fin d) : Tendsto (fun y => tilt p q y i) (𝓝[>] x) (𝓝 (tilt p q x i)) :=
    ((tilt_continuous p q i).continuousAt (Icc_mem_nhds hx hx')).tendsto.mono_left
      nhdsWithin_le_nhds
  refine le_of_tendsto ((hc p).sub (hc q)) ?_
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hx').filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi x))] with y hy hy'
  have hy0 := hx.trans (Set.mem_Ioi.mp hy)
  have hypos (i : Fin d) := (tilt_pos p q hy0 i).le
  have hy1 := tilt_sum p q hy0.le
  have hwidth := rounded_comparison hp hpq hypos hy1 (tilt_anti hp hq hy0.le hy'.le)
    (he y hy hy'.le) hu
  exact le_of_tendsto_of_tendsto
    (((rounded_limit p hypos hy1 p).sub (rounded_limit p hypos hy1 q)).comp hN)
    ((hr p).sub (hr q)) (hN.eventually hwidth)

theorem normalized_bounded (hu : ∀ᶠ N in atTop, FullSize N (u N)) :
    ∀ᶠ N in atTop, (fun i => (u N i : ℝ) / N) ∈
      Set.Icc (fun _ : Fin d => (0 : ℝ)) (fun _ : Fin d => (2 : ℝ)) := by
  filter_upwards [hu, eventually_ge_atTop (offset d), eventually_gt_atTop 0] with N hN he hn
  refine ⟨fun i => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), fun i => ?_⟩
  apply (div_le_iff₀ (by positivity : 0 < (N : ℝ))).mpr
  change (u N i : ℝ) ≤ 2 * (N : ℝ)
  exact_mod_cast (show u N i ≤ 2 * N by have := hN.le i; omega)

theorem tilt_limit (hp : p.val = 0) (hq : q.val + 1 = d) (hpq : p < q)
    (hu : ∀ᶠ N in atTop, Optimal N p q t (u N)) (hx : 0 < x) (hx' : x < 1)
    (he : entropy (tilt p q x) = t)
    (he' : ∀ y, x < y → y ≤ 1 → t < entropy (tilt p q y)) :
    Tendsto (fun N i => (u N i : ℝ) / N) atTop (𝓝 (tilt p q x)) := by
  have hfull := hu.mono fun _ h => h.1
  apply isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt (normalized_bounded hfull)
  intro s hs hcl
  obtain ⟨N, hn, hN⟩ := hcl.tendsto_subseq
  have hNt := hn.tendsto_atTop
  have hr : ∀ i, Tendsto (fun k => (u (N k) i : ℝ) / N k) atTop (𝓝 (s i)) :=
    tendsto_pi_nhds.mp hN
  have hu' : ∀ᶠ k in atTop, FullSize (N k) ((u ∘ N) k) := hNt.eventually hfull
  have h1 := normalized_sum hNt hu' hr
  apply unique_profile hpq hx hx' hs.1 h1 _ (width_at_limit hp hq hpq hu hx hx' he' hNt hr)
  rw [he]
  apply ge_of_tendsto (score_limit hNt hu' hr)
  filter_upwards [hNt.eventually hu, hNt.eventually (eventually_gt_atTop 0)] with k hk hk'
  apply (le_div_iff₀ (by positivity : 0 < (N k : ℝ))).mpr
  rw [mul_comm]
  exact hk.2.1.le

theorem profile (hp : p.val = 0) (hq : q.val + 1 = d) (ht : 0 < t) (ht' : t < log d)
    (hu : ∀ᶠ N in atTop, Optimal N p q t (u N)) :
    ∃ r : Fin d → ℝ, (∀ i, Tendsto (fun N => (u N i : ℝ) / N) atTop (𝓝 (r i))) ∧
      (∀ i, 0 < r i) ∧ (∀ i, p < i → r i < r p) ∧ (∀ i, i < q → r q < r i) ∧
      (∀ i j, p < i → i < q → p < j → j < q → r i = r j) := by
  obtain ⟨x, hx, hx', he, he'⟩ := boundary p q ht ht'
  have hpq := endpoints hp hq ht ht'
  exact ⟨tilt p q x, tendsto_pi_nhds.mp (tilt_limit hp hq hpq hu hx hx' he he'),
    tilt_pos p q hx, tilt_left hx.le hx', tilt_right hpq hx hx', tilt_middle p q x⟩

end OsculatingCongruences.Jet.Rate
