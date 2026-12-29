module
public import OsculatingCongruences.Pieri

/-! Limits along varying rates, including the endpoint of zero entropy. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Jet.Uniform
open Real Finset Filter Topology Rate

variable {d : ℕ} {p q : Fin d} {t x : ℝ} {τ : ℕ → ℝ} {u : ℕ → Fin d → ℕ}
  {r : Fin d → ℝ}

theorem compact_rates {c : ℝ} (P : ℕ → ℝ → Prop)
    (h : ∀ t ∈ Set.Icc 0 c, ∀ τ : ℕ → ℝ, Tendsto τ atTop (𝓝 t) →
      ∀ᶠ N in atTop, P N (τ N)) : ∀ᶠ N in atTop, ∀ t ∈ Set.Icc 0 c, P N t := by
  classical
  by_contra! he
  obtain ⟨k,hk,hb⟩ := subseq_forall_of_frequently (x := id) (p := fun N =>
    ∃ t ∈ Set.Icc 0 c, ¬ P N t) tendsto_id he
  choose s hs hb using hb
  obtain ⟨l,hl⟩ := strictMono_subseq_of_tendsto_atTop hk
  obtain ⟨t,ht,j,hj,hlim⟩ := isCompact_Icc.tendsto_subseq (fun i => hs (l i))
  let f := (k ∘ l) ∘ j
  have hf : StrictMono f := hl.2.comp hj
  let g := (s ∘ l) ∘ j
  let τ := Function.extend f g (fun _ => t)
  have ht' : Tendsto τ atTop (𝓝 t) := by
    intro S hS
    obtain ⟨i,hi⟩ := mem_atTop_sets.mp (hlim hS)
    refine mem_atTop_sets.mpr ⟨f i,fun N hN => ?_⟩
    change τ N ∈ S
    unfold τ
    by_cases h' : ∃ r, f r = N
    · obtain ⟨r,rfl⟩ := h'
      rw [hf.injective.extend_apply]
      exact hi r (hf.le_iff_le.mp hN)
    rw [Function.extend_apply' _ _ _ h']
    exact mem_of_mem_nhds hS
  obtain ⟨i,hi⟩ := (hf.tendsto_atTop.eventually (h t ht τ ht')).exists
  unfold τ at hi
  rw [hf.injective.extend_apply] at hi
  exact hb (l (j i)) hi

theorem optimal_seq (hp : p.val = 0) (hq : q.val+1 = d)
    (ht : t < log d) (hτ : Tendsto τ atTop (𝓝 t)) :
    ∃ u : ℕ → Fin d → ℕ, ∀ᶠ N in atTop, Optimal N p q (τ N) (u N) ∧ Shape.Maximal p q (u N) := by
  classical
  obtain ⟨b,hb,hb'⟩ := exists_between ht
  have hr (i : Fin d) := (tilt_pos p q one_pos i).le
  have ha := tilt_anti hp hq (x := 1) zero_le_one le_rfl
  have hh : b < entropy (tilt p q 1) := by rwa [entropy_one]
  have he : ∀ᶠ N in atTop, ∃ v, Optimal N p q (τ N) v ∧ Shape.Maximal p q v := by
    filter_upwards [rounded_above hp hr (tilt_sum p q zero_le_one) ha hh,
      hτ.eventually_lt_const hb] with N hN hτ'
    exact best_at_size p q ⟨_,rounded_full N hp hr (tilt_sum p q zero_le_one) ha,
      (mul_le_mul_of_nonneg_left hτ'.le (Nat.cast_nonneg _)).trans_lt hN⟩
  let u := fun N : ℕ =>
    if h : ∃ v, Optimal N p q (τ N) v ∧ Shape.Maximal p q v then h.choose else 0
  refine ⟨u,?_⟩
  filter_upwards [he] with N hN
  simpa only [u,dite_eq_left hN] using hN.choose_spec

theorem width_limit (hp : p.val = 0) (hq : q.val + 1 = d) (hpq : p < q)
    (hτ : Tendsto τ atTop (𝓝 t)) (hu : ∀ᶠ N in atTop, Optimal N p q (τ N) (u N))
    (hx : 0 ≤ x) (hx' : x < 1) (he : ∀ y, x < y → y ≤ 1 → t < entropy (tilt p q y))
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hr : ∀ i, Tendsto (fun k => (u (N k) i : ℝ) / N k) atTop (𝓝 (r i))) :
    tilt p q x p - tilt p q x q ≤ r p - r q := by
  have hc (i : Fin d) : Tendsto (fun y => tilt p q y i) (𝓝[>] x) (𝓝 (tilt p q x i)) :=
    ((tilt_continuous p q i).continuousWithinAt ⟨hx,hx'.le⟩).mono_left
      (nhdsWithin_le_of_mem (mem_of_superset (Icc_mem_nhdsGT hx') (fun _ h => ⟨hx.trans h.1,h.2⟩)))
  refine le_of_tendsto ((hc p).sub (hc q)) ?_
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds hx').filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi x))] with y hy hy'
  have hy0 := hx.trans_lt (Set.mem_Ioi.mp hy)
  have hypos (i : Fin d) := (tilt_pos p q hy0 i).le
  have hy1 := tilt_sum p q hy0.le
  obtain ⟨b,hb,hb'⟩ := exists_between (he y hy hy'.le)
  have ha := tilt_anti hp hq hy0.le hy'.le
  apply le_of_tendsto_of_tendsto
    (((rounded_limit p hypos hy1 p).sub (rounded_limit p hypos hy1 q)).comp hN)
    ((hr p).sub (hr q))
  filter_upwards [hN.eventually hu,hN.eventually (rounded_above hp hypos hy1 ha hb'),
    hN.eventually (hτ.eventually_lt_const hb)] with k hk he' hs
  have hv := rounded_full (N k) hp hypos hy1 ha
  have hw := hk.2.2 _ hv ((mul_le_mul_of_nonneg_left hs.le (Nat.cast_nonneg _)).trans_lt he')
  simp only [Function.comp_apply,← sub_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← Nat.cast_sub (hv.1 hpq).le, ← Nat.cast_sub (hk.1.1 hpq).le]
  exact Nat.cast_le.mpr hw

theorem positive_limit (hp : p.val = 0) (hq : q.val + 1 = d) (hpq : p < q)
    (hτ : Tendsto τ atTop (𝓝 t)) (hu : ∀ᶠ N in atTop, Optimal N p q (τ N) (u N))
    (hx : 0 < x) (hx' : x < 1) (he : entropy (tilt p q x) = t)
    (he' : ∀ y, x < y → y ≤ 1 → t < entropy (tilt p q y)) :
    Tendsto (fun N i => (u N i : ℝ) / N) atTop (𝓝 (tilt p q x)) := by
  have hfull := hu.mono fun _ h => h.1
  apply isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt (normalized_bounded hfull)
  intro s hs hcl
  obtain ⟨N,hn,hN⟩ := hcl.tendsto_subseq
  have hNt := hn.tendsto_atTop
  have hr : ∀ i, Tendsto (fun k => (u (N k) i : ℝ) / N k) atTop (𝓝 (s i)) :=
    tendsto_pi_nhds.mp hN
  have hu' : ∀ᶠ k in atTop, FullSize (N k) ((u ∘ N) k) := hNt.eventually hfull
  have h1 := normalized_sum hNt hu' hr
  apply unique_profile hpq hx hx' hs.1 h1 _ (width_limit hp hq hpq hτ hu hx.le hx' he' hNt hr)
  rw [he]
  apply le_of_tendsto_of_tendsto (hτ.comp hNt) (score_limit hNt hu' hr)
  filter_upwards [hNt.eventually hu, hNt.eventually (eventually_gt_atTop 0)] with k hk hk'
  apply (le_div_iff₀ (by positivity : 0 < (N k : ℝ))).mpr
  rw [mul_comm]
  exact hk.2.1.le

def spike (p i : Fin d) : ℝ := if i = p then 1 else 0

theorem spike_of_one (hr : ∀ i, 0 ≤ r i) (hs : ∑ i, r i = 1) (hp : 1 ≤ r p) :
    r = spike p := by
  have he : r p = 1 := le_antisymm
    ((single_le_sum (f := r) (fun i _ => hr i) (mem_univ p)).trans_eq hs) hp
  have h0 : ∑ i ∈ univ.erase p, r i = 0 := by
    have := sum_erase_add univ r (mem_univ p)
    linarith
  ext i
  by_cases hi : i = p
  · simp [spike,hi,he]
  simpa [spike,hi] using (sum_eq_zero_iff_of_nonneg (fun i _ => hr i)).mp h0 i
    (mem_erase.mpr ⟨hi,mem_univ _⟩)

theorem entropy_positive (hr : ∀ i, 0 ≤ r i)
    (hs : ∑ i, r i = 1) (hl : ∀ i, r i < 1) : 0 < entropy r := by
  obtain ⟨i,hi⟩ : ∃ i, 0 < r i := by
    by_contra! h
    have hz : (∑ i, r i) ≤ 0 := sum_nonpos fun i _ => h i
    linarith
  exact sum_pos' (fun i _ => neg_nonneg.mpr
    (mul_nonpos_of_nonneg_of_nonpos (hr i) (log_nonpos (hr i) (hl i).le)))
    ⟨i,mem_univ _,neg_pos.mpr (mul_neg_of_pos_of_neg hi (log_neg hi (hl i)))⟩

theorem tilt_positive_entropy (hpq : p < q) (hx : 0 < x) :
    0 < entropy (tilt p q x) := by
  have hsum := tilt_sum p q hx.le
  have ht (i : Fin d) := tilt_pos p q hx i
  apply entropy_positive (fun i => (ht i).le) hsum
  intro i
  by_contra! h
  have he := spike_of_one (fun i => (ht i).le) hsum h
  obtain ⟨j,hj⟩ : ∃ j, j ≠ i := by
    by_cases hi : p = i
    · exact ⟨q,hi ▸ hpq.ne'⟩
    exact ⟨p,hi⟩
  simpa [he,spike,hj] using ht j

theorem zero_limit (hp : p.val = 0) (hq : q.val+1 = d) (hpq : p < q)
    (hτ : Tendsto τ atTop (𝓝 0)) (hu : ∀ᶠ N in atTop, Optimal N p q (τ N) (u N)) :
    Tendsto (fun N i => (u N i : ℝ) / N) atTop (𝓝 (spike p)) := by
  have hfull := hu.mono fun _ h => h.1
  apply isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt (normalized_bounded hfull)
  intro s hs hcl
  obtain ⟨N,hn,hN⟩ := hcl.tendsto_subseq
  have hNt := hn.tendsto_atTop
  have hr : ∀ i, Tendsto (fun k => (u (N k) i : ℝ) / N k) atTop (𝓝 (s i)) :=
    tendsto_pi_nhds.mp hN
  have hu' : ∀ᶠ k in atTop, FullSize (N k) ((u ∘ N) k) := hNt.eventually hfull
  apply spike_of_one hs.1 (normalized_sum hNt hu' hr)
  have hw := width_limit hp hq hpq hτ hu (le_refl 0) one_pos
    (fun _ h _ => tilt_positive_entropy hpq h) hNt hr
  have ht : tilt p q 0 p - tilt p q 0 q = 1 := by
    simp [tilt,normalizer,weight,hpq.ne']
  rw [ht] at hw
  exact hw.trans (sub_le_self _ (hs.1 q))

/-- A shape with subexponential hook value has all but a vanishing fraction
of its cells in the first row. This is a statement about all such shapes. -/
theorem low_limit (hp : p.val = 0) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (hu : ∀ᶠ k in atTop, FullSize (N k) (u k))
    (hr : ∀ i, Tendsto (fun k => (u k i : ℝ) / N k) atTop (𝓝 (r i)))
    (hs : ∀ i, 0 ≤ r i) (hτ : Tendsto τ atTop (𝓝 0))
    (hl : ∀ᶠ k in atTop, score (N k) (u k) ≤ (N k : ℝ) * τ (N k)) :
    r = spike p := by
  have h1 := normalized_sum hN hu hr
  apply spike_of_one hs h1
  by_contra! h
  have hlt (i : Fin d) : r i < 1 := by
    refine lt_of_le_of_lt (le_of_tendsto_of_tendsto (hr i) (hr p) ?_) h
    filter_upwards [hu] with k hk
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hk.1.antitone (by omega))) (Nat.cast_nonneg _)
  apply (entropy_positive hs h1 hlt).not_ge
  apply le_of_tendsto_of_tendsto (score_limit hN hu hr) (hτ.comp hN)
  filter_upwards [hl,hN.eventually (eventually_gt_atTop 0)] with k hk hn
  rw [div_le_iff₀ (by positivity : 0 < (N k : ℝ)),mul_comm]
  exact hk

end OsculatingCongruences.Jet.Uniform
