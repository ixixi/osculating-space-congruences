module

public import OsculatingCongruences.ShapeMove

/-! Divergence of every gap for a sequence of hook maximizers at prescribed widths. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Jet.Shape

open Filter Topology

variable {d : ℕ} {p q : Fin d} {u : ℕ → Fin d → ℕ}

theorem eventually_long_interval
    {i j : Fin d} (hij : i < j)
    (hm : ∀ a b : Fin d, a < b → j.val - i.val < b.val - a.val →
      Tendsto (fun N => gap (u N) a b) atTop atTop) (B : ℝ) :
    ∀ᶠ N in atTop, (∀ k, k < i → B ≤ gap (u N) k j) ∧
      (∀ k, j < k → B ≤ gap (u N) i k) := by
  have hL : ∀ᶠ N in atTop, ∀ k, k < i → B ≤ gap (u N) k j := by
    rw [eventually_all]
    intro k
    by_cases hk : k < i
    · exact (tendsto_atTop.mp (hm k j (hk.trans hij) (by omega)) B).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hk h).elim
  have hR : ∀ᶠ N in atTop, ∀ k, j < k → B ≤ gap (u N) i k := by
    rw [eventually_all]
    intro k
    by_cases hk : j < k
    · exact (tendsto_atTop.mp (hm i k (hij.trans hk) (by omega)) B).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hk h).elim
  exact hL.and hR

theorem interior_gap {i j : Fin d} (hpi : p < i) (hij : i < j) (hjq : j < q)
    (hs : ∀ᶠ N in atTop, StrictAnti (u N))
    (hm : ∀ᶠ N in atTop, Maximal p q (u N))
    (hg : Tendsto (fun N => (u N j : ℝ)) atTop atTop)
    (hw : ∀ a b : Fin d, a < b → j.val - i.val < b.val - a.val →
      Tendsto (fun N => gap (u N) a b) atTop atTop) :
    Tendsto (fun N => gap (u N) i j) atTop atTop := by
  rw [tendsto_atTop]
  intro C
  by_contra hbad
  have hf : ∃ᶠ N in atTop, gap (u N) i j ≤ C :=
    (not_eventually.mp hbad).mono fun _ h => (lt_of_not_ge h).le
  obtain ⟨_, hc, hs'⟩ := (hf.and_eventually hs).exists
  have hc' : 0 < C := (gap_pos hs' hij).trans_le hc
  let D := ((pairs d).card + 1 : ℝ) * (C + 2)
  have hd : 0 < D := by unfold D; positivity
  have hsize : ((pairs d).card + 1 : ℝ) * (1 / D) < 2 / (C + 2) := by
    unfold D
    field_simp
    norm_num
  obtain ⟨N, hgap, hstrict, hmax, hj, hl, hr⟩ := (hf.and_eventually
    (hs.and (hm.and ((tendsto_atTop.mp hg (D * (C + 1))).and
      (eventually_long_interval hij hw (D + 1 + C)))))).exists
  have hL (k : Fin d) (hk : k < i) : D + 1 ≤ gap (u N) k i := by
    specialize hl k hk
    unfold gap at *
    linarith
  have hR (k : Fin d) (hk : j < k) : D + 1 ≤ gap (u N) j k := by
    specialize hr k hk
    unfold gap at *
    linarith
  obtain ⟨ha, he, hlt⟩ := improvement hstrict hij hd hgap hj hL hR hsize
  apply hlt.not_ge (hmax _ ha he ?_)
  simp [separate, hpi.ne, (hpi.trans hij).ne, hjq.ne', (hij.trans hjq).ne']

/-- Choose a pair of greatest index distance among all pairs whose gaps fail to diverge. -/
theorem all_gaps_of_edges
    (hp : p.val = 0) (hq : q.val + 1 = d)
    (hs : ∀ᶠ N in atTop, StrictAnti (u N))
    (hm : ∀ᶠ N in atTop, Maximal p q (u N))
    (hg : ∀ i, Tendsto (fun N => (u N i : ℝ)) atTop atTop)
    (hL : ∀ i, p < i → Tendsto (fun N => gap (u N) p i) atTop atTop)
    (hR : ∀ i, i < q → Tendsto (fun N => gap (u N) i q) atTop atTop)
    (a b : Fin d) (hab : a < b) :
    Tendsto (fun N => gap (u N) a b) atTop atTop := by
  classical
  by_contra hn
  let bad := (pairs d).filter fun z =>
    ¬Tendsto (fun N => gap (u N) z.1 z.2) atTop atTop
  have hmem (i j : Fin d) : (i,j) ∈ bad ↔ i < j ∧
      ¬Tendsto (fun N => gap (u N) i j) atTop atTop := by simp [bad, pairs]
  obtain ⟨⟨i,j⟩, hbad, hmax⟩ := Finset.exists_max_image bad
    (fun z => z.2.val - z.1.val) ⟨(a,b), (hmem _ _).mpr ⟨hab, hn⟩⟩
  obtain ⟨hij, hnot⟩ := (hmem i j).mp hbad
  have hpi : p < i := by
    by_contra! hi
    have he : p = i := by omega
    subst i
    exact hnot (hL j hij)
  have hjq : j < q := by
    by_contra! hj
    have he : j = q := by omega
    subst j
    exact hnot (hR i hij)
  apply hnot
  apply interior_gap hpi hij hjq hs hm (hg j)
  intro k l hkl hlen
  by_contra h
  exact hlen.not_ge (hmax (k,l) ((hmem _ _).mpr ⟨hkl, h⟩))

theorem unscale {f : ℕ → ℝ} {r : ℝ}
    (h : Tendsto (fun N : ℕ => f N / N) atTop (𝓝 r)) (hr : 0 < r) :
    Tendsto f atTop atTop := by
  have hu := h.pos_mul_atTop hr (tendsto_natCast_atTop_atTop (R := ℝ))
  apply hu.congr'
  filter_upwards [eventually_gt_atTop 0] with N hn
  exact div_mul_cancel₀ _ (by exact_mod_cast hn.ne' : (N : ℝ) ≠ 0)

/-- Endpoint separation in the limiting profile suffices, without a rate of convergence. -/
theorem all_gaps {r : Fin d → ℝ}
    (hp : p.val = 0) (hq : q.val + 1 = d)
    (hs : ∀ᶠ N in atTop, StrictAnti (u N))
    (hm : ∀ᶠ N in atTop, Maximal p q (u N))
    (hr : ∀ i, Tendsto (fun N => (u N i : ℝ) / N) atTop (𝓝 (r i)))
    (hpos : ∀ i, 0 < r i) (hl : ∀ i, p < i → r i < r p)
    (hu : ∀ i, i < q → r q < r i) (i j : Fin d) (hij : i < j) :
    Tendsto (fun N => (u N i : ℝ) - u N j) atTop atTop := by
  have hg (a b : Fin d) (h : r b < r a) :
      Tendsto (fun N => gap (u N) a b) atTop atTop := by
    apply unscale _ (sub_pos.mpr h)
    simp only [gap, sub_div]
    exact (hr a).sub (hr b)
  exact all_gaps_of_edges hp hq hs hm (fun k => unscale (hr k) (hpos k))
    (fun k hk => hg p k (hl k hk)) (fun k hk => hg k q (hu k hk)) i j hij

end OsculatingCongruences.Jet.Shape
