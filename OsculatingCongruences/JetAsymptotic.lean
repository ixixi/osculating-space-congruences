module
public import OsculatingCongruences.JetRows

/-! The numerical hook test and the group count along a maximizing sequence. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Jet.Rate
open Real Filter Topology Hook

variable {d N : ℕ} {u : ℕ → Fin d → ℕ} {p q : Fin d} {r : Fin d → ℝ} {t : ℝ}

def margin (d : ℕ) (x : ℝ) := 4 * (pairs d).card * (log x / (x - 1))

theorem margin_zero (d : ℕ) : Tendsto (margin d) atTop (𝓝 0) := by
  have ht := tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero
  unfold margin
  simpa [sub_eq_add_neg,Function.comp_def] using
    ht.const_mul (4 * ((pairs d).card : ℝ))

theorem margin_exists (hl : ∀ i, p < i → r i < r p)
    (hu : ∀ i, i < q → r q < r i) :
    ∃ x : ℝ, 1 < x ∧ (∀ i, p < i → 2 * margin d x < r p - r i) ∧
      (∀ i, i < q → 2 * margin d x < r i - r q) := by
  have hh := (margin_zero d).const_mul 2
  have hc {a b : ℝ} (h : b < a) := hh.eventually_lt_const (show 2 * 0 < a-b by linarith)
  have h₁ : ∀ᶠ x in atTop, ∀ i, p < i → 2 * margin d x < r p - r i := by
    rw [eventually_all]
    intro i
    by_cases hi : p < i
    · exact (hc (hl i hi)).mono fun _ h _ => h
    simp [hi]
  have h₂ : ∀ᶠ x in atTop, ∀ i, i < q → 2 * margin d x < r i - r q := by
    rw [eventually_all]
    intro i
    by_cases hi : i < q
    · exact (hc (hu i hi)).mono fun _ h _ => h
    simp [hi]
  exact ((eventually_gt_atTop 1).and (h₁.and h₂)).exists

theorem eventual_edge (hr : ∀ i, Tendsto (fun N => (u N i : ℝ) / N) atTop (𝓝 (r i)))
    {i j : Fin d} {c : ℝ} (hc : 2*c < r i - r j) :
    ∀ᶠ N : ℕ in atTop, 2 * (c * ((N:ℝ)+d)) ≤ (u N i : ℝ) - u N j := by
  have hd := (tendsto_const_nhds (x := (d : ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have he := ((hd.const_add 1).const_mul (2*c)).eventually_lt ((hr i).sub (hr j))
    (show 2*c*(1+0) < r i - r j by simpa using hc)
  filter_upwards [he,eventually_gt_atTop 0] with N h hn
  have hN : (0 : ℝ) < N := by exact_mod_cast hn
  field_simp at h
  linarith

theorem profiles (hp : p.val = 0) (hq : q.val+1 = d) (hne : p ≠ q)
    (hs : ∀ᶠ N in atTop, FullSize N (u N))
    (hm : ∀ᶠ N in atTop, Shape.Maximal p q (u N))
    (hr : ∀ i, Tendsto (fun N => (u N i : ℝ) / N) atTop (𝓝 (r i)))
    (hpos : ∀ i, 0 < r i) (hl : ∀ i, p < i → r i < r p)
    (hu : ∀ i, i < q → r q < r i) :
    ∀ᶠ N in atTop, ∃ s : Profile d N, s.row = u N ∧ s.p = p ∧ s.q = q := by
  obtain ⟨x,hx,h₁,h₂⟩ := margin_exists hl hu
  have hg := Shape.all_gaps hp hq (hs.mono (fun _ h => h.1)) hm hr hpos hl hu
  have hgap : ∀ᶠ N in atTop, ∀ z ∈ pairs d, x ≤ (u N z.1 : ℝ) - u N z.2 := by
    apply (eventually_all_finite (pairs d).finite_toSet).mpr
    exact fun z hz => (hg z.1 z.2 (Finset.mem_filter.mp hz).2).eventually (eventually_ge_atTop x)
  have hedge : ∀ᶠ N in atTop, ∀ i,
      inward p q (u N) (margin d x * ((N:ℝ)+d)) q ≤
        inward p q (u N) (margin d x * ((N:ℝ)+d)) i ∧
      inward p q (u N) (margin d x * ((N:ℝ)+d)) i ≤
        inward p q (u N) (margin d x * ((N:ℝ)+d)) p := by
    rw [eventually_all]
    intro i
    have hpi : p < q := by omega
    by_cases hip : i = p
    · subst i
      filter_upwards [eventual_edge hr (h₁ q hpi)] with N h
      simp only [inward, ↓reduceIte, ite_eq_right hne, ite_eq_right hne.symm]
      constructor <;> linarith
    by_cases hiq : i = q
    · subst i
      filter_upwards [eventual_edge hr (h₁ q hpi)] with N h
      simp only [inward, ↓reduceIte, ite_eq_right hne, ite_eq_right hne.symm]
      constructor <;> linarith
    filter_upwards [eventual_edge hr (h₁ i (by omega)),eventual_edge hr (h₂ i (by omega))]
      with N h₃ h₄
    have hx' : 0 ≤ log x := log_nonneg hx.le
    have ht : 0 ≤ margin d x * ((N:ℝ)+d) := by
      unfold margin
      have := sub_pos.mpr hx
      positivity
    simp only [inward, ↓reduceIte, ite_eq_right hne, ite_eq_right hne.symm, ite_eq_right hip, ite_eq_right hiq]
    constructor <;> linarith
  filter_upwards [hs,hedge,hgap] with N hN hE hG
  refine ⟨⟨u N,p,q,hp,hq,hne,margin d x * ((N:ℝ)+d),x,hN.bounds,hE,hx,hG,?_⟩,rfl,rfl,rfl⟩
  unfold margin
  exact le_of_eq (by ring)

theorem part_tendsto (hs : ∀ᶠ N in atTop, FullSize N (u N))
    (hr : ∀ i, Tendsto (fun N => (u N i : ℝ) / N) atTop (𝓝 (r i))) (i : Fin d) :
    Tendsto (fun N => (part (u N) i : ℝ) / N) atTop (𝓝 (r i)) := by
  have hc := (tendsto_const_nhds (x := ((d - 1 - i.val : ℕ) : ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hh := (hr i).sub hc
  rw [sub_zero] at hh
  apply hh.congr'
  filter_upwards [hs] with N hN
  rw [part,Nat.cast_sub (offset_le hN.1 i),sub_div]

def width (p q : Fin d) (u : Fin d → ℕ) := part u p - part u q

theorem group_count (hs : ∀ᶠ N in atTop, FullSize N (u N))
    (hr : ∀ i, Tendsto (fun N => (u N i : ℝ) / N) atTop (𝓝 (r i)))
    (hpq : r q < r p) {a b : Fin d} (hab : r a = r b) :
    ∀ᶠ N in atTop, (d^2) * width a b (u N) ≤ width p q (u N) := by
  have hh := part_tendsto hs hr
  have hc := (((hh a).sub (hh b)).const_mul ((d^2:ℕ):ℝ)).eventually_lt ((hh p).sub (hh q))
    (by rw [hab,sub_self,mul_zero]; exact sub_pos.mpr hpq)
  filter_upwards [hc,eventually_gt_atTop 0] with N h hn
  have hN : (0 : ℝ) < N := by exact_mod_cast hn
  field_simp at h
  by_cases h' : part (u N) a ≤ part (u N) b
  · simp [width,Nat.sub_eq_zero_of_le h']
  have h₁ : (0 : ℝ) < (part (u N) a:ℝ) - part (u N) b :=
    sub_pos.mpr (by exact_mod_cast lt_of_not_ge h')
  have h₂ : part (u N) q ≤ part (u N) p := by
    have hx : (0:ℝ) ≤ (↑(d ^ 2 : ℕ) : ℝ) * (↑(part (u N) a) - ↑(part (u N) b)) := by positivity
    exact_mod_cast (sub_nonneg.mp (hx.trans h.le))
  apply (Nat.cast_le (α := ℝ)).mp
  rw [Nat.cast_mul,width,width,Nat.cast_sub (lt_of_not_ge h').le,Nat.cast_sub h₂]
  exact h.le

end OsculatingCongruences.Jet.Rate
