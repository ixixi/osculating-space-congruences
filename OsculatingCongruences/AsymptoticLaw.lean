module
public import OsculatingCongruences.AsymptoticUpper
public import OsculatingCongruences.AsymptoticHeight

/-! The Gibbs law is unique even in the presence of tied costs. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Jet.Cost
open Real Finset Filter Topology Rate Shape

variable {d N : ℕ} {s : Fin d → ℝ} {u : Fin d → ℕ}

variable {c : Fin d → ℝ} {t θ : ℝ}

structure Gibbs (c s : Fin d → ℝ) (t θ : ℝ) : Prop extends Profile s where
  angle : 0 < θ
  ent : entropy s = t
  affine : ∃ a, ∀ i, log (s i) = a - θ * c i

theorem Gibbs.strict (h : Gibbs c s t θ) {i j} (he : c i < c j) : s j < s i := by
  obtain ⟨a,ha⟩ := h.affine
  rw [← log_lt_log_iff (h.pos j) (h.pos i),ha,ha]
  linarith [mul_lt_mul_of_pos_left he h.angle]

theorem Gibbs.eqv (h : Gibbs c s t θ) (i j) : s i = s j ↔ c i = c j := by
  obtain ⟨a,ha⟩ := h.affine
  rw [← log_injOn_pos.eq_iff (h.pos i) (h.pos j),ha,ha]
  exact (sub_right_inj).trans (mul_right_injective₀ h.angle.ne').eq_iff

/-- The affine logarithm turns the entropy inequality into a cost comparison.
The competitor is a positive probability vector in any order. -/
theorem Gibbs.cross_entropy {r : Fin d → ℝ} (h : Gibbs c s t θ)
    (hr : ∀ i, 0 < r i) (hsum : ∑ i, r i = 1) (ht : entropy r = t) (hne : r ≠ s) :
    t < -(∑ i, r i * log (s i)) ∧
      -(∑ i, r i * log (s i)) = t + θ * ∑ i, c i * (r i - s i) := by
  obtain ⟨a,ha⟩ := h.affine
  have he (f : Fin d → ℝ) (hf : ∑ i, f i = 1) :
      -(∑ i, f i * log (s i)) = θ*(∑ i, c i * f i) - a := by
    have hb (i) : f i * log (s i) = f i * a - θ * (c i * f i) := by rw [ha]; ring
    simp_rw [hb]
    rw [sum_sub_distrib,←sum_mul,←mul_sum,hf]
    ring
  have hs := h.ent
  rw [entropy,sum_neg_distrib,he s h.sum] at hs
  have hk := entropy_strict (fun i => (hr i).le) h.pos hsum h.sum hne
  rw [ht] at hk
  refine ⟨hk,?_⟩
  rw [he r hsum,← hs]
  simp_rw [mul_sub,sum_sub_distrib]
  ring

theorem Gibbs.strict_min {r : Fin d → ℝ} (h : Gibbs c s t θ)
    (hr : Profile r) (ht : entropy r = t) (hne : r ≠ s) :
    ∑ i, c i * s i < ∑ i, c i * r i := by
  obtain ⟨hk,he⟩ := h.cross_entropy hr.pos hr.sum ht hne
  rw [he] at hk
  simp_rw [mul_sub,sum_sub_distrib] at hk
  exact lt_of_mul_lt_mul_left (by linarith : θ*(∑ i, c i * s i) < θ*(∑ i, c i * r i))
    h.angle.le

theorem Gibbs.unique {r : Fin d → ℝ} {φ : ℝ} (h : Gibbs c s t θ)
    (g : Gibbs c r t φ) {i j} (hc : c i < c j) : s = r ∧ θ = φ := by
  have he : s = r := by
    by_contra hn
    exact (h.strict_min g.toProfile g.ent (Ne.symm hn)).not_ge
      (g.strict_min h.toProfile h.ent hn).le
  subst r
  obtain ⟨a,ha⟩ := h.affine
  obtain ⟨b,hb⟩ := g.affine
  refine ⟨rfl,mul_right_cancel₀ (sub_ne_zero.mpr hc.ne) ?_⟩
  linarith [ha i,ha j,hb i,hb j]

theorem gibbs {p : Fin d} (hc : Monotone c) (hp : ∀ i, i ≠ p → c p < c i)
    (ht : 0 < t) (ht' : t < log d) : ∃ s θ, Gibbs c s t θ := by
  let f (x : ℝ) (i : Fin d) := x ^ (c i - c p)
  let Z (x : ℝ) := ∑ i, f x i
  let g (x : ℝ) (i : Fin d) := f x i / Z x
  have hf (i) : Continuous (fun x => f x i) := continuous_rpow_const (by
    rcases eq_or_ne i p with rfl | hi
    · simp
    exact sub_nonneg.mpr (hp _ hi).le)
  have hz (x : ℝ) (hx : 0 ≤ x) : 0 < Z x := sum_pos' (fun _ _ => by unfold f; positivity)
    ⟨p,mem_univ _,by simp [f]⟩
  have hg : ContinuousOn (fun x => entropy (g x)) (Set.Icc 0 1) := by
    have hZ : Continuous Z := continuous_finsetSum _ fun i _ => hf i
    exact continuousOn_finsetSum _ fun i _ =>
      (continuous_mul_log.comp_continuousOn ((hf i).continuousOn.div hZ.continuousOn
        (fun x hx => (hz x hx.1).ne'))).neg
  have h0 : entropy (g 0) = 0 := by
    have he (i) : f 0 i = if i = p then 1 else 0 := by
      split
      · next h => simp [f,h]
      · next h => exact zero_rpow (sub_ne_zero.mpr (hp _ h).ne')
    have hZ : Z 0 = 1 := by simp [Z,he]
    exact sum_eq_zero fun i _ => by by_cases h : i = p <;> simp [g,he,h,hZ]
  have h1 : entropy (g 1) = log d := by
    have hd : (d:ℝ) ≠ 0 := by exact_mod_cast p.pos.ne'
    have hZ : Z 1 = d := by simp [Z,f]
    simp [entropy,g,f,hZ,log_inv]
    field_simp
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc zero_le_one hg
    (show t ∈ Set.Icc (entropy (g 0)) (entropy (g 1)) from by rw [h0,h1]; exact ⟨ht.le,ht'.le⟩)
  have hx0 : 0 < x := hx.1.lt_of_ne fun h => ht.ne (h0.symm.trans (h ▸ he))
  have hx1 : x < 1 := hx.2.lt_of_ne fun h => ht'.ne (he.symm.trans (h ▸ h1))
  have hs : Profile (g x) := by
    refine ⟨fun i => div_pos (rpow_pos_of_pos hx0 _) (hz x hx0.le),?_,?_⟩
    · unfold g; rw [←sum_div]; exact div_self (hz x hx0.le).ne'
    intro i j hij
    exact div_le_div_of_nonneg_right
      (rpow_le_rpow_of_exponent_ge hx0 hx.2 (sub_le_sub_right (hc hij) _)) (hz x hx0.le).le
  refine ⟨g x,-log x,hs,neg_pos.mpr (log_neg hx0 hx1),he, -c p * log x - log (Z x),?_⟩
  intro i
  unfold g f
  rw [log_div (by positivity) (hz x hx0.le).ne',log_rpow hx0]
  ring

end OsculatingCongruences.Jet.Cost
