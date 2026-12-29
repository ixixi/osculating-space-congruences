module
public import OsculatingCongruences.ArithmeticRadiusTerms

/-! Rounding candidates at fixed additive offsets from the logarithmic centre. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Arithmetic
open Real Filter Topology Jet.Rate Finset

variable {q : ℕ} {ρ θ c t : ℝ}

theorem root_small {x : ℝ} (hx : 0 < x) :
    ∀ᶠ N : ℕ in atTop, √N ≤ N*x := by
  have ht : Tendsto (fun N : ℕ => √(N:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (1/x))] with N h
  have hx' := (div_le_iff₀ hx).mp h
  have h' := mul_le_mul_of_nonneg_left hx' (sqrt_nonneg (N:ℝ))
  rw [mul_one,← mul_assoc,← sq,sq_sqrt (by positivity)] at h'
  exact h'

theorem log_small (θ x : ℝ) :
    ∀ᶠ N : ℕ in atTop, log N / (2*θ) + x ≤ √N := by
  have ht : Tendsto (fun N : ℕ => √(N:ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun N : ℕ => log (√N) / √N) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp ht
  have hx : Tendsto (fun N : ℕ => x/√N) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht
  have h := ((hl.div_const θ).add hx).eventually (gt_mem_nhds (show 0/θ+0 < 1 by simp))
  filter_upwards [h,eventually_gt_atTop 0] with N hN hN'
  rw [log_sqrt (by positivity)] at hN
  apply (div_le_one (show 0 < √(N:ℝ) by positivity)).mp
  convert hN.le using 1
  ring

def probe (N : ℕ) (ρ θ x : ℝ) := ⌊radiusShift N ρ θ+x⌋₊

theorem probe_bounds (hp : 0 < ρ) (hs : ρ < 1) (hθ : 0 < θ)
    (hc : 0 < c) (he : ρ < c*q*(1-ρ)) (x : ℝ) :
    ∀ᶠ N : ℕ in atTop, let k := probe N ρ θ x
      k ≤ N ∧ |(k:ℝ)-N*ρ| + 1 ≤ √N ∧ (k:ℝ) ≤ c*q*((N:ℝ)-k) ∧
      x-1 < (k:ℝ)-radiusShift N ρ θ ∧ (k:ℝ)-radiusShift N ρ θ ≤ x := by
  have hg : 0 < (c*q*(1-ρ)-ρ)/(1+c*q) := div_pos (sub_pos.mpr he) (by positivity)
  filter_upwards [root_small hp,root_small (sub_pos.mpr hs),root_small hg,
    log_small θ (|x|+2),eventually_ge_atTop 1] with N h1 h2 h3 h4 hN
  have h5 : 0 ≤ log N/(2*θ) :=
    div_nonneg (log_nonneg (by exact_mod_cast hN)) (by positivity)
  let k := probe N ρ θ x
  have hlo : radiusShift N ρ θ + x < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hhi : (k:ℝ) ≤ radiusShift N ρ θ + x := Nat.floor_le (by
    unfold radiusShift
    linarith only [h1,h4,h5,neg_le_abs x])
  have hδ : |(k:ℝ)-N*ρ| + 1 ≤ √N := by
    rw [← le_sub_iff_add_le, abs_le]
    unfold radiusShift at hlo hhi
    constructor <;> linarith only [hlo,hhi,h4,h5,neg_le_abs x,le_abs_self x]
  have hk := le_trans (le_abs_self ((k:ℝ)-N*ρ)) (le_sub_iff_add_le.mpr hδ)
  refine ⟨?_,hδ,?_,by linarith only [hlo],by linarith only [hhi]⟩
  · exact_mod_cast (show (k:ℝ) ≤ N by linarith only [hk,h2])
  · rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at h3
    have h := mul_le_mul_of_nonneg_right hk (show 0 ≤ 1+c*q by positivity)
    change (k:ℝ) ≤ _
    linarith only [h,h3,show 0 ≤ c*q by positivity]

theorem sample (hq : 0 < q) (hp : 0 < ρ) (hs : ρ < 1)
    (he : θ = log ((q:ℝ)*(1-ρ)/ρ)) (hθ : 0 < θ)
    (ht : t = -(1-ρ)*log (1-ρ)-ρ*log ρ+ρ*log (q:ℝ))
    (hc : 0 < c) (hg : ρ < c*q*(1-ρ)) (x : ℝ) :
    ∀ᶠ N : ℕ in atTop, let k := probe N ρ θ x
      0 < (term N q k:ℝ) ∧ (1-c)*(volume N q (k+1) : ℝ) ≤ term N q k ∧
      |log (term N q k) - (N*t + θ*((k:ℝ)-radiusShift N ρ θ) -
        (log ρ + log (1-ρ))/2)| ≤ 1 + err ρ + err (1-ρ) ∧
      x-1 < (k:ℝ)-radiusShift N ρ θ ∧ (k:ℝ)-radiusShift N ρ θ ≤ x := by
  filter_upwards [probe_bounds hp hs hθ hc hg x,eventually_gt_atTop 0] with N hh hN
  obtain ⟨hk,hx,hr,hd⟩ := hh
  exact ⟨Nat.cast_pos.mpr (Nat.mul_pos (Nat.choose_pos hk) (pow_pos hq _)),
    volume_bound hk hc.le hr,local_term hq hp hs he ht hθ hN hk hx,hd⟩

end OsculatingCongruences.Arithmetic
