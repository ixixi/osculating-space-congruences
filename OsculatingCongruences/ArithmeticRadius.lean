module
public import OsculatingCongruences.ArithmeticRadiusSample

/-! The exact logarithmic correction for the first volume crossing. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Arithmetic
open Real Filter Topology Jet.Rate Finset

variable {N q k l T : ℕ}

theorem bracket (h : volume N q (k+1) ≤ T) (h' : T < volume N q (l+1)) :
    ∃ r : ℕ, volume N q r ≤ T ∧ T < volume N q (r+1) ∧ k < r ∧ r ≤ l := by
  have hex : ∃ r, T < volume N q (r+1) := ⟨l,h'⟩
  let r := Nat.find hex
  have hr : T < volume N q (r+1) := Nat.find_spec hex
  have hk : k < r := by
    by_contra! he
    exact hr.not_ge ((volume_mono N q (Nat.succ_le_succ he)).trans h)
  refine ⟨r,?_,hr,hk,Nat.find_min' hex h'⟩
  have hh : ¬T < volume N q (r-1+1) := Nat.find_min hex (show r-1 < r by omega)
  rwa [Nat.sub_add_cancel (show 1 ≤ r by omega),not_lt] at hh

theorem radius (hq : 0 < q) {ρ : ℝ} (hp : 0 < ρ) (hs : ρ < 1)
    (hθ : 0 < log ((q:ℝ)*(1-ρ)/ρ)) {t : ℝ}
    (ht : t = -(1-ρ)*log (1-ρ)-ρ*log ρ+ρ*log (q:ℝ)) :
    ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ∃ r : ℕ,
      (∑ i ∈ range r, N.choose i * q^i) ≤ cutoffT t N ∧
      cutoffT t N < (∑ i ∈ range (r+1), N.choose i * q^i) ∧
      |(r:ℝ)-N*ρ-log N/(2*log ((q:ℝ)*(1-ρ)/ρ))| ≤ C := by
  let θ := log ((q:ℝ)*(1-ρ)/ρ)
  have hpθ : 0 < θ := hθ
  have hρ : 0 < 1-ρ := sub_pos.mpr hs
  have hh := (log_pos_iff (by positivity)).mp hθ
  rw [lt_div_iff₀ hp,one_mul] at hh
  obtain ⟨c,hc,hc'⟩ := exists_between ((div_lt_one (by positivity)).mpr hh)
  have hc0 : 0 < c := lt_trans (by positivity) hc
  rw [div_lt_iff₀ (by positivity),← mul_assoc] at hc
  let B := (log ρ+log (1-ρ))/2
  let E := 1+err ρ+err (1-ρ)
  let x := (log (1-c)+B-E)/θ
  let y := (E+B)/θ+1
  have ex : θ*x = log (1-c)+B-E := mul_div_cancel₀ _ hpθ.ne'
  have ey : θ*(y-1) = E+B := by unfold y; rw [add_sub_cancel_right,mul_div_cancel₀ _ hpθ.ne']
  refine ⟨max (1-x) y,?_⟩
  filter_upwards [sample hq hp hs rfl hpθ ht hc0 hc x,
    sample hq hp hs rfl hpθ ht hc0 hc y] with N hx hy
  let k := probe N ρ θ x
  let l := probe N ρ θ y
  obtain ⟨hk,hb,hx',hkl,hkr⟩ := hx
  obtain ⟨hl,_,hy',hll,hlr⟩ := hy
  change |log (term N q k) - (N*t + θ*((k:ℝ)-radiusShift N ρ θ) - B)| ≤ E at hx'
  change |log (term N q l) - (N*t + θ*((l:ℝ)-radiusShift N ρ θ) - B)| ≤ E at hy'
  have hlow : volume N q (k+1) ≤ cutoffT t N := by
    apply Nat.le_floor
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hc')
    refine le_trans hb ?_
    rw [← log_le_log_iff hk (by positivity), log_mul (by positivity) (by positivity),log_exp]
    linarith only [(abs_le.mp hx').2,mul_le_mul_of_nonneg_left hkr hpθ.le,ex]
  have hhigh : cutoffT t N < volume N q (l+1) := by
    apply (Nat.floor_lt (exp_pos _).le).mpr
    have he : (term N q l:ℝ) ≤ volume N q (l+1) := by rw [volume_succ,Nat.cast_add]; simp
    refine lt_of_lt_of_le ?_ he
    rw [← log_lt_log_iff (exp_pos _) hl,log_exp]
    linarith only [(abs_le.mp hy').1,mul_lt_mul_of_pos_left hll hpθ,ey]
  obtain ⟨r,hr,hr',hk',hl'⟩ := bracket hlow hhigh
  refine ⟨r,hr,hr',?_⟩
  rw [← sub_add_eq_sub_sub]
  change |(r:ℝ)-radiusShift N ρ θ| ≤ _
  rw [abs_le]
  constructor
  · have h : (k:ℝ) < r := by exact_mod_cast hk'
    linarith only [h,hkl,le_max_left (1-x) y]
  · have h : (r:ℝ) ≤ l := by exact_mod_cast hl'
    linarith only [h,hlr,le_max_right (1-x) y]

end OsculatingCongruences.Arithmetic
