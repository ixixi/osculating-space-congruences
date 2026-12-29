module
public import OsculatingCongruences.AsymptoticRound

/-! The matching high partition and bounds for every minimizer. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Jet.Cost
open Real Finset Filter Topology Rate Shape

variable {d N : ℕ} {s : Fin d → ℝ} {u : Fin d → ℕ}

def separation (s : Fin d → ℝ) (z : Fin d × Fin d) :=
  if s z.1 = s z.2 then perturb s z.1 - perturb s z.2 else s z.1 - s z.2

theorem sep_pos (h : Profile s) {z} (hz : z ∈ pairs d) : 0 < separation s z := by
  have he := (mem_filter.mp hz).2
  unfold separation
  split
  · next ha => exact sub_pos.mpr (perturb_gap he ha)
  · next ha => exact sub_pos.mpr (lt_of_le_of_ne (h.anti he.le) (Ne.symm ha))

variable (p q : Fin d)

theorem sep_limit (h : Profile s) (C : ℝ) (z) :
    Tendsto (fun N => diff N s (candidate s p q C N) z) atTop (𝓝 (separation s z)) := by
  have ha := (candidate_shift s p q C h z.1).sub (candidate_shift s p q C h z.2)
  by_cases he : s z.1 = s z.2
  · rw [separation,ite_eq_left he]
    refine ha.congr fun N => ?_
    simp only [diff,scale,shift,he,ite_true]
    ring
  rw [separation,ite_eq_right he]
  have hb := (ha.div_atTop sqrt_limit).const_add (s z.1 - s z.2)
  rw [add_zero] at hb
  refine hb.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hn
  simp only [shift,diff,scale,ite_eq_right he,←sub_div,div_div,←sq,sq_sqrt (Nat.cast_nonneg N)]
  field_simp
  ring

def gapSum (s : Fin d → ℝ) := ∑ z ∈ pairs d, log (separation s z / 2)
def cap (s : Fin d → ℝ) := ∑ i, (2 + 2*((perturb s i ^ 2 + 1) / s i))

theorem candidate_score (h : Profile s) (C : ℝ) :
    ∀ᶠ N in atTop, FullSize N (candidate s p q C N) ∧
      N * entropy s + excess N s (candidate s p q C N) + gapSum s - cap s ≤
        score N (candidate s p q C N) := by
  have hl : ∀ᶠ N in atTop, ∀ z ∈ pairs d, separation s z / 2 < diff N s (candidate s p q C N) z := by
    apply (eventually_all_finite (pairs d).finite_toSet).mpr
    exact fun z hz => (sep_limit p q h C z).eventually_const_lt (half_lt_self (sep_pos h hz))
  have hr : ∀ᶠ N in atTop, ∀ i, shift N (candidate s p q C N i) (s i) ^ 2 < perturb s i ^ 2 + 1 :=
    eventually_all.mpr fun i => ((candidate_shift s p q C h i).pow 2).eventually_lt_const
      (lt_add_one _)
  filter_upwards [hl,hr,eventually_gt_atTop (offset d),target_nonneg s p q C h]
    with N hn hm hk hv
  have hp : 0 < N := by omega
  have hu : FullSize N (candidate s p q C N) := by
    refine ⟨fun i j hij => ?_,(rounded_estimate p N (target_sum s p q C N h) hv).1⟩
    have he : (i,j) ∈ pairs d := mem_filter.mpr ⟨mem_univ _,hij⟩
    have hh := lt_trans (half_pos (sep_pos h he)) (hn _ he)
    rw [diff, lt_div_iff₀ (by unfold scale; split <;> positivity : 0 < scale N s (i,j)), zero_mul,
      sub_pos] at hh
    exact_mod_cast hh
  refine ⟨hu,?_⟩
  have hg : gapSum s ≤ ∑ z ∈ pairs d, log (diff N s (candidate s p q C N) z) :=
    sum_le_sum fun z hz => log_le_log (half_pos (sep_pos h hz)) (hn z hz).le
  have hc : ∑ i, residual N (candidate s p q C N i) (s i) ≤ cap s := by
    refine sum_le_sum fun i _ => ?_
    apply (residual_est hp (by have := hu.le i; omega) (h.pos i) (h.le i)).2.trans
    gcongr
    · exact (h.pos i).le
    · exact (hm i).le
  have hs : 0 ≤ surplus N := (stirling N hp).1
  linarith [centered_hook hp hu h]

theorem attainable (h : Profile s) (he : s q < s p) :
    ∃ L : ℝ, ∀ᶠ N in atTop, ∃ v, FullSize N v ∧ N*entropy s < score N v ∧
      excess N s v ≤ L := by
  let C := cap s - gapSum s + roundingError s + 1
  refine ⟨C + roundingError s,?_⟩
  filter_upwards [candidate_score p q h C,candidate_cost s p q C h he] with N hu hc
  obtain ⟨hl,hr⟩ := abs_le.mp hc
  refine ⟨_,hu.1,?_,by linarith⟩
  dsimp [C] at *
  linarith [hu.2]

end OsculatingCongruences.Jet.Cost
