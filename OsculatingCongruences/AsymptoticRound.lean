module
public import OsculatingCongruences.AsymptoticBound

/-! An integral approximation with square-root gaps inside ties and
a freely prescribed constant shift of the logarithmic correction. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Jet.Cost
open Real Finset Filter Topology Rate Shape

variable {d N : ℕ} {s : Fin d → ℝ} {u : Fin d → ℕ}

def perturb (s : Fin d → ℝ) (i : Fin d) :=
  ∑ j : Fin d, if s i = s j then (j.val:ℝ) - i.val else 0

theorem perturb_zero {w : Fin d → ℝ} (hw : ∀ i j, s i = s j → w i = w j) :
    (∑ i, perturb s i * w i) = 0 := by
  unfold perturb
  simp_rw [sum_mul]
  suffices (∑ i, ∑ j, (if s i = s j then (j.val:ℝ) - i.val else 0)*w i) =
      -(∑ i, ∑ j, (if s i = s j then (j.val:ℝ) - i.val else 0)*w i) by linarith
  conv_rhs => rw [sum_comm,←sum_neg_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [←sum_neg_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : s i = s j
  · rw [ite_eq_left h,ite_eq_left h.symm,hw i j h]; ring
  simp [h,Ne.symm h]

theorem perturb_gap {i j : Fin d} (h : i < j) (he : s i = s j) :
    perturb s j < perturb s i := by
  unfold perturb
  have hij : (i.val:ℝ) < j.val := by exact_mod_cast h
  refine sum_lt_sum (fun k _ => ?_) ⟨i,mem_univ _,?_⟩
  · rw [he]
    split <;> linarith
  · rw [ite_eq_left he.symm,ite_eq_left rfl]; linarith

variable (s) (p q : Fin d)
def drift (i : Fin d) := ((if i = q then 1 else 0) - (if i = p then 1 else 0)) /
  (log (s p) - log (s q))

def target (C : ℝ) (N : ℕ) (i : Fin d) :=
  N*s i + √N*perturb s i + (beta s * log N + C)*drift s p q i

theorem target_sum (C : ℝ) (N : ℕ) (h : Profile s) :
    (∑ i, target s p q C N i) = N := by
  have hz : (∑ i, perturb s i) = 0 := by
    simpa using (perturb_zero (s := s) (w := fun _ => 1) (by simp))
  have hw : (∑ i, drift s p q i) = 0 := by
    simp [drift,←sum_div,sum_sub_distrib]
  simp [target,sum_add_distrib,←mul_sum,h.sum,hz,hw]

theorem target_cost (C : ℝ) (N : ℕ) (h : Profile s) (he : s q < s p) :
    (∑ i, -((target s p q C N i - N * s i) * log (s i))) = beta s * log N + C := by
  have hz := perturb_zero (s := s) (w := fun i => log (s i)) (fun _ _ e => congrArg _ e)
  have hw : (∑ i, drift s p q i * log (s i)) = -1 := by
    have hne := (log_lt_log (h.pos q) he).ne'
    simp only [drift,div_mul_eq_mul_div,←sum_div,sub_mul,ite_mul,zero_mul,
      one_mul,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]
    rw [←neg_sub,neg_div,div_self (sub_ne_zero.mpr hne)]
  have ht (i) : -((target s p q C N i - N * s i) * log (s i)) =
      -(√N*(perturb s i * log (s i)) + (beta s * log N + C)*(drift s p q i * log (s i))) := by
    unfold target; ring
  simp_rw [ht]
  rw [sum_neg_distrib,sum_add_distrib,←mul_sum,←mul_sum,hz,hw]
  ring

def rounded (p : Fin d) (N : ℕ) (f : Fin d → ℝ) (i : Fin d) :=
  ⌊f i⌋₊ + if i = p then N + offset d - ∑ j, ⌊f j⌋₊ else 0

def roundingBound (d : ℕ) : ℝ := d + (offset d:ℝ) + 2

theorem rounded_estimate (N : ℕ) {f : Fin d → ℝ}
    (hs : ∑ i, f i = N) (hp : ∀ i, 0 ≤ f i) :
    (∑ i, rounded p N f i) = N + offset d ∧
    ∀ i, |(rounded p N f i:ℝ) - f i| ≤ roundingBound d := by
  have hl : (∑ i, ⌊f i⌋₊) ≤ N := by
    exact_mod_cast (show (∑ i, (⌊f i⌋₊:ℝ)) ≤ N from
      (sum_le_sum (fun i _ => Nat.floor_le (hp i))).trans hs.le)
  have hu : N ≤ (∑ i, ⌊f i⌋₊) + d := by
    have h : (N:ℝ) ≤ (∑ i, ((⌊f i⌋₊:ℝ) + 1)) := hs.ge.trans
      (sum_le_sum (fun i _ => (Nat.lt_floor_add_one (f i)).le))
    simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
    exact_mod_cast h
  constructor
  · simp only [rounded,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
    omega
  intro i
  have h₁ : (⌊f i⌋₊:ℝ) ≤ rounded p N f i := by exact_mod_cast (show ⌊f i⌋₊ ≤ _ by unfold rounded; omega)
  have h₂ : (rounded p N f i:ℝ) ≤ (⌊f i⌋₊:ℝ) + d + offset d := by
    exact_mod_cast (show rounded p N f i ≤ ⌊f i⌋₊ + d + offset d by unfold rounded; split <;> omega)
  unfold roundingBound
  rw [abs_le]
  constructor <;> linarith [Nat.lt_floor_add_one (f i),Nat.floor_le (hp i),
    Nat.cast_nonneg (α := ℝ) d,Nat.cast_nonneg (α := ℝ) (offset d)]

def candidate (C : ℝ) (N : ℕ) := rounded p N (target s p q C N)

theorem sqrt_limit : Tendsto (fun N : ℕ => √N) atTop atTop :=
  tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

theorem log_limit : Tendsto (fun N : ℕ => log N / √N) atTop (𝓝 0) := by
  have h : Tendsto (fun N : ℕ => log (√N)/√N) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp sqrt_limit
  have h' : Tendsto (fun N : ℕ => 2*(log (√N)/√N)) atTop (𝓝 0) := by
    simpa using h.const_mul 2
  exact h'.congr (fun N => by rw [log_sqrt (by positivity)]; ring)

theorem target_limit (C : ℝ) (i) :
    Tendsto (fun N => (target s p q C N i - N*s i)/√N) atTop (𝓝 (perturb s i)) := by
  have h := ((log_limit.const_mul (beta s)).add (sqrt_limit.const_div_atTop C)).mul_const
    (drift s p q i)
  have hh := h.const_add (perturb s i)
  simp only [mul_zero,add_zero,zero_mul] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hn
  unfold target
  field_simp
  ring

theorem target_nonneg (C : ℝ) (h : Profile s) :
    ∀ᶠ N in atTop, ∀ i, 0 ≤ target s p q C N i := by
  rw [eventually_all]
  intro i
  have hlim : Tendsto (fun N => target s p q C N i / N) atTop (𝓝 (s i)) := by
    have he := ((target_limit s p q C i).div_atTop sqrt_limit).const_add (s i)
    rw [add_zero] at he
    refine he.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hn
    rw [div_div, ←sq,sq_sqrt (by positivity)]
    field_simp
    ring
  exact (hlim.eventually_const_lt (h.pos i)).mono fun N hN => by
    by_contra! he
    exact not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg he.le (by positivity)) hN

theorem candidate_shift (C : ℝ) (h : Profile s) (i) :
    Tendsto (fun N => shift N (candidate s p q C N i) (s i)) atTop (𝓝 (perturb s i)) := by
  have hp : Tendsto (fun N => ((candidate s p q C N i:ℝ) - target s p q C N i)/√N)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (sqrt_limit.const_div_atTop (-roundingBound d))
      (sqrt_limit.const_div_atTop (roundingBound d)) ?_ ?_
    · filter_upwards [target_nonneg s p q C h] with N hn
      exact div_le_div_of_nonneg_right (abs_le.mp
        ((rounded_estimate p N (target_sum s p q C N h) hn).2 i)).1 (by positivity)
    filter_upwards [target_nonneg s p q C h] with N hn
    exact div_le_div_of_nonneg_right (abs_le.mp
      ((rounded_estimate p N (target_sum s p q C N h) hn).2 i)).2 (by positivity)
  have h' := (hp.add (target_limit s p q C i)).add (sqrt_limit.const_div_atTop 1)
  simp only [zero_add,add_zero] at h'
  exact h'.congr (fun N => by unfold shift; ring)

def roundingError (s : Fin d → ℝ) := ∑ i, (roundingBound d + 1)*|log (s i)|

theorem candidate_cost (C : ℝ) (h : Profile s) (he : s q < s p) :
    ∀ᶠ N in atTop, |excess N s (candidate s p q C N) - C| ≤ roundingError s := by
  filter_upwards [target_nonneg s p q C h] with N hn
  unfold excess
  rw [sub_sub,←target_cost s p q C N h he,delta,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  have h' : |(candidate s p q C N i:ℝ) - target s p q C N i| ≤ roundingBound d :=
    (rounded_estimate p N (target_sum s p q C N h) hn).2 i
  rw [show -(((candidate s p q C N i:ℝ)-N*s i+1/2)*log (s i)) -
      -((target s p q C N i-N*s i)*log (s i)) =
      -(((candidate s p q C N i:ℝ)-target s p q C N i+1/2)*log (s i)) by ring,
    abs_neg,abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr (by
    obtain ⟨h₁,h₂⟩ := abs_le.mp h'
    constructor <;> linarith)) (abs_nonneg _)

end OsculatingCongruences.Jet.Cost
