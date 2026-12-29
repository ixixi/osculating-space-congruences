module
public import OsculatingCongruences.UniformRate

/-! An endpoint hook comparison. Only row one can lose boxes. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Jet.Uniform
open Real Finset Filter Topology Rate

theorem fact_step (a : ℕ) :
    log (a+1).factorial = log a.factorial + log ((a:ℝ)+1) := by
  have h : 0 < (a.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,log_mul (by positivity) h.ne',
    add_comm]

theorem fact_upper {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    log b.factorial - log a.factorial ≤ ((b:ℝ)-a) * log c := by
  induction b,hab using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    have he := ih (by omega)
    have hc := log_le_log (x := (b:ℝ)+1) (y := (c:ℝ)) (by positivity) (by exact_mod_cast hbc)
    rw [fact_step,Nat.cast_add,Nat.cast_one]
    linarith

theorem fact_lower {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    ((b:ℝ)-a) * log a ≤ log b.factorial - log a.factorial := by
  induction b,hab using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    have hc := log_le_log (x := (a:ℝ)) (y := (b:ℝ)+1) (by positivity)
      (by exact_mod_cast (show a ≤ b+1 by omega))
    rw [fact_step,Nat.cast_add,Nat.cast_one]
    linarith

theorem log_loss {a b q : ℝ} (ha : 0 < a) (hb : 1 ≤ b) (hq : 0 ≤ q)
    (h : a - b ≤ q) : log a - log b ≤ q := by
  have hp : 0 < b := by linarith
  rw [← log_div ha.ne' hp.ne']
  apply (log_le_sub_one_of_pos (div_pos ha hp)).trans
  rw [sub_le_iff_le_add,div_le_iff₀ hp]
  nlinarith

variable {n N : ℕ} {u v : Fin (n+3) → ℕ}

theorem endpoint (hu : FullSize N u) (hv : FullSize N v)
    (h : ∀ i, i ≠ first n → u i ≤ v i)
    (he : exp (2*(Shape.pairs (n+3)).card) * (v (second n) : ℝ) ≤ v (first n)) :
    score N u ≤ score N v := by
  let p := first n
  let s := second n
  let R := univ.erase p
  let q := (u p : ℝ) - v p
  have hp : 0 < v p := Nat.zero_lt_of_lt (hv.1 (show p < s by simp [p,s,first,second]))
  have hs : 0 < v s := Nat.zero_lt_of_lt
    (hv.1 (show s < last n by simp [s,last,second,Fin.lt_def]))
  have hi (i : Fin (n+3)) (h : i ≠ p) : s ≤ i := by
    simp only [p,first,ne_eq,Fin.ext_iff,Fin.val_zero] at h
    simp [s,second,Fin.le_def]
    omega
  have hm (i) (h' : i ∈ R) : u i ≤ v i := h i (mem_erase.mp h').1
  have htotal : ∑ i, (u i : ℝ) = ∑ i, (v i : ℝ) := by
    exact_mod_cast hu.2.trans hv.2.symm
  have hsum : (∑ i ∈ R, ((v i : ℝ)-u i)) = q := by
    rw [sum_sub_distrib]
    simp only [R,sum_erase_eq_sub (mem_univ _),htotal,q]
    ring
  have hq : 0 ≤ q := hsum ▸ (sum_nonneg fun i h =>
    sub_nonneg.mpr (Nat.cast_le.mpr (hm i h)))
  have hfirst : v p ≤ u p := Nat.cast_le.mp (sub_nonneg.mp hq)
  have hup (i) : (u i : ℝ) - v i ≤ q := by
    by_cases h' : i = p
    · rw [h']
    exact (sub_nonpos.mpr (Nat.cast_le.mpr (h i h'))).trans hq
  have hdown (i) : (v i : ℝ) - u i ≤ q := by
    by_cases h' : i = p
    · rw [h']; exact (sub_nonpos.mpr (Nat.cast_le.mpr hfirst)).trans hq
    rw [← hsum]
    exact single_le_sum (f := fun j => (v j : ℝ) - u j)
      (fun j hj => sub_nonneg.mpr (Nat.cast_le.mpr (hm j hj))) (mem_erase.mpr ⟨h',mem_univ _⟩)
  have hl (z : Fin (n+3) × Fin (n+3)) (hz : z ∈ Shape.pairs (n+3)) :
      log ((u z.1:ℝ) - u z.2) - log ((v z.1:ℝ) - v z.2) ≤ 2*q := by
    have hlt := (mem_filter.mp hz).2
    have hle : v z.2 + 1 ≤ v z.1 := hv.1 hlt
    exact log_loss (sub_pos.mpr (Nat.cast_lt.mpr (hu.1 hlt)))
      (by rw [le_sub_iff_add_le,add_comm]; exact_mod_cast hle) (by positivity)
      (by linarith [hup z.1,hdown z.2])
  have hL := sum_le_sum hl
  rw [sum_const,nsmul_eq_mul,sum_sub_distrib] at hL
  have hb (i) (hi' : i ∈ R) :
      log (v i).factorial - log (u i).factorial ≤ ((v i : ℝ)-u i) * log (v s) :=
    fact_upper (hm i hi') (hv.1.antitone (hi i (mem_erase.mp hi').1))
  have hB := sum_le_sum hb
  rw [← sum_mul,hsum,sum_sub_distrib] at hB
  simp only [R,sum_erase_eq_sub (mem_univ _)] at hB
  have hx : 0 < (v s : ℝ) := by positivity
  have hd := log_le_log (mul_pos (exp_pos _) hx) he
  rw [log_mul (exp_pos _).ne' hx.ne',log_exp] at hd
  change _ ≤ log (v p) at hd
  have hD := mul_le_mul_of_nonneg_left hd hq
  have hf := fact_lower hp hfirst
  change q * _ ≤ _ at hf
  unfold score Hook.logHook
  linarith

variable {τ : ℕ → ℝ}

theorem low_gap (n : ℕ) (c : ℝ) (ht : Tendsto τ atTop (𝓝 0)) :
    ∀ᶠ N in atTop, ∀ v : Fin (n+3) → ℕ, FullSize N v → score N v ≤ N * τ N →
      c * (v (second n) : ℝ) ≤ v (first n) := by
  classical
  by_contra! he
  obtain ⟨N,hN,hv⟩ := subseq_forall_of_frequently (x := id) (p := fun N =>
    ∃ v : Fin (n+3) → ℕ, FullSize N v ∧ score N v ≤ N * τ N ∧
      (v (first n):ℝ) < c * v (second n)) tendsto_id he
  change Tendsto N atTop atTop at hN
  choose v hv hb hl using hv
  simp only [id_eq] at hv hb
  have hcomp : ∀ᶠ k in atTop, (fun i => (v k i : ℝ) / N k) ∈
      Set.Icc (fun _ : Fin (n+3) => (0:ℝ)) (fun _ => (2:ℝ)) := by
    filter_upwards [hN.eventually (eventually_ge_atTop (offset (n+3))),
      hN.eventually (eventually_gt_atTop 0)] with k hk hn
    refine ⟨fun i => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), fun i => ?_⟩
    apply (div_le_iff₀ (by positivity : 0 < (N k : ℝ))).mpr
    change (v k i : ℝ) ≤ 2 * (N k : ℝ)
    exact_mod_cast (show v k i ≤ 2 * N k by have := (hv k).le i; omega)
  obtain ⟨r,hr,j,hj,hlim⟩ := isCompact_Icc.tendsto_subseq' hcomp.frequently
  have hd := hN.comp hj.tendsto_atTop
  have hh : ∀ i, Tendsto (fun k => (v (j k) i : ℝ) / N (j k)) atTop (𝓝 (r i)) :=
    tendsto_pi_nhds.mp hlim
  have hsp := low_limit (p := first n) rfl hd (u := v ∘ j)
    (Eventually.of_forall fun k => hv (j k)) hh hr.1 ht (Eventually.of_forall fun k => hb (j k))
  have h' : r (first n) ≤ c * r (second n) := by
    apply le_of_tendsto_of_tendsto (hh (first n)) ((hh (second n)).const_mul c)
    refine Eventually.of_forall fun k => ?_
    dsimp only
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hl (j k)).le (Nat.cast_nonneg _)
  have hne : second n ≠ first n := by simp [second,first]
  exact one_pos.not_ge (by simpa [hsp,spike,hne] using h')

theorem zero_supported (n : ℕ) (ht : Tendsto τ atTop (𝓝 0)) :
    ∀ᶠ N in atTop, ∀ u v : Fin (n+3) → ℕ, FullSize N u → FullSize N v →
      N * τ N < score N u → (∀ i, i ≠ first n → u i ≤ v i) → N * τ N < score N v := by
  filter_upwards [low_gap n (exp (2*(Shape.pairs (n+3)).card)) ht] with N hn
  intro u v hu hv hs he
  by_contra! hh
  exact (hs.trans_le (endpoint hu hv he (hn v hv hh))).not_ge hh

end OsculatingCongruences.Jet.Uniform
