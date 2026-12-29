module

public import OsculatingCongruences.Shape
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! The entropy optimizer for a prescribed lower bound on the width. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Jet.Rate

open Filter Topology Real

variable {d : ℕ} {p q : Fin d} {t x : ℝ}

def entropy (r : Fin d → ℝ) : ℝ := ∑ i, -(r i * log (r i))

def weight (p q : Fin d) (x : ℝ) (i : Fin d) : ℝ :=
  if i = p then 1 else if i = q then x ^ 2 else x

def normalizer (p q : Fin d) (x : ℝ) : ℝ := ∑ i, weight p q x i

def tilt (p q : Fin d) (x : ℝ) (i : Fin d) : ℝ := weight p q x i / normalizer p q x

theorem weight_nonneg (p q : Fin d) (hx : 0 ≤ x) (i : Fin d) : 0 ≤ weight p q x i := by
  unfold weight
  split_ifs <;> positivity

theorem normalizer_pos (p q : Fin d) (hx : 0 ≤ x) : 0 < normalizer p q x :=
  Finset.sum_pos' (fun i _ => weight_nonneg p q hx i)
    ⟨p, Finset.mem_univ _, by simp [weight]⟩

theorem tilt_pos (p q : Fin d) (hx : 0 < x) (i : Fin d) : 0 < tilt p q x i := by
  apply div_pos _ (normalizer_pos p q hx.le)
  unfold weight
  split_ifs <;> positivity

theorem tilt_sum (p q : Fin d) (hx : 0 ≤ x) : (∑ i, tilt p q x i) = 1 := by
  unfold tilt
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [← div_eq_mul_inv]
  exact div_self (normalizer_pos p q hx).ne'

theorem tilt_anti (hp : p.val = 0) (hq : q.val + 1 = d) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    Antitone (tilt p q x) := by
  intro i j hij
  apply div_le_div_of_nonneg_right _ (normalizer_pos p q hx).le
  have hs : x ^ 2 ≤ x := by nlinarith
  unfold weight
  split_ifs <;> first | omega | linarith

theorem tilt_left (hx : 0 ≤ x) (hx' : x < 1) (i : Fin d) (hi : p < i) :
    tilt p q x i < tilt p q x p := by
  apply (div_lt_div_iff_of_pos_right (normalizer_pos p q hx)).mpr
  simp only [weight, ite_eq_right hi.ne', ite_true]
  split_ifs <;> nlinarith

theorem tilt_right (hpq : p < q) (hx : 0 < x) (hx' : x < 1) (i : Fin d) (hi : i < q) :
    tilt p q x q < tilt p q x i := by
  apply (div_lt_div_iff_of_pos_right (normalizer_pos p q hx.le)).mpr
  simp only [weight, ite_eq_right hpq.ne', ite_eq_right hi.ne, ite_true]
  split_ifs <;> nlinarith

theorem tilt_middle (p q : Fin d) (x : ℝ) (i j : Fin d)
    (hi : p < i) (hi' : i < q) (hj : p < j) (hj' : j < q) :
    tilt p q x i = tilt p q x j := by
  simp [tilt, weight, hi.ne', hi'.ne, hj.ne', hj'.ne]

theorem tilt_continuous (p q i : Fin d) : ContinuousOn (fun x => tilt p q x i) (Set.Icc 0 1) := by
  have hw (k : Fin d) : Continuous (fun x => weight p q x k) := by
    unfold weight
    split_ifs <;> fun_prop
  have hz : Continuous (normalizer p q) := continuous_finsetSum _ (fun k _ => hw k)
  exact (hw i).continuousOn.div hz.continuousOn fun x hx => (normalizer_pos _ _ hx.1).ne'

theorem entropy_continuous (p q : Fin d) :
    ContinuousOn (fun x => entropy (tilt p q x)) (Set.Icc 0 1) := by
  unfold entropy
  exact continuousOn_finsetSum _ (fun i _ =>
    (continuous_mul_log.comp_continuousOn (tilt_continuous p q i)).neg)

theorem entropy_zero (p q : Fin d) : entropy (tilt p q 0) = 0 := by
  have hz : normalizer p q 0 = 1 := by simp [normalizer, weight]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i = p <;> simp [tilt, weight, hz, hi]

theorem entropy_one (p q : Fin d) : entropy (tilt p q 1) = log d := by
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast p.pos.ne'
  have hz : normalizer p q 1 = d := by simp [normalizer, weight]
  simp [entropy, tilt, weight, hz, log_inv]
  field_simp

/-- The largest parameter at entropy t has larger entropy immediately to its right.
No monotonicity assumption is required. -/
theorem boundary (p q : Fin d) (ht : 0 < t) (ht' : t < log d) :
    ∃ x, 0 < x ∧ x < 1 ∧ entropy (tilt p q x) = t ∧
      ∀ y, x < y → y ≤ 1 → t < entropy (tilt p q y) := by
  let f := fun x => entropy (tilt p q x)
  have hc : ContinuousOn f (Set.Icc 0 1) := entropy_continuous _ _
  have ha : f 0 < t := by simpa only [f, entropy_zero] using ht
  have hb : t < f 1 := by simpa only [f, entropy_one] using ht'
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc zero_le_one hc
    (show t ∈ Set.Icc (f 0) (f 1) from ⟨ha.le, hb.le⟩)
  have hs : IsCompact (Set.Icc 0 1 ∩ f ⁻¹' {t}) :=
    isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) Set.inter_subset_left
  obtain ⟨y, ⟨hy, hy'⟩, hmax⟩ := hs.exists_isMaxOn ⟨x, hx, he⟩ continuousOn_id
  change f y = t at hy'
  have h0 : 0 < y := hy.1.lt_of_ne fun h => ha.ne (by rw [h, hy'])
  have h1 : y < 1 := hy.2.lt_of_ne fun h => hb.ne (by rw [← h, hy'])
  refine ⟨y, h0, h1, hy', ?_⟩
  intro z hz hz'
  by_contra! hf
  obtain ⟨w, hw, hw'⟩ := intermediate_value_Icc hz'
    (hc.mono (Set.Icc_subset_Icc (h0.trans hz).le le_rfl))
    (show t ∈ Set.Icc (f z) (f 1) from ⟨hf, hb.le⟩)
  exact (hz.trans_le hw.1).not_ge (hmax (show w ∈ Set.Icc 0 1 ∩ f ⁻¹' {t} from
    ⟨⟨(h0.trans hz).le.trans hw.1, hw.2⟩, hw'⟩))


theorem tangent_strict {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) (hne : u ≠ v) :
    -(u * log u) < v - u - u * log v := by
  rcases hu.eq_or_lt with he | h
  · subst u
    simpa using hv
  have h' := log_lt_sub_one_of_pos (div_pos hv h) (mt (div_eq_one_iff_eq h.ne').mp hne.symm)
  rw [log_div hv.ne' h.ne'] at h'
  have h'' := mul_lt_mul_of_pos_left h' h
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ h.ne'] at h''
  linarith

theorem entropy_strict {r s : Fin d → ℝ} (hr : ∀ i, 0 ≤ r i) (hs : ∀ i, 0 < s i)
    (hr' : ∑ i, r i = 1) (hs' : ∑ i, s i = 1) (hne : r ≠ s) :
    entropy r < -(∑ i, r i * log (s i)) := by
  have h (i : Fin d) : -(r i * log (r i)) ≤ s i - r i - r i * log (s i) := by
    by_cases he : r i = s i
    · simp [he]
    · exact (tangent_strict (hr i) (hs i) he).le
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  have ht := Finset.sum_lt_sum (s := Finset.univ) (fun i _ => h i)
    ⟨j, Finset.mem_univ _, tangent_strict (hr j) (hs j) hj⟩
  simpa only [entropy, Finset.sum_sub_distrib, hr', hs', sub_self, zero_sub] using ht

theorem cross_entropy (hpq : p < q) (hx : 0 < x) {r : Fin d → ℝ} (hr : ∑ i, r i = 1) :
    -(∑ i, r i * log (tilt p q x i)) =
      log (normalizer p q x) - (1 - (r p - r q)) * log x := by
  have h (i : Fin d) : r i * log (tilt p q x i) =
      (r i - (if i = p then r i else 0) + (if i = q then r i else 0)) * log x -
        r i * log (normalizer p q x) := by
    have hw : 0 < weight p q x i := by unfold weight; split_ifs <;> positivity
    rw [tilt, log_div hw.ne' (normalizer_pos p q hx.le).ne']
    unfold weight
    split_ifs with h1 h2
    · exact (hpq.ne (h1.symm.trans h2)).elim
    · rw [log_one]; ring
    · rw [log_pow]; push_cast; ring
    · ring
  simp only [h, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, hr]
  ring

theorem unique_profile (hpq : p < q) (hx : 0 < x) (hx' : x < 1)
    {r : Fin d → ℝ} (hr : ∀ i, 0 ≤ r i) (hr' : ∑ i, r i = 1)
    (he : entropy (tilt p q x) ≤ entropy r)
    (hw : tilt p q x p - tilt p q x q ≤ r p - r q) :
    r = tilt p q x := by
  by_contra hne
  have h := entropy_strict hr (tilt_pos p q hx) hr' (tilt_sum p q hx.le) hne
  rw [cross_entropy hpq hx hr'] at h
  unfold entropy at he
  rw [Finset.sum_neg_distrib, cross_entropy hpq hx (tilt_sum p q hx.le)] at he
  unfold entropy at h
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hw) (log_neg hx hx').le]

end OsculatingCongruences.Jet.Rate
