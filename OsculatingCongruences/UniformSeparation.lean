module
public import OsculatingCongruences.RepresentationColumns
public import OsculatingCongruences.JetTheorem

/-! Uniform separation, with arbitrary column alphabet and arbitrary centres. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Jet.Uniform
open Rect Multi Rate Filter Topology Real Finset Representation Witness

variable {A B I ι : Type} [Fintype A] [Fintype B] [Fintype ι] [DecidableEq A] [DecidableEq B]
  {n N T K : ℕ} {t : ℝ} {e : A ≃ Row n} {X : ι → Matrix A B ℚ} {s : ι → ℕ}

/-- Combined assertions for a length budget K+1. -/
def Separates (N T : ℕ) (X : ι → Matrix A B ℚ) (s : ι → ℕ) : Prop :=
  (space (Fin N) X s ⊓ lowSpan Orbit T = ⊥) ∧
  BoundedRatio Orbit T (space (Fin N) X s) ∧
  Module.finrank ℚ (space (Fin N) X s) = ∑ i,
    (Fintype.card A * Fintype.card B + s i - 2).choose (Fintype.card A * Fintype.card B - 1)

theorem separate {c : ℕ} {l r : List (Height n)}
    (hp : Support (Fin N) T e c l r B) (hg : Gap l r)
    (hr : ∀ i, (X i).rank = Fintype.card A) (hd : Distinct X)
    (hs : ∑ i, s i ≤ l.length+r.length+1) (hN : ∑ i, s i ≤ N+1)
    (hpos : ∀ i, 0 < s i) : Separates N T X s :=
  ⟨intersection hr hd hs hg hp hpos, bounded hr hd hs hg hp hpos,
    dimension e hr hd (by simpa using hN) hpos⟩

theorem Design.le_N (d : Design n N t) : d.K ≤ N := by
  have h := d.opt.1.total
  exact (Nat.sub_le _ _).trans ((single_le_sum (f := part d.row) (fun _ _ => Nat.zero_le _)
    (mem_univ (first n))).trans_eq h)

theorem Design.maximum (d : Design n N t) (f : Pieri.Weight n → ℕ)
    (hf : ∀ v, FullSize N v → 0 < f v ∧ log (f v) = score N v) :
    IsMaximum n N (cutoffT t N) d.K f :=
  ⟨⟨d.row,d.opt.1,(high_iff (hf d.row d.opt.1).1 (hf d.row d.opt.1).2).mpr d.opt.2.1,rfl⟩,
    fun v hv ht => d.optimal_width hv ((high_iff (hf v hv).1 (hf v hv).2).mp ht)⟩

theorem Design.separate (d : Design n N t) {e : A ≃ Row (n+1)}
    (m : Model e B N) (he : m.HookSizes) (hr : ∀ i, (X i).rank = Fintype.card A)
    (hd : Distinct X) (hs : ∑ i, s i ≤ d.K+1) (hpos : ∀ i, 0 < s i) :
    Separates N (cutoffT t N) X s := by
  have h := d.size
  refine Uniform.separate (support_many m he d) d.full_gap hr hd ?_
    (hs.trans (Nat.add_le_add_right d.le_N 1)) hpos
  rw [List.length_cons]
  omega

theorem binary_separate {e : A ≃ Row 0} (m : Model e B N)
    (he : ∀ v, Antitone v → (∑ i, v i) = N → m.size v = Two.mult N (v 1))
    {i : ℕ} (hi : Two.Interval N T i)
    (hr : ∀ j, (X j).rank = Fintype.card A) (hd : Distinct X)
    (hs : ∑ j, s j ≤ N-2*i+1) (hpos : ∀ j, 0 < s j) : Separates N T X s := by
  have hg : Gap (free 0 (N-2*i) 0) [] := by simp [Gap]
  exact separate (support_binary m he hi) hg hr hd (by simpa [free] using hs) (by omega) hpos

theorem thresholds {c : ℝ} (hc : c < log ((n+3:ℕ) : ℝ)) :
    ∀ᶠ N : ℕ in atTop, ∀ T : ℕ, 1 ≤ T → (T:ℝ) ≤ exp (N*c) →
      ∃ t : ℝ, T = cutoffT t N ∧ Nonempty (Design n N t) := by
  filter_upwards [uniform_design n hc,eventually_gt_atTop 0] with N hd hn
  intro T ht he
  have hp : (1:ℝ) ≤ T := by exact_mod_cast ht
  have ht' := zero_lt_one.trans_le hp
  have hn' : 0 < (N:ℝ) := by positivity
  refine ⟨log T / N,?_,hd _ ⟨div_nonneg (log_nonneg hp) hn'.le,?_⟩⟩
  · rw [cutoffT,mul_div_cancel₀ _ hn'.ne',exp_log ht',Nat.floor_natCast]
  · rw [div_le_iff₀ hn',mul_comm]
    exact (log_le_iff_le_exp ht').mpr he

theorem binary_thresholds {c : ℝ} (hc : c < log 2) :
    ∀ᶠ N : ℕ in atTop, ∀ T : ℕ, 1 ≤ T → (T:ℝ) ≤ exp (N*c) → ∃ i, Two.Interval N T i := by
  filter_upwards [Two.middle_eventually hc] with N hn
  intro T ht he
  exact Two.high_interval ht ((Nat.le_floor he).trans_lt hn)

theorem box_count (l : List (Multi.Height n)) :
    ∑ i, boxes l i = (l.map fun h => h.val+1).sum := by
  induction l with
  | nil => simp [boxes]
  | cons h l ih =>
    have he : boxes (h::l) = strip h + boxes l := by ext; simp [boxes,strip]
    simp only [he,Pi.add_apply,sum_add_distrib,ih,List.map_cons,List.sum_cons,add_left_inj]
    let j : Row n := ⟨h.val,by have := h.isLt; omega⟩
    have e (i : Row n) : strip h i = if i ≤ j then 1 else 0 := rfl
    simp only [e,← card_filter]
    have hs : univ.filter (fun i => i ≤ j) = Iic j := by ext; simp
    rw [hs,Fin.card_Iic]

omit [DecidableEq A] [DecidableEq B] in
theorem all_shared {e : A ≃ Row (n+1)} (m : Model e B N) (he : m.HookSizes)
    {v : Pieri.Weight n} (hv : FullSize N v) (ht : (N:ℝ)*t < score N v) :
    ∃ l : List (Multi.Height (n+1)), l.length = width (first n) (last n) v ∧
      (n+3)*part v (last n) + (l.map fun h => h.val+1).sum = N ∧
      Support (Fin N) (cutoffT t N) e (part v (last n)) [] l B := by
  let c := part v (last n)
  let f (i : Fin (n+3)) := part v i - c
  obtain ⟨l,hl,he'⟩ := columns (v := f)
    (fun _ _ hij => Nat.sub_le_sub_right (part_anti hv.1 hij) _) (by simp [f,c])
  have hrow : (fun i => boxes l i + c) = part v := by
    ext i
    change Pieri.rows l i + c = _
    rw [he']
    exact Nat.sub_add_cancel (part_anti hv.1 (Fin.le_last i))
  refine ⟨l,hl,?_,?_⟩
  · have htot := hv.total
    rw [← hrow] at htot
    rw [sum_add_distrib,box_count,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at htot
    exact (add_comm _ _).trans htot
  intro p hp
  obtain ⟨V,F,q,r,hq,hr,rfl⟩ := hp
  cases hr
  rw [mul_one,mul_comm]
  have hw := he _ hv
  apply valid_seed m (part_anti hv.1) hv.total ((high_iff hw.1 hw.2).mpr ht)
  refine Submodule.subset_span ⟨F,?_⟩
  change Seed e B F (part v) (q * major e V ^ c)
  rw [← hrow]
  exact Seed.mul (seed_shared hq) (seed_power V c)

end OsculatingCongruences.Jet.Uniform
