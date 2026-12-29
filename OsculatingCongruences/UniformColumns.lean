module
public import OsculatingCongruences.UniformHook
public import OsculatingCongruences.MultiSupport

/-! Free columns and flags along maximizing sequences. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Jet.Uniform
open Rate Filter Topology Real Finset Many Witness

variable {n N : ℕ} {t : ℝ} {τ : ℕ → ℝ}
  {u : ℕ → Fin (n+3) → ℕ} {r : Fin (n+3) → ℝ}

theorem varying_count (ht : ∀ᶠ N in atTop, 0 < τ N)
    (ho : ∀ᶠ N in atTop, Optimal N (first n) (last n) (τ N) (u N))
    (hr : ∀ i, Tendsto (fun N => (u N i : ℝ) / N) atTop (𝓝 (r i)))
    (hp : ∀ i, 0 < r i)
    (hl : r (last n) < r (first n)) :
    ∀ᶠ N in atTop, cutoffT (τ N) N < Fintype.card
      (Weight (Option (Fin n)) (Fin N) (width (first n) (last n) (u N)+1)) := by
  have hc := part_tendsto (ho.mono (fun _ h => h.1)) hr
  obtain ⟨m,hm⟩ := exists_nat_gt (r (first n) / r (second n))
  have hm' := (div_lt_iff₀ (hp _)).mp hm
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have h2 := ((hc (first n)).add h1).eventually_lt ((hc (second n)).const_mul (m:ℝ))
    (by rwa [add_zero])
  have h3 := (hc (last n)).eventually_lt (hc (first n)) hl
  have h4 := (Shape.unscale (hc (second n)) (hp _)).eventually
    (eventually_ge_atTop ((144*m*m+1:ℕ) : ℝ))
  have h5 := (Shape.unscale (hc (last n)) (hp _)).eventually
    (eventually_ge_atTop ((144*m*m:ℕ) : ℝ))
  filter_upwards [ht,ho,h2,h3,h4,h5,eventually_gt_atTop 0] with N hτ hN hA hC hB hE hpos
  have hn : (0 : ℝ) < N := by exact_mod_cast hpos
  field_simp at hA hC
  let v := part (u N)
  obtain ⟨w,hw⟩ := hist_reindex v
  have ha : v (first n)+1 ≤ m * v (second n) := by exact_mod_cast hA.le
  have hb : 144*m*m+1 ≤ v (second n) := by exact_mod_cast hB
  have he : 144*m*m ≤ v (last n) := by exact_mod_cast hE
  have hd : v (last n) ≤ v (first n) := by exact_mod_cast hC.le
  have hh : Interior (Fin N) (Fin n) (cutoffT (τ N) N) (width (first n) (last n) (u N)) := by
    refine ⟨v (first n),v (second n),v (last n),w,m,?_,?_,ha,by omega,he,?_⟩
    · simp only [← histogram_sum,hw,Function.comp_apply,(frequencyOrder n).sum_comp v,Fintype.card_fin]
      exact hN.1.total
    · exact (Nat.add_sub_of_le hd).symm
    · rw [hw,reindex_mult]
      exact hN.count hτ
  exact hh.count


theorem varying_certificate (ht : 0 < t) (ht' : t < log ((n+3:ℕ) : ℝ))
    (hτ : Tendsto τ atTop (𝓝 t))
    (hu : ∀ᶠ N in atTop, Optimal N (first n) (last n) (τ N) (u N) ∧
      Shape.Maximal (first n) (last n) (u N)) :
    ∀ᶠ N in atTop, ∃ c : Certificate n N (τ N), c.s.row = u N ∧ 0 < Pieri.short c := by
  have hp : (first n).val = 0 := rfl
  have hq : (last n).val+1 = n+3 := rfl
  have ho := hu.mono fun _ h => h.1
  have hs := ho.mono fun _ h => h.1
  have hm := hu.mono fun _ h => h.2
  have hlt := endpoints hp hq ht ht'
  obtain ⟨x,hx,hx',he,he'⟩ := boundary (first n) (last n) ht ht'
  have hr := tendsto_pi_nhds.mp (positive_limit hp hq hlt hτ ho hx hx' he he')
  let r := tilt (first n) (last n) x
  have hpos (i) : 0 < r i := tilt_pos _ _ hx i
  have hl (i) (hi : first n < i) : r i < r (first n) := tilt_left hx.le hx' i hi
  have hi (i) (hi : i < last n) : r (last n) < r i := tilt_right hlt hx hx' i hi
  have heq : r (second n) = r (penult n) :=
    tilt_middle _ _ _ _ _ (by simp [second,first]) (by simp [Fin.lt_def,second,last])
      (by simp [Fin.lt_def,first,penult]) (by simp [Fin.lt_def,last,penult])
  have ht0 := hτ.eventually_const_lt ht
  have hw := varying_count ht0 ho hr hpos (hl _ hlt)
  have hp' := part_tendsto hs hr
  have hfirst := (hp' (second n)).eventually_lt (hp' (first n)) (hl _ (by simp [first,second]))
  filter_upwards [hu,profiles hp hq hlt.ne hs hm hr hpos hl hi,
    group_count hs hr (hl _ hlt) heq, hw, ht0,hfirst,eventually_gt_atTop 0]
    with N hN hP hG hW htN hF hn
  obtain ⟨s,hs',hp',hq'⟩ := hP
  have hn' : 0 < (N : ℝ) := by positivity
  have hF' := (div_lt_div_iff_of_pos_right hn').mp hF
  rw [← hs'] at hN hG hW hF'
  exact ⟨⟨s,hp',hq',hN.1,hN.2,hN.1.large htN,hG,hW⟩,hs',
    Nat.sub_pos_of_lt (Nat.cast_lt.mp hF')⟩

def freeCols (n a b : ℕ) : List (Pieri.Height n) :=
  List.replicate a 0 ++ List.replicate b (Fin.last (n+1))

def start (c : ℕ) (l : List (Pieri.Height n)) : Pieri.Weight n := fun i => Pieri.rows l i + c

/-- Numerical data independent of the alphabets and representation choices.
One short column remains available after interpolation at the other points. -/
structure Design (n N : ℕ) (t : ℝ) where
  row : Pieri.Weight n
  opt : Optimal N (first n) (last n) t row
  a : ℕ
  b : ℕ
  c : ℕ
  mid : List (Pieri.Height n)
  length : a + 1 + b + mid.length = width (first n) (last n) row
  gaps : (n+3)^2 * mid.length ≤ width (first n) (last n) row
  origin : Pieri.Reach (start c mid) (a+1) b (part row)
  support : ∀ v : Pieri.Weight n, ∀ w : ℕ, FullSize N v → 0 < w → log w = score N v →
    Pieri.Reach (start c mid) (a+1) b (part v) → cutoffT t N < w

namespace Design
variable (d : Design n N t)
def tail := freeCols n d.a d.b
def K := width (first n) (last n) d.row

theorem size : d.tail.length + d.mid.length + 1 = d.K := by
  simp only [tail,freeCols,List.length_append,List.length_replicate,K,← d.length]
  omega

theorem gap : Multi.Gap d.tail d.mid := by
  have h := d.gaps
  rw [← d.length] at h
  simp only [Multi.Gap,tail,freeCols,List.length_append,List.length_replicate]
  by_cases he : d.mid.length = 0
  · simp [he]
  rw [Nat.mul_sub,Nat.mul_one,Nat.sub_mul,Nat.one_mul]
  have hh : 1 ≤ (n+1+2)^2 - 1 := by
    have := Nat.pow_le_pow_left (show 2 ≤ n+1+2 by omega) 2
    omega
  change 1 ≤ (n+3)^2 - 1 at hh
  change (n+3)^2 * d.mid.length - d.mid.length - ((n+3)^2 - 1) ≤ _
  omega

theorem full_gap : Multi.Gap (0 :: d.tail) d.mid := by
  have h := d.gap
  unfold Multi.Gap at *
  rw [List.length_cons]
  omega

theorem total {v : Pieri.Weight n} (h : Pieri.Reach (start d.c d.mid) (d.a+1) d.b v) :
    ∑ i, v i = N :=
  (Nat.add_right_cancel (h.total.trans d.origin.total.symm)).trans d.opt.1.total

theorem optimal_width {v : Pieri.Weight n} (hv : FullSize N v) (ht : (N:ℝ)*t < score N v) :
    width (first n) (last n) v ≤ d.K := by
  have he : first n ≤ last n := by simp [first,last]
  have hh := d.opt.2.2 v hv ht
  rw [shifted_width hv.1 he,shifted_width d.opt.1.1 he] at hh
  exact Nat.le_of_add_le_add_right hh

end Design

def positive (c : Certificate n N t) (h : 0 < Pieri.short c) : Design n N t where
  row := c.s.row
  opt := c.optimal
  a := Pieri.short c - 1
  b := Pieri.long c
  c := Pieri.full c
  mid := Pieri.mid c
  length := by
    rw [Nat.sub_add_cancel h,Pieri.middle]
    simpa [Pieri.free,Certificate.K] using Pieri.capacity c
  gaps := by rw [Pieri.middle]; exact c.groups
  origin := by
    rw [Nat.sub_add_cancel h]
    unfold start
    rw [Pieri.common_rows]
    exact Pieri.initial_shape c
  support := by
    intro v w hv hw hd hr
    rw [Nat.sub_add_cancel h] at hr
    unfold start at hr
    rw [Pieri.common_rows] at hr
    exact c.s.large (Pieri.Reach.occurs c hv hw hd hr) c.large

theorem columns {v : Pieri.Weight n} (hv : Antitone v) (hz : v (last n) = 0) :
    ∃ l : List (Pieri.Height n), l.length = v (first n) ∧ Pieri.rows l = v := by
  let m := v (first n)
  let S (j : Fin m) := univ.filter fun i => j.val < v i
  have lo (j : Fin m) (i : Fin (n+3)) (h : j.val < v i) : i.val + 1 ≤ #(S j) := by
    rw [← Fin.card_Iic]
    exact card_le_card fun k hk => mem_filter.mpr ⟨mem_univ _,h.trans_le (hv (mem_Iic.mp hk))⟩
  have hi (j : Fin m) (i : Fin (n+3)) (h : ¬ j.val < v i) : #(S j) ≤ i.val := by
    rw [← Fin.card_Iio]
    exact card_le_card fun k hk => mem_Iio.mpr (lt_of_not_ge fun hh =>
      h ((mem_filter.mp hk).2.trans_le (hv hh)))
  let col (j : Fin m) : Pieri.Height n := ⟨#(S j)-1,by
    have hl : #(S j) ≤ n+2 := hi j (last n) (by simp [hz])
    omega⟩
  refine ⟨List.ofFn col,List.length_ofFn,?_⟩
  funext i
  have hiff (j : Fin m) : i.val ≤ (col j).val ↔ j.val < v i := by
    have hp := lo j (first n) j.isLt
    simp only [col]
    exact ⟨fun h => by_contra fun hn => by have := hi j i hn; omega,
      fun h => by have := lo j i h; omega⟩
  have he (j : Fin m) : (if i.val ≤ (col j).val then 1 else 0 : ℕ) =
      (if j.val < v i then 1 else 0 : ℕ) := if_congr (hiff j) rfl rfl
  simp only [Pieri.rows,List.map_ofFn,List.sum_ofFn,Function.comp_apply,he]
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < v i then (1:ℕ) else 0),← card_filter]
  have he' : (range m).filter (fun k => k < v i) = range (v i) := by
    ext k
    simp only [mem_filter,mem_range]
    exact ⟨And.right,fun h => ⟨h.trans_le (hv (Fin.zero_le i)),h⟩⟩
  rw [he',card_range]

theorem sparse_design {v : Pieri.Weight n} (hv : Optimal N (first n) (last n) t v)
    (ha : 0 < width (first n) (second n) v)
    (hg : (n+3)^2 * width (second n) (last n) v ≤ width (first n) (last n) v)
    (hs : ∀ w : Pieri.Weight n, FullSize N w → (∀ i, i ≠ first n → v i ≤ w i) →
      N * t < score N w) : Nonempty (Design n N t) := by
  let b := part v (second n)
  let c := part v (last n)
  let f (i : Fin (n+3)) := min (part v i) b - c
  have hh := part_anti hv.1.1
  have hb : b ≤ part v (first n) := hh (Fin.zero_le _)
  have hc (i) : c ≤ part v i := hh (Fin.le_last _)
  have he (i : Fin (n+3)) (hi : i ≠ first n) : part v i ≤ b := by
    apply hh
    simp only [first,ne_eq,Fin.ext_iff,Fin.val_zero] at hi
    simp only [second,Fin.le_def]
    omega
  obtain ⟨l,hl,hl'⟩ := columns (v := f) (fun _ _ hij =>
    Nat.sub_le_sub_right (min_le_min_right _ (hh hij)) _) (by simp [f,c])
  rw [show f (first n) = b-c by simp [f,min_eq_right hb]] at hl
  have he' (i) (h : i ≠ first n) : start c l i = part v i := by
    simp only [start,hl',f,min_eq_left (he i h),Nat.sub_add_cancel (hc i)]
  let a := width (first n) (second n) v
  refine ⟨⟨v,hv,a-1,0,c,l,?_,?_,?_,?_⟩⟩
  · have hc' : c ≤ b := hc (second n)
    rw [hl,Nat.sub_add_cancel ha]
    exact Nat.sub_add_sub_cancel hb hc'
  · rw [hl]; exact hg
  · rw [Nat.sub_add_cancel ha]
    refine ⟨fun i => if i = first n then a else 0,0,by simp [a],by simp,fun i => ?_⟩
    by_cases h : i = first n
    · subst i
      have hc' : c ≤ b := hc (second n)
      simp only [start,hl',f,min_eq_right hb,Nat.sub_add_cancel hc',a,width,
        Pi.zero_apply,add_zero,ite_true]
      exact (Nat.add_sub_of_le hb).symm
    simp [he' i h,h]
  · intro w k hw hk hlog h
    apply (high_iff hk hlog).mpr
    apply hs w hw
    intro i hi
    obtain ⟨a',b',_,hb',heq⟩ := h
    have hb0 : b' i ≤ 0 := (single_le_sum (f := b') (fun _ _ => Nat.zero_le _)
      (mem_univ i)).trans_eq hb'
    have h' := heq i
    rw [he' i hi] at h'
    have := part_eq hw.1 i
    have := part_eq hv.1.1 i
    omega

theorem sparse_sequence (ht : Tendsto τ atTop (𝓝 0))
    (hu : ∀ᶠ N in atTop, Optimal N (first n) (last n) (τ N) (u N)) :
    ∀ᶠ N in atTop, Nonempty (Design n N (τ N)) := by
  have hs := hu.mono fun _ h => h.1
  have hlt : first n < last n := by simp [first,last,Fin.lt_def]
  have hr := tendsto_pi_nhds.mp (zero_limit rfl rfl hlt ht hu)
  have hl : spike (first n) (last n) < spike (first n) (first n) := by simp [spike,hlt.ne']
  have hne : second n ≠ first n := by simp [second,first]
  have he : spike (first n) (second n) = spike (first n) (last n) := by simp [spike,hne,hlt.ne']
  have hp := part_tendsto hs hr
  have ha := (hp (second n)).eventually_lt (hp (first n)) (he.trans_lt hl)
  filter_upwards [hu,group_count hs hr hl he,ha,zero_supported n ht,eventually_gt_atTop 0]
    with N hN hG hA hS hn
  have h' := (div_lt_div_iff_of_pos_right (by positivity : 0 < (N:ℝ))).mp hA
  exact sparse_design hN (Nat.sub_pos_of_lt (Nat.cast_lt.mp h')) hG
    (fun w hw => hS _ w hN.1 hw hN.2.1)

theorem uniform_design (n : ℕ) {c : ℝ} (hc : c < log ((n+3:ℕ) : ℝ)) :
    ∀ᶠ N in atTop, ∀ t ∈ Set.Icc 0 c, Nonempty (Design n N t) := by
  apply compact_rates
  intro t ht τ hτ
  have hb := ht.2.trans_lt hc
  obtain ⟨u,hu⟩ := optimal_seq (p := first n) (q := last n) rfl rfl hb hτ
  rcases ht.1.eq_or_lt with h | h
  · subst t
    exact sparse_sequence hτ (hu.mono fun _ h => h.1)
  filter_upwards [varying_certificate h hb hτ hu] with N hN
  obtain ⟨a,_,ha⟩ := hN
  exact ⟨positive a ha⟩

end OsculatingCongruences.Jet.Uniform
