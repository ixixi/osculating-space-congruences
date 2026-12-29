module
public import OsculatingCongruences.UniformSeparation

/-! A second high partition at fixed positive rate. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Jet.Uniform
open Filter Topology Real Finset Rate

variable {n N : ℕ} {t x : ℝ} {u : ℕ → Pieri.Weight n} {v : Pieri.Weight n}

def neighbor (v : Pieri.Weight n) (i : Fin (n+3)) :=
  if i = first n then v i - 2 else if i = second n then v i + 3 else if i = last n then v i - 1 else v i

theorem indices (n : ℕ) : first n < second n ∧ second n < last n := by
  simp [first,second,last,Fin.lt_def]

def Wide (v : Pieri.Weight n) := 0 < v (last n) ∧ ∀ i j, i < j → v j + 6 ≤ v i

theorem neighbor_bounds (v : Pieri.Weight n) (i) :
    v i ≤ neighbor v i + 2 ∧ neighbor v i ≤ v i + 3 := by
  unfold neighbor
  split_ifs <;> omega

theorem neighbor_full (hv : FullSize N v) (hw : Wide v) : FullSize N (neighbor v) := by
  constructor
  · intro i j hij
    have := neighbor_bounds v i
    have := neighbor_bounds v j
    have := hw.2 i j hij
    omega
  have hi := indices n
  have hr := hw.2 _ _ hi.1
  have hl := hw.1
  have e (i : Fin (n+3)) : neighbor v i + (if i = first n then 2 else 0) +
      (if i = last n then 1 else 0) = v i + (if i = second n then 3 else 0) := by
    unfold neighbor
    split_ifs <;> subst_vars <;> omega
  have h := sum_congr (s₁ := univ) rfl (fun i _ => e i)
  simp only [sum_add_distrib,sum_ite_eq',mem_univ,ite_true,hv.2] at h
  omega

def gain (v : Pieri.Weight n) :=
  log (v (first n)) + log ((v (first n) : ℝ) - 1) + log (v (last n)) -
    (log ((v (second n) : ℝ) + 1) + log ((v (second n) : ℝ) + 2) +
      log ((v (second n) : ℝ) + 3))

theorem neighbor_gain (hw : Wide v) :
    (∑ i, log (v i).factorial) - ∑ i, log (neighbor v i).factorial = gain v := by
  obtain ⟨h₁,h₂⟩ := indices n
  have hr := hw.2 _ _ h₁
  have hl := hw.1
  have minus (m : ℕ) (hm : 1 ≤ m) :
      log (m-1).factorial = log m.factorial - log m := by
    have h := fact_step (m-1)
    rw [Nat.sub_add_cancel hm,Nat.cast_pred hm,sub_add_cancel] at h
    linarith
  have e (i : Fin (n+3)) : log (v i).factorial - log (neighbor v i).factorial =
      (if i = first n then log (v (first n)) + log ((v (first n) : ℝ)-1) else 0)
      + (if i = last n then log (v (last n)) else 0) -
      (if i = second n then log ((v (second n) : ℝ)+1) + log ((v (second n) : ℝ)+2) +
        log ((v (second n) : ℝ)+3) else 0) := by
    by_cases h : i = first n
    · subst i
      simp only [neighbor,ite_true,ite_eq_right (h₁.trans h₂).ne,ite_eq_right h₁.ne]
      rw [show v (first n)-2 = v (first n)-1-1 by omega,minus _ (by omega),
        minus _ (by omega),Nat.cast_pred (by omega)]
      ring
    by_cases h' : i = second n
    · subst i
      simp only [neighbor,ite_true,ite_eq_right h,ite_eq_right h₂.ne]
      rw [fact_step (v _ + 2),fact_step (v _ + 1),fact_step (v (second n))]
      push_cast
      ring_nf
    by_cases h'' : i = last n
    · subst i
      simp only [neighbor,ite_true,ite_eq_right h,ite_eq_right h',minus _ hl]
      ring
    simp [neighbor,h,h',h'']
  rw [← sum_sub_distrib]
  simp only [e,sum_sub_distrib,sum_add_distrib,sum_ite_eq',mem_univ,ite_true,gain]

theorem relative_gap {g h : ℕ → ℝ} (hg : Tendsto g atTop atTop)
    (hh : ∀ k, g k - 5 ≤ h k ∧ h k ≤ g k + 5) :
    Tendsto (fun k => log (h k) - log (g k)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun k => (5 : ℝ)/g k) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hg
  have e : Tendsto (fun k => h k / g k) atTop (𝓝 1) := by
    have ha := (tendsto_const_nhds (x := (1:ℝ))).sub h0
    have hb := h0.const_add 1
    rw [sub_zero] at ha
    rw [add_zero] at hb
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ha hb
    · filter_upwards [hg.eventually (eventually_gt_atTop 0)] with k hk
      rw [sub_le_iff_le_add,← add_div,le_div_iff₀ hk]
      linarith [(hh k).1]
    filter_upwards [hg.eventually (eventually_gt_atTop 0)] with k hk
    rw [← sub_le_iff_le_add,← sub_div,div_le_iff₀ hk]
    linarith [(hh k).2]
  have hl := e.log one_ne_zero
  rw [log_one] at hl
  apply hl.congr'
  filter_upwards [hg.eventually (eventually_gt_atTop 5)] with k hk
  exact log_div (by linarith [(hh k).1]) (by linarith)

theorem log_scaled {r : ℝ} {f : ℕ → ℕ} (h : Tendsto (fun k => (f k:ℝ)/k) atTop (𝓝 r))
    (hr : 0 < r) (b : ℝ) :
    Tendsto (fun k => log ((f k:ℝ)+b) - log k) atTop (𝓝 (log r)) := by
  have hb := h.add ((tendsto_const_nhds (x := b)).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  rw [add_zero] at hb
  apply (hb.log hr.ne').congr'
  filter_upwards [(Shape.unscale h hr).eventually (eventually_gt_atTop (-b)),
    eventually_gt_atTop 0] with k hk hn
  rw [← add_div,log_div (by linarith : (f k:ℝ)+b ≠ 0) (by positivity)]

theorem gain_limit (hx : 0 < x)
    (hr : ∀ i, Tendsto (fun k => (u k i:ℝ)/k) atTop (𝓝 (tilt (first n) (last n) x i))) :
    Tendsto (fun k => gain (u k)) atTop (𝓝 (-log x)) := by
  let p := first n
  let s := second n
  let q := last n
  have h (i) (c : ℝ) := log_scaled (f := fun k => u k i) (hr i) (tilt_pos _ _ hx i) c
  have hh := (((h p 0).add (h p (-1))).add (h q 0)).sub
    (((h s 1).add (h s 2)).add (h s 3))
  have e : log (tilt p q x p) + log (tilt p q x p) + log (tilt p q x q) -
      (log (tilt p q x s) + log (tilt p q x s) + log (tilt p q x s)) = -log x := by
    have he : p < s ∧ s < q := indices n
    have hz := normalizer_pos p q hx.le
    simp only [tilt,weight,ite_true,ite_eq_right (he.1.trans he.2).ne',
      ite_eq_right he.1.ne',ite_eq_right he.2.ne,log_div one_ne_zero hz.ne',
      log_div hx.ne' hz.ne',log_div (pow_ne_zero 2 hx.ne') hz.ne',log_pow,log_one]
    push_cast
    ring
  rw [← e]
  apply hh.congr
  intro k
  unfold gain
  change log ((u k p : ℝ)+0) - _ + (log ((u k p : ℝ)+-1) - _) + (log ((u k q : ℝ)+0) - _) -
    _ = log (u k p) + log ((u k p : ℝ)-1) + log (u k q) - _
  simp only [add_zero,← sub_eq_add_neg]
  ring

theorem neighbor_ratio
    (hw : ∀ᶠ k in atTop, Wide (u k)) (hx : 0 < x)
    (hr : ∀ i, Tendsto (fun k => (u k i:ℝ)/k) atTop (𝓝 (tilt (first n) (last n) x i)))
    (hg : ∀ i j, i < j → Tendsto (fun k => (u k i : ℝ) - u k j) atTop atTop) :
    Tendsto (fun k => score k (neighbor (u k)) - score k (u k)) atTop (𝓝 (-log x)) := by
  let h (z : Fin (n+3) × Fin (n+3)) (k : ℕ) :=
    log ((neighbor (u k) z.1:ℝ)-neighbor (u k) z.2) - log ((u k z.1:ℝ)-u k z.2)
  have hh (z : Fin (n+3) × Fin (n+3)) (hz : z ∈ Shape.pairs (n+3)) :
      Tendsto (h z) atTop (𝓝 0) := by
    refine relative_gap (hg _ _ (mem_filter.mp hz).2) (h := fun k =>
      (neighbor (u k) z.1:ℝ)-neighbor (u k) z.2) ?_
    intro k
    have hb (i) : (u k i:ℝ) ≤ neighbor (u k) i + 2 ∧
        (neighbor (u k) i:ℝ) ≤ u k i + 3 := by exact_mod_cast neighbor_bounds (u k) i
    constructor <;> linarith [hb z.1,hb z.2]
  have hs := (tendsto_finsetSum (Shape.pairs (n+3)) hh).add (gain_limit hx hr)
  rw [sum_const_zero,zero_add] at hs
  apply hs.congr'
  filter_upwards [hw] with k hk
  simp only [score,Hook.logHook,h,sum_sub_distrib,← neighbor_gain hk]
  ring

/-- A finite package for the first order beyond separation. -/
structure Adjacent (n N : ℕ) (t : ℝ) where
  main : Certificate n N t
  wide : Wide main.s.row
  enough : n+3 ≤ Pieri.short main
  larger : score N main.s.row < score N (neighbor main.s.row)

theorem adjacent_varying (n : ℕ) (ht : 0 < t) (ht' : t < log ((n+3:ℕ):ℝ))
    {τ : ℕ → ℝ} (hτ : Tendsto τ atTop (𝓝 t)) :
    ∀ᶠ N in atTop, Nonempty (Adjacent n N (τ N)) := by
  let p := first n
  let q := last n
  have hpq : p < q := (indices n).1.trans (indices n).2
  obtain ⟨u,hu⟩ := optimal_seq (p := p) (q := q) rfl rfl ht' hτ
  obtain ⟨x,hx,hx',he,he'⟩ := boundary p q ht ht'
  have ho := hu.mono fun _ h => h.1
  have hm := hu.mono fun _ h => h.2
  have hr := tendsto_pi_nhds.mp (positive_limit rfl rfl hpq hτ ho hx hx' he he')
  have hg := Shape.all_gaps rfl rfl (ho.mono fun _ h => h.1.1) hm hr
    (tilt_pos _ _ hx) (tilt_left hx.le hx') (tilt_right hpq hx hx')
  have he' : ∀ᶠ k in atTop, ∀ i j, i < j → u k j + 6 ≤ u k i := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    by_cases hij : i < j
    · filter_upwards [(hg i j hij).eventually (eventually_ge_atTop 6)] with k hk _
      rw [le_sub_iff_add_le,add_comm] at hk
      exact_mod_cast hk
    simp [hij]
  have hw : ∀ᶠ k in atTop, Wide (u k) := by
    filter_upwards [he',(Shape.unscale (f := fun k => (u k q:ℝ))
      (hr q) (tilt_pos _ _ hx q)).eventually (eventually_gt_atTop 0)] with k hk hh
    exact ⟨Nat.cast_pos.mp hh,hk⟩
  have hlim := neighbor_ratio hw hx hr hg
  have hd := hlim.eventually_const_lt (neg_pos.mpr (log_neg hx hx'))
  have hc := varying_certificate ht ht' hτ hu
  have hshort := (hg _ _ (indices n).1).eventually (eventually_ge_atTop ((n+4:ℕ):ℝ))
  filter_upwards [hw,hd,hc,hshort] with k hW hD hC hs
  obtain ⟨c,hc,_⟩ := hC
  rw [← hc] at hW hD hs
  refine ⟨⟨c,hW,?_,sub_pos.mp hD⟩⟩
  rw [le_sub_iff_add_le] at hs
  have h1 : n+4+c.s.row (second n) ≤ c.s.row (first n) := by exact_mod_cast hs
  have h2 := shifted_width c.optimal.1.1 (indices n).1.le
  change c.s.row (first n) - c.s.row (second n) = Pieri.short c + 1 at h2
  omega

theorem adjacent_eventually (n : ℕ) (ht : 0 < t) (ht' : t < log ((n+3:ℕ):ℝ)) :
    ∀ᶠ N in atTop, Nonempty (Adjacent n N t) :=
  adjacent_varying n ht ht' (tendsto_const_nhds (x := t))

namespace Adjacent
variable (a : Adjacent n N t)

theorem spare (i j : Fin (n+3)) (h : i < j) (he : i.val+1 = j.val) :
    part a.main.s.row j + 5 ≤ part a.main.s.row i := by
  have hv := a.main.optimal.1.1
  have := part_eq hv i
  have := part_eq hv j
  have := a.wide.2 i j h
  omega

theorem short : 5 ≤ Pieri.short a.main := by
  have := a.spare _ _ (indices n).1 rfl
  unfold Pieri.short width
  omega

theorem long : 5 ≤ Pieri.long a.main := by
  have := a.spare (penult n) (last n) (by simp [penult,last,Fin.lt_def]) rfl
  unfold Pieri.long width
  omega

theorem full : 0 < Pieri.full a.main := by
  simpa [Pieri.full,part,last] using a.wide.1

theorem alt : FullSize N (neighbor a.main.s.row) :=
  neighbor_full a.main.optimal.1 a.wide

theorem alt_high : (N:ℝ)*t < score N (neighbor a.main.s.row) :=
  a.main.optimal.2.1.trans a.larger

theorem alt_last :
    part (neighbor a.main.s.row) (last n) = Pieri.full a.main - 1 := by
  obtain ⟨h,g⟩ := indices n
  simp only [part,Pieri.full,neighbor,ite_eq_right g.ne',ite_eq_right (h.trans g).ne',ite_true]
  omega

theorem alt_first :
    part (neighbor a.main.s.row) (first n) = part a.main.s.row (first n) - 2 := by
  simp only [part,neighbor,ite_true]
  omega


theorem two_column (hn : 0 < n) : ∃ j ∈ Pieri.mid a.main, j.val = 1 := by
  let i : Fin (n+3) := ⟨2,by omega⟩
  have hi : second n < i := by simp [second,i,Fin.lt_def]
  have hip : i ≤ penult n := by simp [i,penult,Fin.le_def]; omega
  have hp := part_anti a.main.optimal.1.1 hip
  have hl := a.spare _ _ hi rfl
  have hs : Pieri.tau a.main (second n) = a.main.middle := by simp [Pieri.tau,Certificate.middle,width]
  have hj : Pieri.tau a.main i < a.main.middle := by
    simp only [Pieri.tau,Certificate.middle,width]
    omega
  let j : Fin a.main.middle := ⟨_,hj⟩
  have hu := (Pieri.column_iff a.main j (second n)).mpr (by rw [hs]; exact j.isLt)
  have hv := mt (Pieri.column_iff a.main j i).mp (lt_irrefl _)
  change 1 ≤ (Pieri.column a.main j).val at hu
  change ¬ 2 ≤ (Pieri.column a.main j).val at hv
  exact ⟨Pieri.column a.main j,List.mem_ofFn.mpr ⟨j,rfl⟩,by omega⟩

variable {A B : Type} [Fintype A] [Fintype B] {e : A ≃ Rect.Row (n+1)}

theorem supports (m : Representation.Model e B N) (he : m.HookSizes) :
    Multi.Support (Fin N) (cutoffT t N) e (Pieri.full a.main) (Pieri.free a.main)
      (Pieri.mid a.main) B := by
  have hs := Representation.support_many m he (positive a.main (by have := a.short; omega))
  have hh : 0 :: (positive a.main (by have := a.short; omega)).tail = Pieri.free a.main := by
    simp only [positive,Design.tail,freeCols,Pieri.free]
    rw [← List.cons_append,← List.replicate_succ,Nat.sub_add_cancel (show 1 ≤ Pieri.short a.main by have := a.short; omega)]
  rwa [hh] at hs

theorem alternative (m : Representation.Model e B N) (he : m.HookSizes) :
    ∃ l : List (Multi.Height (n+1)), l.length + 1 = a.main.K ∧
      (n+3)*(Pieri.full a.main-1) + (l.map fun h => h.val+1).sum = N ∧
      Multi.Support (Fin N) (cutoffT t N) e (Pieri.full a.main-1) [] l B := by
  obtain ⟨l,hl,ht,hs⟩ := all_shared m he a.alt a.alt_high
  rw [a.alt_last] at ht hs
  refine ⟨l,?_,ht,hs⟩
  rw [hl,width,a.alt_first,a.alt_last]
  have hh : part a.main.s.row (last n) ≤ part a.main.s.row (second n) :=
    (part_anti a.main.optimal.1.1 (Fin.le_last (second n)))
  have hg := a.short
  have hc := a.full
  unfold Certificate.K width
  unfold Pieri.short width at hg
  unfold Pieri.full at *
  omega

end Adjacent
end OsculatingCongruences.Jet.Uniform
