module
public import OsculatingCongruences.UniformSeparation

/-! Construct the prescribed list directly from the chosen diagram, without
any optimality hypothesis in the finite theorem. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Jet.Uniform
open Rect Multi Rate Filter Topology Real Finset Representation Witness

variable {A B ι : Type} [Fintype A] [Fintype B] [Fintype ι] [DecidableEq A] [DecidableEq B]
  {n N T : ℕ} {u v : Pieri.Weight n} {e : A ≃ Row (n+1)}
  {X : ι → Matrix A B ℚ} {s : ι → ℕ} {D R : ℝ} {l : List (Pieri.Height n)}
  {x : Fin (n+3)}

def middleShape (u : Pieri.Weight n) (x i : Fin (n+3)) :=
  min (part u i) (part u (second n)) - part u x

structure Layout (u : Pieri.Weight n) (x : Fin (n+3)) (l : List (Pieri.Height n)) : Prop where
  length : l.length = width (second n) x u
  middle : Pieri.rows l = middleShape u x
  capacity : width (first n) (second n) u + width x (last n) u + l.length =
    width (first n) (last n) u
  decompose : ∀ i, part u i = start (part u (last n)) l i +
    (if i = first n then width (first n) (second n) u else 0) +
    (if i = last n then 0 else width x (last n) u)

theorem layout (hu : StrictAnti u) (hx : x = penult n ∨ x = last n) :
    ∃ l, Layout u x l := by
  have h := part_anti hu
  have h1 : part u (second n) ≤ part u (first n) := h (Fin.zero_le _)
  have h2 : part u x ≤ part u (second n) := h (by
    rcases hx with rfl | rfl <;> simp [Fin.le_def,second,penult,last])
  have h3 : part u (last n) ≤ part u x := h (Fin.le_last _)
  obtain ⟨l,hl,hl'⟩ := columns (v := middleShape u x)
    (fun _ _ hij => Nat.sub_le_sub_right (min_le_min_right _ (h hij)) _)
    (Nat.sub_eq_zero_of_le ((min_le_left _ _).trans h3))
  simp only [middleShape,min_eq_right h1] at hl
  refine ⟨l,hl,hl',?_,fun i => ?_⟩
  · unfold width
    omega
  rw [start,hl']
  simp only [middleShape,width]
  have hne : first n ≠ last n := by simp [first,last]
  by_cases hi : i = first n
  · subst i
    simp only [hne,ite_true,ite_false,min_eq_right h1]; omega
  by_cases hj : i = last n
  · subst i
    simp only [hne.symm,ite_true,ite_false]; omega
  have h4 : part u i ≤ part u (second n) := h (by
    simp only [first,Fin.ext_iff,Fin.val_zero] at hi
    simp only [second,Fin.le_def]
    omega)
  have h5 : part u x ≤ part u i := h (by
    simp only [last,Fin.ext_iff,Fin.val_last] at hj
    rcases hx with rfl | rfl <;> simp only [penult,last,Fin.le_def,Fin.val_last] <;> omega)
  split_ifs; omega

def attainable (u : Pieri.Weight n) (x : Fin (n+3)) (l : List (Pieri.Height n)) :=
  Pieri.Reach (start (part u (last n)) l) (width (first n) (second n) u) (width x (last n) u)

theorem Layout.origin (h : Layout u x l) : attainable u x l (part u) := by
  refine ⟨fun i => if i = first n then width (first n) (second n) u else 0,
    fun i => if i = last n then width x (last n) u else 0,by simp,by simp,fun i => ?_⟩
  dsimp only
  rw [h.decompose i]
  split_ifs <;> omega

theorem Layout.total (h : Layout u x l) (hu : FullSize N u) (hv : attainable u x l v) :
    ∑ i, v i = N := by
  have ho := h.origin
  unfold attainable at hv ho
  exact (Nat.add_right_cancel (hv.total.trans ho.total.symm)).trans hu.total

theorem Layout.profile (h : Layout u x l) (hu : FullSize N u)
    (hd : 1 < D) (hg : ∀ i j, i < j → D ≤ (u i:ℝ) - u j)
    (hc : 4*((N:ℝ)+(n+3:ℕ))*(pairs (n+3)).card * (log D / (D-1)) ≤ R)
    (he : ∀ i, first n < i → i < last n → (u (last n):ℝ)+R ≤ u i ∧
      (u i:ℝ) ≤ (u (first n):ℝ)-R) :
    ∃ b : Profile (n+3) N, b.row = u ∧ b.p = first n ∧ b.q = last n ∧
      ∀ v (w : ℕ), FullSize N v → 0 < w → log w = score N v → attainable u x l (part v) → b.occurs w := by
  have hne : first n ≠ last n := by simp [first,last]
  have hh := he (second n) (by simp [first,second]) (by simp [second,last,Fin.lt_def])
  have edge (i : Fin (n+3)) :
      Hook.inward (first n) (last n) u R (last n) ≤ Hook.inward (first n) (last n) u R i ∧
      Hook.inward (first n) (last n) u R i ≤ Hook.inward (first n) (last n) u R (first n) := by
    by_cases hp : i = first n
    · subst i; simp [Hook.inward,hne,hne.symm]; linarith [hh.1,hh.2]
    by_cases hq : i = last n
    · subst i; simp [Hook.inward,hne,hne.symm]; linarith [hh.1,hh.2]
    simpa [Hook.inward,hne,hne.symm,hp,hq] using he i
      (lt_of_le_of_ne (Fin.zero_le _) (Ne.symm hp)) (lt_of_le_of_ne (Fin.le_last _) hq)
  let b : Profile (n+3) N := ⟨u,first n,last n,rfl,rfl,hne,R,D,hu.bounds,edge,hd,
    fun z hz => hg _ _ (mem_filter.mp hz).2,hc⟩
  refine ⟨b,rfl,rfl,rfl,fun v w hv hw hf hr => ?_⟩
  obtain ⟨a,b',ha,hb,hr⟩ := hr
  refine ⟨v,fun i => a i,fun i => b' i,fun i => Int.natCast_nonneg _,
    fun i => Int.natCast_nonneg _,fun i => ?_,hv.bounds,fun i => ?_,fun z hz => ?_,hw,hf⟩
  · dsimp only [b]
    rw [← Nat.cast_sum,← Nat.cast_sum,ha,hb]
    have := hr i
    have hc' := h.decompose i
    have := part_eq hu.1 i
    have := part_eq hv.1 i
    split_ifs at hc' ⊢ <;> omega
  · exact ⟨hv.1.antitone (Fin.le_last _),hv.1.antitone (Fin.zero_le _)⟩
  · have h' : v z.2 + 1 ≤ v z.1 := hv.1 (mem_filter.mp hz).2
    rw [le_sub_iff_add_le,add_comm]
    exact_mod_cast h'

omit [DecidableEq A] [DecidableEq B] in
theorem Layout.support (h : Layout u x l) (hu : FullSize N u)
    (m : Model e B N) (hm : m.HookSizes)
    (ha : ∀ v (w : ℕ), FullSize N v → 0 < w → log w = score N v → attainable u x l (part v) → T < w) :
    Support (Fin N) T e (part u (last n))
      (free (n+1) (width (first n) (second n) u) (width x (last n) u)) l B := by
  refine m.support (fun _ hv => h.total hu hv) ?_
  intro v hv hr
  have hs := shift_valid hv (h.total hu hr)
  have hh := hm _ hs
  rw [unshift] at hh
  exact ha _ _ hs hh.1 hh.2 (by rw [unshift]; exact hr)

theorem any_shape (m : Model e B N) (hm : m.HookSizes) (hu : FullSize N u)
    (ht : 0 < T) (ht' : T < m.size (part u))
    (hd : 1 < D) (hg : ∀ i j, i < j → D ≤ (u i:ℝ) - u j)
    (hc : 4*((N:ℝ)+(n+3:ℕ))*(pairs (n+3)).card * (log D / (D-1)) ≤ R)
    (he : ∀ i, first n < i → i < last n → (u (last n):ℝ)+R ≤ u i ∧
      (u i:ℝ) ≤ (u (first n):ℝ)-R)
    (hgap : ((n+3)^2-1)*(width (second n) (penult n) u-1) ≤
       width (first n) (second n) u + width (penult n) (last n) u)
    (hr : ∀ i, (X i).rank = Fintype.card A) (hx : Distinct X)
    (hs : ∑ i, s i ≤ width (first n) (last n) u+1) (hpos : ∀ i, 0 < s i) :
    Separates N T X s := by
  obtain ⟨l,hl⟩ := layout hu.1 (x := penult n) (Or.inl rfl)
  obtain ⟨b,hb,_,_,ho⟩ := hl.profile hu hd hg hc he
  have hlog : log T < score N b.row := by
    rw [hb,← (hm _ hu).2]
    exact log_lt_log (by exact_mod_cast ht) (by exact_mod_cast ht')
  have hp := hl.support hu m hm (T := T) (fun v w hv hw hf ha =>
    b.large (ho v w hv hw hf ha) hlog)
  have hn : width (first n) (last n) u ≤ N :=
    (Nat.sub_le _ _).trans ((single_le_sum (f := part u) (fun _ _ => Nat.zero_le _)
      (mem_univ (first n))).trans_eq hu.total)
  refine separate hp ?_ hr hx ?_ (hs.trans (Nat.add_le_add_right hn 1)) hpos
  · simpa only [Gap,free,hl.length,List.length_append,List.length_replicate] using hgap
  · simpa only [free,List.length_append,List.length_replicate,hl.capacity] using hs

def Sparse (N : ℕ) (t : ℝ) (u : Pieri.Weight n) : Prop :=
  ∃ l, Layout u (last n) l ∧
    Gap (free (n+1) (width (first n) (second n) u) 0) l ∧
    ∀ {A B : Type} [Fintype A] [Fintype B] {e : A ≃ Row (n+1)}
      (m : Model e B N), m.HookSizes →
      Support (Fin N) (cutoffT t N) e (part u (last n))
        (free (n+1) (width (first n) (second n) u) 0) l B

theorem sparse_at {t : ℝ} (hv : Optimal N (first n) (last n) t u)
    (hg : (n+3)^2 * width (second n) (last n) u ≤ width (first n) (last n) u)
    (hs : ∀ w : Pieri.Weight n, FullSize N w → (∀ i, i ≠ first n → u i ≤ w i) →
      N * t < score N w) : Sparse N t u := by
  obtain ⟨l,hl⟩ := layout hv.1.1 (x := last n) (Or.inr rfl)
  have hz : width (last n) (last n) u = 0 := Nat.sub_self _
  refine ⟨l,hl,?_,?_⟩
  · have h := hl.capacity
    rw [← hl.length] at hg
    simp only [Gap,free,List.length_append,List.length_replicate,Nat.add_zero]
    refine (Nat.mul_le_mul_left _ (Nat.sub_le l.length 1)).trans ?_
    rw [Nat.sub_mul,Nat.one_mul]
    change (n+3)^2 * l.length - l.length ≤ _
    omega
  · intro A B _ _ e m hm
    rw [← hz]
    refine hl.support hv.1 m hm (fun v w hw hp hf hr => (high_iff hp hf).mpr ?_)
    refine hs v hw (fun i hi => ?_)
    obtain ⟨a,b,_,hb,he⟩ := hr
    have hi' : b i ≤ 0 :=
      ((single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq hb).trans_eq hz
    have := he i
    have hd := hl.decompose i
    rw [ite_eq_right hi,hz] at hd
    have := part_eq hw.1 i
    have := part_eq hv.1.1 i
    split_ifs at hd <;> omega

theorem sparse_all (n : ℕ) {τ : ℕ → ℝ} (ht : Tendsto τ atTop (𝓝 0)) :
    ∀ᶠ N in atTop, (∃ v, Optimal N (first n) (last n) (τ N) v) ∧
      ∀ v, Optimal N (first n) (last n) (τ N) v → Sparse N (τ N) v := by
  classical
  have hlt : first n < last n := by simp [first,last,Fin.lt_def]
  obtain ⟨w,hw⟩ := optimal_seq (p := first n) (q := last n) rfl rfl
    (log_pos (by exact_mod_cast (show 1 < n+3 by omega))) ht
  let bad (N : ℕ) := ∃ v, Optimal N (first n) (last n) (τ N) v ∧ ¬ Sparse N (τ N) v
  let z (N : ℕ) := if h : bad N then h.choose else w N
  have hu : ∀ᶠ N in atTop, Optimal N (first n) (last n) (τ N) (z N) := by
    filter_upwards [hw] with N hN
    unfold z
    split
    · rename_i h; exact h.choose_spec.1
    exact hN.1
  have hs := hu.mono fun _ h => h.1
  have hr := tendsto_pi_nhds.mp (zero_limit rfl rfl hlt ht hu)
  have hl : spike (first n) (last n) < spike (first n) (first n) := by simp [spike,hlt.ne']
  have he : spike (first n) (second n) = spike (first n) (last n) := by
    simp [spike,show second n ≠ first n by simp [second,first],hlt.ne']
  filter_upwards [hu,group_count hs hr hl he,zero_supported n ht] with N hN hG hS
  refine ⟨⟨_,hN⟩,fun v hv => ?_⟩
  by_contra hn
  have hb : bad N := ⟨v,hv,hn⟩
  have hz := sparse_at hN hG (fun w hw => hS _ w hN.1 hw hN.2.1)
  unfold z at hz
  rw [dite_eq_left hb] at hz
  exact hb.choose_spec.2 hz

end OsculatingCongruences.Jet.Uniform
