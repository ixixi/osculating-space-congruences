module
public import OsculatingCongruences.MultiSlots

/-! Simultaneous allocation of initial monomials and orders of vanishing. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Jet.Multi
open Matrix Rect Chart MvPolynomial

variable {α A B ι : Type} {k m n : ℕ}

def Below (m : ℕ) (y : Functional α) : Prop :=
  ∀ t : Multiset α, m ≤ t.card → y (mono t) = 0

def Vanish (m : ℕ) (p : Poly α) : Prop := ∀ y : Functional α, Below m y → y p = 0

theorem Below.zero {y : Functional α} (h : Below 0 y) : y = 0 :=
  separated fun t => h t (Nat.zero_le _)

theorem Vanish.zero (p : Poly α) : Vanish 0 p :=
  fun y hy => by rw [hy.zero]; rfl

theorem Vanish.first {p : Poly α} (hp : constantCoeff p = 0) : Vanish 1 p :=
  fun y hy => by rw [const_value (show OrderLE 0 y from hy) p,hp,zero_mul]

theorem Vanish.mul {p q : Poly α} (hp : Vanish m p) (hq : Vanish k q) :
    Vanish (m+k) (p*q) := by
  intro y hy
  apply hq (y.comp (LinearMap.mulLeft ℚ p))
  intro s hs
  apply hp (y.comp (LinearMap.mulRight ℚ (mono s)))
  intro t ht
  change y (mono t * mono s) = 0
  rw [← mono_add]
  exact hy _ (by rw [Multiset.card_add]; omega)

variable (Z : ι → Matrix A B (Poly α)) (a : ι)
def Ready (Q : Height n → Fun A B → Prop) (ok : α → Prop) (away : ι → Prop) : Prop :=
  (∀ h, ∃ p u, Q h p ∧ Lift Z p u ∧ Leads 0 (u a)) ∧
  (∀ h x, ok x → ∃ p u, Q h p ∧ Lift Z p u ∧ Leads {x} (u a)) ∧
  ∀ h i, away i → ∃ p u, Q h p ∧ Lift Z p u ∧ Leads 0 (u a) ∧ constantCoeff (u i) = 0

variable {Z a} [DecidableEq ι]

theorem Ready.fill {Q : Height n → Fun A B → Prop} {ok : α → Prop} {away : ι → Prop}
    (H : Ready Z a Q ok away) (l : List (Height n)) (s : Multiset α) (o : Multiset ι)
    (hs : ∀ x ∈ s, ok x) (ho : ∀ i ∈ o, away i) (hc : s.card + o.card ≤ l.length) :
    ∃ p u, Factors Q l p ∧ Lift Z p u ∧ Leads s (u a) ∧ ∀ i, Vanish (o.count i) (u i) := by
  induction l generalizing s o with
  | nil =>
    rw [List.length_nil] at hc
    have h1 := Multiset.card_eq_zero.mp (show s.card = 0 by omega)
    have h2 := Multiset.card_eq_zero.mp (show o.card = 0 by omega)
    subst s o
    exact ⟨1,1,.one,Lift.one Z,fun y _ => by simp [mono],fun _ => Vanish.zero _⟩
  | cons h l ih =>
    rw [List.length_cons] at hc
    cases s using Multiset.induction_on with
    | @cons x s =>
      rw [Multiset.card_cons] at hc
      obtain ⟨p,u,hp,hu,hl⟩ := H.2.1 h x (hs x (Multiset.mem_cons_self _ _))
      obtain ⟨q,v,hq,hv,ht,hw⟩ := ih s o (fun x hx => hs x (Multiset.mem_cons_of_mem hx)) ho
        (by omega)
      exact ⟨_,_,.cons hp hq,hu.mul hv,by simpa using hl.mul ht,
        fun i => by simpa using (Vanish.zero (u i)).mul (hw i)⟩
    | empty =>
      cases o using Multiset.induction_on with
      | empty =>
        obtain ⟨p,u,hp,hu,hl⟩ := H.1 h
        obtain ⟨q,v,hq,hv,ht,hw⟩ := ih 0 0 hs ho (by simp)
        exact ⟨_,_,.cons hp hq,hu.mul hv,by simpa using hl.mul ht,fun _ => Vanish.zero _⟩
      | @cons i o =>
        rw [Multiset.card_cons] at hc
        obtain ⟨p,u,hp,hu,hl,hz⟩ := H.2.2 h i (ho i (Multiset.mem_cons_self _ _))
        obtain ⟨q,v,hq,hv,ht,hw⟩ := ih 0 o hs (fun j hj => ho j (Multiset.mem_cons_of_mem hj))
          (by omega)
        refine ⟨_,_,.cons hp hq,hu.mul hv,by simpa using hl.mul ht,fun j => ?_⟩
        by_cases h : j = i
        · subst j
          simpa [Multiset.count_cons,add_comm] using (Vanish.first hz).mul (hw i)
        · simpa [Multiset.count_cons,h] using (Vanish.zero (u j)).mul (hw j)

omit [DecidableEq ι] in
theorem reserve [Fintype ι] [DecidableEq ι] (s : ι → ℕ) (a : ι) :
    ∃ o : Multiset ι, (∀ i ∈ o, i ≠ a) ∧ (∀ i, i ≠ a → o.count i = s i) ∧
      s a + o.card = ∑ i, s i := by
  let S := Finset.univ.erase a
  let o := ∑ i ∈ S, Multiset.replicate (s i) i
  have he (j : ι) : o.count j = if j ∈ S then s j else 0 := by
    change (S.val.map (fun i => Multiset.replicate (s i) i)).sum.count j = _
    rw [Multiset.count_sum]
    change (∑ i ∈ S, Multiset.count j (Multiset.replicate (s i) i)) = _
    simp [Multiset.count_replicate]
  refine ⟨o,?_,fun i hi => by simp [he,S,hi],?_⟩
  · rintro i hi rfl
    exact (Multiset.count_eq_zero.mp (by simp [he,S] : o.count i = 0)) hi
  · simp only [o,Multiset.card_sum,Multiset.card_replicate]
    exact Finset.add_sum_erase _ _ (Finset.mem_univ _)

variable {E : Type} [Fintype E] [Fintype A] [Fintype B] [Fintype ι] [DecidableEq B] [DecidableEq E]
variable {e : A ≃ Row n} {X : ι → Matrix A B ℚ} (D : ∀ i, Change e (X i) E) (a : ι)

omit [DecidableEq ι] [Fintype ι] in
theorem local_ready (g : Color n) :
    Ready (charts D) a (shared (pull e (basicFlag g))) (fun l => color l = g)
      (fun _ => False) := by
  refine ⟨fun h => ?_,fun h x hx => ?_,fun _ _ hf => hf.elim⟩
  · obtain ⟨p,hp,hl⟩ := (slot_available (E := E) g h).1
    obtain ⟨q,u,hq,hu,he⟩ := slot_lift D a g h hp
    exact ⟨q,u,hq,hu,he.symm ▸ hl⟩
  · obtain ⟨p,hp,hl⟩ := (slot_available g h).2 x hx
    obtain ⟨q,u,hq,hu,he⟩ := slot_lift D a g h hp
    exact ⟨q,u,hq,hu,he.symm ▸ hl⟩

omit [DecidableEq ι] in
theorem away_ready (hd : Distinct X) :
    ∃ F : Flag n A, Ready (charts D) a (shared F) (fun _ => False) (fun i => i ≠ a) := by
  obtain ⟨F,hF⟩ := separate_lift D a hd
  by_cases h : ∃ i, i ≠ a
  · obtain ⟨i,hi⟩ := h
    refine ⟨F,fun r => ?_,fun _ _ hf => hf.elim,hF⟩
    obtain ⟨p,u,hp,hu,hl,_⟩ := hF r i hi
    exact ⟨p,u,hp,hu,hl⟩
  · let g : Color n := .inl ⟨0, other 0⟩
    exact ⟨_,(local_ready D a g).1,fun _ _ hf => hf.elim,
      fun _ i hi => False.elim (h ⟨i,hi⟩)⟩

omit [DecidableEq ι] in
theorem free_ready (hd : Distinct X) :
    Ready (n := n) (charts D) a independent (fun _ => True) (fun i => i ≠ a) := by
  obtain ⟨F,hF⟩ := away_ready D a hd
  refine ⟨fun r => ?_,fun r x _ => ?_,fun r i hi => ?_⟩
  · obtain ⟨p,u,hp,hu,hl⟩ := hF.1 r
    exact ⟨p,u,⟨F,hp⟩,hu,hl⟩
  · obtain ⟨p,u,hp,hu,hl⟩ := (local_ready D a (color x)).2.1 r x rfl
    exact ⟨p,u,⟨_,hp⟩,hu,hl⟩
  · obtain ⟨p,u,hp,hu,hl⟩ := hF.2.2 r i hi
    exact ⟨p,u,⟨F,hp⟩,hu,hl⟩

theorem allocate_all (hd : Distinct X) {free mid : List (Height n)} (hg : Gap free mid)
    (s : Multiset (Letter n E)) (o : Multiset ι) (ho : ∀ i ∈ o, i ≠ a)
    (hc : s.card + o.card ≤ free.length + mid.length) :
    ∃ (F : Flag n A), ∃ p q u v, Factors (shared F) mid p ∧ Factors independent free q ∧
      Lift (charts D) p u ∧ Lift (charts D) q v ∧ Leads s (u a * v a) ∧
      ∀ i, Vanish (o.count i) (u i * v i) := by
  by_cases h : s.card ≤ free.length
  · obtain ⟨F,hF⟩ := away_ready D a hd
    obtain ⟨t,ht,he⟩ := chooseSub o (min mid.length o.card) (by omega)
    obtain ⟨w,hw⟩ := Multiset.le_iff_exists_add.mp ht
    obtain ⟨p,u,hp,hu,hl,hz⟩ := hF.fill mid 0 t (by simp)
      (fun i hi => ho i (Multiset.mem_of_le ht hi)) (by simp [he])
    rw [hw,Multiset.card_add] at hc
    have hj : t.card + w.card = o.card := by rw [hw,Multiset.card_add]
    obtain ⟨q,v,hq,hv,hl',hz'⟩ := (free_ready D a hd).fill free s w (by simp)
      (fun i hi => ho i (by rw [hw];simp [hi])) (by omega)
    exact ⟨F,p,q,u,v,hp,hq,hu,hv,by simpa using hl.mul hl',fun i => by
      simpa [hw] using (hz i).mul (hz' i)⟩
  · let : Nonempty (Color n) := ⟨.inl ⟨0, other 0⟩⟩
    obtain ⟨g,t,w,he,ht,hcol,hw⟩ := allocate color s (f := free.length) (m := mid.length)
      (by omega) (by rw [Rect.count]; exact hg)
    rw [he,Multiset.card_add] at hc h
    obtain ⟨p,u,hp,hu,hl,hz⟩ := (local_ready D a g).fill mid t 0 hcol (by simp)
      (by simp;omega)
    obtain ⟨q,v,hq,hv,hl',hz'⟩ := (free_ready D a hd).fill free w o (by simp) ho (by omega)
    exact ⟨_,p,q,u,v,hp,hq,hu,hv,by simpa [he] using hl.mul hl',fun i => by
      simpa using (hz i).mul (hz' i)⟩

theorem simultaneous (hd : Distinct X) {free mid : List (Height n)} (hg : Gap free mid)
    (c : ℕ) {s : ι → ℕ} (hs : ∑ i, s i ≤ free.length + mid.length + 1)
    (t : Multiset (Letter n E)) (ht : t.card < s a) :
    ∃ p u, Test e c free mid p ∧ Lift (charts D) p u ∧ Leads t (u a) ∧
      ∀ i, i ≠ a → Vanish (s i) (u i) := by
  obtain ⟨o,ho,hw,he⟩ := reserve s a
  obtain ⟨F,p,q,u,v,hp,hq,hu,hv,hl,hz⟩ := allocate_all D a hd hg t o ho (by omega)
  obtain ⟨V,w,hV,hL⟩ := full_lift D a c
  refine ⟨_,_,⟨V,F,p,q,hp,hq,rfl⟩,hV.mul (hu.mul hv),by simpa using hL.mul hl,fun i hi => ?_⟩
  simpa [hw i hi] using (Vanish.zero (w i)).mul (hz i)

end OsculatingCongruences.Jet.Multi
