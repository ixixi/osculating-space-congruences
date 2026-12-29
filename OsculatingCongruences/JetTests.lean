module
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.Data.Rat.Cast.Order

/-! Construct triangular tests from independent slots and a block sharing a flag. -/

@[expose] public section
namespace OsculatingCongruences.Jet

variable {α β : Type}

theorem chooseSub (s : Multiset α) (m : ℕ) (h : m ≤ s.card) :
    ∃ t ≤ s, t.card = m := by
  induction s using Multiset.induction_on generalizing m with
  | empty => exact ⟨0, le_rfl, by simpa using (Nat.eq_zero_of_le_zero h).symm⟩
  | @cons x s ih =>
    cases m with
    | zero => exact ⟨0, Multiset.zero_le _, rfl⟩
    | succ n =>
      obtain ⟨t, ht, hc⟩ := ih n (by simpa using h)
      exact ⟨x ::ₘ t, Multiset.cons_le_cons x ht, by simp [hc]⟩

/-- The middle block can be left entirely inactive or filled with a single color.
The bound counts colors, not variables. -/
theorem allocate [Fintype β] [Nonempty β] (color : α → β) (s : Multiset α)
    {f m : ℕ} (hs : s.card ≤ f + m) (hgap : Fintype.card β * (m - 1) ≤ f) :
    ∃ (g : β) (t u : Multiset α), s = t + u ∧
        (t.card = 0 ∨ t.card = m) ∧ (∀ x ∈ t, color x = g) ∧ u.card ≤ f := by
  classical
  by_cases h : s.card ≤ f
  · exact ⟨Classical.arbitrary β, 0, s, zero_add s |>.symm, .inl rfl, by simp, h⟩
  have hcol : ∃ g, m ≤ (s.map color).count g := by
    by_contra! hbad
    have hsum := Multiset.sum_count_eq_card (s := Finset.univ) (m := s.map color)
      (fun x _ => Finset.mem_univ x)
    rw [Multiset.card_map] at hsum
    apply h
    rw [← hsum]
    calc
      _ ≤ ∑ _g : β, (m - 1) := Finset.sum_le_sum (fun g _ => Nat.le_sub_one_of_lt (hbad g))
      _ ≤ _ := by simpa using hgap
  obtain ⟨g, hg⟩ := hcol
  rw [Multiset.count_map] at hg
  obtain ⟨t, ht, hm⟩ := chooseSub _ m hg
  obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.mp (ht.trans (Multiset.filter_le _ _))
  rw [hu, Multiset.card_add, hm] at hs
  refine ⟨g, t, u, hu, .inr hm, fun x hx => ?_, by omega⟩
  exact ((Multiset.mem_filter.mp (Multiset.mem_of_le ht hx)).2).symm

abbrev Poly (α : Type) := MvPolynomial α ℚ
abbrev Functional (α : Type) := Poly α →ₗ[ℚ] ℚ

noncomputable def mono (s : Multiset α) : Poly α := (s.map MvPolynomial.X).prod

theorem mono_add (s t : Multiset α) : mono (s + t) = mono s * mono t := by
  simp [mono]

theorem mono_cons (x : α) (s : Multiset α) :
    mono (x ::ₘ s) = MvPolynomial.X x * mono s := by simp [mono]

def OrderLE (k : ℕ) (y : Functional α) : Prop :=
  ∀ s : Multiset α, k < s.card → y (mono s) = 0

/-- The initial form is the specified monomial with coefficient one. -/
def Leads (s : Multiset α) (p : Poly α) : Prop :=
  ∀ y : Functional α, OrderLE s.card y → y p = y (mono s)

theorem Leads.mul {s t : Multiset α} {p q : Poly α} (hp : Leads s p) (hq : Leads t q) :
    Leads (s + t) (p * q) := by
  intro y hy
  rw [mono_add]
  have shift (u : Multiset α) (hu : t.card ≤ u.card) : y (p * mono u) = y (mono s * mono u) := by
    apply hp (y.comp (LinearMap.mulRight ℚ (mono u)))
    intro v hv
    change y (mono v * mono u) = 0
    rw [← mono_add]
    exact hy _ (by simp only [Multiset.card_add]; omega)
  have h' : OrderLE t.card (y.comp (LinearMap.mulLeft ℚ p)) := by
    intro u hu
    change y (p * mono u) = 0
    rw [shift u hu.le, ← mono_add]
    exact hy _ (by simp only [Multiset.card_add]; omega)
  exact (hq _ h').trans (shift _ le_rfl)

theorem separated {y : Functional α} (h : ∀ s, y (mono s) = 0) : y = 0 := by
  have h' (p : Poly α) : ∀ s, y (p * mono s) = 0 := by
    induction p using MvPolynomial.induction_on with
    | C c =>
      intro s
      rw [← MvPolynomial.smul_eq_C_mul, map_smul, h, smul_zero]
    | add p q hp hq =>
      intro s
      rw [add_mul, map_add, hp, hq, add_zero]
    | mul_X p i hp =>
      intro s
      rw [mul_assoc, ← mono_cons, hp]
  exact LinearMap.ext fun p => by simpa [mono] using h' p 0

theorem triangular {k : ℕ} {y : Functional α} (hy : OrderLE k y)
    (tests : ∀ s : Multiset α, s.card ≤ k → ∃ p, Leads s p ∧ y p = 0) : y = 0 := by
  have step (j : ℕ) (hj : j ≤ k) (hj' : OrderLE j y) :
      ∀ s : Multiset α, s.card = j → y (mono s) = 0 := by
    intro s hs
    obtain ⟨p, hp, hz⟩ := tests s (hs ▸ hj)
    exact (hp y (by rw [hs]; exact hj')).symm.trans hz
  suffices h : ∀ n, OrderLE (k - n) y by
    apply separated
    intro s
    by_cases hc : s.card = 0
    · exact step 0 (Nat.zero_le _) (by simpa using h k) s hc
    · exact h k s (by omega)
  intro n
  induction n with
  | zero => exact hy
  | succ n ih =>
    intro s hs
    by_cases he : s.card = k - n
    · exact step _ (Nat.sub_le _ _) ih s he
    · exact ih s (by omega)

/-- One factor is chosen from each slot. -/
inductive Product : List (Set (Poly α)) → Poly α → Prop where
  | one : Product [] 1
  | cons {A : Set (Poly α)} {l : List (Set (Poly α))} {p q : Poly α} :
      p ∈ A → Product l q → Product (A :: l) (p * q)

def Available (ok : α → Prop) (A : Set (Poly α)) : Prop :=
  (∃ p ∈ A, Leads 0 p) ∧ ∀ x, ok x → ∃ p ∈ A, Leads {x} p

theorem fill {ok : α → Prop} {l : List (Set (Poly α))}
    (hl : ∀ A ∈ l, Available ok A) (s : Multiset α)
    (hs : ∀ x ∈ s, ok x) (hc : s.card ≤ l.length) : ∃ p, Product l p ∧ Leads s p := by
  induction l generalizing s with
  | nil =>
    have hz : s = 0 := Multiset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hc)
    subst s
    exact ⟨1, .one, fun y _ => by simp [mono]⟩
  | cons A l ih =>
    have hA := hl A (.head _)
    have hl' : ∀ B ∈ l, Available ok B := fun B h => hl B (.tail _ h)
    cases s using Multiset.induction_on with
    | empty =>
      obtain ⟨p, hp, hlead⟩ := hA.1
      obtain ⟨q, hq, hlead'⟩ := ih hl' 0 hs (Nat.zero_le _)
      exact ⟨_, .cons hp hq, by simpa using hlead.mul hlead'⟩
    | @cons x s =>
      obtain ⟨p, hp, hlead⟩ := hA.2 x (hs x (Multiset.mem_cons_self _ _))
      obtain ⟨q, hq, hlead'⟩ := ih hl' s
        (fun i hi => hs i (Multiset.mem_cons_of_mem hi)) (by simpa using hc)
      exact ⟨_, .cons hp hq, by simpa using hlead.mul hlead'⟩

/-- `free` gives the independent slots. All the slots of `block g` use flag `g`. -/
structure Frame (α β : Type) where
  color : α → β
  full : Poly α
  free : List (Set (Poly α))
  block : β → List (Set (Poly α))
  m : ℕ
  size : ∀ g, (block g).length = m
  base : Leads 0 full
  independent : ∀ A ∈ free, Available (fun _ => True) A
  common : ∀ g, ∀ A ∈ block g, Available (fun x => color x = g) A

def Frame.Test (F : Frame α β) (p : Poly α) : Prop :=
  ∃ g a b, Product (F.block g) a ∧ Product F.free b ∧ p = F.full * (a * b)

theorem Frame.realize [Fintype β] [Nonempty β] (F : Frame α β)
    (hgap : Fintype.card β * (F.m - 1) ≤ F.free.length)
    (s : Multiset α) (hs : s.card ≤ F.free.length + F.m) :
    ∃ p, F.Test p ∧ Leads s p := by
  obtain ⟨g, t, u, he, ht, hcolor, hu⟩ := allocate F.color s hs hgap
  obtain ⟨a, ha, ha'⟩ := fill (F.common g) t hcolor (by rw [F.size]; omega)
  obtain ⟨b, hb, hb'⟩ := fill F.independent u (by simp) hu
  exact ⟨_, ⟨g, a, b, ha, hb, rfl⟩, by simpa [he] using F.base.mul (ha'.mul hb')⟩

theorem Frame.separate [Fintype β] [Nonempty β] (F : Frame α β)
    (hgap : Fintype.card β * (F.m - 1) ≤ F.free.length)
    {k : ℕ} (hk : k ≤ F.free.length + F.m)
    {y : Functional α} (hy : OrderLE k y)
    (hkill : ∀ p, F.Test p → y p = 0) : y = 0 := by
  apply triangular hy
  intro s hs
  obtain ⟨p, hp, hlead⟩ := F.realize hgap s (hs.trans hk)
  exact ⟨p, hlead, hkill p hp⟩

end OsculatingCongruences.Jet
