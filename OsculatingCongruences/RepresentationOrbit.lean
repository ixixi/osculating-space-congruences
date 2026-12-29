module
public import OsculatingCongruences.Witness
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! An elementary descent argument for permutation modules on words.
The choice of an ordering of the alphabet is auxiliary. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Descent
open Matrix Finset Witness

variable {I A B D K : Type} [Fintype I] [DecidableEq I] [Fintype A] [Fintype B] [Fintype D]
  [Field K] [CharZero K]

open scoped Classical in
def orbital (x : I → A) (y : I → B) : Matrix (I → A) (I → B) ℚ :=
  of fun u v => if Orbit x y u v then 1 else 0

omit [Fintype I] [DecidableEq I] [Fintype A] [Fintype B] in
theorem orbital_fixed (x : I → A) (y : I → B) : Fixed Orbit (orbital x y) := by
  classical
  rintro u v _ _ ⟨σ,rfl,rfl⟩
  have h : Orbit x y u v ↔ Orbit x y (u ∘ σ) (v ∘ σ) := by
    constructor
    · rintro ⟨τ,rfl,rfl⟩
      exact ⟨σ.trans τ,rfl,rfl⟩
    · rintro ⟨τ,h,k⟩
      exact ⟨σ.symm.trans τ,funext fun i => by simpa using congrFun h (σ.symm i),
        funext fun i => by simpa using congrFun k (σ.symm i)⟩
  simp only [orbital, of_apply, h]

omit [Fintype A] [Fintype D] in
theorem fixed_mul {R : Type} [Semiring R]
    {M : Matrix (I → A) (I → B) R} {P : Matrix (I → B) (I → D) R}
    (hm : Fixed Orbit M) (hp : Fixed Orbit P) : Fixed Orbit (M * P) := by
  rintro x y _ _ ⟨σ,rfl,rfl⟩
  rw [mul_apply, mul_apply, ← Equiv.sum_comp (σ.symm.arrowCongr (Equiv.refl B))
    (fun z => M (x ∘ σ) z * P z (y ∘ σ))]
  refine sum_congr rfl fun z _ => ?_
  exact congrArg₂ (· * ·) (hm _ _ _ _ ⟨σ,rfl,rfl⟩) (hp _ _ _ _ ⟨σ,rfl,rfl⟩)

omit [Fintype I] [DecidableEq I] [Fintype A] [Fintype B] in
theorem fixed_map {R S : Type} (f : R → S) {M : Matrix (I → A) (I → B) R}
    (hm : Fixed Orbit M) : Fixed Orbit (M.map f) := by
  intro x y u v h
  exact congrArg f (hm x y u v h)

omit [Fintype I] [DecidableEq I] [Fintype A] [Fintype B] in
theorem fixed_transpose {R : Type} {M : Matrix (I → A) (I → B) R}
    (hm : Fixed Orbit M) : Fixed Orbit Mᵀ := by
  rintro x y _ _ ⟨σ,rfl,rfl⟩
  exact hm _ _ _ _ ⟨σ,rfl,rfl⟩

omit [DecidableEq I] [Fintype A] [Fintype B] in
theorem orbit_of_sums {x u : I → A} {y v : I → B}
    (h : ∀ f : A → B → ℕ, (∑ i, f (x i) (y i)) = ∑ i, f (u i) (v i)) :
    Orbit x y u v := by
  classical
  have he (p : A × B) : Nonempty ({i // (u i,v i) = p} ≃ {i // (x i,y i) = p}) := by
    apply Fintype.card_eq.mp
    rw [Fintype.card_subtype,Fintype.card_subtype]
    simpa only [sum_boole,Nat.cast_id] using (h (fun a b => if (a,b) = p then 1 else 0)).symm
  let e := fun p => (he p).some
  exact ⟨Equiv.ofFiberEquiv (f := fun i => (u i,v i)) (g := fun i => (x i,y i)) e,
    funext fun i => (congrArg Prod.fst (Equiv.ofFiberEquiv_map e i)).symm,
    funext fun i => (congrArg Prod.snd (Equiv.ofFiberEquiv_map e i)).symm⟩

omit [DecidableEq I] [Fintype A] in
theorem orbit_from_split {x y z u : I → A}
    (h : Orbit z x z u) (hx : ∀ i, z i = x i ∨ z i = y i)
    (hu : ∀ i, z i = u i ∨ z i = y i) : Orbit x y u y := by
  apply orbit_of_sums
  intro f
  have hsum (v : I → A) (hv : ∀ i, z i = v i ∨ z i = y i) :
      (∑ i, f (v i) (y i)) + ∑ i, f (z i) (z i) =
      (∑ i, f (v i) (z i)) + ∑ i, f (z i) (y i) := by
    rw [← sum_add_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rcases hv i with e | e
    · rw [e,add_comm]
    · rw [e]
  obtain ⟨σ,hz,hu'⟩ := h
  have hh : (∑ i, f (x i) (z i)) = ∑ i, f (u i) (z i) := by
    rw [← Equiv.sum_comp σ (fun i => f (x i) (z i))]
    exact sum_congr rfl fun i _ => congrArg₂ f (congrFun hu' i).symm (congrFun hz i).symm
  exact Nat.add_right_cancel ((hsum x hx).trans (by rw [hh,← hsum u hu]))

omit [Fintype A] [DecidableEq I] in
def mass (a : A → ℕ) (x : I → A) := ∑ i, a (x i)

omit [Fintype A] [DecidableEq I] in
def lower (a : A → ℕ) (x y : I → A) : I → A := fun i => if a (x i) ≤ a (y i) then x i else y i

omit [Fintype A] [DecidableEq I] [Fintype I] in
theorem lower_val (a : A → ℕ) (x y : I → A) (i : I) :
    a (lower a x y i) = min (a (x i)) (a (y i)) := by
  simp only [lower,min_def]
  split <;> rfl

omit [Fintype A] [DecidableEq I] in
theorem mass_strict {a : A → ℕ} (ha : Function.Injective a) {x y : I → A}
    (hl : ∀ i, a (x i) ≤ a (y i)) (hn : x ≠ y) : mass a x < mass a y := by
  obtain ⟨i,h⟩ := Function.ne_iff.mp hn
  exact sum_lt_sum (fun i _ => hl i) ⟨i,mem_univ i,(hl i).lt_of_ne (fun e => h (ha e))⟩

omit [Fintype A] [DecidableEq I] in
theorem lower_strict {a : A → ℕ} (ha : Function.Injective a) {x y : I → A}
    (he : mass a x = mass a y) (hn : x ≠ y) : mass a (lower a x y) < mass a x := by
  by_cases h : lower a x y = x
  · rw [he]
    exact mass_strict ha (fun i => by rw [lower_val a x y]; exact min_le_right _ _) (by rw [h]; exact hn)
  exact mass_strict ha (fun i => by rw [lower_val a x y]; exact min_le_left _ _) h

omit [Fintype A] [DecidableEq I] in
theorem split_cases {a : A → ℕ} (ha : Function.Injective a) {x y u : I → A}
    (h : Orbit (lower a x y) x (lower a x y) u) :
    Orbit x y u y ∨ mass a (lower a x y) < mass a (lower a u y) := by
  have h' : ∀ i, a (lower a x y i) ≤ a (u i) := by
    obtain ⟨σ,hz,hu⟩ := h
    intro i
    rw [congrFun hz i,congrFun hu i]
    simp [lower_val]
  by_cases e : lower a x y = lower a u y
  · left
    apply orbit_from_split h
    · intro i
      unfold lower
      split <;> simp
    · intro i
      rw [e]
      unfold lower
      split <;> simp
  exact Or.inr (mass_strict ha (fun i => by
    rw [lower_val a u y]
    exact le_min (h' i) (by rw [lower_val a x y]; exact min_le_right _ _)) e)

/-- A fixed matrix of minimal row weight on a single diagonal orbit has at most
one independent scalar. No positivity in the extension field is used. -/
theorem rational_line {a : A → ℕ} (ha : Function.Injective a) {m : ℕ}
    (Q : Matrix (I → A) (I → A) K) (hf : Fixed Orbit Q) (t : K)
    (hd : ∀ x, Q x x ≠ 0 → Q x x = t)
    (hs : ∀ x y, Q x y ≠ 0 → mass a x = m ∧ mass a y = m)
    (hm : ∀ z x y : I → A, mass a z < m → ((orbital z x).map (Rat.castHom K) * Q) z y = 0)
    (x y : I → A) : ∃ q : ℚ, Q x y = (q : K) * t := by
  classical
  generalize h : m - mass a (lower a x y) = k
  induction k using Nat.strong_induction_on generalizing x y with
  | h k ih =>
    by_cases hxy : Q x y = 0
    · exact ⟨0,by simp [hxy]⟩
    by_cases e : x = y
    · subst y
      exact ⟨1,by simp [hd x hxy]⟩
    obtain ⟨hx,hy⟩ := hs x y hxy
    let z := lower a x y
    have hz : mass a z < m := lt_of_lt_of_eq (lower_strict ha (hx.trans hy.symm) e) hx
    let s := univ.filter (fun u => Orbit z x z u)
    have he : ∑ u ∈ s, Q u y = 0 := by
      have h0 := hm z x y hz
      simpa [mul_apply,orbital,s,sum_filter,apply_ite ((↑) : ℚ → K)] using h0
    let r := s.filter (fun u => Orbit x y u y)
    have hxr : x ∈ r := by
      simp only [r,s,mem_filter,mem_univ,true_and]
      exact ⟨⟨1,rfl,rfl⟩,⟨1,rfl,rfl⟩⟩
    have hr : (∑ u ∈ r, Q u y) = (r.card : K) * Q x y := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun u hu => (hf _ _ _ _ (mem_filter.mp hu).2).symm
    have hu (u : I → A) (hu : u ∈ s \ r) : ∃ q : ℚ, Q u y = (q : K) * t := by
      obtain ⟨hsu,hru⟩ := mem_sdiff.mp hu
      have hne : ¬ Orbit x y u y := fun ho => hru (mem_filter.mpr ⟨hsu,ho⟩)
      have hlt := (split_cases ha (mem_filter.mp hsu).2).resolve_left hne
      exact ih _ (h ▸ Nat.sub_lt_sub_left hz hlt) u y rfl
    choose q hq using fun u => show ∃ q : ℚ, u ∈ s \ r → Q u y = (q : K) * t from by
      by_cases hu' : u ∈ s \ r
      · exact ⟨(hu u hu').choose,fun _ => (hu u hu').choose_spec⟩
      exact ⟨0,fun h' => (hu' h').elim⟩
    have hu' : (∑ u ∈ s \ r, Q u y) = ((∑ u ∈ s \ r, q u : ℚ) : K) * t := by
      rw [Rat.cast_sum,sum_mul]
      exact sum_congr rfl hq
    rw [← sum_sdiff (show r ⊆ s from filter_subset _ _),hr,hu'] at he
    have hn : (r.card : K) ≠ 0 := Nat.cast_ne_zero.mpr (card_pos.mpr ⟨x,hxr⟩).ne'
    refine ⟨-(∑ u ∈ s \ r, q u) / r.card,?_⟩
    rw [Rat.cast_div,Rat.cast_neg,Rat.cast_natCast,div_mul_eq_mul_div,eq_div_iff hn,
      mul_comm (Q x y),neg_mul]
    exact eq_neg_of_add_eq_zero_left (by rwa [add_comm])

end OsculatingCongruences.Descent
