module

public import OsculatingCongruences.ManyCount
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr

/-! Moving the two end counts and one middle count. -/

@[expose] public section
namespace OsculatingCongruences.Many

open Finset Nat

private theorem ratio_step {n j : ℕ} (hj : 4*j*j ≤ n) :
    (n-2*j*j) * ((n+j)! * (n-j)!) ≤ n * (n ! * n !) := by
  induction j with
  | zero => simp
  | succ j ih =>
    specialize ih (by nlinarith)
    have hnj : j < n := by nlinarith
    have hs : (n-2*(j+1)*(j+1)) * (n+j+1) ≤ (n-j) * (n-2*j*j) := by
      have h₁ : (n-2*(j+1)*(j+1)) + 2*(j+1)*(j+1) = n :=
        Nat.sub_add_cancel (by nlinarith)
      have h₂ : (n-2*j*j) + 2*j*j = n := Nat.sub_add_cancel (by nlinarith)
      have h₃ : n-j+j = n := Nat.sub_add_cancel hnj.le
      have he : n-2*j*j = n-2*(j+1)*(j+1) + 2*(2*j+1) := by nlinarith
      have ht : n-2*(j+1)*(j+1) ≤ 2*(n-j) := by nlinarith
      rw [he, show n+j+1=n-j+(2*j+1) by omega]
      nlinarith [Nat.mul_le_mul_right (2*j+1) ht]
    have hf : (n-j) * (n-(j+1))! = (n-j)! := by
      rw [← show n-(j+1)+1=n-j by omega, ← Nat.factorial_succ]
    rw [← add_assoc, Nat.factorial_succ]
    calc
      _ = ((n-2*(j+1)*(j+1)) * (n+j+1)) * ((n+j)! * (n-(j+1))!) := by ring
      _ ≤ ((n-j) * (n-2*j*j)) * ((n+j)! * (n-(j+1))!) :=
        Nat.mul_le_mul_right _ hs
      _ = (n-2*j*j) * ((n+j)! * (n-j)!) := by rw [← hf]; ring
      _ ≤ _ := ih

theorem ratio_bound {n j : ℕ} (hj : 4*j*j ≤ n) :
    (n+j)! * (n-j)! ≤ 2 * (n ! * n !) := by
  by_cases hz : n = 0
  · have hj0 : j = 0 := by nlinarith
    simp [hz,hj0]
  have h : n ≤ 2*(n-2*j*j) := by nlinarith [Nat.sub_add_cancel (show 2*j*j ≤ n by nlinarith)]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hz)
  calc
    _ ≤ 2*(n-2*j*j) * ((n+j)! * (n-j)!) := Nat.mul_le_mul_right _ h
    _ = 2 * ((n-2*j*j) * ((n+j)! * (n-j)!)) := by ring
    _ ≤ 2 * (n * (n ! * n !)) := Nat.mul_le_mul_left 2 (ratio_step hj)
    _ = _ := by ring

private def size (a b c : ℕ) := a ! * b ! * c !

theorem nearby {a b c j : ℕ} (ha : 4*j*j ≤ a) (hb : 4*(2*j)*(2*j) ≤ b)
    (hc : 4*j*j ≤ c) :
    ∃ A B C, A + B + C = a+b+c ∧ A + c = C + a ∧
      (C = c+j ∨ C+j = c) ∧ A ! * B ! * C ! ≤ 3 * (a ! * b ! * c !) := by
  have ha' : j ≤ a := by nlinarith [Nat.le_mul_self j]
  have hb' : 2*j ≤ b := by nlinarith [Nat.le_mul_self j]
  have hc' : j ≤ c := by nlinarith [Nat.le_mul_self j]
  have h : size (a+j) (b-2*j) (c+j) * size (a-j) (b+2*j) (c-j) ≤
      (3 * size a b c) * (3 * size a b c) := by
    calc
      _ = ((a+j)! * (a-j)!) * ((b+2*j)! * (b-2*j)!) * ((c+j)! * (c-j)!) := by
        unfold size; ring
      _ ≤ (2 * (a ! * a !)) * (2 * (b ! * b !)) * (2 * (c ! * c !)) :=
        Nat.mul_le_mul (Nat.mul_le_mul (ratio_bound ha) (ratio_bound hb)) (ratio_bound hc)
      _ = 8 * (size a b c * size a b c) := by unfold size; ring
      _ ≤ 9 * (size a b c * size a b c) := Nat.mul_le_mul_right _ (by decide)
      _ = _ := by ring
  rcases le_or_gt (size (a+j) (b-2*j) (c+j)) (3*size a b c) with h₁ | h₁
  · exact ⟨a+j,b-2*j,c+j,by omega,by omega,Or.inl rfl,h₁⟩
  refine ⟨a-j,b+2*j,c-j,by omega,by omega,Or.inr (by omega),?_⟩
  exact le_of_not_gt fun h₂ => (Nat.mul_lt_mul_of_lt_of_lt h₁ h₂).not_ge h

variable {E I : Type} [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]

/-- First, last and one chosen middle multiplicity, followed by all other letters. -/
def histogram (a b c : ℕ) (p : E → ℕ) : Letter (Option E) → ℕ
  | none => c
  | some none => a
  | some (some none) => b
  | some (some (some i)) => p i

omit [DecidableEq E] in
theorem histogram_sum (a b c : ℕ) (p : E → ℕ) :
    ∑ i, histogram a b c p i = a+b+c+∑ i, p i := by
  simp only [Fintype.sum_option,histogram]
  ring

omit [DecidableEq E] in
theorem histogram_prod (a b c : ℕ) (p : E → ℕ) :
    ∏ i, (histogram a b c p i)! = a ! * b ! * c ! * ∏ i, (p i)! := by
  simp only [Fintype.prod_option,histogram]
  ring

omit [DecidableEq E] in
private theorem hist_bound {a b c A B C m : ℕ} (p : E → ℕ)
    (hs : A+B+C = a+b+c) (hd : A ! * B ! * C ! ≤ m * (a ! * b ! * c !)) :
    multinomial univ (histogram a b c p) ≤
      m * multinomial univ (histogram A B C p) := by
  have hp := prod_pos (s := univ) (f := fun i => (histogram a b c p i)!)
    (fun _ _ => factorial_pos _)
  apply Nat.le_of_mul_le_mul_left _ hp
  rw [multinomial_spec, histogram_sum]
  calc
    _ = (∏ i, (histogram A B C p i)!) * multinomial univ (histogram A B C p) := by
      rw [multinomial_spec, histogram_sum, hs]
    _ ≤ (m * (∏ i, (histogram a b c p i)!)) * multinomial univ (histogram A B C p) := by
      rw [histogram_prod,histogram_prod,← mul_assoc m]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd)
    _ = _ := by ring

/-- M bounds the one-box loss. Moving one middle letter and then choosing
    3M disjoint nearby histograms compensates for this loss. -/
theorem word_bound {a b c K M : ℕ} (p : E → ℕ)
    (hs : a+b+c + ∑ i, p i = Fintype.card I) (hk : a = c+K)
    (hm : a+1 ≤ M*b) (hb : 144*M*M ≤ b-1) (hc : 144*M*M ≤ c) :
    multinomial univ (histogram a b c p) ≤
      Fintype.card (Weight (Option E) I (K+1)) := by
  have hb' : 0 < b := Nat.pos_of_ne_zero (by intro he; simp [he] at hm)
  have hm' : 0 < M := Nat.pos_of_ne_zero (by intro he; simp [he] at hm)
  have hshift : (a+1)! * (b-1)! * c ! ≤ M * (a ! * b ! * c !) := by
    have he : b ! = b * (b-1)! := by
      conv => lhs; rw [← Nat.sub_add_cancel hb', factorial_succ]
      rw [Nat.sub_add_cancel hb']
    rw [he, factorial_succ]
    calc
      _ ≤ M * b * a ! * (b-1)! * c ! :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm))
      _ = _ := by ring
  have hget (i : Fin (3*M)) : ∃ A B C, A + B + C = a+b+c ∧ A = C+(K+1) ∧
      (C = c+i.val ∨ C+i.val = c) ∧ A ! * B ! * C ! ≤ 3*M * (a ! * b ! * c !) := by
    have hi : 16*i.val*i.val ≤ 144*M*M := by
      have h := Nat.mul_self_le_mul_self i.isLt.le
      nlinarith
    obtain ⟨A,B,C,h₁,h₂,h₃,h₄⟩ := nearby (a := a+1) (b := b-1) (c := c) (j := i.val)
      (by nlinarith) (by nlinarith) (by nlinarith)
    exact ⟨A,B,C,by omega,by omega,h₃,h₄.trans (by rw [mul_assoc 3 M]; exact Nat.mul_le_mul_left 3 hshift)⟩
  choose A B C H using hget
  let n := fun i => histogram (A i) (B i) (C i) p
  have hi : Function.Injective n := by
    intro i j e
    have eq : C i = C j := congrFun e none
    have h₁ := (H i).2.2.1
    have h₂ := (H j).2.2.1
    exact Fin.ext (by omega)
  have hw := weight_lower (I := I) (u := K+1) n hi
    (fun i => by rw [show n i = _ from rfl,histogram_sum,(H i).1,hs]) (fun i => (H i).2.1)
  apply le_trans _ hw
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 3*M by omega)
  rw [Finset.mul_sum]
  have hsum := Finset.sum_le_sum (s := univ) fun i _ =>
    hist_bound p (H i).1 (H i).2.2.2
  simpa [n] using hsum

end OsculatingCongruences.Many
