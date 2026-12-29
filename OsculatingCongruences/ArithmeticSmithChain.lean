module
public import OsculatingCongruences.ArithmeticChain
public import Mathlib.Data.DFinsupp.WellFounded

/-! An integral diagonal with a divisibility chain, independent of the prime. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Arithmetic
open Matrix Module Jet Jet.Rect
variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
  {n : ℕ} {X : Matrix A B ℤ} {d : Row n → ℤ} {i j : Row n}

namespace Pair

def mix (i j : Row n) (a b c d : ℤ) : Matrix (Row n) (Row n) ℤ :=
  Matrix.of fun r =>
    if r = i then Pi.single i a + Pi.single j b
    else if r = j then Pi.single i c + Pi.single j d else Pi.single r 1

theorem mul (h : i ≠ j) (a b c d : ℤ) (M : Matrix (Row n) (Row n) ℤ) (r s : Row n) :
    (mix i j a b c d * M) r s =
      if r = i then a * M i s + b * M j s else if r = j then c * M i s + d * M j s else M r s := by
  change ((if r = i then Pi.single i a + Pi.single j b
    else if r = j then Pi.single i c + Pi.single j d else Pi.single r 1) ᵥ* M) s = _
  by_cases hi : r = i
  · subst r; simp [add_vecMul,single_vecMul]
  by_cases hj : r = j
  · subst r; simp [add_vecMul,single_vecMul,h.symm]
  simp [hi,hj,single_vecMul]

theorem inverse (h : i ≠ j) {a b c d : ℤ} (he : a*d - b*c = 1) :
    mix i j a b c d * mix i j d (-b) (-c) a = 1 := by
  ext r s
  rw [mul h]
  by_cases hi : r = i
  · subst r
    by_cases hs : s = i
    · subst s; simp [mix,h,h.symm]; linarith
    by_cases ht : s = j
    · subst s; simp [mix,h,h.symm]; ring
    simp [mix,hs,ht,Ne.symm hs,h.symm]
  by_cases hj : r = j
  · subst r
    by_cases hs : s = i
    · subst s; simp [mix,h,h.symm]; ring
    by_cases ht : s = j
    · subst s; simp [mix,h.symm]; linarith
    simp [mix,hs,ht,Ne.symm ht,h.symm]
  simp [mix,hi,hj,Matrix.one_apply]; split <;> simp_all

def changeTwo (d : Row n → ℤ) (i j : Row n) (g z : ℤ) (r : Row n) :=
  if r = i then g else if r = j then z else d r

theorem exchange (h : i ≠ j) {x y u v g : ℤ}
    (hi : d i = g*x) (hj : d j = g*y) (he : x*u + y*v = 1) :
    diagonal d = mix i j x (-v) y u * diagonal (changeTwo d i j g (g*x*y)) *
      mix i j (u*x) (v*y) (-1) 1 := by
  ext r s
  rw [Matrix.mul_assoc,mul h]
  by_cases hr : r = i
  · subst r
    by_cases hs : s = i
    · subst s; simp [mix,changeTwo,diagonal_mul,h,h.symm,hi]
      linear_combination -g*x*he
    by_cases ht : s = j
    · subst s; simp [mix,changeTwo,diagonal_mul,h,h.symm]; ring
    simp [mix,changeTwo,diagonal_mul,hs,ht,Ne.symm hs,h.symm]
  by_cases hr' : r = j
  · subst r
    by_cases hs : s = i
    · subst s; simp [mix,changeTwo,diagonal_mul,h,h.symm]; ring
    by_cases ht : s = j
    · subst s; simp [mix,changeTwo,diagonal_mul,h.symm,hj]
      linear_combination -g*y*he
    simp [mix,changeTwo,diagonal_mul,hs,ht,Ne.symm ht,h.symm]
  by_cases hs : s = r
  · subst s; simp [mix,changeTwo,diagonal_mul,hr,hr']
  simp [mix,changeTwo,diagonal_mul,hr,hr',hs,Ne.symm hs]


theorem improve (h : Decomposition X d) (hij : i < j) (hn : ¬ d i ∣ d j) :
    ∃ d', Nonempty (Decomposition X d') ∧
      (∀ r, r < i → d' r = d r) ∧ (d' i).natAbs < (d i).natAbs := by
  let g := ((d i).gcd (d j) : ℤ)
  let u := (d i).gcdA (d j)
  let v := (d i).gcdB (d j)
  obtain ⟨x,hx⟩ := Int.gcd_dvd_left (d i) (d j)
  obtain ⟨y,hy⟩ := Int.gcd_dvd_right (d i) (d j)
  change d i = g*x at hx
  change d j = g*y at hy
  have hg : g ≠ 0 := by unfold g; exact_mod_cast Int.gcd_ne_zero_left (b := d j) (h.nonzero i)
  have he : x*u + y*v = 1 := by
    apply mul_left_cancel₀ hg
    rw [mul_one,mul_add,← mul_assoc,← mul_assoc,← hx,← hy]
    exact (Int.gcd_eq_gcd_ab _ _).symm
  have hl : x*u - -v*y = 1 := by linarith
  have hr : u*x*1 - v*y*(-1) = 1 := by linarith
  let L := mix i j x (-v) y u
  let U := mix i j u (- -v) (-y) x
  let R := mix i j (u*x) (v*y) (-1) 1
  let V := mix i j 1 (-(v*y)) (- -1) (u*x)
  have hlu : L * U = 1 := inverse hij.ne hl
  have hul : U * L = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hlu
  have hrv : R * V = 1 := inverse hij.ne hr
  let d' := changeTwo d i j g (g*x*y)
  have hd : diagonal d = L * diagonal d' * R := exchange hij.ne hx hy he
  refine ⟨d',⟨h.P * L,U * h.U,R * h.R,h.V * V,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc L,hlu,Matrix.one_mul,h.pu]
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc h.U,h.up,Matrix.one_mul,hul]
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc h.R,h.rv,Matrix.one_mul,hrv]
  · refine h.eq.trans ?_
    rw [hd]
    simp only [Matrix.mul_assoc]
  · intro r
    have hy' : y ≠ 0 := right_ne_zero_of_mul (show g*y ≠ 0 by rw [← hy]; exact h.nonzero j)
    have hxy : g*x*y ≠ 0 := by rw [← hx]; exact mul_ne_zero (h.nonzero i) hy'
    unfold d' changeTwo
    split_ifs <;> first | assumption | exact h.nonzero _
  · intro r hr'
    simp [d',changeTwo,hr'.ne,(hr'.trans hij).ne]
  simp only [d',changeTwo,ite_true,g,Int.natAbs_natCast]
  exact lt_of_le_of_ne
    (by simpa only [Int.natAbs_natCast] using (Int.natAbs_le_of_dvd_ne_zero (Int.gcd_dvd_left (d i) (d j)) (h.nonzero i)))
    (fun H => hn (Int.gcd_eq_natAbs_left_iff_dvd.mp H))

end Pair

theorem chain_exists (e : A ≃ Row n) (hX : (ratMat X).rank = Fintype.card A) :
    ∃ d : Row n → ℤ, Chain d ∧ Nonempty (Decomposition X d) := by
  let key (d : Row n → ℤ) : Lex (Row n → ℕ) := toLex (fun i => (d i).natAbs)
  let S : Set (Lex (Row n → ℕ)) := {w | ∃ d, Nonempty (Decomposition X d) ∧ w = key d}
  obtain ⟨d,_,hd⟩ := decomposition_exists e hX 2
  obtain ⟨w,⟨b,⟨h⟩,rfl⟩,hm⟩ := wellFounded_lt.has_min S ⟨key d,d,hd,rfl⟩
  refine ⟨b,?_,⟨h⟩⟩
  intro i j hij
  rcases hij.eq_or_lt with rfl | hlt
  · exact dvd_rfl
  by_contra hn
  obtain ⟨b',hb',hprev,hs⟩ := Pair.improve h hlt hn
  exact hm (key b') ⟨b',hb',rfl⟩ ⟨i,fun r hr => congrArg Int.natAbs (hprev r hr),hs⟩

end OsculatingCongruences.Arithmetic
