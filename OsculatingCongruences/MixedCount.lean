module

public import OsculatingCongruences.MixedBlocks

/-! A full top block and an integer comparison of the two multinomial counts. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Mixed
open Matrix Finset Witness Polynomial Jet Jet.Rect
open scoped Pointwise


open Many Two
variable {n a b c u : ℕ} {E : Type} [Fintype E] [DecidableEq E]

theorem column_top {R : Type} [CommRing R] (t : R) (a b : ℕ) :
    (((column t a b).coeff (a+b)).coeff (a+b)) =
      (-1)^a * ((a+b).choose b : R) * t^b := by
  rw [Two.column,affine_top]
  have he : (-X * (1 + C t * X))^a * (1 + C t * X)^b =
      C ((-1 : R)^a) * (1 + C t * X)^(a+b) * X^a := by
    rw [map_pow,map_neg,map_one,pow_add,mul_pow,show (-X : R[X]) = (-1)*X by simp,mul_pow]
    ring
  rw [he,coeff_mul_X_pow',ite_eq_left_iff.mpr (by omega),Nat.add_sub_cancel_left,
    coeff_C_mul,coeff_binomial]
  ring

def eigen (r : ℕ) (j : Fin (r+1)) : ℚ := (-1)^(r-j.val) * r.choose j.val

theorem diagonal_top (r : ℕ) : symMixed r r = Matrix.diagonal (eigen r) := by
  ext i j
  have he := column_top (X : ℚ[X]) (r-j.val) j.val
  rw [Nat.sub_add_cancel (show j.val ≤ r by omega)] at he
  have hc : (-1 : ℚ[X])^(r-j.val) * r.choose j.val = C (eigen r j) := by
    simp [eigen]
  rw [hc] at he
  simp only [symMixed,Matrix.of_apply,he,coeff_C_mul_X_pow,Matrix.diagonal_apply]
  by_cases hi : i = j
  · simp [hi]
  simp [hi,show i.val ≠ j.val from fun e => hi (Fin.ext e)]

theorem top_rank (r : ℕ) : (symMixed r r).rank = r+1 := by
  have h (j : Fin (r+1)) : eigen r j ≠ 0 := by
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr
      (Nat.choose_pos (by omega)).ne')
  rw [diagonal_top,Matrix.rank_diagonal,Fintype.card_subtype]
  simp [h]

theorem mixed_top (e : Coordinates n) (hc : 2*c ≤ n) (hu : n-2*c = u) :
    (u+1) * mult n c ≤ (Two.mixed n u).rank := by
  let i : Two.Shape n := ⟨c,by omega⟩
  rw [Two.mixed_eq e,e.rankSum]
  refine le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i))
  change _ ≤ (symMixed (n-2*c) u).rank * mult n c
  rw [hu,top_rank]

def tags (a b c : ℕ) (p : E → ℕ) : Option (Option E) → ℕ
  | none => a+c+1
  | some none => b-1
  | some (some i) => p i

omit [DecidableEq E] in
theorem tag_total (a b c : ℕ) (p : E → ℕ) (hb : 0 < b) :
    (∑ i, tags a b c p i) = ∑ i, histogram a b c p i := by
  rw [histogram_sum]
  simp only [Fintype.sum_option,tags]
  omega

omit [DecidableEq E] in
theorem tag_ratio (a b c : ℕ) (p : E → ℕ) (hb : 0 < b) :
    Nat.multinomial univ (tags a b c p) * (a+c+1).choose c * (a+1) =
      Nat.multinomial univ (histogram a b c p) * b := by
  have hh := (Nat.multinomial_spec univ (tags a b c p)).trans
    ((congrArg Nat.factorial (tag_total a b c p hb)).trans
      (Nat.multinomial_spec univ (histogram a b c p)).symm)
  rw [histogram_prod] at hh
  have ht : (∏ i, (tags a b c p i).factorial) =
      (a+c+1).factorial * (b-1).factorial * ∏ i, (p i).factorial := by
    simp only [Fintype.prod_option,tags]
    ring
  have hc := Nat.choose_mul_factorial_mul_factorial (show c ≤ a+c+1 by omega)
  rw [show a+c+1-c = a+1 by omega,Nat.factorial_succ a] at hc
  have hf : b.factorial = b * (b-1).factorial := by
    simpa [Nat.sub_add_cancel hb] using Nat.factorial_succ (b-1)
  rw [ht,← hc,hf] at hh
  have hp : 0 < ∏ i, (p i).factorial := prod_pos fun _ _ => Nat.factorial_pos _
  apply Nat.eq_of_mul_eq_mul_left (show 0 < a.factorial * (b-1).factorial *
    c.factorial * ∏ i, (p i).factorial by positivity)
  linear_combination (norm := ring) hh

theorem gain (ha : c ≤ a) (hb : 0 < b) (hc : c ≤ b) (hu : a-c+1 = u) :
    u * (a+2) < b * (u+1)^2 := by
  have he : a+2 = u+c+1 := by omega
  rw [he]
  nlinarith [Nat.mul_le_mul_right (u*u) hb,Nat.mul_le_mul_right u hc,Nat.mul_le_mul_right u hb]

omit [DecidableEq E] in
theorem tag_gain (p : E → ℕ) (ha : c ≤ a) (hb : 0 < b) (hc : c ≤ b) (hu : a-c+1 = u) :
    Nat.multinomial univ (histogram a b c p) * u <
      (Nat.multinomial univ (tags a b c p) * ((u+1) * mult (a+c+1) c)) * (a+1) := by
  have h := mult_formula (show 2*c ≤ a+c+1 by omega)
  rw [show a+c+1-c+1 = a+2 by omega, show a+c+1-2*c+1 = u+1 by omega] at h
  apply Nat.lt_of_mul_lt_mul_right (a := a+2)
  calc
    _ = Nat.multinomial univ (histogram a b c p) * (u * (a+2)) := by ring
    _ < Nat.multinomial univ (histogram a b c p) * (b * (u+1)^2) :=
      Nat.mul_lt_mul_of_pos_left (gain ha hb hc hu) (Nat.multinomial_pos _ _)
    _ = _ := by
      rw [← mul_assoc,← tag_ratio a b c p hb]
      linear_combination (norm := ring) (Nat.multinomial univ (tags a b c p) * (a+1) * (u+1)) * h.symm

end OsculatingCongruences.Mixed
