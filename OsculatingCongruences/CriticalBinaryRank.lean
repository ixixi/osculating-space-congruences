module

public import OsculatingCongruences.MixedFinite


/-! Exact binary divided-power ranks in the coefficient model. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Critical
open Matrix Finset Witness Polynomial Jet Jet.Rect
open scoped Pointwise


open Many
variable {r n u : ℕ}

theorem binary_column (t : ℚ[X]) (a b u : ℕ) :
    ((Two.column t a b).coeff u).coeff 0 = t^(b-u) * (b.choose u : ℚ[X]) := by
  rw [coeff_zero_eq_eval_zero]
  change evalRingHom 0 _ = _
  rw [← Polynomial.coeff_map]
  have he : (Two.column t a b).map (evalRingHom 0) = (X + C t)^b := by
    simp [Two.column,Two.affine,add_comm]
  rw [he,coeff_X_add_C_pow]

def lowerBlock (r u : ℕ) : Mat (Fin (r+1)) (Fin (r+1)) :=
  Matrix.of fun i j => if i.val+u = j.val then (j.val.choose u : ℚ) else 0

theorem lower_coeff (i j : Fin (r+1)) (u : ℕ) :
    (((Two.column (X : ℚ[X]) (r-j.val) j.val).coeff u).coeff 0).coeff i.val =
      lowerBlock r u i j := by
  rw [binary_column,← C_eq_natCast,mul_comm,coeff_C_mul_X_pow,lowerBlock,Matrix.of_apply]
  by_cases h : j.val < u
  · simp [Nat.choose_eq_zero_of_lt h,show i.val+u ≠ j.val by omega]
  have he : i.val = j.val-u ↔ i.val+u = j.val := by omega
  simp [he]

theorem lower_rank (r u : ℕ) : (lowerBlock r u).rank = r+1-u := by
  let w (i : Fin (r+1)) : ℚ := if i.val < r+1-u then 1 else 0
  have he : Matrix.diagonal w * lowerBlock r u = lowerBlock r u := by
    ext i j
    rw [Matrix.diagonal_mul]
    by_cases hi : i.val < r+1-u
    · simp [w,hi]
    simp [lowerBlock,w,hi,show i.val+u ≠ j.val by omega]
  apply le_antisymm
  · have hl := Matrix.rank_mul_le_left (Matrix.diagonal w) (lowerBlock r u)
    rw [he,Matrix.rank_diagonal] at hl
    let f : {i : Fin (r+1) // w i ≠ 0} → Fin (r+1-u) := fun i =>
      ⟨i.val.val,by have hi := i.property; simp [w] at hi; omega⟩
    have hf : Function.Injective f := fun _ _ h => Subtype.ext (Fin.ext (congrArg (fun z : Fin (r+1-u) => z.val) h))
    exact hl.trans ((Fintype.card_le_of_injective f hf).trans_eq (Fintype.card_fin _))
  let a (i : Fin (r+1-u)) : Fin (r+1) := ⟨i.val,by omega⟩
  let b (i : Fin (r+1-u)) : Fin (r+1) := ⟨i.val+u,by omega⟩
  let v (i : Fin (r+1-u)) := ((i.val+u).choose u : ℚ)
  have hs : (lowerBlock r u).submatrix a b = Matrix.diagonal v := by
    ext i j
    simp [lowerBlock,a,b,v,Matrix.diagonal_apply,Fin.ext_iff]
    split <;> simp_all
  have hv (i) : v i ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
  have hh := Matrix.rank_submatrix_le (lowerBlock r u) a b
  rw [hs,Matrix.rank_diagonal,Fintype.card_subtype] at hh
  simpa [hv] using hh

def binaryLayer (n u : ℕ) : Two.Square n :=
  (Two.family n).map fun p => (p.coeff u).coeff 0

theorem binary_layer_eq (e : Two.Coordinates n) (u : ℕ) :
    binaryLayer n u = Two.assemble e.unit (fun p => lowerBlock (n-2*p.val) u) := by
  ext x y
  simp only [binaryLayer,Matrix.map_apply,e.expand,Two.assemble,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul,← lower_coeff]
  simp only [← lcoeff_apply,map_sum]
  simp only [lcoeff_apply,coeff_C_mul,Two.projectY_coeff]
  simp only [mul_comm]

def binaryRank (n u : ℕ) : ℕ :=
  ∑ i : Two.Shape n, (n-2*i.val+1-u) * Two.mult n i.val

theorem binary_rank (e : Two.Coordinates n) (u : ℕ) :
    (binaryLayer n u).rank = binaryRank n u := by
  rw [binary_layer_eq e,e.rankSum]
  simp only [lower_rank,binaryRank]

end OsculatingCongruences.Critical
