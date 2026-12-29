module

public import OsculatingCongruences.Two
public import OsculatingCongruences.Pure
public import Mathlib.Tactic.FinCases

/-! From a coefficientwise two-row block decomposition to a high-rank witness. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Two
open Polynomial Finset Matrix

variable {N T m u : ℕ}

abbrev Binary (N : ℕ) := Fin N → Fin 2
abbrev Square (N : ℕ) := Matrix (Binary N) (Binary N) ℚ

/-- Binary direction (1,v)ᵀ (-v,1). -/
def direction {R : Type} [CommRing R] (v : R) (a b : Fin 2) : R :=
  (if a = 0 then 1 else v) * (if b = 0 then -v else 1)

/-- The two-variable line I + z A(v). -/
def shear (a b : Fin 2) : ℚ[X][X] :=
  C (if a = b then 1 else 0) + C (direction X a b) * X

theorem shear_det : (Matrix.of shear).det = 1 := by
  rw [Matrix.det_fin_two]
  simp [shear, direction]
  ring

/-- Tensor power of the binary line, with outer variable z. -/
def family (N : ℕ) : Matrix (Binary N) (Binary N) ℚ[X][X] :=
  of fun x y => ∏ i, shear (x i) (y i)

/-- The actual mixed coefficient on all words. -/
def mixed (N u : ℕ) : Square N :=
  (family N).map (fun p => (p.coeff u).coeff u)

/-- Coefficient of order u on a constant direction. -/
def directional (N u : ℕ) (D : Fin 2 → Fin 2 → ℚ) : Square N :=
  of fun x y => (∏ i, (C (if x i = y i then 1 else 0) + C (D (x i) (y i)) * X)).coeff u

theorem directional_eq (N u : ℕ) (v : ℚ) (x y : Binary N) :
    directional N u (direction v) x y = ((family N x y).coeff u).eval v := by
  change _ = (evalRingHom v) ((family N x y).coeff u)
  rw [← Polynomial.coeff_map]
  simp only [directional, of_apply, family, Polynomial.map_prod, shear, Polynomial.map_add,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
  have he (a b : Fin 2) : (evalRingHom v) (direction X a b) = direction v a b := by
    unfold direction
    split_ifs <;> simp
  have hd (a b : Fin 2) : (evalRingHom v) (if a = b then 1 else 0) = if a=b then 1 else 0 := by
    split_ifs <;> simp
  simp only [he,hd]

/-- The second extraction is a rational linear combination of ordinary
    directional coefficients of order u. -/
theorem mixed_mem (W : Submodule ℚ (Square N))
    (hw : ∀ D, directional N u D ∈ W) : mixed N u ∈ W := by
  let f := fun x y : Binary N => ((family N x y).coeff u).natDegree
  let n := ∑ x, ∑ y, f x y
  have hd (x y : Binary N) : ((family N x y).coeff u).natDegree ≤ n :=
    (single_le_sum (f := f x) (fun _ _ => Nat.zero_le _) (mem_univ y)).trans
      (single_le_sum (f := fun a => ∑ b, f a b) (fun _ _ => Nat.zero_le _) (mem_univ x))
  have he : mixed N u = ∑ i : Fin (n+1),
      Many.factor u i • directional N u (direction (Many.node i)) := by
    ext x y
    simp only [mixed, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, directional_eq]
    exact (Many.extract _ (hd x y) _).symm
  rw [he]
  exact W.sum_mem fun i _ => W.smul_mem _ (hw _)

/-- Take a coefficient in y while retaining the outer variables v and z. -/
def projectY (p : ℚ[X][X][X]) (i : ℕ) : ℚ[X][X] :=
  ∑ a ∈ range (p.natDegree+1), C
    (∑ b ∈ range ((p.coeff a).natDegree+1), C (((p.coeff a).coeff b).coeff i) * X^b) * X^a

theorem projectY_coeff (p : ℚ[X][X][X]) (i a b : ℕ) :
    ((projectY p i).coeff a).coeff b = ((p.coeff a).coeff b).coeff i := by
  have aux {R S : Type} [CommRing R] [CommRing S] (q : R[X]) (a : ℕ)
      (f : R → S) (hf : f 0 = 0) :
      (∑ j ∈ range (q.natDegree+1), C (f (q.coeff j)) * X^j).coeff a = f (q.coeff a) := by
    rw [← lcoeff_apply, map_sum]
    simp only [lcoeff_apply, coeff_C_mul_X_pow]
    rw [sum_eq_single a]
    · simp
    · intro j _ hj
      simp [hj.symm]
    · intro ha
      simp only [mem_range, not_lt] at ha
      simp [coeff_eq_zero_of_natDegree_lt (show q.natDegree < a by omega),hf]
  unfold projectY
  rw [aux p a (fun q => ∑ j ∈ range (q.natDegree+1), C ((q.coeff j).coeff i) * X^j)
    (by simp)]
  exact aux (p.coeff a) b (fun q => q.coeff i) (by simp)

abbrev Shape (N : ℕ) := Fin (N/2+1)
abbrev Index (N : ℕ) (p : Shape N) := Fin (N-2*p.val+1)
abbrev Block (N : ℕ) (p : Shape N) := Matrix (Index N p) (Index N p) ℚ
abbrev Units (N : ℕ) := (p : Shape N) → Index N p → Index N p → Square N

def assemble (e : Units N) (F : (p : Shape N) → Block N p) : Square N :=
  ∑ p, ∑ a, ∑ b, F p a b • e p a b

/-- Standard two-row decomposition data in a fixed basis. This is a
    representation-theoretic input, independent of the threshold T. -/
structure Coordinates (N : ℕ) where
  unit : Units N
  unitRank : ∀ p a b, (unit p a b).rank = mult N p.val
  rankSum : ∀ F, (assemble unit F).rank =
    ∑ p : Shape N, (F p).rank * mult N p.val
  expand : ∀ x y, family N x y = ∑ p, ∑ a, ∑ b, C (C (unit p a b x y)) *
    projectY (column X (N-2*p.val-b.val) b.val) a.val

theorem mixed_eq (e : Coordinates N) (u : ℕ) :
    mixed N u = assemble e.unit (fun p => symMixed (N-2*p.val) u) := by
  ext x y
  simp only [mixed, map_apply, e.expand, assemble, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, symMixed, of_apply]
  simp only [← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, coeff_C_mul, projectY_coeff]
  simp only [mul_comm]

theorem mixed_low (e : Coordinates N) (L : Submodule ℚ (Square N))
    (hl : ∀ p a b, (e.unit p a b).rank ≤ T → e.unit p a b ∈ L)
    (he : ∀ i : ℕ, i < m → mult N i ≤ T) (hm : 2*m ≤ N) :
    mixed N (N-2*m+1) ∈ L := by
  rw [mixed_eq e]
  unfold assemble
  refine L.sum_mem fun p _ => L.sum_mem fun a _ => L.sum_mem fun b _ => ?_
  by_cases hp : p.val < m
  · exact L.smul_mem _ (hl _ _ _ ((e.unitRank _ _ _).trans_le (he _ hp)))
  change symMixed (N-2*p.val) (N-2*m+1) a b • e.unit p a b ∈ L
  rw [symMixed_zero (show N-2*p.val < N-2*m+1 by omega)]
  simp

theorem mixed_high (e : Coordinates N) (hpos : 0 < m) (hm : 2*m ≤ N)
    (ht : T < mult N m) : T < (mixed N (N-2*m+1)).rank := by
  cases m with
  | zero => omega
  | succ k =>
    let p : Shape N := ⟨k, by omega⟩
    rw [mixed_eq e, e.rankSum]
    apply lt_of_lt_of_le _ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ p))
    change T < (symMixed (N-2*k) (N-2*(k+1)+1)).rank * mult N k
    rw [show N-2*(k+1)+1 = N-2*k-1 by omega]
    exact mixed_bound hm ht

/-- Binary obstruction at the first order beyond the high-shape width. -/
theorem mixed_witness (e : Coordinates N) (W L : Submodule ℚ (Square N))
    (hw : ∀ D, directional N (N-2*m+1) D ∈ W)
    (hl : ∀ p a b, (e.unit p a b).rank ≤ T → e.unit p a b ∈ L)
    (hpos : 0 < m) (hm : 2*m ≤ N) (ht : T < mult N m)
    (he : ∀ i : ℕ, i < m → mult N i ≤ T) :
    ∃ B ∈ W, B ∈ L ∧ T < B.rank :=
  ⟨mixed N (N-2*m+1), mixed_mem W hw, mixed_low e L hl he hm, mixed_high e hpos hm ht⟩

end OsculatingCongruences.Two
