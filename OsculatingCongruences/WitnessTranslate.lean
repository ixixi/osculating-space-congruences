module

public import OsculatingCongruences.WitnessBlocks

/-! From translates of products of minors to coordinate products.
Row and column multilinearity suffice, including singular translating matrices. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Witness.Translate

open Matrix Finset

variable {A : Type} [Fintype A] [DecidableEq A] {r K n : ℕ}

abbrev Square (A : Type) := Matrix A A ℚ

omit [DecidableEq A] in
/-- Multilinear Cauchy–Binet, retaining all functions before collecting like terms. -/
theorem rows (P X : Square A) (s t : Fin r → A) :
    ((P * X).submatrix s t).det = ∑ u : Fin r → A,
      (∏ i, P (s i) (u i)) * (X.submatrix u t).det := by
  let f := (detRowAlternating (R := ℚ) (n := Fin r)).toMultilinearMap
  have h : ((P * X).submatrix s t).det =
      f (fun i => ∑ k : A, P (s i) k • (fun j => X k (t j))) := by
    change f ((P * X).submatrix s t) = _
    congr 1
    funext i j
    simp [mul_apply]
  rw [h, f.map_sum (α := fun _ => A) (fun i k => P (s i) k • (fun j => X k (t j)))]
  refine sum_congr rfl fun u _ => ?_
  exact f.map_smul_univ (fun i => P (s i) (u i)) (X.submatrix u t)

omit [DecidableEq A] in
theorem columns (X Q : Square A) (s t : Fin r → A) :
    ((X * Q).submatrix s t).det = ∑ v : Fin r → A,
      (∏ i, Q (v i) (t i)) * (X.submatrix s v).det := by
  rw [← det_transpose, transpose_submatrix, transpose_mul, rows]
  simp only [transpose_apply, ← transpose_submatrix, det_transpose]

/-- A finite sum of products of a power of the determinant and K coordinate minors. -/
def products (A : Type) [Fintype A] [DecidableEq A] (K : ℕ) :
    Set (Square A → ℚ) :=
  {f | ∃ (q : ℕ) (r : Fin K → ℕ) (s t : ∀ i, Fin (r i) → A),
    (∀ i, Function.Injective (s i)) ∧
    ∀ X, f X = X.det ^ q * ∏ i, (X.submatrix (s i) (t i)).det}

def space (A : Type) [Fintype A] [DecidableEq A] (K : ℕ) :=
  Submodule.span ℚ (products A K)

theorem coord {f : Square A → ℚ} (hf : f ∈ space A K) (u v : Fin r → A) :
    (fun X => (X.submatrix u v).det * f X) ∈ space A (K+1) := by
  by_cases hu : Function.Injective u
  · induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨q,l,s,t,hs,hf⟩ := hf
      let l' : Fin (K+1) → ℕ := Fin.cons r l
      let s' : ∀ i, Fin (l' i) → A := Fin.cons (α := fun i => Fin (l' i) → A) u s
      let t' : ∀ i, Fin (l' i) → A := Fin.cons (α := fun i => Fin (l' i) → A) v t
      apply Submodule.subset_span
      refine ⟨q,l',s',t',?_,?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => exact hu
        | succ i => exact hs i
      · intro X
        simp only [hf, Fin.prod_univ_succ]
        exact mul_left_comm _ _ _
    | zero =>
      simp only [Pi.zero_apply,mul_zero]
      exact (space A (K+1)).zero_mem
    | add f g _ _ ih jh =>
      simpa [mul_add, ← Pi.add_def] using (space A (K+1)).add_mem ih jh
    | smul c f _ ih =>
      simpa [mul_left_comm,Pi.smul_def,smul_eq_mul] using (space A (K+1)).smul_mem c ih
  unfold Function.Injective at hu
  push Not at hu
  obtain ⟨i,j,hij,hne⟩ := hu
  have he (X : Square A) : (X.submatrix u v).det = 0 := by
    apply det_zero_of_row_eq hne
    funext k
    simp [hij]
  simp only [he,zero_mul]
  exact (space A (K+1)).zero_mem

theorem right {f : Square A → ℚ} (hf : f ∈ space A K) (Q : Square A) (s t : Fin r → A) :
    (fun X => ((X * Q).submatrix s t).det * f X) ∈ space A (K+1) := by
  have he : (fun X => ((X * Q).submatrix s t).det * f X) =
      ∑ v : Fin r → A, (∏ i, Q (v i) (t i)) •
        (fun X => (X.submatrix s v).det * f X) := by
    funext X
    simp only [columns, sum_mul, Finset.sum_apply, Pi.smul_apply,smul_eq_mul,mul_assoc]
  rw [he]
  exact Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ (coord hf s v)

theorem both {f : Square A → ℚ} (hf : f ∈ space A K) (P Q : Square A) (s t : Fin r → A) :
    (fun X => ((P * X * Q).submatrix s t).det * f X) ∈ space A (K+1) := by
  have he : (fun X => ((P * X * Q).submatrix s t).det * f X) =
      ∑ u : Fin r → A, (∏ i, P (s i) (u i)) •
        (fun X => ((X * Q).submatrix u t).det * f X) := by
    funext X
    rw [Matrix.mul_assoc, rows]
    simp only [sum_mul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_assoc]
  rw [he]
  exact Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _ (right hf Q u t)

theorem pad {f : Square A → ℚ} (hf : f ∈ space A n) (hn : n ≤ K) :
    f ∈ space A K := by
  induction K,hn using Nat.le_induction with
  | base => exact hf
  | succ K _ ih =>
    simpa only [det_fin_zero,one_mul] using
      (coord ih (Fin.elim0 : Fin 0 → A) (Fin.elim0 : Fin 0 → A))

theorem full (P Q : Square A) (q : ℕ) :
    (fun X : Square A => (P * X * Q).det ^ q) ∈ space A 0 := by
  have he : (fun X : Square A => (P * X * Q).det ^ q) =
      (P.det ^ q * Q.det ^ q) • (fun X : Square A => X.det^q) := by
    funext X
    simp only [det_mul,mul_pow,Pi.smul_apply,smul_eq_mul]
    ring
  rw [he]
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact ⟨q,Fin.elim0,(fun i => Fin.elim0 i),(fun i => Fin.elim0 i),(fun i => Fin.elim0 i),fun X => by simp⟩

theorem translate (P Q : Square A) (q : ℕ) (l : Fin n → ℕ)
    (s t : ∀ i, Fin (l i) → A) (hn : n ≤ K) :
    (fun X : Square A => (P * X * Q).det ^ q *
      ∏ i, ((P * X * Q).submatrix (s i) (t i)).det) ∈ space A K := by
  apply pad _ hn
  induction n with
  | zero => simpa using full P Q q
  | succ n ih =>
    have h := both (ih (Fin.tail l) (Fin.tail s) (Fin.tail t) (by omega)) P Q (s 0) (t 0)
    convert h using 1
    funext X
    rw [Fin.prod_univ_succ, mul_left_comm]
    rfl

/-- Choose one finite list of coefficients valid simultaneously for every X. -/
theorem decompose {f : Square A → ℚ} {p : Prop} (hf : p → f ∈ space A K) :
    ∃ (n : ℕ) (c : Fin n → Square A → ℚ),
      (∀ X, f X = ∑ j, c j X) ∧
      (p → ∀ j, ∃ (a : ℚ) (q : ℕ) (r : Fin K → ℕ)
          (s t : ∀ i, Fin (r i) → A), (∀ i, Function.Injective (s i)) ∧
          ∀ X, c j X = a * X.det ^ q * ∏ i, (X.submatrix (s i) (t i)).det) := by
  by_cases h : p
  · obtain ⟨n,w,g,he⟩ := Submodule.mem_span_set'.mp (hf h)
    refine ⟨n,fun i => w i • (g i).val,?_,?_⟩
    · intro X
      simpa only [Finset.sum_apply] using congrFun he.symm X
    · intro _ j
      obtain ⟨q,r,s,t,hs,hg⟩ := (g j).property
      refine ⟨w j,q,r,s,t,hs,fun X => ?_⟩
      simp only [Pi.smul_apply,smul_eq_mul,hg,mul_assoc]
  · exact ⟨1,fun _ => f,fun X => by simp,fun hp => (h hp).elim⟩

end OsculatingCongruences.Witness.Translate

namespace OsculatingCongruences.Witness
open Many Translate

variable {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  {K T : ℕ}

abbrev WordSplit (I D : Type) [Fintype I] [DecidableEq I] [Fintype D] :=
  SplitBlocks (Orbit (I := I) (A := Letter D) (B := Letter D))

def component (S : WordSplit I D) (h : ∀ a, 0 < S.width a) (a : Fin S.count)
    (X : Square (Letter D)) : ℚ :=
  (S.left a * power I X * S.right a) ⟨0,h a⟩ ⟨0,h a⟩

omit [DecidableEq D] in
theorem component_eq (S : WordSplit I D) (h : ∀ a, 0 < S.width a) (a : Fin S.count)
    (X : Square (Letter D)) :
    S.left a * power I X * S.right a = component S h a X •
      (1 : Matrix (Fin (S.width a)) (Fin (S.width a)) ℚ) := by
  obtain ⟨c,hc⟩ := S.expand (power I X) (power_fixed I X)
  rw [component,hc,S.extractRational]
  simp

def MinorExpansion.ofSpan (S : WordSplit I D) (h : ∀ a, 0 < S.width a)
    (hh : ∀ a, T < S.width a → component S h a ∈ space (Letter D) K) :
    MinorExpansion I D T K := by
  choose n c hc hform using fun a => decompose (hh a)
  exact {
    split := S
    positive := h
    terms := n
    coeff := c
    entries := fun a X => by rw [component_eq S h, hc]
    minors := hform }

end OsculatingCongruences.Witness
