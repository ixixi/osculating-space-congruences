module

public import OsculatingCongruences.Many
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.Polynomial.BigOperators

/-! Finite interpolation on the unipotent line, with a separate expansion
    hypothesis for identifying the low-rank span. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Many

open Matrix Finset Polynomial

variable {D I : Type} [DecidableEq D] [Fintype I] {u n : ℕ}

/-- Distinct integral interpolation nodes. -/
def node (i : Fin (n+1)) : ℚ := i.val

theorem node_injective (n : ℕ) : Function.Injective (node (n := n)) :=
  fun _ _ h => Fin.ext (Nat.cast_injective h)

/-- Weight of a node in the extraction of degree u. -/
def factor (u : ℕ) (i : Fin (n+1)) : ℚ :=
  (Lagrange.basis univ node i).coeff u

theorem extract (p : ℚ[X]) (hp : p.natDegree ≤ n) (u : ℕ) :
    (∑ i : Fin (n+1), factor u i * p.eval (node i)) = p.coeff u := by
  have hd : p.degree < (↑(univ : Finset (Fin (n+1))).card : WithBot ℕ) := by
    rw [card_univ, Fintype.card_fin, degree_lt_iff_coeff_zero]
    exact fun m hm => coeff_eq_zero_of_natDegree_lt (by omega)
  have he := congrArg (lcoeff ℚ u) (Lagrange.eq_interpolate (node_injective n).injOn hd)
  rw [Lagrange.interpolate_apply, map_sum] at he
  simpa only [lcoeff_apply, coeff_C_mul, coeff_mul_C, factor, mul_comm] using he.symm

/-- Pure tensor powers at the points of the line. -/
def sample (D I : Type) [DecidableEq D] [Fintype I] (z : ℚ) :
    Matrix (Words D I) (Words D I) ℚ :=
  (curve D I).map (eval z)

/-- Apply the interpolation weights even if the degree exceeds n. -/
def blend (D I : Type) [DecidableEq D] [Fintype I] (n u : ℕ) :
    Matrix (Words D I) (Words D I) ℚ :=
  ∑ i : Fin (n+1), factor u i • sample D I (node i)

theorem blend_mem (W : Submodule ℚ (Matrix (Words D I) (Words D I) ℚ))
    (hW : ∀ i : Fin (n+1), sample D I (node i) ∈ W) (u : ℕ) : blend D I n u ∈ W :=
  W.sum_mem (fun i _ => W.smul_mem _ (hW i))

theorem curve_degree (x y : Words D I) :
    (curve D I x y).natDegree ≤ Fintype.card I := by
  have h (i : I) : (line (x i) (y i)).natDegree ≤ 1 := by
    unfold line
    split_ifs <;> simp
  exact (natDegree_prod_le univ _).trans ((sum_le_sum (fun i _ => h i)).trans (by simp))

theorem blend_eq_term (D I : Type) [DecidableEq D] [Fintype I] (hn : Fintype.card I ≤ n)
    (u : ℕ) : blend D I n u = term D I u := by
  ext x y
  simp only [blend, Matrix.sum_apply, sample, Matrix.smul_apply, smul_eq_mul, map_apply, term]
  exact extract _ ((curve_degree _ _).trans hn) _

/-- Compression only requires degree u even for much longer words. -/
theorem blend_rank (D I : Type) [DecidableEq D] [Fintype D] [Fintype I] [DecidableEq I]
    (hn : u ≤ n) : Fintype.card (Weight D I u) ≤ (blend D I n u).rank := by
  have he : (blend D I n u).submatrix outputWord inputWord =
      kernel (active (D := D) (I := I)) u := by
    ext x y
    simp only [blend, submatrix_apply, Matrix.sum_apply, sample, Matrix.smul_apply, smul_eq_mul,
      map_apply, curve_entry]
    have hd : (C (kernel active u x y) * X^u).natDegree ≤ n :=
      (natDegree_C_mul_le _ _).trans (by simpa using hn)
    rw [extract _ hd, coeff_C_mul_X_pow]
    simp
  rw [← kernel_rank (active (D := D) (I := I)) u, ← he]
  exact Matrix.rank_submatrix_le _ _ _

theorem affine_extract {K : ℕ} (hn : K ≤ n) (hu : K < u)
    (c : ℚ) (a b : Fin K → ℚ) :
    (∑ i : Fin (n+1), factor u i * (c * ∏ j, (a j + b j * node i))) = 0 := by
  let p : ℚ[X] := C c * ∏ j, (C (a j) + C (b j) * X)
  have hd : p.natDegree ≤ K := by
    have h (j : Fin K) : (C (a j) + C (b j) * X).natDegree ≤ 1 :=
      natDegree_add_le_of_degree_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le)
    exact (natDegree_C_mul_le _ _).trans ((natDegree_prod_le univ _).trans
      ((sum_le_sum (fun j _ => h j)).trans (by simp)))
  have h := extract p (hd.trans hn) u
  rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hu)] at h
  simpa only [p, eval_mul, eval_C, eval_prod, eval_add, eval_X] using h

/-- An expansion by fixed matrices. Low-rank matrices may have arbitrary
    coefficient functions. For the rest the coefficients must factor along
    the line into at most K affine factors, with constant factors allowed. -/
structure Expansion (D I : Type) [Fintype D] [DecidableEq I] [DecidableEq D] [Fintype I]
    (L : Submodule ℚ (Matrix (Words D I) (Words D I) ℚ)) (T K : ℕ)
    (Γ : Type) [Fintype Γ] where
  block : Γ → Matrix (Words D I) (Words D I) ℚ
  weight : Γ → ℚ → ℚ
  expand : ∀ z : ℚ, sample D I z = ∑ j, weight j z • block j
  low : ∀ j, (block j).rank ≤ T → block j ∈ L
  high : ∀ j, T < (block j).rank → ∃ (c : ℚ) (a b : Fin K → ℚ),
    ∀ z : ℚ, weight j z = c * ∏ k, (a k + b k * z)

section Expansion

variable [Fintype D] [DecidableEq I] {Γ : Type} [Fintype Γ] {T K : ℕ}
  {L : Submodule ℚ (Matrix (Words D I) (Words D I) ℚ)}

theorem blend_low (e : Expansion D I L T K Γ) (hn : K ≤ n) (hu : K < u) :
    blend D I n u ∈ L := by
  simp only [blend, e.expand, Finset.smul_sum, smul_smul]
  rw [sum_comm]
  refine L.sum_mem fun j _ => ?_
  rw [← Finset.sum_smul]
  rcases le_or_gt (e.block j).rank T with h | h
  · exact L.smul_mem _ (e.low j h)
  obtain ⟨c,a,b,he⟩ := e.high j h
  simp only [he, affine_extract hn hu, zero_smul, Submodule.zero_mem]

/-- The one-centre witness. -/
theorem term_witness (e : Expansion D I L T K Γ)
    (hc : T < Fintype.card (Weight D I (K+1))) :
    term D I (K+1) ∈ L ∧ T < (term D I (K+1)).rank := by
  refine ⟨?_, hc.trans_le (term_rank _ _ _)⟩
  rw [← blend_eq_term _ _ (le_max_left (Fintype.card I) K)]
  exact blend_low e (le_max_right _ _) (Nat.lt_succ_self _)

/-- A witness in the span of K+2 integral samples. -/
theorem pure_witness (e : Expansion D I L T K Γ)
    (hc : T < Fintype.card (Weight D I (K+1)))
    (W : Submodule ℚ (Matrix (Words D I) (Words D I) ℚ))
    (hW : ∀ i : Fin (K+2), sample D I (node i) ∈ W) :
    ∃ B ∈ W, B ∈ L ∧ T < B.rank :=
  ⟨blend D I (K+1) (K+1), blend_mem W hW _, blend_low e (Nat.le_succ _) (Nat.lt_succ_self _),
    hc.trans_le (blend_rank D I le_rfl)⟩

end Expansion
end OsculatingCongruences.Many
