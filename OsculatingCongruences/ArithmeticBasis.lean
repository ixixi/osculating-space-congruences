module
public import OsculatingCongruences.ArithmeticSmith
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Data.Fin.Tuple.Sort

/-! Obtaining the rectangular integral data directly from the column lattice. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Arithmetic
open Matrix Module Jet Jet.Multi Jet.Rect Representation Witness Finset Descent

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A]
  {n : ℕ} {X : Matrix A B ℤ} {d : Row n → ℤ}

omit [DecidableEq A] in
theorem column_full (hX : (ratMat X).rank = Fintype.card A) :
    finrank ℤ (LinearMap.range X.mulVecLin) = finrank ℤ (A → ℤ) := by
  obtain ⟨r,c,hr⟩ := integerRankMinor X
  have h := rank_submatrix_le X r c
  rw [rank_of_det_ne_zero hr,Fintype.card_fin,hX] at h
  rw [finrank_pi]
  exact le_antisymm X.rank_le_card_height h

theorem decomposition_basis (e : A ≃ Row n) (b : Basis (Row n) ℤ (A → ℤ))
    (c : Basis (Row n) ℤ (LinearMap.range X.mulVecLin))
    (he : ∀ i, (c i : A → ℤ) = d i • b i) : Nonempty (Decomposition X d) := by
  classical
  let P : Matrix A (Row n) ℤ := of fun i j => b j i
  let U : Matrix (Row n) A ℤ := of fun j i => b.repr (Pi.single i 1) j
  have hpu : P * U = 1 := by
    ext i j
    have h := congrFun (b.sum_repr (Pi.single j 1)) i
    simpa [P,U,mul_apply,Pi.single_apply,one_apply,mul_comm,eq_comm] using h
  have hup := (Matrix.mul_eq_one_comm_of_equiv e).mp hpu
  let W := LinearMap.range X.mulVecLin
  let y (i : B) : W := ⟨X.col i,Pi.single i 1,by rw [mulVecLin_apply,mulVec_single_one]⟩
  let R : Matrix (Row n) B ℤ := of fun j i => c.repr (y i) j
  have heq : X = P * diagonal d * R := by
    ext i j
    have h := congrArg (fun z : W => z.val i) (c.sum_repr (y j))
    change (∑ x, (c.repr (y j)) x • c x : W).val i = X i j at h
    simp only [Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul_of_tower,Pi.smul_apply,
      smul_eq_mul,he] at h
    rw [mul_apply]
    simpa [P,R,mul_diagonal,mul_comm,mul_left_comm,mul_assoc] using h.symm
  have hn (i) : d i ≠ 0 := by
    intro h
    apply c.ne_zero i
    apply Subtype.ext
    simp [he,h]
  choose v hv using fun i => (LinearMap.mem_range.mp (c i).property)
  let V : Matrix B (Row n) ℤ := of fun i j => v j i
  have hx : X * V = P * diagonal d := by
    ext i j
    have h := congrFun (hv j) i
    rw [he] at h
    rw [mul_apply,mul_diagonal]
    simpa [mulVecLin_apply,mulVec,dotProduct,P,V,mul_apply,mul_comm] using h
  have hrv : R * V = 1 := by
    have h : diagonal d * (R * V) = diagonal d * (1 : Matrix (Row n) (Row n) ℤ) := by
      have h := congrArg (fun M => U*M) hx
      rw [heq] at h
      simpa only [← Matrix.mul_assoc,hup,Matrix.one_mul,Matrix.mul_one] using h
    ext i j
    have h1 := congrArg (fun M => M i j) h
    rw [diagonal_mul,diagonal_mul] at h1
    exact mul_left_cancel₀ (hn i) h1
  exact ⟨P,U,R,V,hpu,hup,hrv,heq,hn⟩

/-- At any specified prime one can arrange nondecreasing valuations.
The integer units in the diagonal entries remain unrestricted. -/
theorem decomposition_exists (e : A ≃ Row n) (hX : (ratMat X).rank = Fintype.card A) (p : ℕ) :
    ∃ d : Row n → ℤ, Monotone (fun i => (d i).natAbs.factorization p) ∧
      Nonempty (Decomposition X d) := by
  obtain ⟨b,d,c,h⟩ := Submodule.exists_smith_normal_form_of_rank_eq
    ((Pi.basisFun ℤ A).reindex e) (column_full hX)
  let a (i : Row n) := (d i).natAbs.factorization p
  let σ := Tuple.sort a
  refine ⟨d ∘ σ,Tuple.monotone_sort a,decomposition_basis e (b.reindex σ.symm)
    (c.reindex σ.symm) ?_⟩
  intro i
  simp [Basis.coe_reindex,h]

end OsculatingCongruences.Arithmetic
