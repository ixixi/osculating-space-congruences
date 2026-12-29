module
public import OsculatingCongruences.PieriMoves

/-! All compressed slots come from initial minors of one row matrix. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Jet.Pieri
open Rect Chart Matrix

variable {n : ℕ} {E : Type}

abbrev FrameRows (n : ℕ) := Fin (n+2) → Row (n+1) → ℚ

def columns (n : ℕ) (E : Type) : Submodule ℚ (Row (n+1) → P (n+1) E) :=
  Submodule.span ℚ (Set.range fun j i => standard (n+1) E i j)

def prefixRow (r : Height n) (i : Fin (r.val+1)) : Fin (n+2) :=
  Fin.castLE (Nat.succ_le_iff.mpr r.isLt) i

def initial (F : FrameRows n) (r : Height n)
    (V : Fin (r.val+1) → Row (n+1) → P (n+1) E) :
    Matrix (Fin (r.val+1)) (Fin (r.val+1)) (P (n+1) E) :=
  Matrix.of fun i j => ∑ k, F (prefixRow r i) k • V j k

def head (g : Color (n+1)) : Row (n+1) → ℚ :=
  match g with
  | .inl a => Pi.single a.1 1
  | .inr i => Pi.single i.1 1 + Pi.single 0 1

def flagRows (g : Color (n+1)) : FrameRows n :=
  Fin.cases (head g) (fun j => Pi.single (tailRow g j) 1)

theorem fromHead_eq (g : Color (n+1)) (v : Row (n+1) → P (n+1) E) :
    ∑ k, head g k • v k = fromHead g v := by
  cases g <;> simp [head,fromHead,Pi.single_apply,ite_smul,add_smul,Finset.sum_add_distrib]

theorem initial_head (g : Color (n+1)) (r : Height n) (v : Row (n+1) → P (n+1) E) :
    ∑ k, flagRows g (prefixRow r 0) k • v k = fromHead g v := by
  rw [show prefixRow r 0 = 0 by rfl,flagRows,Fin.cases_zero,fromHead_eq]

theorem initial_tail (g : Color (n+1)) (r : Height n) (i : Fin r.val)
    (v : Row (n+1) → P (n+1) E) :
    ∑ k, flagRows g (prefixRow r i.succ) k • v k = v (cut g r i) := by
  rw [show prefixRow r i.succ = (Fin.castLE (Nat.le_of_lt_succ r.isLt) i).succ by rfl,
    flagRows,Fin.cases_succ]
  simp [cut,Pi.single_apply,ite_smul]

def chosen (g : Color (n+1)) (r : Height n) (v : Row (n+1) → P (n+1) E) :
    Fin (r.val+1) → Row (n+1) → P (n+1) E :=
  Fin.cases v (fun t k => square k (cut g r t))

theorem compressed_eq (g : Color (n+1)) (r : Height n) (v : Row (n+1) → P (n+1) E) :
    compressed g r v = initial (flagRows g) r (chosen g r v) := by
  apply Matrix.ext
  intro i j
  cases i using Fin.cases with
  | zero => exact (initial_head g r (chosen g r v j)).symm
  | succ i => exact (initial_tail g r i (chosen g r v j)).symm

theorem first_columns (i : Row (n+1)) :
    (fun k => square k i) ∈ columns n E := Submodule.subset_span ⟨.inl i,rfl⟩

theorem letter_columns (x : Letter (n+1) E) : Rect.column x ∈ columns n E := by
  rcases x with (⟨i,j,h⟩ | ⟨i,h⟩) | ⟨i,e⟩
  · exact first_columns j
  · exact (columns n E).sub_mem (first_columns i) (first_columns 0)
  · exact Submodule.subset_span ⟨.inr e,rfl⟩

theorem chosen_columns (g : Color (n+1)) (r : Height n) {v : Row (n+1) → P (n+1) E}
    (h : v ∈ columns n E) (j : Fin (r.val+1)) : chosen g r v j ∈ columns n E := by
  cases j using Fin.cases with
  | zero => exact h
  | succ j => exact first_columns _

theorem slot_initial (g : Color (n+1)) (r : Height n) {p : P (n+1) E} (h : p ∈ slot g r) :
    ∃ V, (∀ j, V j ∈ columns n E) ∧ p = (initial (flagRows g) r V).det := by
  rcases h with h | ⟨x,hx,h⟩
  · refine ⟨_,chosen_columns g r (first_columns (src g)),?_⟩
    rw [h,compressed_eq]
  · subst g
    refine ⟨_,chosen_columns (color x) r (letter_columns x),?_⟩
    rw [h,compressed_eq]

end OsculatingCongruences.Jet.Pieri
