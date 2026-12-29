module
public import OsculatingCongruences.SchurLeading

/-! Square extraction and the highest product use the same Schur summand. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Schur
open Matrix Finset Jet Jet.Multi Jet.Rect Jet.Rate Representation Witness
variable {n N : ℕ}

def coords (n : ℕ) := (1 : Matrix (Alphabet n) (Alphabet n) ℚ).submatrix id (reindex n).symm

theorem highest_eq (u : Fin (n+3) → ℕ) :
    highestProduct u 1 1 = product (n := n+1) (reindex n) (coords n) (part u) := by
  funext X
  have he : X * coords n = X.submatrix id (reindex n).symm := by
    ext i j; exact congrArg (fun M => M i ((reindex n).symm j)) (Matrix.mul_one X)
  have hd : major (n := n+1) (reindex n) (coords n) X = X.det := by
    rw [major,he]
    exact det_submatrix_equiv_self (reindex n).symm X
  simp only [highestProduct,Matrix.one_mul,Matrix.mul_one,product,Pi.mul_apply,Pi.pow_apply,
    hd,Finset.prod_apply,leading,he]
  rfl

theorem highest_seed (a : Label (n+3) N) :
    Seed (n := n+1) (reindex n) (Alphabet n) (standardFlag (n := n+1) (reindex n)) a.val
      (highestProduct a.rows 1 1) := by
  rw [highest_eq,a.unshift]
  exact product_seed _ _ a.property.1

namespace System
variable (s : System N (Label (n+3) N))

def factors (ha : s.Complete (Alphabet n)) (hw : s.Weights (n := n+1) (reindex n))
    (hf : s.Frobenius) : SimpleFactors n N where
  split := s.split ha (Alphabet n)
  positive i := s.positive (s.index (Alphabet n) (Alphabet n) i).1
  shape i := (s.index (Alphabet n) (Alphabet n) i).1.rows
  size i := (s.index (Alphabet n) (Alphabet n) i).1.full
  hook i := s.logWidth hf (s.index (Alphabet n) (Alphabet n) i).1
  family i := entries (s.simple (s.index (Alphabet n) (Alphabet n) i).1) (Alphabet n) (Alphabet n)
  entry i := by
    let p := s.index (Alphabet n) (Alphabet n) i
    exact Submodule.subset_span ⟨s.proj p.1 p.2.1,s.inc p.1 p.2.2,⟨0,s.positive p.1⟩,rfl⟩
  seed i := s.standard_entries _ ha hw (highest_seed _)
  stable i := s.stable_entries _
  simple i := by
    intro W hW hstable hn
    obtain ⟨p,hp,hp'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
    exact s.entries_le _ ha hstable hp hp' (hW hp)

end System
end OsculatingCongruences.Schur
