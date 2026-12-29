module
public import OsculatingCongruences.BinaryRealizationTrace
public import Mathlib.LinearAlgebra.Trace

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Binary.Construction
open Matrix Polynomial Finset Two Witness

variable {N : ℕ}

theorem inverse_exists {I : Type} [Fintype I] [DecidableEq I] (A : Matrix I I ℚ) :
    ∃ B, A*B*A = A := by
  let f := A.mulVecLin
  obtain ⟨g,hg⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨k,hk⟩ := f.range.subtype.exists_leftInverse_of_injective f.range.ker_subtype
  refine ⟨LinearMap.toMatrix' (g.comp k),?_⟩
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul,Matrix.toLin'_mul,Matrix.toLin'_toMatrix']
  change (f.comp (g.comp k)).comp f = f
  apply LinearMap.ext
  intro x
  have hx := LinearMap.congr_fun hk (f.rangeRestrict x)
  have hy := LinearMap.congr_fun hg (f.rangeRestrict x)
  change k (f x) = f.rangeRestrict x at hx
  change f (g (k (f x))) = f x
  rw [hx]
  exact congrArg Subtype.val hy

theorem trace_of_inverse {I : Type} [Fintype I] [DecidableEq I] {A B : Matrix I I ℚ}
    (h : A*B*A = A) : trace (A*B) = (A.rank : ℚ) := by
  have he : IsIdempotentElem (Matrix.toLin' (A*B)) := by
    change (Matrix.toLin' (A*B)).comp (Matrix.toLin' (A*B)) = _
    rw [← Matrix.toLin'_mul,← Matrix.mul_assoc,h]
  have hk : (A*B).rank = A.rank := by
    apply le_antisymm (rank_mul_le_left _ _)
    simpa only [h] using rank_mul_le_left (A*B) A
  rw [← hk,← Matrix.trace_toLin'_eq]
  exact (LinearMap.IsIdempotentElem.isProj_range _ he).trace

theorem write_rank (F : Blocks N) :
    (write N F).rank = ∑ p, (F p).rank * Two.mult N p.val := by
  choose G hG using fun p => inverse_exists (F p)
  have h : F*G*F = F := funext hG
  have hy : write N F * write N G * write N F = write N F := by
    rw [← write_mul,← write_mul,h]
  have he := trace_of_inverse hy
  rw [← write_mul,trace_formula] at he
  simp only [Pi.mul_apply,trace_of_inverse (hG _)] at he
  exact_mod_cast he.symm

def units (N : ℕ) : Units N := fun p a b => write N (unitAt p a b)

theorem units_rank (p : Shape N) (a b : Index N p) :
    (units N p a b).rank = Two.mult N p.val := by
  have h : units N p a b * units N p b a * units N p a b = units N p a b := by
    simp only [units,← write_mul,unit_same]
  have he := trace_of_inverse h
  rw [units,units,← write_mul,unit_same,trace_unit,ite_eq_left rfl,trace_value] at he
  exact_mod_cast he.symm

theorem assemble_write (F : Blocks N) : assemble (units N) F = write N F := by
  conv => rhs; rw [expand_blocks F]
  simp only [assemble,units,map_sum,map_smul]

theorem powers (N : ℕ) (M : Base) :
    power (Fin N) M = assemble (units N) (block M) := by
  rw [assemble_write,write_power]

end OsculatingCongruences.Binary.Construction
