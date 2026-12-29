module
public import OsculatingCongruences.BinaryRealizationRows

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Binary.Construction
open Matrix Polynomial Finset Two Witness

variable {N : ℕ}

variable {B : Type} [Fintype B]

theorem expand_rect (Y : Rect N B) (hy : Fixed Orbit Y) :
    ∃ c : Key B N → ℚ, Y = ∑ i, c i • term i := by
  let w (s : Spot N) : rows B s := ⟨E s * Y, fixed_mul (E_fixed s) hy,
    by rw [← Matrix.mul_assoc,E_idem]⟩
  refine ⟨fun i => (basis B i.1).repr (w i.1) i.2,?_⟩
  rw [Fintype.sum_sigma]
  have hh (s : Spot N) : ∑ j, (basis B s).repr (w s) j • term (B := B) ⟨s,j⟩ = E s * Y := by
    have h := congrArg (rows B s).subtype ((basis B s).sum_repr (w s))
    rw [map_sum] at h
    simp only [map_smul] at h
    exact h
  simp only [hh,← Matrix.sum_mul,E_sum,Matrix.one_mul]

def keys (B : Type) (N : ℕ) := (Fintype.equivFin (Key B N)).symm

def split (B : Type) [Fintype B] (N : ℕ) :
    SplitBlocks (Orbit (I := Fin N) (A := Fin 2) (B := B)) where
  count := Fintype.card (Key B N)
  width i := width (keys B N i).1
  unit i := term (keys B N i)
  left i := V (keys B N i).1
  right i := coeff (keys B N i)
  fixed i := term_fixed _
  expand Y hy := by
    obtain ⟨c,h⟩ := expand_rect Y hy
    exact ⟨fun i => c (keys B N i), h.trans
      (Equiv.sum_comp (keys B N) (fun i => c i • term i)).symm⟩
  factor i := by
    let j := keys B N i
    exact ⟨U j.1,V j.1 * term j,by rw [← Matrix.mul_assoc,UV,E_term]⟩
  extract i j := by simpa using extract_term (keys B N i) (keys B N j)

end OsculatingCongruences.Binary.Construction
