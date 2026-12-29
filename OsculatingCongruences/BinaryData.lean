module
public import OsculatingCongruences.TwoBlock
public import OsculatingCongruences.Witness

/-! The standard two-row coefficient formula, independent of the threshold. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Binary
open Matrix Polynomial Witness

variable {N : ℕ}

abbrev Base := Matrix (Fin 2) (Fin 2) ℚ

def block (M : Base) (p : Two.Shape N) : Two.Block N p := of fun a b =>
  M.det ^ p.val * (((C (M 0 0)+C (M 1 0)*X)^(N-2*p.val-b.val) *
    (C (M 0 1)+C (M 1 1)*X)^b.val).coeff a.val)

structure Data (N : ℕ) extends Two.Coordinates N where
  fixed : ∀ p a b, Fixed Orbit (unit p a b)
  powers : ∀ M : Base, power (Fin N) M = Two.assemble unit (block M)

end OsculatingCongruences.Binary
