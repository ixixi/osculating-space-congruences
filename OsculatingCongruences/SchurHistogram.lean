module
public import OsculatingCongruences.ArithmeticLattice
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! The integral orbit basis, including every degree-N exponent. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Schur
open Matrix Finset Jet Jet.Multi Witness Arithmetic MvPolynomial
variable {A B : Type} [DecidableEq A] [DecidableEq B] {N : ℕ}

abbrev Exponent (A B : Type) (N : ℕ) := {d : A × B →₀ ℕ // d.degree = N}

def histogram (x : Fin N → A) (y : Fin N → B) : Exponent A B N :=
  ⟨Multiset.toFinsupp (typeOf x y),by
    change (Multiset.toFinsupp (typeOf x y)).sum (fun _ => id) = N
    simp [Multiset.toFinsupp_sum_eq,typeOf]⟩

theorem histogram_eq (x x' : Fin N → A) (y y' : Fin N → B) :
    histogram x y = histogram x' y' ↔ Orbit x y x' y' := by
  refine ⟨fun h => same_orbit _ _ _ _ (Multiset.toFinsupp.injective
    (congrArg Subtype.val h)),?_⟩
  rintro ⟨σ,rfl,rfl⟩
  apply Subtype.ext
  change Multiset.toFinsupp _ = Multiset.toFinsupp _
  apply congrArg Multiset.toFinsupp
  ext z
  simp only [typeOf,Multiset.count_map,Function.comp_apply]
  change (univ.filter (fun i => z = (x i,y i))).card =
    (univ.filter (fun i => z = (x (σ i),y (σ i)))).card
  exact Finset.card_bij' (fun i _ => σ.symm i) (fun i _ => σ i)
    (by simp) (by simp) (by simp) (by simp)

theorem exponent_words (d : Exponent A B N) :
    ∃ w : (Fin N → A) × (Fin N → B), histogram w.1 w.2 = d := by
  let v : List.Vector (A × B) N := ⟨d.val.toMultiset.toList,by
    rw [Multiset.length_toList,Finsupp.card_toMultiset]; exact d.property⟩
  refine ⟨⟨fun i => (v.get i).1,fun i => (v.get i).2⟩,Subtype.ext ?_⟩
  change Multiset.toFinsupp _ = d.val
  rw [Multiset.toFinsupp_eq_iff]
  ext z
  have h := Fin.card_filter_univ_eq_vector_get_eq_count z v
  simp only [typeOf,Multiset.count_map, Prod.mk.eta]
  have he : (v.toList : Multiset (A × B)) = d.val.toMultiset := Multiset.coe_toList _
  rw [← he]
  simpa only [Finset.card_def,Finset.filter_val,eq_comm,Multiset.coe_count] using h

variable [Fintype A] [Fintype B]

instance exponentFinite (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (N : ℕ) : Fintype (Exponent A B N) :=
  Fintype.ofSurjective (fun w : (Fin N → A) × (Fin N → B) => histogram w.1 w.2) exponent_words

def invariant (R A B : Type) [CommRing R] (N : ℕ) :
    Submodule R (Matrix (Fin N → A) (Fin N → B) R) where
  carrier := {M | Fixed Orbit M}
  zero_mem' := by intro x y u v _; rfl
  add_mem' := by intro M L h k x y u v e; simp [h x y u v e,k x y u v e]
  smul_mem' := by intro a M h x y u v e; simp [h x y u v e]

variable (R : Type) [CommRing R]

def tabulate (A B : Type) [DecidableEq A] [DecidableEq B] (N : ℕ) :
    (Exponent A B N → R) ≃ₗ[R] invariant R A B N where
  toFun f := ⟨Matrix.of fun x y => f (histogram x y),
    fun x y u v e => congrArg f ((histogram_eq ..).mpr e)⟩
  invFun M d := M.val (exponent_words d).choose.1 (exponent_words d).choose.2
  left_inv := by intro f; funext d; exact congrArg f (exponent_words d).choose_spec
  right_inv := by
    intro M
    apply Subtype.ext
    ext x y
    exact M.property _ _ x y ((histogram_eq ..).mp (exponent_words (histogram x y)).choose_spec)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def orbitBasis (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (N : ℕ) :=
  (Pi.basisFun R (Exponent A B N)).map (tabulate R A B N)

theorem orbitBasis_apply (d : Exponent A B N) (x : Fin N → A) (y : Fin N → B) :
    (orbitBasis R A B N d).val x y = if histogram x y = d then 1 else 0 := by
  rw [orbitBasis,Module.Basis.map_apply,Pi.basisFun_apply]
  exact Pi.single_apply _ _ _

end OsculatingCongruences.Schur
