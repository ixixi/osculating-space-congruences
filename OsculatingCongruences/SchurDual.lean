module
public import OsculatingCongruences.SchurHistogram
public import OsculatingCongruences.RepresentationTrace

/-! The homogeneous polynomial dual over the integers and over the rationals. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Schur
open Matrix Finset Jet Jet.Multi Witness Arithmetic MvPolynomial
variable {A B : Type} [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B] {N : ℕ}

variable (R : Type) [CommRing R]

def homogeneousCoords (A B : Type) [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B]
    (N : ℕ) : homogeneousSubmodule (A × B) R N ≃ₗ[R] (Exponent A B N → R) where
  toFun p d := p.val.coeff d.val
  invFun f := ⟨∑ d, monomial d.val (f d),
    Submodule.sum_mem _ fun d _ => isHomogeneous_monomial _ d.property⟩
  left_inv := by
    intro p
    apply Subtype.ext
    apply MvPolynomial.ext
    intro m
    simp only [coeff_sum,coeff_monomial]
    by_cases h : m.degree = N
    · rw [sum_eq_single_of_mem (⟨m,h⟩ : Exponent A B N) (mem_univ _)]
      · simp
      · intro d _ hd
        exact ite_eq_right (fun he => hd (Subtype.ext he))
    have hp := (mem_homogeneousSubmodule _ _).mp p.property
    rw [hp.coeff_eq_zero h]
    exact sum_eq_zero fun d _ => ite_eq_right (fun (he : d.val = m) => h ((congrArg Finsupp.degree he.symm).trans d.property))
  right_inv := by
    intro f
    funext d
    simp only [coeff_sum,coeff_monomial]
    rw [sum_eq_single_of_mem d (mem_univ _)]
    · simp
    · exact fun k _ hk => ite_eq_right (fun he => hk (Subtype.ext he))
  map_add' := by intro p q; funext d; rfl
  map_smul' := by intro a p; funext d; exact MvPolynomial.coeff_smul ..

def polynomialDual (A B : Type) [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B]
    (N : ℕ) : Module.Dual R (invariant R A B N) ≃ₗ[R] homogeneousSubmodule (A × B) R N :=
  (orbitBasis R A B N).dualBasis.equivFun.trans (homogeneousCoords R A B N).symm

theorem polynomialDual_coeff (φ : Module.Dual R (invariant R A B N)) (d : Exponent A B N) :
    (polynomialDual R A B N φ).val.coeff d.val = φ (orbitBasis R A B N d) := by
  change (homogeneousCoords R A B N) (polynomialDual R A B N φ) d = _
  rw [polynomialDual,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,
    Module.Basis.dualBasis_equivFun]

theorem polynomialDual_monomial (d : Exponent A B N) :
    (polynomialDual R A B N ((orbitBasis R A B N).dualBasis d)).val =
      monomial d.val 1 := by
  have h := congrArg Subtype.val (show polynomialDual R A B N ((orbitBasis R A B N).dualBasis d) =
      ⟨monomial d.val 1,isHomogeneous_monomial _ d.property⟩ from by
    apply (homogeneousCoords R A B N).injective
    rw [polynomialDual,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply]
    funext e
    change _ = (monomial d.val (1:R)).coeff e.val
    simp [Module.Basis.equivFun_apply,coeff_monomial,Subtype.val_inj,Finsupp.single_apply,eq_comm])
  exact h

def integralDual (A B : Type) [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B]
    (N : ℕ) : Module.Dual ℤ (fixedLattice (Orbit (I := Fin N) (A := A) (B := B))) ≃ₗ[ℤ]
      homogeneousSubmodule (A × B) ℤ N := polynomialDual ℤ A B N

def rationalDual (A B : Type) [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B]
    (N : ℕ) : Module.Dual ℚ (fixedSpace (Orbit (I := Fin N) (A := A) (B := B))) ≃ₗ[ℚ]
      homogeneousSubmodule (A × B) ℚ N := polynomialDual ℚ A B N

theorem orbitDual_power (d : Exponent A B N) (Z : Matrix A B ℚ) :
    (orbitBasis ℚ A B N).dualBasis d ⟨power (Fin N) Z,power_fixed _ _⟩ =
      eval (fun z => Z z.1 z.2) (monomial d.val 1) := by
  obtain ⟨⟨a,b⟩,rfl⟩ := exponent_words d
  let φ : Module.Dual ℚ (invariant ℚ A B N) :=
    (entryLinearMap ℚ ℚ a b).comp (invariant ℚ A B N).subtype
  have hφ : (orbitBasis ℚ A B N).dualBasis (histogram a b) = φ := by
    apply (orbitBasis ℚ A B N).ext
    intro e
    simp [φ,orbitBasis_apply,Finsupp.single_apply,eq_comm]
  rw [hφ]
  change power (Fin N) Z a b =
    eval (fun z => Z z.1 z.2) (monomial (typeOf a b).toFinsupp 1)
  rw [← generic_power]
  simp [power,Arithmetic.generic]

theorem polynomialDual_power (φ : Module.Dual ℚ (invariant ℚ A B N)) (Z : Matrix A B ℚ) :
    φ ⟨power (Fin N) Z,power_fixed _ _⟩ =
      eval (fun z => Z z.1 z.2) (polynomialDual ℚ A B N φ).val := by
  conv_lhs => rw [← (orbitBasis ℚ A B N).dualBasis.sum_repr φ]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,Module.Basis.dualBasis_repr,
    orbitDual_power,smul_eq_mul]
  unfold polynomialDual
  rw [LinearEquiv.trans_apply]
  change _ = eval _ (∑ d : Exponent A B N, monomial d.val
    ((orbitBasis ℚ A B N).dualBasis.equivFun φ d))
  rw [map_sum]
  exact sum_congr rfl (fun d _ => by rw [Module.Basis.dualBasis_equivFun,eval_monomial,
    eval_monomial,one_mul])

theorem polynomialDual_cast (φ : Module.Dual ℤ (invariant ℤ A B N))
    (ψ : Module.Dual ℚ (invariant ℚ A B N))
    (h : ∀ d, ψ (orbitBasis ℚ A B N d) = φ (orbitBasis ℤ A B N d)) :
    (polynomialDual ℚ A B N ψ).val =
      MvPolynomial.map (Int.castRingHom ℚ) (polynomialDual ℤ A B N φ).val := by
  apply MvPolynomial.ext
  intro m
  rw [coeff_map]
  by_cases he : m.degree = N
  · rw [polynomialDual_coeff ℚ ψ ⟨m,he⟩,polynomialDual_coeff ℤ φ ⟨m,he⟩]
    exact h _
  have h1 := (mem_homogeneousSubmodule _ _).mp (polynomialDual ℚ A B N ψ).property
  have h2 := (mem_homogeneousSubmodule _ _).mp (polynomialDual ℤ A B N φ).property
  rw [h1.coeff_eq_zero he,h2.coeff_eq_zero he,map_zero]

theorem extend_integral (φ : Module.Dual ℤ (invariant ℤ A B N)) :
    ∃! ψ : Module.Dual ℚ (invariant ℚ A B N),
      (polynomialDual ℚ A B N ψ).val =
        MvPolynomial.map (Int.castRingHom ℚ) (polynomialDual ℤ A B N φ).val := by
  let f := polynomialDual ℚ A B N
  have h := (mem_homogeneousSubmodule _ _).mp (polynomialDual ℤ A B N φ).property
  let p : homogeneousSubmodule (A × B) ℚ N := ⟨_,h.map (Int.castRingHom ℚ)⟩
  refine ⟨f.symm p,congrArg Subtype.val (f.apply_symm_apply _),fun ψ hψ => ?_⟩
  exact f.injective ((Subtype.ext hψ : f ψ = p).trans (f.apply_symm_apply _).symm)

end OsculatingCongruences.Schur
