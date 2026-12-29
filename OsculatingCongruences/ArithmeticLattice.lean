module
public import OsculatingCongruences.MultiDual
public import OsculatingCongruences.GeneralDual
public import Mathlib.RingTheory.MvPolynomial.Basic
public import OsculatingCongruences.RepresentationDescent

/-! Integral polynomial coefficients give genuine integral forms on invariant lattices. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Arithmetic
open Matrix Jet Jet.Multi Witness MvPolynomial

variable {I A B α : Type} [Fintype I] [Fintype A] [Fintype B] [DecidableEq I]
  [DecidableEq A] [DecidableEq B]

def typeOf (a : I → A) (b : I → B) := Finset.univ.val.map (fun i => (a i,b i))

omit [Fintype A] [Fintype B] [DecidableEq I] in
theorem same_orbit (a a' : I → A) (b b' : I → B)
    (h : typeOf a b = typeOf a' b') : Orbit a b a' b' := by
  let f := fun i => (a i,b i)
  let g := fun i => (a' i,b' i)
  have hc (z : A × B) : Fintype.card {i // g i = z} = Fintype.card {i // f i = z} := by
    have ht := congrArg (Multiset.count z) h.symm
    simp only [typeOf,Multiset.count_map] at ht
    rw [Fintype.card_subtype,Fintype.card_subtype]
    simpa [f,g,eq_comm,Finset.card_def] using ht
  let e := fun z => Fintype.equivOfCardEq (hc z)
  refine ⟨Equiv.ofFiberEquiv e,funext fun i => ?_,funext fun i => ?_⟩
  · exact congrArg Prod.fst (Equiv.ofFiberEquiv_map e i).symm
  · exact congrArg Prod.snd (Equiv.ofFiberEquiv_map e i).symm

def generic (A B : Type) : Matrix A B (Poly (A × B)) := of fun a b => X (a,b)

omit [DecidableEq I] [Fintype A] [Fintype B] in
theorem generic_power (a : I → A) (b : I → B) :
    power I (generic A B) a b = monomial (Multiset.toFinsupp (typeOf a b)) 1 := by
  rw [← Multi.monomial_eq]
  simp [typeOf,mono,power,generic]

def multiples (m : ℕ) : Submodule ℤ ℚ := Submodule.span ℤ {(m:ℚ)}

theorem mem_multiples {q : ℚ} {m : ℕ} :
    q ∈ multiples m ↔ ∃ z : ℤ, (z:ℚ) * m = q := by
  rw [multiples,Submodule.mem_span_singleton]
  simp [zsmul_eq_mul]

theorem mem_multiples_int {z : ℤ} {m : ℕ} :
    (z:ℚ) ∈ multiples m ↔ (m:ℤ) ∣ z := by
  rw [mem_multiples,dvd_def]
  exact exists_congr fun w => by rw [mul_comm,← Int.cast_natCast,← Int.cast_mul,Int.cast_inj,eq_comm]

abbrev ints := multiples 1

def polyInts (α : Type) := (MvPolynomial.map (σ := α) (Int.castRingHom ℚ)).range

theorem integer_coeff {p : Poly α} (hp : p ∈ polyInts α) (d : α →₀ ℕ) :
    p.coeff d ∈ ints := by
  obtain ⟨q,rfl⟩ := hp
  rw [coeff_map,mem_multiples]
  exact ⟨q.coeff d,by simp⟩

theorem polyInts_X (x : α) : X x ∈ polyInts α := ⟨X x,by simp⟩
theorem polyInts_C {x : ℚ} (h : x ∈ ints) : C x ∈ polyInts α := by
  obtain ⟨z,hz⟩ := mem_multiples.mp h
  exact ⟨C z,by simpa using congrArg (C (σ := α)) hz⟩

def weights (Y : Matrix (I → A) (I → B) ℤ) (d : A × B →₀ ℕ) : ℤ := by
  classical
  exact if h : ∃ ab : (I → A) × (I → B), Multiset.toFinsupp (typeOf ab.1 ab.2) = d
    then Y h.choose.1 h.choose.2 else 0

theorem weights_apply {Y : Matrix (I → A) (I → B) ℤ} (hY : Fixed Orbit Y) (a : I → A) (b : I → B) :
    weights Y (Multiset.toFinsupp (typeOf a b)) = Y a b := by
  unfold weights
  split
  · rename_i h
    exact hY _ _ _ _ (same_orbit _ _ _ _ (Multiset.toFinsupp.injective h.choose_spec))
  · rename_i h
    exact False.elim (h ⟨(a,b),rfl⟩)

def read (Y : Matrix (I → A) (I → B) ℤ) : Functional (A × B) :=
  (basisMonomials (A × B) ℚ).constr ℚ (fun d => (weights Y d : ℚ))

theorem read_monomial (Y : Matrix (I → A) (I → B) ℤ) (d : A × B →₀ ℕ) (r : ℚ) :
    read Y (monomial d r) = r * weights Y d := by
  have he : monomial d r = r • basisMonomials (A × B) ℚ d := by
    rw [coe_basisMonomials,← map_smul,smul_eq_mul,mul_one]
  rw [he,map_smul,read,Module.Basis.constr_basis,smul_eq_mul]

theorem read_int (Y : Matrix (I → A) (I → B) ℤ) {p : Poly (A × B)}
    (hp : p ∈ polyInts _) : read Y p ∈ ints := by
  rw [← support_sum_monomial_coeff p,map_sum]
  refine Submodule.sum_mem _ fun d _ => ?_
  rw [read_monomial,mul_comm,← zsmul_eq_mul]
  exact Submodule.smul_mem _ _ (integer_coeff hp d)

theorem integer_form {Y : Matrix (I → A) (I → B) ℤ} (hY : Fixed Orbit Y)
    (φ : Mat I A B →ₗ[ℚ] ℚ) (hp : applyPoly φ (power I (generic A B)) ∈ polyInts _) :
    φ (ratMat Y) ∈ ints := by
  have h := read_int Y hp
  rw [apply_matrix]
  simpa only [applyPoly,map_sum,map_smul,smul_eq_mul,generic_power,read_monomial,one_mul,
    weights_apply hY,ratMat_apply] using h


theorem as_int {q : ℚ} (h : q ∈ ints) : ∃ z : ℤ, (z:ℚ) = q := by
  simpa [ints,mem_multiples] using h

theorem int_form_dvd {T m : ℕ} (Y : Matrix (I → A) (I → B) ℤ) (hY : Fixed Orbit Y)
    (hG : CommonDivisor (lowSpan Orbit T) Y m) (φ : Mat I A B →ₗ[ℚ] ℚ)
    (hφ : ∀ Z ∈ lowSpan Orbit T, φ Z = 0)
    (hp : applyPoly φ (power I (generic A B)) ∈ polyInts _) :
    φ (ratMat Y) ∈ multiples m := by
  let R := Orbit (I := I) (A := A) (B := B)
  choose f hf using (fun Z : fixedLattice R => as_int (integer_form Z.property φ hp))
  let L : fixedLattice R →ₗ[ℤ] ℤ :=
    { toFun := f
      map_add' := by
        intro U V
        apply Int.cast_injective (α := ℚ)
        rw [Int.cast_add,hf,hf,hf,← map_add]
        congr 1
        ext i j
        simp [ratMat]
      map_smul' := by
        intro c U
        apply Int.cast_injective (α := ℚ)
        rw [RingHom.id_apply,smul_eq_mul,Int.cast_mul,hf,hf,← smul_eq_mul,← map_smul]
        congr 1
        ext i j
        simp [ratMat] }
  obtain ⟨C,hC⟩ := integral_coefficients L
  have h : Annihilates (lowSpan Orbit T) C := by
    apply annihilates_of_integral (lowSpan_le_fixedSpace _ _)
    intro Z hz
    rw [hC]
    exact Int.cast_injective (α := ℚ) ((hf Z).trans ((hφ _ hz).trans (Int.cast_zero.symm)))
  let Z : fixedLattice R := ⟨Y,hY⟩
  change φ (ratMat Z.val) ∈ _
  rw [← hf,mem_multiples_int]
  change (m:ℤ) ∣ L Z
  rw [← hC,Int.natCast_dvd]
  exact hG C h

end OsculatingCongruences.Arithmetic
