module
public import OsculatingCongruences.ArithmeticCost
public import OsculatingCongruences.RepresentationTrace

/-! Recover integral divisibility after the rational representation calculation. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Arithmetic
open Matrix Jet Jet.Multi Jet.Rect Representation Witness Finset Polynomial

variable {n N T s : ℕ} {a : ShapeIndex n} {d q : Row n → ℤ}

theorem integral_order {I : Type} [Fintype I] [DecidableEq I]
    (B : Matrix (I → Row n) (I → Row n) ℤ)
    (h : orderAt a q s (fun M => pairing B (power I M)))
    {p : ℕ} (hd : ∀ i, d i = (p:ℤ)^a i * q i) :
    p^s ∣ (pairing B (power I (diagonal d))).natAbs := by
  let Z : Matrix (Row n) (Row n) ℤ[X] := diagonal fun i => X ^ a i * C (q i)
  let H := pairing B (power I Z)
  have evalH {K : Type} [CommRing K] (f : ℤ[X] →+* K) :
      f H = pairing B (power I (diagonal fun i => f X ^ a i * (q i : K))) := by
    rw [show H = pairing B (power I Z) from rfl,pairing_map]
    congr 1
    ext i j
    rw [Matrix.map_apply,power,power,of_apply,of_apply,map_prod]
    refine prod_congr rfl fun k _ => ?_
    by_cases he : i k = j k
    · simp [Z,he]
    simp [Z,he]
  obtain ⟨P,hP,eP⟩ := h
  have hm : H.map (Int.castRingHom ℚ) = P := by
    apply Polynomial.funext
    intro t
    rw [eP,eval_map]
    simpa [curve] using evalH (eval₂RingHom (Int.castRingHom ℚ) t)
  have hH : X^s ∣ H := by
    rw [← hm,X_pow_dvd_iff] at hP
    rw [X_pow_dvd_iff]
    intro i hi
    have h0 := hP i hi
    simpa [coeff_map] using h0
  have he : (evalRingHom (p:ℤ)) H = pairing B (power I (diagonal d)) := by
    rw [evalH]
    simp [← hd]
  rw [← Int.natCast_dvd,Nat.cast_pow,← he]
  simpa using map_dvd (evalRingHom (p:ℤ)) hH

abbrev SquareModel (n N : ℕ) := Model (Equiv.refl (Row n)) (Row n) N

theorem cost_lower {m : SquareModel n N}
    (ha : Monotone a) {p : ℕ} (hd : ∀ i, d i = (p:ℤ)^a i * q i)
    (hl : ∀ v, Antitone v → (∑ i, v i) = N → T < m.size v → s ≤ cost a v) :
    CommonDivisor (lowSpan Orbit T) (power (Fin N) (diagonal d)) (p^s) := by
  intro B hB
  let φ : Mat (Fin N) (Row n) (Row n) →ₗ[ℚ] ℚ :=
    { toFun := pairing B
      map_add' := by intro X Y; simp [pairing,mul_add,sum_add_distrib]
      map_smul' := by intro c X; simp only [pairing,Matrix.smul_apply,smul_eq_mul,
        RingHom.id_apply,mul_left_comm,mul_sum] }
  exact integral_order B (order_family ha hl
    (cauchy_of_model m T _ ⟨φ,hB,fun _ => rfl⟩)) hd

end OsculatingCongruences.Arithmetic
