module

public import OsculatingCongruences.GeneralProjection

/-! Entry functionals give the entire integral dual, including in orbit coordinates. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences

open Matrix

variable {I J : Type}

def fixedLattice (R : I → J → I → J → Prop) : Submodule ℤ (Matrix I J ℤ) where
  carrier := {A | Fixed R A}
  zero_mem' := by intro i j k l h; rfl
  add_mem' := by
    intro A B ha hb i j k l h
    simp only [Matrix.add_apply, ha i j k l h, hb i j k l h]
  smul_mem' := by
    intro a A ha i j k l h
    simp only [Matrix.smul_apply, ha i j k l h]

variable {R : I → J → I → J → Prop}

theorem fixed_ratMat_iff (Y : Matrix I J ℤ) : Fixed R (ratMat Y) ↔ Fixed R Y := by
  simp [Fixed]

/-- Retain one entry from each class of positions that must agree. -/
theorem lattice_retraction (R : I → J → I → J → Prop) :
    ∃ P : Matrix I J ℤ →ₗ[ℤ] fixedLattice R,
      ∀ Y : fixedLattice R, P Y.val = Y := by
  let key : I × J → (fixedLattice R → ℤ) := fun a Y => Y.val a.1 a.2
  let r (a : I × J) : I × J := by
    let : Nonempty (I × J) := ⟨a⟩
    exact Function.invFun key (key a)
  have hr (i : I) (j : J) (k : I) (l : J) (h : R i j k l) : r (i,j) = r (k,l) := by
    let : Nonempty (I × J) := ⟨(i,j)⟩
    exact congrArg (Function.invFun key) (show key (i,j) = key (k,l) from
      funext fun Y => Y.property i j k l h)
  let g (Y : Matrix I J ℤ) := of fun i j => Y (r (i,j)).1 (r (i,j)).2
  have hg (Y : Matrix I J ℤ) : Fixed R (g Y) := by
    intro i j k l h
    simp only [g, of_apply, hr i j k l h]
  let P : Matrix I J ℤ →ₗ[ℤ] fixedLattice R :=
    { toFun := fun Y => ⟨g Y, hg Y⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨P, fun Y => ?_⟩
  apply Subtype.ext
  ext i j
  let : Nonempty (I × J) := ⟨(i,j)⟩
  exact congrFun (Function.invFun_eq (f := key) (b := key (i,j)) ⟨(i,j), rfl⟩) Y

variable [Fintype I] [Fintype J]

theorem integral_coefficients (f : fixedLattice R →ₗ[ℤ] ℤ) :
    ∃ C : Matrix I J ℤ, ∀ Y : fixedLattice R, pairing C Y.val = f Y := by
  classical
  obtain ⟨P, hp⟩ := lattice_retraction R
  refine ⟨of fun i j => f (P (single i j 1)), fun Y => ?_⟩
  have he : Y.val = ∑ i, ∑ j, Y.val i j • single i j (1 : ℤ) := by
    simpa only [smul_single, smul_eq_mul, mul_one] using matrix_eq_sum_single Y.val
  calc
    pairing _ Y.val = f (P Y.val) := by
      conv_rhs => rw [he]
      simp only [pairing, Int.cast_id, of_apply, map_sum, map_smul, smul_eq_mul, mul_comm]
    _ = _ := by rw [hp]

theorem pairing_linear (C : Matrix I J ℤ) :
    ∃ f : fixedLattice R →ₗ[ℤ] ℤ, ∀ Y : fixedLattice R, f Y = pairing C Y.val := by
  let f : fixedLattice R →ₗ[ℤ] ℤ := {
    toFun := fun Y => pairing C Y.val
    map_add' := by
      intro A B
      simp [pairing, mul_add, Finset.sum_add_distrib]
    map_smul' := by
      intro a A
      simp only [RingHom.id_apply, Submodule.coe_smul_of_tower, pairing, Matrix.smul_apply,
        smul_eq_mul, Finset.mul_sum, mul_left_comm]
  }
  exact ⟨f, fun _ => rfl⟩

theorem annihilates_of_integral {L : Submodule ℚ (Matrix I J ℚ)} (hl : L ≤ fixedSpace R)
    (C : Matrix I J ℤ) (h : ∀ Y : fixedLattice R, ratMat Y.val ∈ L → pairing C Y.val = 0) :
    Annihilates L C := by
  intro B hb
  obtain ⟨D, hd, A, ha⟩ := integerMultiple B
  have hal : ratMat A ∈ L := by rw [ha]; exact L.smul_mem _ hb
  have haf : Fixed R A := (fixed_ratMat_iff _).mp (hl hal)
  have he : pairing C (ratMat A) = 0 := by
    rw [pairing_ratMat, Int.cast_eq_zero]
    exact h ⟨A, haf⟩ hal
  rw [ha] at he
  have hs : pairing C ((D : ℚ) • B) = (D : ℚ) * pairing C B := by
    simp only [pairing, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]
  rw [hs] at he
  exact (mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr hd.ne')

/-- The positive gcd outside L may equivalently be computed with all lattice forms. -/
theorem dvd_G_iff_integral_forms {L : Submodule ℚ (Matrix I J ℚ)} (hl : L ≤ fixedSpace R)
    (Y : fixedLattice R) (hy : ratMat Y.val ∉ L) (m : ℕ) :
    m ∣ G L Y.val ↔ ∀ f : fixedLattice R →ₗ[ℤ] ℤ,
      (∀ X : fixedLattice R, ratMat X.val ∈ L → f X = 0) → m ∣ (f Y).natAbs := by
  constructor
  · intro hd f hf
    obtain ⟨C, hc⟩ := integral_coefficients f
    have ha := annihilates_of_integral hl C (fun X hx => by rw [hc, hf X hx])
    rw [← hc]
    exact dvd_trans hd (G_commonDivisor hy C ha)
  · intro h
    apply dvd_G hy
    intro C hc
    obtain ⟨f, hf⟩ := pairing_linear (R := R) C
    rw [← hf]
    apply h f
    intro X hx
    rw [hf]
    have he := hc _ hx
    rwa [pairing_ratMat, Int.cast_eq_zero] at he

omit [Fintype I] in
theorem lowSpan_le_fixedSpace (R : I → J → I → J → Prop) (T : ℕ) :
    lowSpan R T ≤ fixedSpace R := Submodule.span_le.mpr fun _ h => h.1

end OsculatingCongruences
