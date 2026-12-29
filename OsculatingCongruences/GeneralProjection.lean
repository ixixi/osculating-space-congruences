module

public import OsculatingCongruences.GeneralLocal

/-! A rational projection adapted to two subspaces, and its common denominator. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences

open Matrix

variable {I J : Type}

/-- Project along L and a complement of W + L to a complement of W ∩ L in W. -/
theorem compatibleProjection {V : Type} [AddCommGroup V] [Module ℚ V]
    (W L : Submodule ℚ V) :
    ∃ P : V →ₗ[ℚ] V, (∀ x ∈ L, P x = 0) ∧ (∀ y ∈ W, y - P y ∈ W ⊓ L) := by
  obtain ⟨Z, hz⟩ := (W ⊓ L).exists_isCompl
  obtain ⟨S, hs⟩ := (W ⊔ L).exists_isCompl
  let U := W ⊓ Z
  have hU : U ⊔ (W ⊓ L) = W := by
    rw [show U = W ⊓ Z from rfl, inf_sup_assoc_of_le Z (inf_le_left : W ⊓ L ≤ W),
      hz.symm.sup_eq_top, inf_top_eq]
  have hUL : U ⊔ L = W ⊔ L := by
    calc U ⊔ L = U ⊔ (W ⊓ L) ⊔ L := by rw [sup_assoc, sup_eq_right.mpr (inf_le_right : W ⊓ L ≤ L)]
         _ = W ⊔ L := by rw [hU]
  have hmeet : (W ⊔ L) ⊓ (L ⊔ S) = L := by
    rw [sup_comm L S, ← inf_sup_assoc_of_le S le_sup_right, hs.inf_eq_bot, bot_sup_eq]
  have h : IsCompl U (L ⊔ S) := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff, ← sup_assoc, hUL, hs.sup_eq_top]
    refine ⟨?_, rfl⟩
    calc
      U ⊓ (L ⊔ S) = (U ⊓ (W ⊔ L)) ⊓ (L ⊔ S) := by
        rw [inf_eq_left.mpr (le_trans (inf_le_left : U ≤ W) le_sup_left)]
      _ = U ⊓ L := by rw [inf_assoc, hmeet]
      _ = ⊥ := by rw [show U = W ⊓ Z from rfl, inf_right_comm, hz.inf_eq_bot]
  refine ⟨U.projection (L ⊔ S) h, fun x hx =>
    Submodule.projection_apply_of_mem_right h (Submodule.mem_sup_left hx), fun y hy => ?_⟩
  have hw := W.sub_mem hy (Submodule.projection_apply_mem h y).1
  refine ⟨hw, ?_⟩
  apply (show (W ⊔ L) ⊓ (L ⊔ S) ≤ L from hmeet.le)
  exact (show y - U.projection (L ⊔ S) h y ∈ (W ⊔ L) ⊓ (L ⊔ S) from
    ⟨Submodule.mem_sup_left hw, Submodule.sub_projection_mem h y⟩)

variable [Fintype I] [Fintype J]

theorem integerCoordinates (P : Matrix I J ℚ →ₗ[ℚ] Matrix I J ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∃ C : I → J → Matrix I J ℤ,
      ∀ i j X, pairing (C i j) X = (D : ℚ) * P X i j := by
  classical
  obtain ⟨D, hd, he⟩ := commonDenominator (fun a : (I × J) × (I × J) =>
    P (single a.2.1 a.2.2 1) a.1.1 a.1.2)
  choose f hf using he
  refine ⟨D, hd, fun i j => of (fun u v => f ((i,j),(u,v))), fun i j X => ?_⟩
  have hex : X = ∑ u, ∑ v, X u v • single u v (1 : ℚ) := by
    simpa only [smul_single, smul_eq_mul, mul_one] using matrix_eq_sum_single X
  conv_rhs => rw [hex]
  simp only [pairing, of_apply, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [hf ((i,j),(u,v))]
  ring

theorem pairing_ratMat (C Y : Matrix I J ℤ) :
    pairing C (ratMat Y) = ((pairing C Y : ℤ) : ℚ) := by
  simp [pairing]

theorem equations_detect (L : Submodule ℚ (Matrix I J ℚ)) {Y : Matrix I J ℤ}
    (hy : ratMat Y ∉ L) : ∃ C, Annihilates L C ∧ pairing C Y ≠ 0 := by
  obtain ⟨P, hp, hw⟩ := compatibleProjection ⊤ L
  obtain ⟨D, hd, C, hc⟩ := integerCoordinates P
  by_contra! h
  have he : P (ratMat Y) = 0 := by
    ext i j
    have ha : Annihilates L (C i j) := fun B hb => by rw [hc, hp B hb]; simp
    have hv := hc i j (ratMat Y)
    rw [pairing_ratMat, h _ ha, Int.cast_zero] at hv
    exact (mul_eq_zero.mp hv.symm).resolve_left (by exact_mod_cast hd.ne')
  have h' := (hw (ratMat Y) trivial).2
  rw [he, sub_zero] at h'
  exact hy h'

variable {L : Submodule ℚ (Matrix I J ℚ)} {Y : Matrix I J ℤ}

theorem G_bounded (hy : ratMat Y ∉ L) : BddAbove {m : ℕ | CommonDivisor L Y m} := by
  obtain ⟨C, hc, h⟩ := equations_detect L hy
  exact ⟨(pairing C Y).natAbs, fun m hm => Nat.le_of_dvd (Int.natAbs_pos.mpr h) (hm C hc)⟩

theorem G_commonDivisor (hy : ratMat Y ∉ L) : CommonDivisor L Y (G L Y) :=
  Nat.sSup_mem (s := {m : ℕ | CommonDivisor L Y m})
    ⟨1, fun _ _ => one_dvd _⟩ (G_bounded hy)

theorem G_pos (hy : ratMat Y ∉ L) : 0 < G L Y :=
  le_csSup (G_bounded hy) (show CommonDivisor L Y 1 from fun _ _ => one_dvd _)

theorem dvd_G {n : ℕ} (hy : ratMat Y ∉ L) (hn : CommonDivisor L Y n) :
    n ∣ G L Y := by
  obtain ⟨C, hc, h⟩ := equations_detect L hy
  have hn0 := Nat.pos_of_dvd_of_pos (hn C hc) (Int.natAbs_pos.mpr h)
  have hl : CommonDivisor L Y (n.lcm (G L Y)) :=
    fun A ha => Nat.lcm_dvd (hn A ha) (G_commonDivisor hy A ha)
  have he := (show n.lcm (G L Y) ≤ G L Y from le_csSup (G_bounded hy) hl).antisymm
    (Nat.le_of_dvd (Nat.lcm_pos hn0 (G_pos hy)) (Nat.dvd_lcm_right _ _))
  exact he ▸ Nat.dvd_lcm_left _ _

theorem F_dvd_G {R : I → J → I → J → Prop} {T : ℕ} (hl : LocalSpan R T)
    (hy : ratMat Y ∉ lowSpan R T) (hr : T < (ratMat Y).rank) :
    F R T Y ∣ G (lowSpan R T) Y :=
  dvd_G hy (F_commonDivisor hl hr)

end OsculatingCongruences
