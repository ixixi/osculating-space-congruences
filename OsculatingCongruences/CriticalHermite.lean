module

public import OsculatingCongruences.WitnessCutoff
public import Mathlib.RingTheory.Polynomial.DegreeLT

/-! Hermite data, including repeated nodes with independent prescribed orders. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Critical
open Polynomial Finset Matrix Witness

variable {ι A B I : Type} {s : ι → ℕ} {z : ι → ℚ} {u : ℕ}

/-- A slot is a point and one of its Taylor coefficients. -/
abbrev Slot (s : ι → ℕ) := Σ i, Fin (s i)

/-- Coefficients start at zero and exclude the prescribed multiplicity. -/
def data (z : ι → ℚ) (s : ι → ℕ) : ℚ[X] →ₗ[ℚ] (Slot s → ℚ) :=
  LinearMap.pi fun t => (lcoeff ℚ t.2.val).comp (taylor (z t.1))

theorem data_apply (p : ℚ[X]) (t : Slot s) :
    data z s p t = (taylor (z t.1) p).coeff t.2.val := rfl

variable [Fintype ι]

theorem data_zero_iff (hz : Function.Injective z) (p : ℚ[X]) :
    data z s p = 0 ↔ ∏ i, (X - C (z i)) ^ s i ∣ p := by
  constructor
  · intro h
    apply Fintype.prod_dvd_of_coprime (fun _ _ hne => (pairwise_coprime_X_sub_C hz hne).pow)
    intro i
    rw [X_sub_C_pow_dvd_iff, X_pow_dvd_iff]
    exact fun d hd => congrFun h ⟨i,d,hd⟩
  · intro h
    funext t
    have hd := (Finset.dvd_prod_of_mem (fun i => (X - C (z i)) ^ s i) (mem_univ t.1)).trans h
    rw [X_sub_C_pow_dvd_iff, X_pow_dvd_iff] at hd
    exact hd _ t.2.isLt

theorem data_injective (hz : Function.Injective z) :
    Function.Injective ((data z s).comp (degreeLT ℚ (∑ i, s i)).subtype) := by
  refine (injective_iff_map_eq_zero _).mpr fun p hp => ?_
  have hd := (data_zero_iff hz p.val).mp hp
  apply Subtype.ext
  change p.val = 0
  by_contra he
  have hn := natDegree_le_of_dvd hd he
  rw [natDegree_prod _ _ (fun i _ => ((monic_X_sub_C _).pow (s i)).ne_zero)] at hn
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one] at hn
  have hb := mem_degreeLT.mp p.property
  rw [degree_eq_natDegree he] at hb
  exact (show p.val.natDegree < ∑ i, s i by exact_mod_cast hb).not_ge hn

/-- Hermite interpolation with no restriction on the number of distinct nodes. -/
def hermite (s : ι → ℕ) (hz : Function.Injective z) :
    degreeLT ℚ (∑ i, s i) ≃ₗ[ℚ] (Slot s → ℚ) := by
  let f := (data z s).comp (degreeLT ℚ (∑ i, s i)).subtype
  have : FiniteDimensional ℚ (degreeLT ℚ (∑ i, s i)) :=
    Module.Finite.equiv (degreeLTEquiv ℚ _).symm
  have hd : Module.finrank ℚ (degreeLT ℚ (∑ i, s i)) = Module.finrank ℚ (Slot s → ℚ) := by
    rw [(degreeLTEquiv ℚ _).finrank_eq, Module.finrank_pi, Module.finrank_pi]
    simp [Slot, Fintype.card_sigma]
  exact LinearEquiv.ofBijective f ⟨data_injective hz,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp (data_injective hz)⟩

def leading (s : ι → ℕ) (hz : Function.Injective z) (u : ℕ) : ℚ[X] →ₗ[ℚ] ℚ :=
  (lcoeff ℚ u).comp ((degreeLT ℚ (∑ i, s i)).subtype.comp
    ((hermite s hz).symm.toLinearMap.comp (data z s)))

theorem leading_eq (hz : Function.Injective z) (p : ℚ[X]) (hp : p.natDegree < ∑ i, s i) :
    leading s hz u p = p.coeff u := by
  have hm : p ∈ degreeLT ℚ (∑ i, s i) := mem_degreeLT.mpr
    (degree_le_natDegree.trans_lt (by exact_mod_cast hp))
  change ((hermite s hz).symm ((hermite s hz) ⟨p,hm⟩)).val.coeff u = _
  rw [LinearEquiv.symm_apply_apply]

theorem dual_coordinates {J : Type} [Fintype J] [DecidableEq J] (φ : (J → ℚ) →ₗ[ℚ] ℚ)
    (v : J → ℚ) :
    φ v = ∑ i, φ (Pi.single i 1) * v i := by
  have hv : ∑ i, v i • (Pi.single i 1 : J → ℚ) = v := by
    ext i
    simp [Pi.single_apply]
  conv => lhs; rw [← hv, map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]

theorem leading_weights (s : ι → ℕ) (hz : Function.Injective z) (u : ℕ) :
    ∃ w : Slot s → ℚ, ∀ p : ℚ[X], leading s hz u p = ∑ t, w t * data z s p t := by
  classical
  let φ := (lcoeff ℚ u).comp ((degreeLT ℚ (∑ i, s i)).subtype.comp
    (hermite s hz).symm.toLinearMap)
  exact ⟨fun i => φ (Pi.single i 1), fun p => dual_coordinates φ (data z s p)⟩

end OsculatingCongruences.Critical
