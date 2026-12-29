module
public import OsculatingCongruences.MultiDimension
public import OsculatingCongruences.MultiHomogeneous

/-! The dual restriction map, its codimension, and the dimension of the sum of jets. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Jet.Multi
open Matrix Rect Chart Witness MvPolynomial Module

section Duality

variable {U V : Type} [AddCommGroup U] [Module ℚ U] [AddCommGroup V] [Module ℚ V]

theorem restricted_annihilator (f : U →ₗ[ℚ] V) (L : Submodule ℚ V) :
    (L.dualAnnihilator.map f.dualMap).dualCoannihilator.map f = f.range ⊓ L := by
  ext v
  constructor
  · rintro ⟨u,h,rfl⟩
    refine ⟨⟨u,rfl⟩,?_⟩
    change f u ∈ L
    rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := L),
      Submodule.mem_dualCoannihilator]
    exact fun φ hφ => (Submodule.mem_dualCoannihilator u).mp h _ ⟨φ,hφ,rfl⟩
  · rintro ⟨⟨u,rfl⟩,h⟩
    refine ⟨u,(Submodule.mem_dualCoannihilator u).mpr ?_,rfl⟩
    rintro _ ⟨φ,hφ,rfl⟩
    exact (Submodule.mem_dualAnnihilator φ).mp hφ _ h

theorem restricted_codim [Module.Finite ℚ U] (f : U →ₗ[ℚ] V) (L : Submodule ℚ V)
    (hf : Function.Injective f) :
    finrank ℚ (L.dualAnnihilator.map f.dualMap) + finrank ℚ (f.range ⊓ L : Submodule ℚ V) =
      finrank ℚ U := by
  let R := (L.dualAnnihilator.map f.dualMap).dualCoannihilator
  have hi : Function.Injective (f.domRestrict R) := fun _ _ h => Subtype.ext (hf h)
  rw [← restricted_annihilator,← LinearMap.range_domRestrict R f,
    LinearMap.finrank_range_of_inj hi]
  exact Subspace.finrank_add_finrank_dualCoannihilator_eq _

end Duality

variable {A B I ι E : Type} {n : ℕ} [Fintype A] [Fintype B] [Fintype ι] [Fintype E]
variable [Fintype I] [DecidableEq I] [DecidableEq A] [DecidableEq B] [DecidableEq E]
variable {e : A ≃ Row n} {X : ι → Matrix A B ℚ} {s : ι → ℕ}

abbrev Rows (n : ℕ) (E : Type) (s : ι → ℕ) := (i : ι) → localDual (Letter n E) (s i)

def pack (I : Type) [Fintype I] (D : ∀ i, Change e (X i) E) (s : ι → ℕ) :
    Rows n E s →ₗ[ℚ] Mat I A B where
  toFun := fun y => ∑ i, represent I (charts D i) (y i).val
  map_add' := fun y z => by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Matrix.ext fun _ _ => rfl
  map_smul' := fun r y => by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => Matrix.ext fun _ _ => rfl

variable (D : ∀ i, Change e (X i) E)

theorem pack_range (hpos : ∀ i, 0 < s i) :
    (pack I D s).range = space I X s := by
  ext V
  constructor
  · rintro ⟨y,rfl⟩
    exact Submodule.sum_mem _ fun i _ =>
      (le_iSup (fun j => jet I (X j) (s j - 1)) i) ((D i).mem_jet (y := (y i).val) (y i).property)
  · intro hv
    obtain ⟨Y,hy,rfl⟩ := decompose hv
    obtain ⟨y,ho,he⟩ := distributions D hy (fun i hi => False.elim ((hpos i).ne' hi))
    exact ⟨fun i => ⟨y i,ho i⟩,Finset.sum_congr rfl fun i _ => (he i).symm⟩

theorem pack_injective (hd : Distinct X) (hs : ∑ i, s i ≤ Fintype.card I + 1) :
    Function.Injective (pack I D s) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y hz
  exact funext fun i => Subtype.ext (all_forms D hd hs
    (y := fun j => (y j).val) (fun j => (y j).property) hz i)

theorem full_restriction (hd : Distinct X) (hs : ∑ i, s i ≤ Fintype.card I + 1) :
    Function.Surjective (pack I D s).dualMap :=
  LinearMap.dualMap_surjective_of_injective (pack_injective D hd hs)

theorem codimension (hd : Distinct X) (hs : ∑ i, s i ≤ Fintype.card I + 1)
    (hpos : ∀ i, 0 < s i) (L : Submodule ℚ (Mat I A B)) :
    finrank ℚ (L.dualAnnihilator.map (pack I D s).dualMap) +
      finrank ℚ (space I X s ⊓ L : Submodule ℚ (Mat I A B)) = finrank ℚ (Rows n E s) := by
  have h := restricted_codim (pack I D s) L (pack_injective D hd hs)
  rwa [pack_range D hpos] at h

theorem iff_onto (hd : Distinct X) (hs : ∑ i, s i ≤ Fintype.card I + 1)
    (hpos : ∀ i, 0 < s i) (L : Submodule ℚ (Mat I A B)) :
    L.dualAnnihilator.map (pack I D s).dualMap = ⊤ ↔ space I X s ⊓ L = ⊥ := by
  have h := codimension D hd hs hpos L
  constructor
  · intro ht
    rw [ht,finrank_top,Subspace.dual_finrank_eq,add_eq_left] at h
    exact Submodule.finrank_eq_zero.mp h
  · intro hz
    rw [hz,finrank_bot,add_zero] at h
    apply Submodule.eq_top_of_finrank_eq
    rwa [Subspace.dual_finrank_eq]

theorem dimension (e : A ≃ Row n) (hr : ∀ i, (X i).rank = Fintype.card A)
    (hd : Distinct X) (hs : ∑ i, s i ≤ Fintype.card I + 1) (hpos : ∀ i, 0 < s i) :
    finrank ℚ (space I X s) = ∑ i,
      (Fintype.card A * Fintype.card B + s i - 2).choose (Fintype.card A * Fintype.card B - 1) := by
  let D := fun i => Classical.choice (change_exists e (hr i))
  rw [← pack_range (I := I) D hpos,LinearMap.finrank_range_of_inj (pack_injective D hd hs),
    finrank_pi_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he := Fintype.card_congr e
  rw [Fintype.card_fin] at he
  have hb := (hr i).symm.le.trans (X i).rank_le_card_width
  have hc : Fintype.card (Letter n (Extra n B)) + 1 = Fintype.card A * Fintype.card B := by
    rw [Fintype.card_sum,Rect.count,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,he]
    rw [he] at hb
    have h : 1 ≤ (n+2)^2 := by nlinarith
    rw [Nat.mul_sub_left_distrib]
    have h' := Nat.mul_le_mul_left (n+2) hb
    rw [pow_two] at *
    omega
  have hα : 0 < Fintype.card (Letter n (Extra n B)) := by
    rw [Fintype.card_sum,Rect.count]
    have hl : 2 ≤ (n + 2)^2 := by nlinarith
    omega
  rw [local_finrank hα (hpos i),← hc]
  congr 1
  omega

/-- The high part itself interpolates. No numerical estimate on N is needed
once the product support hypothesis has been established. -/
theorem high_onto {T c : ℕ} {free mid : List (Height n)}
    (hd : Distinct X) (hs : ∑ i, s i ≤ free.length + mid.length + 1)
    (hg : Gap free mid) (hp : Support I T e c free mid B) :
    (lowSpan Orbit T).dualAnnihilator.map (pack I D s).dualMap = ⊤ := by
  let U := (lowSpan Orbit T).dualAnnihilator.map (pack I D s).dualMap
  have hz : U.dualCoannihilator = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    have hl : pack I D s y ∈ lowSpan Orbit T := by
      rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := lowSpan Orbit T),
        Submodule.mem_dualCoannihilator]
      exact fun φ hφ => (Submodule.mem_dualCoannihilator y).mp hy _ ⟨φ,hφ,rfl⟩
    have he := interpolate D hd hs hg c (fun i => (y i).val) (fun i => (y i).property)
      (fun p u ht hu => annihilate (Z := charts D) (y := fun i => (y i).val) (fun _ => rfl)
        hl (hp p ht) hu)
    exact show y = 0 from funext fun i => Subtype.ext (he i)
  have h := Subspace.finrank_add_finrank_dualCoannihilator_eq U
  rw [hz,finrank_bot,add_zero] at h
  apply Submodule.eq_top_of_finrank_eq
  rw [Subspace.dual_finrank_eq]
  exact h

end OsculatingCongruences.Jet.Multi
