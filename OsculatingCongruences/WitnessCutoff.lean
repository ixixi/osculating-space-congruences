module

public import OsculatingCongruences.Witness
public import OsculatingCongruences.TwoBlock

/-! Apply the subspace criterion to the two kinds of obstruction. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Witness
open Matrix Polynomial Many

variable {B D I Γ : Type} {m k N T K : ℕ}

section Binary
variable [Fintype B]

/-- Schur coordinates and equivariance of the repeated matrix units are
    the representation-theoretic inputs at the identity. -/
theorem binary_witness (e : Two.Coordinates N)
    (hf : ∀ p a b, Fixed Orbit (e.unit p a b))
    (hpos : 0 < m) (hm : 2*m ≤ N) (ht : T < Two.mult N m)
    (he : ∀ i : ℕ, i < m → Two.mult N i ≤ T) :
    ∃ V ∈ jet (Fin N) (1 : Matrix (Fin 2) (Fin 2) ℚ) (N-2*m+1),
      V ∈ lowSpan Orbit T ∧ T < V.rank := by
  apply Two.mixed_witness e _ _ _ _ hpos hm ht he
  · intro E
    have h : Two.directional N (N-2*m+1) E =
        layer (Fin N) (1 : Matrix (Fin 2) (Fin 2) ℚ) (Matrix.of E) (N-2*m+1) := by
      ext x y
      simp [Two.directional, layer, power, pencil, Matrix.one_apply]
    rw [h]
    exact layer_mem _ _ _ le_rfl
  · intro p a b h
    exact Submodule.subset_span ⟨hf _ _ _,h⟩

theorem binary_unbounded (e : Two.Coordinates N)
    (hf : ∀ p a b, Fixed Orbit (e.unit p a b))
    (hpos : 0 < m) (hm : 2*m ≤ N) (ht : T < Two.mult N m)
    (he : ∀ i : ℕ, i < m → Two.mult N i ≤ T)
    {M : Matrix (Fin 2) B ℚ} (hr : M.rank = 2) (hk : N-2*m < k)
    (ho : power (Fin N) M ∉ lowSpan Orbit T)
    (hl : LocalSpan (Orbit (I := Fin N) (A := Fin 2) (B := B)) T) :
    ¬ BoundedRatio Orbit T (jet (Fin N) M k) :=
  unbounded (by simpa using hr) ho hl (binary_witness e hf hpos hm ht he) hk

end Binary

section General

variable [DecidableEq D]

def raise : Matrix (Letter D) (Letter D) ℚ :=
  of fun a b => if a = none ∧ b = some none then 1 else 0

def centre (D : Type) [DecidableEq D] (z : ℚ) : Matrix (Letter D) (Letter D) ℚ :=
  1 + z • raise

theorem centre_injective (D : Type) [DecidableEq D] : Function.Injective (centre D) := by
  intro z w h
  have he := congrArg (fun M : Matrix (Letter D) (Letter D) ℚ => M none (some none)) h
  simpa [centre, raise, Matrix.one_apply] using he

theorem integral_centre (D : Type) [DecidableEq D] (i : Fin (K+2)) :
    ∃ M : Matrix (Letter D) (Letter D) ℤ, ratMat M = centre D (node i) := by
  refine ⟨1 + (i.val : ℤ) • (Matrix.of fun a b => if a = none ∧ b = some none
    then 1 else 0), ?_⟩
  ext a b
  by_cases hab : a = none ∧ b = some none <;> by_cases he : a = b <;>
    simp [ratMat, centre, raise, node, hab, he]

variable [Fintype I]

theorem term_layer (D I : Type) [DecidableEq D] [Fintype I] (u : ℕ) :
    term D I u = layer I (1 : Matrix (Letter D) (Letter D) ℚ) raise u := by
  have he : pencil (1 : Matrix (Letter D) (Letter D) ℚ) raise = of line := by
    ext a b : 1
    simp only [pencil, Matrix.of_apply, Matrix.one_apply, raise, line]
    split_ifs <;> simp
    grind
  rw [layer, he]
  rfl

theorem sample_power (D I : Type) [DecidableEq D] [Fintype I] (z : ℚ) :
    sample D I z = power I (centre D z) := by
  have he (a b : Letter D) : (line a b).eval z = centre D z a b := by
    simp only [line, centre, raise, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, Matrix.of_apply]
    split_ifs <;> simp
    grind
  ext x y
  simp [sample, curve, power, eval_prod, he]

variable [Fintype D] [DecidableEq I] [Fintype Γ]

theorem centre_full (D : Type) [DecidableEq D] [Fintype D] (z : ℚ) :
    (centre D z).rank = Fintype.card (Letter D) := by
  have hm : (raise (D := D) * raise) = 0 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.zero_apply]
    exact Finset.sum_eq_zero fun x _ => by
      simp only [raise, of_apply]
      split_ifs <;> simp
      grind
  apply Matrix.mulVec_surjective_iff_rank_eq_card.mp
  apply Matrix.mulVec_surjective_iff_exists_right_inverse.mpr
  refine ⟨centre D (-z),?_⟩
  simp [centre, Matrix.add_mul, Matrix.mul_add, hm]

theorem many_witness (e : Expansion D I (lowSpan Orbit T) T K Γ)
    (hc : T < Fintype.card (Weight D I (K+1))) :
    ∃ V ∈ jet I (1 : Matrix (Letter D) (Letter D) ℚ) (K+1),
      V ∈ lowSpan Orbit T ∧ T < V.rank :=
  ⟨term D I (K+1), by rw [term_layer]; exact layer_mem _ _ _ le_rfl, term_witness e hc⟩

theorem many_unbounded [Fintype B] (e : Expansion D I (lowSpan Orbit T) T K Γ)
    (hc : T < Fintype.card (Weight D I (K+1)))
    {M : Matrix (Letter D) B ℚ} (hr : M.rank = Fintype.card (Letter D)) (hk : K < k)
    (ho : power I M ∉ lowSpan Orbit T)
    (hl : LocalSpan (Orbit (I := I) (A := Letter D) (B := B)) T) :
    ¬ BoundedRatio Orbit T (jet I M k) :=
  unbounded hr ho hl (many_witness e hc) hk

/-- The K+2 integral centres are I + j E, with 0 ≤ j ≤ K+1. -/
def pureSpace (D I : Type) [DecidableEq D] [Fintype I] (K : ℕ) :=
  Submodule.span ℚ (Set.range (fun j : Fin (K+2) => power I (centre D (node j))))

theorem pure_unbounded (e : Expansion D I (lowSpan Orbit T) T K Γ)
    (hc : T < Fintype.card (Weight D I (K+1)))
    (ho : power I (1 : Matrix (Letter D) (Letter D) ℚ) ∉ lowSpan Orbit T)
    (hl : LocalSpan (Orbit (I := I) (A := Letter D) (B := Letter D)) T) :
    ¬ BoundedRatio Orbit T (pureSpace D I K) := by
  have hf : pureSpace D I K ≤ fixedSpace Orbit := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact power_fixed _ _
  have hi : power I (1 : Matrix (Letter D) (Letter D) ℚ) ∈ pureSpace D I K := by
    apply Submodule.subset_span
    exact ⟨0,by simp [node, centre]⟩
  obtain ⟨V,hv,hL,hr⟩ := pure_witness e hc (pureSpace D I K)
    (fun i => by rw [sample_power]; exact Submodule.subset_span ⟨i,rfl⟩)
  intro hb
  exact hr.not_ge (intersection_of_bounded hf ⟨_,hi,power_full I rank_one⟩
    ⟨_,hi,ho⟩ hl hb V hv hL)

end General
end OsculatingCongruences.Witness
