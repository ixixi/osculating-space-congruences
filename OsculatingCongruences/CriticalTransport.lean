module

public import OsculatingCongruences.CriticalDefect
public import OsculatingCongruences.CriticalProducts
public import OsculatingCongruences.RepresentationDescent

/-! Transport of the critical relation through changes of rows and columns. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Critical
open Polynomial Finset Matrix Witness Many

variable {I A B D ι Γ : Type} [Fintype I] [DecidableEq I]
  {T K k : ℕ} {Z : ι → Mat A B} {s : ι → ℕ}

section Left

variable [Fintype A]

theorem left_layer (U : Mat A A) (M E : Mat A B) (l : ℕ) :
    layer I (U*M) (U*E) l = power I U * layer I M E l := by
  have he : pencil (U*M) (U*E) = U.map C * pencil M E := by
    ext x y : 1
    simp only [pencil, of_apply, mul_apply, map_apply, map_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib, map_mul]
    exact sum_congr rfl (fun _ _ => by ring)
  ext x y
  rw [layer,he,power_mul]
  simp only [Matrix.map_apply, Matrix.mul_apply,layer,power,of_apply,← map_prod,
    finsetSum_coeff,coeff_C_mul]

theorem left_jet (U : Mat A A) {M : Mat A B} {V : Tensor I A B} (hv : V ∈ jet I M k) :
    power I U * V ∈ jet I (U*M) k := by
  induction hv using Submodule.span_induction with
  | mem V hv =>
    obtain ⟨l,hl,E,rfl⟩ := hv
    rw [← left_layer]
    exact layer_mem _ _ _ hl
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.mul_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ _ hx

theorem left_low [Fintype B] (U : Mat A A) {V : Tensor I A B} (hv : V ∈ lowSpan Orbit T) :
    power I U * V ∈ lowSpan Orbit T := by
  induction hv using Submodule.span_induction with
  | mem V hv =>
    exact Submodule.subset_span
      ⟨fixed_mul (power_fixed _ _) hv.1, (rank_mul_le_right _ _).trans hv.2⟩
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.mul_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ _ hx

end Left

/-- Projective points on a standard shear after a change of rows and a full-row-rank
right factor. The row and column changes do not depend on the point. -/
def NormalShear [DecidableEq D] [Fintype D] [Fintype B] (Z : ι → Mat (Letter D) B) : Prop :=
  ∃ (U : Mat (Letter D) (Letter D)) (M : Mat (Letter D) B) (z r : ι → ℚ),
    IsUnit U ∧ M.rank = Fintype.card (Letter D) ∧ Function.Injective z ∧
    (∀ i, r i ≠ 0) ∧ ∀ i, Z i = r i • (U * centre D (z i) * M)

variable [Fintype B] [Fintype D] [DecidableEq D] [Fintype ι]

theorem NormalShear.witness {Z : ι → Mat (Letter D) B} (hn : NormalShear Z)
    [Fintype Γ] (e : Expansion D I (lowSpan Orbit T) T K Γ)
    (hs : K+2 ≤ ∑ i, s i) :
    ∃ V ∈ (⨆ i, jet I (Z i) (s i-1)) ⊓ lowSpan Orbit T, V.rank = (term D I (K+1)).rank := by
  obtain ⟨U,M,z,r,hu,hm,hz,hr,hzi⟩ := hn
  let W := applyTo (curve D I) (leading s hz (K+1))
  obtain ⟨hw,hl,_⟩ := shear_witness e hz hs
  change W ∈ _ at hw
  change W ∈ _ at hl
  refine ⟨power I U * W * power I M,⟨?_,low_mul M (left_low U hl)⟩,?_⟩
  · clear hl
    refine Submodule.iSup_induction (motive := fun H => power I U * H * power I M ∈
      ⨆ i, jet I (Z i) (s i-1)) _ hw ?_ ?_ ?_
    · intro i x hx
      apply Submodule.mem_iSup_of_mem i
      rw [hzi]
      exact jet_scale _ _ (hr _) _ (jet_mul _ (left_jet _ hx))
    · simp
    · intro x y hx hy
      rw [Matrix.mul_add,Matrix.add_mul]
      exact Submodule.add_mem _ hx hy
  · have hup : IsUnit (power I U) := by
      obtain ⟨P,hp⟩ := isUnit_iff_exists_inv.mp hu
      exact isUnit_iff_exists_inv.mpr ⟨power I P,by rw [← power_mul,hp,power_one]⟩
    rw [rank_mul_power hm,rank_mul_eq_right_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp hup)]
    apply applyTo_rank_eq
    · intro n hn
      rw [leading_eq hz _ (by rw [natDegree_X_pow]; omega),coeff_X_pow]
      simp [hn.ne']
    · rw [leading_eq hz _ (by rw [natDegree_X_pow]; omega),coeff_X_pow]
      simp

variable [Fintype A] [DecidableEq A] [Nonempty A]

theorem Boundary.outside (h : Boundary I Z s K T) (a : ι) (hr : (Z a).rank = Fintype.card A) :
    power I (Z a) ∉ lowSpan Orbit T := by
  classical
  intro ht
  let t (i : ι) := if i = a then 1 else 0
  let Y (i : ι) := if i = a then power I (Z a) else 0
  have he : ∑ i, Y i = power I (Z a) := by simp [Y]
  have hy : Pieces Z t Y := by
    constructor
    · intro i
      by_cases hi : i = a
      · subst i
        simp only [Y,↓reduceIte]
        exact power_mem _ _ _
      simp [Y,hi]
    intro i hi
    simp [t] at hi
    simp [Y,hi]
  have h0 := h.subcritical t (fun i => by
    by_cases hi : i = a
    · subst i
      simpa [t] using (show 1 ≤ s a from h.pos a)
    simp [t,hi]) (by simp [t]) Y hy (he.symm ▸ ht)
  have hp := power_full I hr
  rw [he] at h0
  rw [h0,rank_zero] at hp
  exact Fintype.card_pos.ne hp

theorem Boundary.criterion (h : Boundary I Z s K T) (a : ι) (hr : (Z a).rank = Fintype.card A) :
    BoundedRatio Orbit T (⨆ i, jet I (Z i) (s i-1)) ↔
      ∀ V ∈ (⨆ i, jet I (Z i) (s i-1)) ⊓ lowSpan Orbit T, V.rank ≤ T := by
  have hp : power I (Z a) ∈ ⨆ i, jet I (Z i) (s i-1) :=
    Submodule.mem_iSup_of_mem a (power_mem _ _ _)
  rw [Descent.criterion T _ (iSup_le fun i => jet_fixed I (Z i) _)
    ⟨_,hp,power_full I hr⟩ ⟨_,hp,h.outside a hr⟩]
  simp [Submodule.mem_inf,and_imp]

theorem Boundary.shear [DecidableEq B] {Z : ι → Mat (Letter D) B} (h : Boundary I Z s K T)
    (hn : NormalShear Z) [Fintype Γ] (e : Expansion D I (lowSpan Orbit T) T K Γ)
    {a b : ι} (ha : a ≠ b) (hr : (Z a).rank = Fintype.card (Letter D))
    (hc : T < (term D I (K+1)).rank) :
    let W := ⨆ i, jet I (Z i) (s i-1)
    ¬ BoundedRatio Orbit T W ∧ Module.finrank ℚ ↥(W ⊓ lowSpan Orbit T) = 1 ∧
      ∀ V ∈ W ⊓ lowSpan Orbit T, V ≠ 0 → V.rank = (term D I (K+1)).rank := by
  obtain ⟨V,hv,hvr⟩ := hn.witness e h.total.ge
  have hne : V ≠ 0 := by
    rintro rfl
    rw [rank_zero] at hvr
    omega
  have he := h.defect_one ha hv hne
  refine ⟨fun hb => hc.not_ge (hvr ▸ (h.criterion a hr).mp hb V hv),?_,?_⟩
  · rw [he]
    exact finrank_span_singleton hne
  · intro W hw hne'
    rw [he] at hw
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
    have hcn : c ≠ 0 := fun hc => hne' (by rw [hc,zero_smul])
    rw [rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hcn),hvr]

end OsculatingCongruences.Critical
