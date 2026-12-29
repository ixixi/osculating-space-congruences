module

public import OsculatingCongruences.CriticalLine

/-! A critical relation on a line has at most one free coefficient. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Critical
open Polynomial Finset Matrix Witness

variable {ι A B I : Type} [Fintype ι] [Fintype I] {s : ι → ℕ} {Z : ι → Mat A B}
  {Y : ι → Tensor I A B} {V : Tensor I A B} {k K T : ℕ}

/-- Sums of jets in which a point of multiplicity zero is omitted. -/
def Pieces (Z : ι → Mat A B) (s : ι → ℕ) (Y : ι → Tensor I A B) : Prop :=
  (∀ i, Y i ∈ jet I (Z i) (s i - 1)) ∧ (∀ i, s i = 0 → Y i = 0)

theorem decompose (hs : ∀ i, 0 < s i)
    (hv : V ∈ ⨆ i, jet I (Z i) (s i-1)) :
    ∃ Y, Pieces Z s Y ∧ ∑ i, Y i = V := by
  classical
  obtain ⟨f,hf,he⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hv
  refine ⟨f,⟨hf,fun i hi => False.elim ((hs i).ne' hi)⟩,?_⟩
  rw [← he]
  exact (Finset.sum_subset (subset_univ f.support)
    (fun i _ hi => Finsupp.notMem_support_iff.mp hi)).symm

variable [DecidableEq I] [Fintype A] [Fintype B]

/-- Subcritical separation and the single-factor contractions used at the boundary. -/
structure Boundary (I : Type) [Fintype I] [DecidableEq I] (Z : ι → Mat A B)
    (s : ι → ℕ) (K T : ℕ) : Prop where
  pos : ∀ i, 0 < s i
  total : ∑ i, s i = K+2
  subcritical : ∀ t : ι → ℕ, t ≤ s → ∑ i, t i ≤ K+1 →
    ∀ Y : ι → Tensor I A B, Pieces Z t Y → (∑ i, Y i) ∈ lowSpan Orbit T → ∑ i, Y i = 0
  contraction : ∀ Y : ι → Tensor I A B, Pieces Z s Y → (∑ i, Y i) ∈ lowSpan Orbit T →
    ∀ i a b, a ≠ b → Supported (Submodule.span ℚ {Z a,Z b}) (Y i)

omit [Fintype A] in
theorem Boundary.drop (h : Boundary I Z s K T)
    (hy : Pieces Z s Y) (hl : (∑ i, Y i) ∈ lowSpan Orbit T) (a : ι)
    (hz : s a = 1 → Y a = 0) (hj : 1 < s a → Y a ∈ jet I (Z a) (s a-2)) :
    ∑ i, Y i = 0 := by
  classical
  let t (i : ι) := if i = a then s i-1 else s i
  have ht : ∑ i, t i ≤ K+1 := by
    have he : (∑ i, t i)+1 = ∑ i, s i := by
      rw [← Finset.sum_ite_eq univ a (fun _ => 1) |>.trans (ite_eq_left (mem_univ _)),
        ← Finset.sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i = a
      · subst i
        simp [t,Nat.sub_add_cancel (h.pos a)]
      simp [t,hi,Ne.symm hi]
    rw [h.total] at he
    omega
  have hp := h.pos a
  apply h.subcritical t (fun i => by change t i ≤ s i; unfold t; split <;> omega) ht Y _ hl
  constructor
  · intro i
    by_cases hi : i = a
    · subst i
      by_cases h1 : s a = 1
      · rw [hz h1]
        exact Submodule.zero_mem _
      simpa [t,Nat.sub_sub] using hj (by omega)
    simpa [t,hi] using hy.1 i
  · intro i hi
    by_cases hi' : i = a
    · subst i
      simp [t] at hi
      exact hz (by omega)
    exact False.elim ((h.pos i).ne' (by simpa [t,hi'] using hi))

theorem Boundary.noncollinear [DecidableEq A] [DecidableEq B] (h : Boundary I Z s K T)
    (hy : Pieces Z s Y) (hl : (∑ i, Y i) ∈ lowSpan Orbit T)
    {a b i : ι} (hab : a ≠ b) (hi : Z i ∉ Submodule.span ℚ {Z a,Z b})
    (hk : s i ≤ Fintype.card I) : ∑ i, Y i = 0 := by
  have hp := h.pos i
  have hz := (h.contraction Y hy hl i a b hab).off_line (hy.1 i) hi (by omega)
  exact h.drop hy hl i (fun _ => hz) (fun _ => hz ▸ Submodule.zero_mem _)

section Coordinate

variable [DecidableEq A] [DecidableEq B] {a b : ι} {M E : Mat A B} {r : ℚ}

omit [DecidableEq I] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem jet_scale (M : Mat A B) (r : ℚ) (hr : r ≠ 0) (k : ℕ) :
    jet I M k ≤ jet I (r • M) k := by
  apply Submodule.span_le.mpr
  rintro _ ⟨l,hl,D,rfl⟩
  have he : layer I (r • M) (r • D) l = r^(Fintype.card I) • layer I M D l := by
    ext x y
    have hp : power I (pencil (r • M) (r • D)) x y =
        C (r^(Fintype.card I)) * power I (pencil M D) x y := by
      rw [map_pow, ← card_univ, ← prod_const, power,of_apply,power,of_apply, ← prod_mul_distrib]
      simp only [pencil, of_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
      exact prod_congr rfl (fun _ _ => by ring)
    rw [layer,Matrix.map_apply,hp,coeff_C_mul]
    rfl
  apply (Submodule.smul_mem_iff (jet I (r • M) k) (pow_ne_zero (Fintype.card I) hr)).mp
  rw [← he]
  exact layer_mem _ _ _ hl

omit [DecidableEq A] [DecidableEq B] in
theorem line_top (h : V ∈ lineJet I M E k) :
    ∃ c : ℚ, (k = 0 → V - c • layer I M E k = 0) ∧
      V - c • layer I M E k ∈ jet I M (k-1) := by
  induction h using Submodule.span_induction with
  | mem Y hy =>
    obtain ⟨l,hl,rfl⟩ := hy
    rcases hl.eq_or_lt with h|h
    · subst l
      exact ⟨1,by simp⟩
    exact ⟨0,fun h0 => by omega, by simpa using layer_mem I M E (show l ≤ k-1 by omega)⟩
  | zero => exact ⟨0,by simp⟩
  | add V W _ _ hv hw =>
    obtain ⟨a,ha,hv⟩ := hv
    obtain ⟨b,hb,hw⟩ := hw
    refine ⟨a+b,?_⟩
    rw [add_smul, add_sub_add_comm]
    exact ⟨fun h => by rw [ha h,hb h,add_zero], Submodule.add_mem _ hv hw⟩
  | smul c V _ h =>
    obtain ⟨a,ha,hv⟩ := h
    refine ⟨c*a,?_⟩
    rw [← smul_smul, ← smul_sub]
    exact ⟨fun h => by rw [ha h,smul_zero],Submodule.smul_mem _ _ hv⟩

theorem Boundary.coordinate (h : Boundary I Z s K T)
    (ha : a ≠ b) (hm : Z a = r • M) (hr : r ≠ 0) (hb : Z b ∈ Submodule.span ℚ {M,E})
    (hy : Pieces Z s Y) (hl : (∑ i, Y i) ∈ lowSpan Orbit T) :
    ∃ c : ℚ, (s a = 1 → Y a - c • layer I M E (s a-1) = 0) ∧
      Y a - c • layer I M E (s a-1) ∈ jet I (Z a) (s a-2) := by
  have hs : Supported (Submodule.span ℚ {M,E}) (Y a) := by
    have hsub : Submodule.span ℚ {Z a,Z b} ≤ Submodule.span ℚ {M,E} := by
      apply Submodule.span_le.mpr
      rintro W (rfl|hW)
      · rw [hm]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
      · exact (show W = Z b from hW).symm ▸ hb
    intro f φ hφ hh
    obtain ⟨j,hj⟩ := hh
    exact h.contraction _ hy hl a a b ha f φ hφ ⟨j,fun W hw => hj W (hsub hw)⟩
  have hay := hy.1 a
  rw [hm] at hay
  obtain ⟨c,hc,hc'⟩ := line_top (hs.on_line hay)
  refine ⟨c,fun h1 => hc (by omega),?_⟩
  rw [hm]
  exact jet_scale M r hr _ hc'

/-- At the boundary a single chosen coefficient controls every relation.
The pair of points can be chosen before knowing the rest of the configuration. -/
theorem Boundary.defect_one (h : Boundary I Z s K T)
    (ha : a ≠ b) (hv : V ∈ (⨆ i, jet I (Z i) (s i-1)) ⊓ lowSpan Orbit T)
    (hne : V ≠ 0) :
    (⨆ i, jet I (Z i) (s i-1)) ⊓ lowSpan Orbit T = Submodule.span ℚ {V} := by
  have hc {Y : ι → Tensor I A B} (hy : Pieces Z s Y)
      (hl : (∑ i, Y i) ∈ lowSpan Orbit T) :=
    h.coordinate (M := Z a) (E := Z b) (r := 1) ha (one_smul ℚ _).symm one_ne_zero
      (Submodule.subset_span (by simp)) hy hl
  obtain ⟨Y,hy,he⟩ := decompose h.pos hv.1
  have hl : (∑ i, Y i) ∈ lowSpan Orbit T := he.symm ▸ hv.2
  obtain ⟨c,hc₁,hc₂⟩ := hc hy hl
  have hcn : c ≠ 0 := by
    rintro rfl
    simp only [zero_smul,sub_zero] at hc₁ hc₂
    exact hne (he.symm.trans (h.drop hy hl a hc₁ fun _ => hc₂))
  refine le_antisymm ?_ (Submodule.span_le.mpr (by simpa using hv))
  intro U hu
  obtain ⟨W,hw,hwe⟩ := decompose h.pos hu.1
  have hwl : (∑ i, W i) ∈ lowSpan Orbit T := hwe.symm ▸ hu.2
  obtain ⟨d,hd₁,hd₂⟩ := hc hw hwl
  let R (i : ι) := c • W i - d • Y i
  have hr : Pieces Z s R := ⟨fun i => Submodule.sub_mem _
    (Submodule.smul_mem _ _ (hw.1 i)) (Submodule.smul_mem _ _ (hy.1 i)),
    fun i hi => False.elim ((h.pos i).ne' hi)⟩
  have hrw : ∑ i, R i = c • U - d • V := by
    simp only [R,sum_sub_distrib,← Finset.smul_sum,hwe,he]
  have hrl : ∑ i, R i ∈ lowSpan Orbit T := by
    rw [hrw]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hu.2) (Submodule.smul_mem _ _ hv.2)
  have hra : R a = c • (W a - d • layer I (Z a) (Z b) (s a-1)) -
      d • (Y a - c • layer I (Z a) (Z b) (s a-1)) := by
    rw [smul_sub,smul_sub,smul_comm c d,sub_sub_sub_cancel_right]
  have h0 := h.drop hr hrl a (fun h1 => by rw [hra,hc₁ h1,hd₁ h1]; simp) (fun _ => by
    rw [hra]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hd₂) (Submodule.smul_mem _ _ hc₂))
  rw [hrw,sub_eq_zero] at h0
  exact (Submodule.smul_mem_iff _ hcn).mp (h0.symm ▸ Submodule.smul_mem _ d
    (Submodule.subset_span (Set.mem_singleton V)))

end Coordinate
end OsculatingCongruences.Critical
