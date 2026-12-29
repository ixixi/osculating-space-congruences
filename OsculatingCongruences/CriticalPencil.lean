module

public import OsculatingCongruences.CriticalRows
public import OsculatingCongruences.CriticalSeparation

/-! The common-row pencil forced by a critical relation. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Critical
open Matrix Finset Witness Jet Jet.Rect Polynomial

variable {A B I ι : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  [Fintype I] [DecidableEq I] [Fintype ι]
  {T K c n : ℕ} {s : ι → ℕ} {Z : ι → Mat A B} {M N : Mat A B} {e : A ≃ Row n}
  {free mid : List (Multi.Height n)}

omit [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B] in
theorem affine_parameters (hd : Multi.Distinct Z) {a b : ι} (hab : a ≠ b)
    (ho : ∀ i, Z i ∈ Submodule.span ℚ {Z a,Z b}) :
    ∃ (δ : ℚ) (z r : ι → ℚ), Function.Injective z ∧ z a = 0 ∧
      (∀ i, r i ≠ 0) ∧ ∀ i, Z i = r i • (Z a + z i • (Z b - δ • Z a)) := by
  classical
  choose p q he using fun i => Submodule.mem_span_pair.mp (ho i)
  obtain ⟨δ,hδ⟩ := (Set.finite_range (fun i => -p i / q i)).exists_notMem
  let r (i) := p i + δ*q i
  have hr (i) : r i ≠ 0 := by
    intro h0
    by_cases hi : q i = 0
    · have hp : p i = 0 := by simpa [r,hi] using h0
      have he' : Z i = 0 := by rw [← he i,hi,hp];simp
      by_cases hia : i = a
      · subst i
        exact hd a b hab 0 (by simp [he'])
      exact hd i a hia 0 (by simp [he'])
    apply hδ
    exact ⟨i,(div_eq_iff hi).mpr (by unfold r at h0; linarith)⟩
  let z (i) := q i / r i
  have hz (i) : Z i = r i • (Z a + z i • (Z b - δ • Z a)) := by
    rw [smul_add,smul_smul,show r i * z i = q i by rw [show z i = _ from rfl,
        mul_div_cancel₀ _ (hr i)],smul_sub,smul_comm (q i) δ]
    conv => rhs; lhs; rw [show r i = p i + δ*q i from rfl,add_smul,mul_smul]
    rw [← he i]
    abel
  have hqa : q a = 0 := by
    by_contra h
    apply hd b a hab.symm ((q a)⁻¹*(1-p a))
    rw [mul_smul,sub_smul,one_smul,show Z a - p a • Z a = q a • Z b from
      (eq_sub_iff_add_eq'.mpr (he a)).symm,inv_smul_smul₀ h]
  refine ⟨δ,z,r,?_,by simp [z,hqa],hr,hz⟩
  intro i j hij
  by_contra hn
  apply hd i j hn (r i / r j)
  rw [hz i,hz j,hij,smul_smul,div_mul_cancel₀ _ (hr j)]

theorem Boundary.pencil (h : Boundary I Z s K T) (hr : ∀ i, (Z i).rank = Fintype.card A)
    (hd : Multi.Distinct Z) (hc : 0 < c)
    (hk : free.length + mid.length = K) (hg : Multi.Gap free mid)
    (hp : Multi.Support I T e c free mid B)
    (hn : Multi.space I Z s ⊓ lowSpan Orbit T ≠ ⊥) (hN : K < Fintype.card I)
    {a b : ι} (hab : a ≠ b) :
    ∃ (R : Mat A A) (z r : ι → ℚ), Function.Injective z ∧ z a = 0 ∧
      (∀ i, r i ≠ 0) ∧ (∀ i, Z i = r i • (Z a + z i • (R * Z a))) ∧
      (∀ c : ℚ, R ≠ c • (1 : Mat A A)) ∧
      ¬ Interval (restrictions I T (Z a) (R * Z a)) (K+1) := by
  classical
  have hc' (i : ι) : s i ≤ Fintype.card I := by
    obtain ⟨j,hij⟩ : ∃ j, i ≠ j := by
      by_cases hi : i = a
      · exact ⟨b,hi ▸ hab⟩
      exact ⟨a,hi⟩
    have hb : s i + s j ≤ ∑ k, s k := by
      rw [← Finset.sum_pair hij]
      exact sum_le_sum_of_subset (subset_univ _)
    have := h.pos j
    rw [h.total] at hb
    omega
  have ho (i) : Z i ∈ Submodule.span ℚ {Z a,Z b} := by
    by_contra hi
    apply hn
    rw [eq_bot_iff]
    rintro V ⟨hv,hl⟩
    obtain ⟨Y,hy,rfl⟩ := decompose h.pos hv
    exact h.noncollinear hy hl hab hi (hc' i)
  obtain ⟨δ,z,r,hz,ha,ht,he⟩ := affine_parameters hd hab ho
  obtain ⟨P,hP⟩ := h.factor hr hd hc hk hg hp hn a b
  let R := P - δ • (1 : Mat A A)
  have hR : R * Z a = Z b - δ • Z a := by
    rw [show R = _ from rfl, Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,← hP]
  have hzi (i) : Z i = r i • (Z a + z i • (R * Z a)) := by rw [hR];exact he i
  refine ⟨R,z,r,hz,ha,ht,hzi,?_,fun ht' => hn (h.separate hab hz ha ht hzi ht')⟩
  intro u hu
  apply hd b a hab.symm (u+δ)
  rw [hu,Matrix.smul_mul,Matrix.one_mul] at hR
  rw [add_smul]
  exact (eq_sub_iff_add_eq.mp hR).symm

end OsculatingCongruences.Critical
