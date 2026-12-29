module

public import OsculatingCongruences.CriticalNormal

/-! At the critical length, nonzero intersection forces a common row space. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Critical
open Matrix Finset Witness Jet Jet.Rect

variable {A B I ι : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {T K c n : ℕ} {s : ι → ℕ} {Z : ι → Mat A B} {M N : Mat A B} {e : A ≃ Row n}

omit [DecidableEq B] in
/-- If M has full row rank, force a chosen preimage in a right inverse. -/
theorem forced_section (hm : M.rank = Fintype.card A) {v : B → ℚ} (hv : M *ᵥ v ≠ 0) :
    ∃ V : Mat B A, M * V = 1 ∧ V *ᵥ (M *ᵥ v) = v := by
  obtain ⟨W,hw⟩ := mulVec_surjective_iff_exists_right_inverse.mp
    (mulVec_surjective_iff_rank_eq_card.mpr hm)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  change (M *ᵥ v) i ≠ 0 at hi
  let f := ((M *ᵥ v) i)⁻¹ • (LinearMap.proj i : (A → ℚ) →ₗ[ℚ] ℚ)
  let V := LinearMap.toMatrix' (W.mulVecLin + f.smulRight (v - W *ᵥ (M *ᵥ v)))
  have he (x : A → ℚ) : V *ᵥ x = W *ᵥ x + f x • (v - W *ᵥ (M *ᵥ v)) := by
    rw [show V = _ from rfl,LinearMap.toMatrix'_mulVec]
    rfl
  refine ⟨V,?_,?_⟩
  · apply Matrix.ext_of_mulVec_single
    intro j
    rw [← mulVec_mulVec, he, mulVec_add, mulVec_smul, mulVec_sub, mulVec_mulVec,
      mulVec_mulVec (M *ᵥ v), hw, one_mulVec, one_mulVec, sub_self, smul_zero, add_zero]
  · rw [he,show f (M *ᵥ v) = 1 from inv_mul_cancel₀ hi,one_smul,add_sub_cancel]

theorem factor_or_major (e : A ≃ Row n) (hm : M.rank = Fintype.card A)
    (hn : N.rank = Fintype.card A) :
    (∃ R : Mat A A, N = R*M) ∨
      ∃ V, Multi.major e V N = 1 ∧ Multi.major e V M = 0 := by
  by_cases h : ∀ v, M *ᵥ v = 0 → N *ᵥ v = 0
  · obtain ⟨P,hp⟩ := mulVec_surjective_iff_exists_right_inverse.mp
      (mulVec_surjective_iff_rank_eq_card.mpr hm)
    left
    refine ⟨N * P,Matrix.ext_of_mulVec_single fun i => ?_⟩
    have hv (v) := h (v - P *ᵥ (M *ᵥ v))
      (by rw [mulVec_sub,mulVec_mulVec,hp,one_mulVec,sub_self])
    rw [← mulVec_mulVec,← mulVec_mulVec]
    exact sub_eq_zero.mp ((mulVec_sub _ _ _).symm.trans (hv _))
  push Not at h
  obtain ⟨v,hv,hv'⟩ := h
  obtain ⟨W,hw,hwe⟩ := forced_section hn hv'
  have h0 : (M * W).det = 0 := by
    by_contra he
    apply hv'
    exact (mulVec_injective_iff_isUnit.mpr
      ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr he))) (by rw [← mulVec_mulVec,hwe,hv,mulVec_zero])
  let V := W.submatrix id e.symm
  have hV (Q : Mat A B) : Multi.major e V Q = (Q * W).det := by
    rw [← Matrix.det_reindex_self e (Q*W)]
    rfl
  exact Or.inr ⟨V,by rw [hV,hw,det_one],by rw [hV,h0]⟩

variable [Fintype I] [DecidableEq I] [Fintype ι] {free mid : List (Multi.Height n)}

theorem Boundary.factor (h : Boundary I Z s K T) (hr : ∀ i, (Z i).rank = Fintype.card A)
    (hd : Multi.Distinct Z) (hc : 0 < c)
    (hk : free.length + mid.length = K) (hg : Multi.Gap free mid)
    (hp : Multi.Support I T e c free mid B)
    (hn : Multi.space I Z s ⊓ lowSpan Orbit T ≠ ⊥)
    (a b : ι) : ∃ R : Mat A A, Z b = R * Z a := by
  classical
  rcases factor_or_major e (hr a) (hr b) with hm|⟨V,hV,h0⟩
  · exact hm
  have hab : a ≠ b := by rintro rfl; simp [h0] at hV
  let t (i : ι) := if i = a then s i-1 else s i
  have ht : ∑ i, t i = K+1 := by
    have hm : (∑ i, t i)+1 = ∑ i, s i := by
      rw [← Finset.sum_ite_eq univ a (fun _ => 1) |>.trans (ite_eq_left (mem_univ _)),
        ← Finset.sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i = a
      · subst i
        simp [t,Nat.sub_add_cancel (h.pos a)]
      simp [t,hi,Ne.symm hi]
    rw [h.total] at hm
    omega
  exfalso
  apply hn
  rw [eq_bot_iff]
  rintro Y ⟨hy,hl⟩
  obtain ⟨W,hw,rfl⟩ := decompose h.pos hy
  let D := fun i => Classical.choice (Multi.change_exists e (hr i))
  obtain ⟨y,ho,he⟩ := Multi.distributions D hw.1 hw.2
  obtain ⟨w,hV'⟩ := Multi.major_lift (Multi.charts D) e V c
  have hw0 : Jet.Leads 0 (w b) := by
    apply leads_one
    rw [hV'.origin,Multi.charts,(D b).origin,Pi.pow_apply,hV,one_pow]
  have hw1 : Multi.Vanish 1 (w a) := by
    apply Multi.Vanish.first
    rw [hV'.origin,Multi.charts,(D a).origin,Pi.pow_apply,h0,zero_pow hc.ne']
  have hz : y b = 0 := by
    have hb := h.pos b
    apply triangular (k := s b-1) (fun u hu => ho b u (by omega))
    intro u hu
    obtain ⟨o,ho',hw',he'⟩ := Multi.reserve t b
    rw [ht,show t b = s b by simp [t,hab.symm]] at he'
    obtain ⟨F,p,q,x,z,fp,fq,hx,hz,hxz,hvan⟩ := Multi.allocate_all D b hd hg u o ho' (by omega)
    have hh := Multi.annihilate (y := y) he hl
      (hp _ ⟨V,F,p,q,fp,fq,rfl⟩) (hV'.mul (hx.mul hz))
    rw [Finset.sum_eq_single_of_mem b (mem_univ b)] at hh
    · exact ⟨_,by simpa using hw0.mul hxz,hh⟩
    intro i _ hi
    have hj := hvan i
    rw [hw' i hi] at hj
    by_cases hi' : i = a
    · subst i
      have hva := hw1.mul hj
      rw [show 1+t a = s a by simp [t]; have := h.pos a; omega] at hva
      exact hva _ (ho a)
    have hva := (Multi.Vanish.zero (w i)).mul hj
    rw [show 0+t i = s i by simp [t,hi']] at hva
    exact hva _ (ho i)
  have hwz : W b = 0 := by rw [he,hz];exact Matrix.ext fun _ _ => rfl
  exact h.drop hw hl b (fun _ => hwz) (fun _ => hwz ▸ Submodule.zero_mem _)

end OsculatingCongruences.Critical
