module

public import OsculatingCongruences.CriticalAdjugate

/-! The extra column forces a scalar shift of rank one. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Critical
open Matrix Finset Witness Polynomial Jet Jet.Rect
open scoped Pointwise


variable {A B I : Type} [Fintype A] [Fintype B] [DecidableEq A] [Fintype I] [DecidableEq I]
  {n c a b T K : ℕ} {R : Mat A A} {M : Mat A B} {e : A ≃ Row (n+1)}
  {mid : List (Multi.Height (n+1))}

theorem shift_of_no_interval (hm : M.rank = Fintype.card A)
    (hp : Multi.Support I T e c
      (List.replicate a 0 ++ List.replicate b (Fin.last (n+1))) mid B)
    (ha : n+1 ≤ a) (hb : 0 < b) (hmid : 0 < n → ∃ j ∈ mid, j.val = 1)
    (hk : a+b+mid.length = K)
    (hr : ∀ c : ℚ, R ≠ c • (1 : Mat A A))
    (hn : ¬ Interval (restrictions I T M (R*M)) (K+1)) :
    ∃ α : ℚ, (R - α • (1 : Mat A A)).rank = 1 := by
  have hd : Fintype.card A = n+3 := (Fintype.card_congr e).trans (Fintype.card_fin _)
  have hk' : a+(List.replicate b (Fin.last (n+1))).length+mid.length = K := by
    rwa [List.length_replicate]
  by_cases hq : R * R ∈ Submodule.span ℚ {(1 : Mat A A),R}
  · rcases quadratic_shift (by omega) hr hq with h|⟨x,y,h⟩
    · exact h
    have hl := h.fintype_card_le_finrank
    rw [Module.finrank_pi,Fintype.card_fin] at hl
    obtain ⟨j,hj,he⟩ := hmid (by omega)
    have hj' : j = 1 := Fin.ext (he.trans (Fin.val_one n).symm)
    obtain ⟨F,⟨D⟩,hf⟩ := wedge_frame (n := n) hd.ge h
    apply False.elim (hn _)
    refine extra_column hm hp ha hk' F (D.simple hm) (.inr ⟨1,hj' ▸ hj,?_⟩)
    exact wedge_double D hm hf
  obtain ⟨x,hx⟩ := nonscalar_pair hr
  obtain ⟨F,⟨D⟩⟩ := frame_exists (n := n+1) hd.ge hx
  exfalso
  apply hn
  refine extra_column hm hp ha hk' F (D.simple hm) (.inl ⟨Fin.last (n+1),?_,?_⟩)
  · exact List.mem_replicate.mpr ⟨hb.ne',rfl⟩
  exact codim_double e hm ((D.simple hm _).mono (flag_le F _)) hq

omit [DecidableEq A] in
theorem Frame.zero_block {m : ℕ} {F : Multi.Flag m A}
    (D : Frame R F) (hr : R.rank = 1) (h : Multi.Height m) : D.block h = 0 := by
  obtain ⟨v,f,_,_,hf⟩ := rank_one_factors R hr
  have he := D.lead
  rw [hf,dotProduct_smul,smul_eq_mul] at he
  have hv : F 0 ⬝ᵥ v ≠ 0 := by
    intro hv
    simp [hv] at he
  ext i j
  have hk := D.rest (Multi.pre h j)
  rw [hf,dotProduct_smul,smul_eq_mul,mul_eq_zero] at hk
  simp [block,matrixAt,hf,hk.resolve_right hv]

theorem Frame.linear {m : ℕ} {F : Multi.Flag m A}
    (D : Frame R F) (hr : R.rank = 1) (hm : M.rank = Fintype.card A)
    (h : Multi.Height m) :
    1 ∈ flag M (R*M) F h ∧ X ∈ flag M (R*M) F h := by
  constructor
  · exact (flag_lift hm (F := F) (h := h) (D.W ∘ Multi.pre h) (p := 1) (R := R)
      fun z => by rw [D.pairing,D.zero_block hr,smul_zero,add_zero,det_one,eval_one]).1
  exact (flag_lift hm (F := F) (h := h) (D.change h) (p := X) (R := R)
    fun z => by rw [D.change_det,D.zero_block hr,smul_zero,add_zero,replaced,
      D.first_zero,mul_one,eval_X]).1

theorem major_rank_one (e : A ≃ Row n) (hm : M.rank = Fintype.card A)
    (hr : R.rank = 1) (hs : R * R ≠ 0) :
    ∃ (V : Mat B (Row n)) (ρ : ℚ), ρ ≠ 0 ∧
      ∀ z : ℚ, Multi.major e V (M + z • (R*M)) = 1 + ρ*z := by
  obtain ⟨v,f,_,_,h⟩ := rank_one_factors R hr
  let w : A → ℚ := fun i => f (Pi.single i 1)
  have he : R = vecMulVec v w := by
    ext i j
    have hh := congrFun (h (Pi.single j 1)) i
    simpa [w,mul_comm,vecMulVec_apply] using hh
  obtain ⟨U,hu⟩ := mulVec_surjective_iff_exists_right_inverse.mp
    (mulVec_surjective_iff_rank_eq_card.mpr hm)
  let V := U.submatrix id e.symm
  refine ⟨V,w ⬝ᵥ v,?_,fun z => ?_⟩
  · intro h0
    exact hs (by rw [he,vecMulVec_mul_vecMulVec,h0,zero_smul,vecMulVec_zero])
  have hg (Q : Mat A B) : Multi.major e V Q = (Q * U).det :=
    Matrix.det_submatrix_equiv_self e.symm (Q*U)
  rw [hg,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_assoc,hu,Matrix.mul_one,he,
    ← smul_vecMulVec,vecMulVec_eq Unit,det_one_add_replicateCol_mul_replicateRow,
    dotProduct_smul,smul_eq_mul,mul_comm]

end OsculatingCongruences.Critical
