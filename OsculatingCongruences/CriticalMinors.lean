module

public import OsculatingCongruences.CriticalFrame

/-! Low-degree column polynomials and the simple zeros of an adapted flag. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Critical
open Matrix Finset Witness Polynomial Jet Jet.Rect
open scoped Pointwise


variable {A B J : Type} [Fintype A] [Fintype B] [Fintype J] [DecidableEq J] {n : ℕ}
  {R : Mat A A} {F : Multi.Flag n A} {M : Mat A B}

theorem det_degree (P Q : Mat J J) :
    (pencil P Q).det.natDegree ≤ Fintype.card J := by
  rw [det_apply']
  refine natDegree_sum_le_of_forall_le _ _ (fun σ _ => ?_)
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast,zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  conv => rhs; rw [← Finset.card_univ,← Finset.sum_const_nat (m := 1) (f := fun _ => 1)
    (by simp) |>.trans (Nat.mul_one _)]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold pencil
  rw [Matrix.of_apply]
  exact natDegree_add_le _ _ |>.trans (max_le (by simp)
    (natDegree_mul_le.trans (by simp)))

theorem eval_det (P Q : Mat J J) (z : ℚ) :
    (pencil P Q).det.eval z = (P + z • Q).det := by
  change evalRingHom z (pencil P Q).det = _
  rw [RingHom.map_det]
  congr 1
  ext
  simp [pencil];ring

theorem replaced (u : J → ℚ) (j : J) : ((1 : Mat J J).updateCol j u).det = u j := by
  simpa [one_apply,ite_eq_right,Finset.sum_ite_eq] using
    Matrix.det_updateCol_sum (1 : Mat J J) j u

def matrixAt (F : Multi.Flag n A) (h : Multi.Height n)
    (W : Multi.Size h → A → ℚ) (Z : Mat A A) : Mat (Multi.Size h) (Multi.Size h) :=
  Matrix.of fun i j => F (Multi.pre h i) ⬝ᵥ (Z *ᵥ W j)

theorem flag_lift [DecidableEq A] (hm : M.rank = Fintype.card A)
    {h : Multi.Height n} (W : Multi.Size h → A → ℚ) {p : ℚ[X]}
    (he : ∀ z : ℚ, p.eval z = (matrixAt F h W (1+z • R)).det) :
    p ∈ flag M (R*M) F h ∧ p.natDegree ≤ h.val+1 := by
  have hh (z : ℚ) : matrixAt F h W (1+z • R) =
      matrixAt F h W 1 + z • matrixAt F h W R := by
    ext
    simp [matrixAt,add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul]
  constructor
  · obtain ⟨U,hu⟩ := mulVec_surjective_iff_exists_right_inverse.mp
      (mulVec_surjective_iff_rank_eq_card.mpr hm)
    let V (i) := U *ᵥ W i
    refine Submodule.subset_span ⟨_,⟨V,rfl⟩,fun z => ?_⟩
    rw [he,Multi.minor]
    congr 1
    ext
    simp [matrixAt,V,mulVec_mulVec,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_assoc,hu]
  · have he' : p = (pencil (matrixAt F h W 1) (matrixAt F h W R)).det := by
      apply Polynomial.funext
      intro z
      rw [eval_det,he,hh]
    rw [he']
    simpa [Multi.Size] using det_degree (matrixAt F h W 1) (matrixAt F h W R)

def Frame.block (D : Frame R F) (h : Multi.Height n) :=
  matrixAt F h (D.W ∘ Multi.pre h) R

theorem Frame.pairing [DecidableEq A] (D : Frame R F) (h : Multi.Height n) (z : ℚ) :
    matrixAt F h (D.W ∘ Multi.pre h) (1+z • R) = 1 + z • D.block h := by
  have hi := Fin.castLE_injective (Nat.succ_le_iff.mpr h.isLt)
  ext
  simp [block,matrixAt,add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,D.dual,one_apply,
    Multi.pre,hi.eq_iff]

def Frame.change (D : Frame R F) (h : Multi.Height n) (j : Multi.Size h) :=
  if j = 0 then D.v else D.W (Multi.pre h j)

def Frame.first (D : Frame R F) (h : Multi.Height n) (i : Multi.Size h) :=
  F (Multi.pre h i) ⬝ᵥ (R *ᵥ D.v)

theorem Frame.first_zero (D : Frame R F) (h : Multi.Height n) : D.first h 0 = 1 := D.lead

theorem Frame.change_det [DecidableEq A] (D : Frame R F) (h : Multi.Height n) (z : ℚ) :
    (matrixAt F h (D.change h) (1+z • R)).det =
      z * ((1 + z • D.block h).updateCol 0 (D.first h)).det := by
  rw [← Matrix.det_updateCol_smul,← D.pairing]
  congr 1
  ext i j
  by_cases hj : j = 0
  · simp [matrixAt,change,first,hj,add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,D.kill]
  simp [matrixAt,change,hj]

theorem Frame.simple [DecidableEq A] (D : Frame R F) (hm : M.rank = Fintype.card A)
    (h : Multi.Height n) : Simple (flag M (R*M) F h) (h.val+1) := by
  let p := (pencil (1 : Mat (Multi.Size h) (Multi.Size h)) (D.block h)).det
  let q := (pencil ((1 : Mat (Multi.Size h) (Multi.Size h)).updateCol 0 (D.first h))
    ((D.block h).updateCol 0 0)).det
  have hp (z : ℚ) : p.eval z = (matrixAt F h (D.W ∘ Multi.pre h) (1+z • R)).det := by
    rw [D.pairing,eval_det]
  have hq (z : ℚ) : q.eval z = ((1+z • D.block h).updateCol 0 (D.first h)).det := by
    rw [eval_det]
    congr 1
    ext i j
    by_cases hj : j = 0 <;> simp [hj]
  obtain ⟨hp',hd⟩ := flag_lift hm _ hp
  obtain ⟨hq',hd'⟩ := flag_lift hm (R := R) (F := F) (h := h) (D.change h) (p := X*q)
    (fun z => by rw [eval_mul,eval_X,hq,D.change_det])
  refine ⟨⟨_,hp',hd,?_⟩,_,hq',hd',?_,?_⟩
  · rw [coeff_zero_eq_eval_zero,hp,D.pairing,zero_smul,add_zero,det_one]
    exact one_ne_zero
  · simp
  rw [show 1 = (0 : ℕ)+1 from rfl,coeff_X_mul,coeff_zero_eq_eval_zero,hq,zero_smul,
    add_zero,replaced,D.first_zero]
  exact one_ne_zero

theorem wedge_double [DecidableEq A] {G : Multi.Flag (n+1) A} (D : Frame R G)
    (hm : M.rank = Fintype.card A)
    (hg : LinearIndependent ℚ ![G 0,G 1,G 0 ᵥ* R,G 1 ᵥ* R]) :
    Double (flag M (R*M) G 1) 2 := by
  let P : Mat (Fin 4) A := Matrix.of ![G 0,G 1,G 0 ᵥ* R,G 1 ᵥ* R]
  have hs : Function.Surjective P.mulVec := LinearIndependent.mulVec_surjective hg
  obtain ⟨v,hv⟩ := hs ![0,0,1,0]
  obtain ⟨w,hw⟩ := hs ![0,0,0,1]
  have p0 : G 0 ⬝ᵥ v = 0 := congrFun hv 0
  have p1 : G 1 ⬝ᵥ v = 0 := congrFun hv 1
  have p2 : (G 0 ᵥ* R) ⬝ᵥ v = 1 := congrFun hv 2
  have p3 : (G 1 ᵥ* R) ⬝ᵥ v = 0 := congrFun hv 3
  have q0 : G 0 ⬝ᵥ w = 0 := congrFun hw 0
  have q1 : G 1 ⬝ᵥ w = 0 := congrFun hw 1
  have q2 : (G 0 ᵥ* R) ⬝ᵥ w = 0 := congrFun hw 2
  have q3 : (G 1 ᵥ* R) ⬝ᵥ w = 1 := congrFun hw 3
  have he (z : ℚ) : eval z (X^2) = (matrixAt G 1 ![v,w] (1+z • R)).det := by
    let Y := matrixAt G 1 ![v,w] (1+z • R)
    rw [eval_pow,eval_X]
    refine Eq.trans ?_ (Matrix.det_fin_two Y).symm
    change z ^ 2 = (G 0 ⬝ᵥ ((1 + z • R) *ᵥ v)) * (G 1 ⬝ᵥ ((1 + z • R) *ᵥ w)) -
      (G 0 ⬝ᵥ ((1 + z • R) *ᵥ w)) * (G 1 ⬝ᵥ ((1 + z • R) *ᵥ v))
    simp [add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,dotProduct_mulVec,
      p0,p1,p2,p3,q0,q1,q2,q3,sq]
  obtain ⟨hp,hd⟩ := flag_lift hm _ he
  exact ⟨D.simple hm 1,_,hp,hd,by simp,by simp,by simp⟩

end OsculatingCongruences.Critical
