module

public import OsculatingCongruences.CriticalBinaryRank

/-! Decomposition of the full divided-power rank by middle letters. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Critical
open Matrix Finset Witness Polynomial Jet Jet.Rect
open scoped Pointwise


open Many
variable {A D I J : Type} [Fintype A] [Fintype D] [DecidableEq D] [Fintype I]
  [DecidableEq I] [Fintype J] {K : J → Type} [∀ j, Fintype (K j)]

theorem sum_rank (Y : Mat A A) (w : (Σ j, K j) ≃ A) (M : ∀ j, Mat (K j) (K j))
    (hd : ∀ j x y, Y (w ⟨j,x⟩) (w ⟨j,y⟩) = M j x y)
    (ho : ∀ j j', j ≠ j' → ∀ x y, Y (w ⟨j,x⟩) (w ⟨j',y⟩) = 0) :
    Y.rank = ∑ j, (M j).rank := by
  classical
  let P := Y.submatrix w w
  have hh (x : (Σ j, K j) → ℚ) (i : J) (a : K i) :
      (P *ᵥ x) ⟨i,a⟩ = (M i *ᵥ fun b => x ⟨i,b⟩) a := by
    rw [Matrix.mulVec,dotProduct,Fintype.sum_sigma,Finset.sum_eq_single i]
    · simp [P,hd,Matrix.mulVec,dotProduct]
    · intro j _ hj
      simp [P,ho i j hj.symm]
    simp
  have hm (y : LinearMap.range P.mulVecLin) (i : J) :
      (fun a => y.val ⟨i,a⟩) ∈ LinearMap.range (M i).mulVecLin := by
    obtain ⟨x,hx⟩ := y.property
    refine ⟨fun a => x ⟨i,a⟩,funext fun a => ?_⟩
    rw [← hx,Matrix.mulVecLin_apply,Matrix.mulVecLin_apply,hh]
  let L : LinearMap.range P.mulVecLin →ₗ[ℚ] ∀ i : J, LinearMap.range (M i).mulVecLin :=
    { toFun := fun y i => ⟨_,hm y i⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hl : Function.Bijective L := by
    constructor
    · intro x y h
      apply Subtype.ext
      funext ⟨i,a⟩
      exact congrFun (congrArg Subtype.val (congrFun h i)) a
    intro y
    choose v hv using fun i => (y i).property
    refine ⟨⟨_,fun p => v p.1 p.2,rfl⟩,funext fun i => Subtype.ext (funext fun a => ?_)⟩
    change (P *ᵥ fun p => v p.1 p.2) ⟨i,a⟩ = _
    rw [hh]
    exact congrFun (hv i) a
  rw [← Y.rank_submatrix w w]
  exact (LinearEquiv.ofBijective L hl).finrank_eq.trans (Module.finrank_pi_fintype _)

def tagSize (f : I → Option D) := Fintype.card {i // f i = none}
def tagEquiv (f : I → Option D) : {i // f i = none} ≃ Fin (tagSize f) := Fintype.equivFin _
def bit (x : Letter D) : Fin 2 := if x = none then 0 else 1

def gather (p : Σ f : I → Option D, Two.Binary (tagSize f)) :=
  Mixed.restore p.1 (tagEquiv p.1) p.2

omit [Fintype D] [DecidableEq I] [DecidableEq D] in
theorem gather_bijective :
    Function.Bijective (gather (D := D) (I := I)) := by
  constructor
  · rintro ⟨f,x⟩ ⟨g,y⟩ h
    have hfg : f = g := by
      funext i
      exact (Mixed.restore_tag f _ x i).symm.trans ((congrArg Option.join
        (congrFun h i)).trans (Mixed.restore_tag g _ y i))
    subst g
    have hxy : x = y := by
      funext j
      obtain ⟨i,rfl⟩ := (tagEquiv f).surjective j
      have h' := congrFun h i.val
      simp only [gather,Mixed.restore,dite_eq_left i.property] at h'
      have he (z : Fin 2) : bit (Mixed.embed z : Letter D) = z := by
        fin_cases z <;> rfl
      exact (he _).symm.trans ((congrArg bit h').trans (he _))
    rw [hxy]
  intro x
  let f := middleTag x
  let y (j : Fin (tagSize f)) := bit (x ((tagEquiv f).symm j).val)
  refine ⟨⟨f,y⟩,funext fun i => ?_⟩
  change Mixed.restore f (tagEquiv f) y i = x i
  by_cases h : f i = none
  · rw [Mixed.restore,dite_eq_left h,show y (tagEquiv f ⟨i,h⟩) = bit (x i) by
        simp [y]]
    change (x i).join = none at h
    rcases hi : x i with _|(_|d) <;> simp_all [Mixed.embed,bit]
  rw [Mixed.restore,dite_eq_right h]
  change (x i).join ≠ none at h
  change some (x i).join = x i
  rcases hi : x i with _|(_|d) <;> simp_all

omit [DecidableEq I] [Fintype D] in
theorem zero_mixed_term (x y : Words D I) (u : ℕ) :
    term D I u x y = ((Mixed.family D I x y).coeff u).coeff 0 := by
  have he : Mixed.turn D (0 : ℚ) = raise := by
    ext i j
    rcases i with _|(_|i) <;> rcases j with _|(_|j) <;>
      simp [Mixed.turn,vecMulVec_apply,Mixed.left,Mixed.right,raise]
  rw [term_layer,coeff_zero_eq_eval_zero,Mixed.eval_family,he]

theorem tag_rank (e : ∀ n, Two.Coordinates n) (u : ℕ) :
    (term D I u).rank = ∑ f : I → Option D, binaryRank (tagSize f) u := by
  let w := Equiv.ofBijective (gather (D := D) (I := I)) gather_bijective
  refine (sum_rank (term D I u) w (fun f => binaryLayer (tagSize f) u) ?_ ?_).trans
    (sum_congr rfl fun f _ => binary_rank (e _) _)
  · intro f x y
    rw [zero_mixed_term]
    exact congrArg (fun p : ℚ[X][X] => (p.coeff u).coeff 0)
      (Mixed.family_block f (tagEquiv f) x y)
  intro f g h x y
  rw [zero_mixed_term]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have he : Mixed.family D I (w ⟨f,x⟩) (w ⟨g,y⟩) = 0 := by
    apply Finset.prod_eq_zero (mem_univ i)
    apply Mixed.entry_diff
    exact fun h' => hi (((Mixed.restore_tag f (tagEquiv f) x i).symm.trans h').trans
      (Mixed.restore_tag g (tagEquiv g) y i))
  rw [he,coeff_zero,coeff_zero]

end OsculatingCongruences.Critical
