module

public import OsculatingCongruences.MixedFamily

/-! Compression by fixed middle letters, retaining the full binary matrix in each block. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Mixed
open Matrix Finset Witness Polynomial Jet Jet.Rect
open scoped Pointwise


open Critical Many
variable {D I J A : Type} [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype A] {n : ℕ}

/-- Exact rank for repeated blocks. -/
theorem repeated_rank (M : Mat A A) (Y : Mat (J × A) (J × A))
    (he : ∀ i j x y, Y (i,x) (j,y) = if i = j then M x y else 0) :
    Y.rank = Fintype.card J * M.rank := by
  have hh (x : J × A → ℚ) (i : J) (a : A) :
      (Y *ᵥ x) (i,a) = (M *ᵥ fun b => x (i,b)) a := by
    simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,he,ite_mul]
  have hm (y : LinearMap.range Y.mulVecLin) (i : J) :
      (fun a => y.val (i,a)) ∈ LinearMap.range M.mulVecLin := by
    obtain ⟨x,hx⟩ := y.property
    refine ⟨fun a => x (i,a),funext fun a => ?_⟩
    rw [← hx,Matrix.mulVecLin_apply,Matrix.mulVecLin_apply,hh]
  let L : LinearMap.range Y.mulVecLin →ₗ[ℚ] J → LinearMap.range M.mulVecLin :=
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
    change (Y *ᵥ fun p => v p.1 p.2) (i,a) = _
    rw [hh]
    exact congrFun (hv i) a
  unfold Matrix.rank
  rw [(LinearEquiv.ofBijective L hl).finrank_eq,Module.finrank_pi_fintype]
  simp

def embed : Fin 2 → Letter D := fun i => if i = 0 then none else some none

omit [Fintype D] in
theorem entry_embed (i j : Fin 2) :
    entry (embed i : Letter D) (embed j) = Two.shear i j := by
  fin_cases i <;> fin_cases j <;>
    simp [entry,Two.shear,Two.direction,turn,vecMulVec_apply,embed,left,right]

omit [Fintype D] in
theorem entry_middle (d : D) : entry (some (some d)) (some (some d)) = 1 := by
  simp [entry,turn,vecMulVec_apply,left]

omit [Fintype D] in
theorem entry_diff {a b : Letter D} (h : a.join ≠ b.join) : entry a b = 0 := by
  have he : a ≠ b := fun hh => h (hh ▸ rfl)
  rw [entry,Matrix.one_apply_ne he]
  rcases a with _|(_|a) <;> rcases b with _|(_|b) <;>
    simp_all [turn,vecMulVec_apply,left,right]

def restore (f : I → Option D) (e : {i // f i = none} ≃ Fin n) (x : Two.Binary n) :
    Words D I := fun i => if h : f i = none then embed (x (e ⟨i,h⟩)) else some (f i)

omit [Fintype D] [Fintype I] [DecidableEq I] [DecidableEq D] in
theorem restore_tag (f : I → Option D) (e : {i // f i = none} ≃ Fin n) (x : Two.Binary n)
    (i : I) : (restore f e x i).join = f i := by
  by_cases h : f i = none
  · simp [restore,h,embed]
    split <;> rfl
  simp [restore,h]

omit [Fintype D] [DecidableEq I] in
theorem family_block (f : I → Option D) (e : {i // f i = none} ≃ Fin n)
    (x y : Two.Binary n) :
    family D I (restore f e x) (restore f e y) = Two.family n x y := by
  let p (i : I) := f i = none
  let g (i : I) (h : p i) := Two.shear (x (e ⟨i,h⟩)) (y (e ⟨i,h⟩))
  have he (i : I) : entry (restore f e x i) (restore f e y i) =
      dite (p i) (g i) (fun _ => 1) := by
    by_cases h : f i = none
    · simp [restore,p,g,h,entry_embed]
    simp only [restore,p,dite_eq_right h]
    obtain ⟨d,hd⟩ := Option.ne_none_iff_exists.mp h
    rw [← hd,entry_middle]
  simp only [family,power,Matrix.of_apply,he]
  rw [Fintype.prod_dite g (fun _ _ => 1),prod_const_one,mul_one]
  exact e.prod_comp (fun i => Two.shear (x i) (y i))

omit [Fintype D] [DecidableEq I] in
theorem family_off {f g : I → Option D} (h : f ≠ g)
    (e : {i // f i = none} ≃ Fin n) (e' : {i // g i = none} ≃ Fin n)
    (x y : Two.Binary n) :
    family D I (restore f e x) (restore g e' y) = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact Finset.prod_eq_zero (mem_univ i) (entry_diff (by rw [restore_tag,restore_tag]; exact hi))

theorem tag_bound (p : Option D → ℕ) (hn : ∑ i, p i = Fintype.card I) (u : ℕ) :
    Nat.multinomial univ p * (Two.mixed (p none) u).rank ≤ (witness D I u).rank := by
  let H := Class I p
  let e (f : H) := Fintype.equivFinOfCardEq (f.property none)
  let w (i : H × Two.Binary (p none)) := restore i.1.val (e i.1) i.2
  have he (i j : H) (x y : Two.Binary (p none)) :
      (witness D I u).submatrix w w (i,x) (j,y) =
        if i = j then Two.mixed (p none) u x y else 0 := by
    by_cases h : i = j
    · subst j
      simp [w,witness,family_block,Two.mixed]
    have h' : i.val ≠ j.val := fun he => h (Subtype.ext he)
    simp [h,w,witness,family_off h']
  exact (Nat.mul_le_mul_right _ (class_lower p hn)).trans
    ((repeated_rank _ _ he).symm.trans_le (Matrix.rank_submatrix_le _ _ _))

end OsculatingCongruences.Mixed
