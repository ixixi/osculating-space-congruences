module
public import OsculatingCongruences.SchurFlag

/-! One-sided highest weights for arbitrary choices of input vectors. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Schur
open Matrix Finset Jet Jet.Multi Jet.Rect Representation
variable {A B : Type} [Fintype A] [Fintype B] {n : ℕ}
  {e : A ≃ Row n} {v : ShapeIndex n} {p : Multi.Fun A B} {L : Matrix A A ℚ}

def character (e : A ≃ Row n) (v : ShapeIndex n) (L : Matrix A A ℚ) :=
  ∏ i, L (e.symm i) (e.symm i) ^ v i

def lower (e : A ≃ Row n) (L : Matrix A A ℚ) :=
  ∀ i j, e i < e j → L i j = 0

def letter (e : A ≃ Row n) (r : Height n) (i : Size r) := e.symm (pre r i).castSucc

omit [Fintype A] in
theorem letter_inj (e : A ≃ Row n) (r : Height n) : Function.Injective (letter e r) := by
  intro i j h
  exact Fin.ext (congrArg (@Fin.val (n+2)) (e.symm.injective h))

omit [Fintype A] in
theorem letter_val (e : A ≃ Row n) (r : Height n) (i : Size r) :
    (e (letter e r i)).val = i.val := by simp [letter,pre]

theorem restrict_dot (h : lower e L) (r : Height n) (i : Size r) (y : A → ℚ) :
    L (letter e r i) ⬝ᵥ y =
      ∑ j, L (letter e r i) (letter e r j) * y (letter e r j) := by
  let U := univ.filter (fun a => (e a).val ≤ r.val)
  symm
  refine Eq.trans (b := ∑ a ∈ U, L (letter e r i) a * y a) ?_ ?_
  · refine sum_bij (fun j _ => letter e r j) ?_ (fun _ _ _ _ h => letter_inj e r h) ?_
      (fun _ _ => rfl)
    · intro j _
      exact mem_filter.mpr ⟨mem_univ _,by rw [letter_val]; exact Nat.le_of_lt_succ j.isLt⟩
    · intro a ha
      refine ⟨⟨(e a).val,Nat.lt_succ_of_le (mem_filter.mp ha).2⟩,mem_univ _,?_⟩
      exact e.injective (Fin.ext (letter_val e r _))
  refine sum_subset (filter_subset _ _) ?_
  intro a ha hu
  have hj : r.val < (e a).val := lt_of_not_ge (fun hh => hu (mem_filter.mpr ⟨ha,hh⟩))
  apply mul_eq_zero_of_left
  apply h
  rw [Fin.lt_def,letter_val]
  exact lt_of_le_of_lt (Nat.le_of_lt_succ i.isLt) hj

omit [Fintype A] in
theorem strip_character (h : lower e L) (r : Height n) :
    (L.submatrix (letter e r) (letter e r)).det = character e (strip r) L := by
  have hm : (L.submatrix (letter e r) (letter e r)).IsLowerTriangular := by
    intro i j hij
    apply h
    rw [Fin.lt_def,letter_val,letter_val]
    exact hij
  rw [det_of_isLowerTriangular _ hm]
  have hp (c : ℚ) (i : Row n) : c ^ strip r i = if i.val ≤ r.val then c else 1 := by
    unfold strip; split <;> simp
  simp only [character,hp,← prod_filter]
  refine prod_bij (fun i _ => (pre r i).castSucc) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i _
    exact mem_filter.mpr ⟨mem_univ _,Nat.le_of_lt_succ i.isLt⟩
  · intro i _ j _ hij
    exact Fin.ext (congrArg (@Fin.val (n+2)) hij)
  · intro i hi
    exact ⟨⟨i.val,Nat.lt_succ_of_le (mem_filter.mp hi).2⟩,mem_univ _,Fin.ext rfl⟩

variable [DecidableEq A] [DecidableEq B]

omit [DecidableEq B] in
theorem full_character (h : lower e L) : L.det = character e (fun _ => 1) L := by
  have hm : (L.submatrix e.symm e.symm).IsLowerTriangular := by
    intro i j hij
    apply h
    rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    exact hij
  rw [← det_submatrix_equiv_self e.symm L,det_of_isLowerTriangular _ hm]
  simp [character]

theorem minor_character (h : lower e L) (r : Height n) (V : Size r → B → ℚ) :
    translate L 1 (minor (standardFlag e) r V) =
      character e (strip r) L • minor (standardFlag e) r V := by
  rw [shift_minor,← strip_character h]
  funext X
  simp only [standardFlag,single_vecMul,one_smul,one_mulVec,minor,single_dotProduct,one_mul,
    row_def,Pi.smul_apply,smul_eq_mul,← det_mul]
  congr 1
  ext i j
  exact restrict_dot h r i _

theorem seed_character (h : lower e L) (hp : Seed e B (standardFlag e) v p) :
    translate L 1 p = character e v L • p := by
  induction hp with
  | one => simp [character]; rfl
  | major V => rw [shift_major,Matrix.one_mul,full_character h]
  | minor r V => exact minor_character h r V
  | @mul u v p q _ _ ih jh =>
    change translate L 1 p * translate L 1 q = _
    rw [ih,jh]
    funext X
    simp only [character,Pi.add_apply,pow_add,prod_mul_distrib,Pi.smul_apply,Pi.mul_apply,
      smul_eq_mul]
    ring

end OsculatingCongruences.Schur
