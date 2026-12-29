module
public import OsculatingCongruences.SchurCoefficient
public import OsculatingCongruences.WitnessHighest

/-! A leading product in every degree and its specialization to the square case. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Schur
open Matrix Finset Jet Jet.Multi Jet.Rect Representation Witness
variable {A B : Type} [Fintype A] [Fintype B] {n N : ℕ}
  {e : A ≃ Row n} {v : ShapeIndex n} {p : Multi.Fun A B}

def tailRow (n : ℕ) : Row n := Fin.last (n+1)
def count (v : ShapeIndex n) := v 0 - v (tailRow n)
def columnHeight (v : ShapeIndex n) (j : Fin (count v)) :=
  #(univ.filter fun i => v (tailRow n) + j.val < v i)

theorem column_le (v : ShapeIndex n) (j : Fin (count v)) : columnHeight v j ≤ n+2 := by
  simpa only [columnHeight,card_univ,Fintype.card_fin] using
    card_filter_le (univ : Finset (Row n)) (fun i => v (tailRow n) + j.val < v i)

theorem column_bounds (hv : Antitone v) (j : Fin (count v)) :
    0 < columnHeight v j ∧ columnHeight v j < n+2 ∧
      ∀ i : Row n, i.val < columnHeight v j ↔ v (tailRow n) + j.val < v i := by
  have lo (i : Row n) (h : v (tailRow n) + j.val < v i) : i.val + 1 ≤ columnHeight v j := by
    rw [← Fin.card_Iic]
    exact card_le_card fun k hk => mem_filter.mpr ⟨mem_univ _,h.trans_le (hv (mem_Iic.mp hk))⟩
  have hi (i : Row n) (h : ¬ v (tailRow n) + j.val < v i) : columnHeight v j ≤ i.val := by
    rw [← Fin.card_Iio]
    exact card_le_card fun k hk => mem_Iio.mpr (lt_of_not_ge fun hh =>
      h ((mem_filter.mp hk).2.trans_le (hv hh)))
  refine ⟨lo 0 ?_,Nat.lt_of_le_of_lt (hi (tailRow n) (by omega)) (tailRow n).isLt,fun i =>
    ⟨fun h => by_contra (fun hn => (not_lt_of_ge (hi i hn)) h),lo i⟩⟩
  have hj := j.isLt
  unfold count at hj
  omega

def addColumn (k : ℕ) (i : Row n) : ℕ := if i.val < k then 1 else 0

theorem sum_columns (hv : Antitone v) :
    (fun _ : Row n => v (tailRow n)) + ∑ j, addColumn (n := n) (columnHeight v j) = v := by
  funext i
  have hi := hv (Fin.zero_le i)
  have hl := hv (show i ≤ tailRow n from Fin.le_last i)
  have he (j : Fin (count v)) :
      addColumn (columnHeight v j) i = if j.val < v i - v (tailRow n) then 1 else 0 :=
    if_congr ((column_bounds hv j).2.2 i |>.trans (by omega)) rfl rfl
  simp only [Pi.add_apply,Finset.sum_apply,he]
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < v i - v (tailRow n) then (1:ℕ) else 0),
    ← card_filter]
  have hs : (range (count v)).filter (fun k => k < v i - v (tailRow n)) =
      range (v i - v (tailRow n)) := by
    ext k
    simp only [mem_filter,mem_range,count]
    omega
  rw [hs,card_range]
  omega

def leading (e : A ≃ Row n) (V : Matrix B (Row n) ℚ) (k : ℕ) (hk : k ≤ n+2) :
    Multi.Fun A B := fun X => ((X * V).submatrix (e.symm ∘ Fin.castLE hk) (Fin.castLE hk)).det

def product (e : A ≃ Row n) (V : Matrix B (Row n) ℚ) (v : ShapeIndex n) :
    Multi.Fun A B :=
  major e V ^ v (tailRow n) * ∏ j, leading e V _ (column_le v j)

variable [DecidableEq A] [DecidableEq B]

omit [DecidableEq B] in
theorem leading_seed (e : A ≃ Row n) (V : Matrix B (Row n) ℚ) {k : ℕ}
    (h : 0 < k) (hk : k < n+2) :
    Seed e B (standardFlag e) (addColumn k) (leading e V k hk.le) := by
  cases k with
  | zero => omega
  | succ k =>
    let r : Height n := ⟨k,by omega⟩
    have hv : addColumn (n := n) (k+1) = strip r := by
      ext i; simp [addColumn,strip,r]
    let W (i : Size r) := V.col (pre r i).castSucc
    have hp : leading e V (k+1) hk.le = minor (standardFlag e) r W := by
      funext X
      simp only [minor,standardFlag,single_dotProduct,one_mul]
      rfl
    rw [hv,hp]
    exact .minor r W

omit [DecidableEq B] in
theorem product_seed (e : A ≃ Row n) (V : Matrix B (Row n) ℚ) (hv : Antitone v) :
    Seed e B (standardFlag e) v (product e V v) := by
  have h (S : Finset (Fin (count v))) :
      Seed e B (standardFlag e) (∑ j ∈ S, addColumn (columnHeight v j))
        (∏ j ∈ S, leading e V _ (column_le v j)) := by
    induction S using Finset.induction_on with
    | empty => simp only [sum_empty,prod_empty]; exact .one
    | @insert j S hj ih =>
      rw [sum_insert hj,prod_insert hj]
      exact .mul (leading_seed _ _ (column_bounds hv j).1 (column_bounds hv j).2.1) ih
  have h' := Seed.mul (seed_power V (v (tailRow n))) (h univ)
  rw [sum_columns hv] at h'
  exact h'

omit [Fintype A] [DecidableEq B] in
theorem product_one (e : A ≃ Row n) (v : ShapeIndex n) {X : Matrix A B ℚ} {P : Matrix B A ℚ}
    (hp : X * P = 1) : product e (P.submatrix id e.symm) v X = 1 := by
  have he : X * P.submatrix id e.symm = (1 : Matrix A A ℚ).submatrix id e.symm := by
    ext i j; exact congrArg (fun M => M i (e.symm j)) hp
  have hu : major e (P.submatrix id e.symm) X = 1 := by
    rw [major,he]
    have h : ((1 : Matrix A A ℚ).submatrix id e.symm).submatrix e.symm id = 1 := by
      ext i j; simp [Matrix.one_apply]
    rw [h,det_one]
  rw [product,Pi.mul_apply,Pi.pow_apply,hu,one_pow,one_mul,prod_apply]
  apply prod_eq_one
  intro j _
  let h := column_le v j
  have ht : Function.Injective (e.symm ∘ Fin.castLE h) :=
    e.symm.injective.comp (Fin.castLE_injective _)
  rw [leading,he]
  exact (congrArg Matrix.det (submatrix_one _ ht)).trans det_one

namespace System
variable (s : System N (Label (n+2) N)) (a : Label (n+2) N)

theorem columns_eq (ha : s.Complete A) (hw : s.Weights e) (hb : Fintype.card A ≤ Fintype.card B) :
    Columns e B a.val = entries (s.simple a) A B := by
  refine le_antisymm (s.columns_le a ha hw) ?_
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le hb
  let X := (1 : Matrix B B ℚ).submatrix j id
  let P := (1 : Matrix B B ℚ).submatrix id j
  have hi : X * P = 1 := by
    ext i k
    change ((1 : Matrix B B ℚ) * (1 : Matrix B B ℚ)) (j i) (j k) = _
    simp [Matrix.one_apply]
  let f := product e (P.submatrix id e.symm) a.val
  have hf : f ∈ Columns e B a.val :=
    Submodule.subset_span ⟨_,product_seed _ _ a.property.1⟩
  refine s.entries_le a ha (stable_columns e B a.val) hf ?_ (s.columns_le a ha hw hf)
  intro hz
  exact one_ne_zero ((product_one e a.val hi).symm.trans (congrFun hz X))

end System
end OsculatingCongruences.Schur
