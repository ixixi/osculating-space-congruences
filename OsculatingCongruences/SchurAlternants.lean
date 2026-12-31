module
public import OsculatingCongruences.SchurSimplicity

/-! Alternating tensors for individual columns and their concatenation. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Schur.Word
open Matrix Finset Witness
variable {d N m : ℕ} {w z : Fin d → ℕ}

def joined : (W d m × W d N) ≃ W d (m+N) where
  toFun x := Fin.append x.1 x.2
  invFun x := (x ∘ Fin.castAdd N, x ∘ Fin.natAdd m)
  left_inv := by intro x; ext <;> simp
  right_inv := by intro x; exact Fin.append_castAdd_natAdd

def concat (u : V d m) (v : V d N) : V d (m+N) :=
  fun x => u (x ∘ Fin.castAdd N) * v (x ∘ Fin.natAdd m)

theorem concat_append (u : V d m) (v : V d N) (x : W d m) (y : W d N) :
    concat u v (Fin.append x y) = u x * v y := by
  change u (joined.symm (joined (x,y))).1 * v (joined.symm (joined (x,y))).2 = _
  rw [Equiv.symm_apply_apply]

theorem high_concat {u : V d m} {v : V d N} (hu : u ∈ high m w) (hv : v ∈ high N z) :
    concat u v ∈ high (m+N) (w+z) := by
  intro M ht hm
  funext xy
  obtain ⟨⟨x,y⟩,rfl⟩ := (joined (d := d) (m := m) (N := N)).surjective xy
  have he : (power (Fin (m+N)) M *ᵥ concat u v) (Fin.append x y) =
      (power (Fin m) M *ᵥ u) x * (power (Fin N) M *ᵥ v) y := by
    unfold Matrix.mulVec dotProduct
    rw [← Equiv.sum_comp joined, Fintype.sum_prod_type,sum_mul]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    change power _ _ _ (Fin.append a b) * concat _ _ (Fin.append a b) = _
    rw [concat_append]
    simp only [power, Matrix.of_apply, Fin.prod_univ_add,Fin.append_left,Fin.append_right]
    ring
  change (power _ _ *ᵥ concat u v) (Fin.append x y) = chi (w+z) M * concat u v (Fin.append x y)
  rw [he,high_apply hu ht hm,high_apply hv ht hm,concat_append]
  simp only [Pi.smul_apply,smul_eq_mul,chi,Pi.add_apply,pow_add,prod_mul_distrib]
  ring

def initial (j : Fin d) : Fin (j.val+1) → Fin d := Fin.castLE j.isLt
def boxes (j i : Fin d) : ℕ := if i ≤ j then 1 else 0
def alt (j : Fin d) : V d (j.val+1) := fun x => ((1 : Mat d).submatrix x (initial j)).det

theorem initial_le (j : Fin d) (i : Fin (j.val+1)) : initial j i ≤ j := Nat.le_of_lt_succ i.isLt

theorem high_alt (j : Fin d) : alt j ∈ high (j.val+1) (boxes j) := by
  intro M ht _
  let k := j.val + 1
  let h := initial j
  have hM : (M.submatrix h h).IsUpperTriangular := fun {a b} hab => ht _ _ hab
  have hdet : (M.submatrix h h).det = chi (boxes j) M := by
    rw [det_of_isUpperTriangular hM]
    have hp (i : Fin d) : M i i ^ boxes j i = if i ≤ j then M i i else 1 := by
      unfold boxes; split <;> simp
    simp only [chi,hp,← prod_filter]
    refine prod_bij (fun i _ => h i) (fun i _ => mem_filter.mpr ⟨mem_univ _,initial_le j i⟩)
      (fun _ _ _ _ e => Fin.ext (congrArg (@Fin.val d) e)) ?_ (fun _ _ => rfl)
    intro i hi
    exact ⟨⟨i.val,Nat.lt_succ_of_le (mem_filter.mp hi).2⟩,mem_univ _,Fin.ext rfl⟩
  funext x
  have he : M.submatrix x h = (1 : Mat d).submatrix x h * M.submatrix h h := by
    ext a b
    simp only [mul_apply,submatrix_apply]
    by_cases ha : x a ≤ j
    · let l : Fin k := ⟨(x a).val,Nat.lt_succ_of_le ha⟩
      have hl : h l = x a := Fin.ext rfl
      rw [sum_eq_single_of_mem l (mem_univ _)]
      · rw [hl,Matrix.one_apply_eq,one_mul]
      intro i _ hi
      rw [Matrix.one_apply_ne (show x a ≠ h i from fun g =>
        hi (Fin.ext (congrArg (@Fin.val d) (g.symm.trans hl)))),zero_mul]
    rw [ht _ _ ((initial_le j b).trans_lt (lt_of_not_ge ha))]
    symm
    exact sum_eq_zero fun i _ => by rw [Matrix.one_apply_ne (show x a ≠ h i from
      fun g => ha (g ▸ initial_le j i)),zero_mul]
  have hs : (power (Fin k) M *ᵥ alt j) x = (M.submatrix x h).det := by
    let F := (detRowAlternating (R := ℚ) (n := Fin k)).toMultilinearMap
    have hF : (M.submatrix x h).det =
        F (fun i => ∑ a : Fin d, M (x i) a • (fun b => (1 : Mat d) a (h b))) := by
      change F _ = _
      congr 1
      funext i b
      simp [Matrix.one_apply]
    rw [hF,F.map_sum (α := fun _ => Fin d) (fun i a => M (x i) a •
      (fun b => (1 : Mat d) a (h b)))]
    refine sum_congr rfl fun y _ => ?_
    rw [F.map_smul_univ (fun i => M (x i) (y i)) (fun i b => (1 : Mat d) (y i) (h b))]
    rfl
  rw [hs,he,det_mul,hdet,mul_comm]
  rfl

theorem alt_start (j : Fin d) : alt j (initial j) = 1 := by
  have hi : Function.Injective (initial j) := Fin.castLE_injective _
  rw [alt,submatrix_one _ hi,det_one]

theorem alt_support (j : Fin d) (x : W d (j.val+1)) (i : Fin (j.val+1)) (hi : j < x i) :
    alt j x = 0 := by
  apply det_eq_zero_of_row_eq_zero i
  intro b
  exact Matrix.one_apply_ne ((initial_le j b).trans_lt hi).ne'


theorem boxes_sum (j : Fin d) : ∑ i, boxes j i = j.val + 1 := by
  have he : univ.filter (fun i => i ≤ j) = Iic j := by ext; simp
  rw [show ∑ i, boxes j i = #(univ.filter (fun i => i ≤ j)) by simp only [boxes,card_filter],he]
  exact Fin.card_Iic j

theorem column_extension (a : Label d N) (j : Fin d)
    (hp : 0 < a.val j) (hr : ∀ t, j < t → a.val t < a.val j)
    (ih : ∀ m < N, ∀ b : Label d m, ∃ v ∈ high m b.val, v ≠ 0) :
    ∃ v ∈ high N a.val, ∃ x, v x ≠ 0 ∧ ∃ i : Fin N, x i = j ∧
      ∀ y : W d N, j < y i → v y = 0 := by
  let b := a.val - boxes j
  have he : boxes j + b = a.val := by
    funext i
    simp only [b,Pi.add_apply,Pi.sub_apply,boxes]
    split
    · rename_i hi; have := a.property.1 hi; omega
    · omega
  have ha : Antitone b := by
    intro i t hit
    have hh := a.property.1 hit
    simp only [b,Pi.sub_apply,boxes]
    by_cases ht : t ≤ j
    · rw [ite_eq_left ht,ite_eq_left (hit.trans ht)]; omega
    rw [ite_eq_right ht]
    split
    · rename_i hi; have := hr t (lt_of_not_ge ht); have := a.property.1 hi; omega
    omega
  let m := ∑ i, b i
  have hs : j.val+1 + m = N := by
    have h := a.property.2
    rw [← he] at h
    simpa only [Pi.add_apply,sum_add_distrib,boxes_sum] using h
  obtain ⟨v,hv,hne⟩ := ih m (by omega) ⟨b,ha,rfl⟩
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hne
  suffices ∀ n : ℕ, j.val+1 + m = n →
      ∃ u ∈ high n a.val, ∃ y, u y ≠ 0 ∧ ∃ i : Fin n, y i = j ∧
        ∀ z : W d n, j < z i → u z = 0 from this N hs
  rintro _ rfl
  refine ⟨concat (alt j) v,he ▸ high_concat (high_alt j) (show v ∈ high m b from hv),
    Fin.append (initial j) x,?_,Fin.castAdd m (Fin.last j.val),?_,?_⟩
  · rw [concat_append,alt_start,one_mul]; exact hx
  · rw [Fin.append_left]; rfl
  · intro y hy
    exact mul_eq_zero_of_left (alt_support j (y ∘ Fin.castAdd m) _ hy) _

theorem high_exists (N : ℕ) (a : Label d N) : ∃ v ∈ high N a.val, v ≠ 0 := by
  classical
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases hn : N = 0
    · subst N
      have ha (i) : a.val i = 0 := Nat.eq_zero_of_le_zero
        ((single_le_sum (f := a.val) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans_eq a.property.2)
      refine ⟨fun _ => 1,?_,fun h => one_ne_zero (congrFun h Fin.elim0)⟩
      intro M _ _
      funext x
      simp [Matrix.mulVec,dotProduct,power,chi,ha]
    let s := univ.filter fun i => 0 < a.val i
    have hs : s.Nonempty := by
      by_contra! h
      apply hn
      rw [← a.property.2]
      refine sum_eq_zero fun i _ => Nat.eq_zero_of_not_pos (fun hp => ?_)
      have hm : i ∈ s := mem_filter.mpr ⟨mem_univ i,hp⟩
      rw [h] at hm
      exact notMem_empty _ hm
    let j := s.max' hs
    have hp := (mem_filter.mp (s.max'_mem hs)).2
    have hr (t) (ht : j < t) : a.val t < a.val j := by
      have hz : ¬ 0 < a.val t := fun h => ht.not_ge (s.le_max' t (mem_filter.mpr ⟨mem_univ t,h⟩))
      exact lt_of_le_of_lt (Nat.le_of_not_lt hz) hp
    obtain ⟨v,hv,x,hx,_⟩ := column_extension a j hp hr ih
    exact ⟨v,hv,fun h => hx (congrFun h x)⟩

end OsculatingCongruences.Schur.Word
