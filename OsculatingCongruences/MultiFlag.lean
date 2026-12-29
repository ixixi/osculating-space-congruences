module
public import OsculatingCongruences.MultiChart

/-! A single rational flag separating a base point from finitely many other points. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Jet.Multi
open Matrix Rect Chart MvPolynomial

variable {n : ℕ} {E ι : Type} [Fintype E] [DecidableEq E]

theorem generic {σ : Type} {J : Type} [Fintype J] (p : J → Poly σ)
    (h : ∀ j, p j ≠ 0) : ∃ x : σ → ℚ, ∀ j, eval x (p j) ≠ 0 := by
  by_contra! hn
  apply (show (∏ j, p j) ≠ 0 from Finset.prod_ne_zero_iff.mpr (fun j _ => h j))
  apply MvPolynomial.funext
  intro x
  obtain ⟨j,hj⟩ := hn x
  rw [map_prod,map_zero]
  exact Finset.prod_eq_zero (Finset.mem_univ j) hj

abbrev Idx (n : ℕ) (E : Type) := Row n ⊕ Col n E

def paired (Y : Matrix (Row n) (Col n E) ℚ) (r : Row n → ℚ) (z : Col n E → ℚ) :=
  r ⬝ᵥ (Y *ᵥ z)

def form (Y : Matrix (Row n) (Col n E) ℚ) : Poly (Idx n E) :=
  ∑ i, X (.inl i) * ∑ j, C (Y i j) * X (.inr j)

def wedge (Y : Matrix (Row n) (Col n E) ℚ) : Poly (Idx n E) :=
  X (.inl 0) * form Y - form (center n E) * (∑ i, X (.inl i) * C (Y i (.inl 0)))

omit [DecidableEq E] in
theorem wedged (Y : Matrix (Row n) (Col n E) ℚ) (r : Row n → ℚ) (z : Col n E → ℚ) :
    eval (Sum.elim r z) (wedge Y) =
      r 0 * paired Y r z - paired (center n E) r z * (r ⬝ᵥ Y.col (.inl 0)) := by
  simp [wedge,form,paired,mulVec,dotProduct]

theorem wedge_ne {Y : Matrix (Row n) (Col n E) ℚ} (hn : ∀ c : ℚ, Y ≠ c • center n E) :
    wedge Y ≠ 0 := by
  intro hz
  have hs (r : Row n → ℚ) (j : Col n E) :
      r 0 * (r ⬝ᵥ Y.col j) = (r ⬝ᵥ (center n E).col j) * (r ⬝ᵥ Y.col (.inl 0)) := by
    have h := wedged Y r (Pi.single j 1)
    rw [hz,map_zero] at h
    simpa [paired,mulVec_single] using sub_eq_zero.mp h.symm
  have top (j : Col n E) : Y 0 j = center n E 0 j * Y 0 (.inl 0) := by
    simpa using hs (Pi.single 0 1) j
  apply hn (Y 0 (.inl 0))
  ext i j
  by_cases hi : i = 0
  · subst i
    simpa [mul_comm] using top j
  have hp (j : Col n E) := hs (Pi.single 0 1 + Pi.single i 1) j
  have hm (j : Col n E) := hs (Pi.single 0 1 - Pi.single i 1) j
  simp only [Pi.add_apply,Pi.sub_apply,Pi.single_eq_same,Pi.single_eq_of_ne (Ne.symm hi),
    add_zero,sub_zero,add_dotProduct,sub_dotProduct,single_dotProduct,one_mul,col_apply] at hp hm
  have hi' : Y i (.inl 0) = 0 := by
    have h1 := hp (.inl i)
    have h2 := hm (.inl i)
    rw [top] at h1 h2
    simp [center,hi] at h1 h2
    linarith
  have h := hp j
  rw [top,hi',add_zero] at h
  simp only [Matrix.smul_apply,smul_eq_mul]
  linarith

theorem common_pair [Fintype ι] (Y : ι → Matrix (Row n) (Col n E) ℚ)
    (hn : ∀ i (c : ℚ), Y i ≠ c • center n E) :
    ∃ (r : Row n → ℚ) (v : Col n E → ℚ), r 0 ≠ 0 ∧ v (.inl 1) ≠ 0 ∧
      paired (center n E) r v = 0 ∧ ∀ i, paired (Y i) r v ≠ 0 := by
  let p : (Bool ⊕ ι) → Poly (Idx n E) :=
    Sum.elim (fun b => if b then X (.inl 0) else X (.inr (.inl 1))) (fun i => wedge (Y i))
  obtain ⟨x,hx⟩ := generic p (by
    rintro (b|i)
    · cases b <;> exact X_ne_zero _
    · exact wedge_ne (hn i))
  let r : Row n → ℚ := x ∘ Sum.inl
  let z : Col n E → ℚ := x ∘ Sum.inr
  have hr : r 0 ≠ 0 := by simpa [p,r] using hx (.inl true)
  have hz : z (.inl 1) ≠ 0 := by simpa [p,z] using hx (.inl false)
  let v := r 0 • z - paired (center n E) r z • Pi.single (.inl 0) (1:ℚ)
  have he (M : Matrix (Row n) (Col n E) ℚ) : paired M r v = eval x (wedge M) := by
    conv_rhs => rw [show x = Sum.elim r z by ext (a|b) <;> rfl,wedged]
    simp [v,paired,mulVec_sub,mulVec_smul,mulVec_single,dotProduct_sub,dotProduct_smul]
  refine ⟨r,v,hr,by simpa [v,Pi.single_apply] using mul_ne_zero hr hz,?_,fun i => ?_⟩
  · have hc : (center n E).col (.inl 0) = Pi.single 0 1 := by
      ext i
      simp [center,Pi.single_apply,eq_comm]
    simp [v,paired,mulVec_sub,mulVec_smul,mulVec_single,dotProduct_sub,dotProduct_smul,hc,mul_comm]
  · rw [he]
    exact hx (.inr i)


abbrev Flag (n : ℕ) (A : Type) := Fin (n+1) → A → ℚ
abbrev Height (n : ℕ) := Fin (n+1)
abbrev Size {n : ℕ} (h : Height n) := Fin (h.val+1)
def pre (h : Height n) (i : Size h) : Fin (n+1) := Fin.castLE (Nat.succ_le_iff.mpr h.isLt) i

theorem aux_pair {v : Col n E → ℚ} {r : Row n → ℚ}
    (hr : r 0 ≠ 0) (hv : v (.inl 1) ≠ 0) (h : paired (center n E) r v = 0) :
    ∃ (F : Flag n (Row n)) (W : Fin (n+1) → Col n E → ℚ),
      F 0 = r ∧ (∀ i, paired (center n E) (F i) v = 0) ∧
      ∀ i j, paired (center n E) (F i) (W j) = if i = j then 1 else 0 := by
  let k : Fin n → Row n := fun i => i.succ.succ
  let F : Flag n (Row n) := Fin.cases r fun i =>
    Pi.single (k i) 1 - (v (.inl (k i)) / v (.inl 1)) • Pi.single 1 1
  let W : Fin (n+1) → Col n E → ℚ := Fin.cases
    (Pi.single (.inl 0) (r 0)⁻¹) fun j =>
      Pi.single (.inl (k j)) 1 - (r (k j) / r 0) • Pi.single (.inl 0) 1
  have hc (x : Col n E → ℚ) (i : Row n) : (center n E *ᵥ x) i = x (.inl i) := by
    simp [mulVec,dotProduct,center,Fintype.sum_sum_type,ite_mul]
  have hd (i : Row n) : (center n E).col (.inl i) = Pi.single i 1 := by
    ext j
    simp [center,Pi.single_apply,eq_comm]
  refine ⟨F,W,by simp [F],?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => simpa [F] using h
    | succ i =>
      simp [paired,F,sub_dotProduct,smul_dotProduct,hc,div_mul_cancel₀ _ hv]
  · intro i j
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero =>
        simp [paired,F,W,mulVec_single,hd,dotProduct_smul,hr]
      | succ j =>
        simp [paired,F,W,mulVec_sub,mulVec_smul,mulVec_single,hd,dotProduct_sub,dotProduct_smul,
          div_mul_cancel₀ _ hr,Ne.symm (Fin.succ_ne_zero j)]
    | succ i =>
      cases j using Fin.cases with
      | zero => simp [paired,F,W,sub_dotProduct,smul_dotProduct,k,center,eq_comm]
      | succ j =>
        simp [paired,F,W,sub_dotProduct,smul_dotProduct,hc,k,Pi.single_apply, show (1 : Row n) ≠ j.succ.succ by intro H; have := congrArg Fin.val H; simp at this]

theorem flag_separation [Fintype ι] (Y : ι → Matrix (Row n) (Col n E) ℚ)
    (hn : ∀ i (c : ℚ), Y i ≠ c • center n E) :
    ∃ F : Flag n (Row n), ∀ i, ∃ W : Fin (n+1) → Col n E → ℚ,
      (∀ a b, paired (center n E) (F a) (W b) = if a = b then 1 else 0) ∧
      ∀ b, paired (Y i) (F 0) (W b) = 0 := by
  obtain ⟨r,v,hr,hv,hp,h⟩ := common_pair Y hn
  obtain ⟨F,W,he,hv',hw⟩ := aux_pair hr hv hp
  refine ⟨F,fun i => ⟨fun b => W b - (paired (Y i) r (W b) / paired (Y i) r v) • v,?_,?_⟩⟩
  · intro a b
    simp only [paired,mulVec_sub,mulVec_smul,dotProduct_sub,dotProduct_smul,smul_eq_mul]
    change paired _ _ _ - _ * paired _ _ _ = _
    rw [hv',hw,mul_zero,sub_zero]
  · intro b
    rw [he]
    simp only [paired,mulVec_sub,mulVec_smul,dotProduct_sub,dotProduct_smul,smul_eq_mul]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (h i)).symm

end OsculatingCongruences.Jet.Multi
