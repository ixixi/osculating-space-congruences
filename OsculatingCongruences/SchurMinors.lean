module
public import OsculatingCongruences.SchurLeading

/-! Row expansion of an exterior coefficient and the lower-triangular filtration. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Schur
open Matrix Finset Jet Jet.Multi Jet.Rect Representation Witness
variable {A B : Type} [Fintype A] [Fintype B] {n k : ℕ}
  {e : A ≃ Row n} {v : ShapeIndex n} {F : Flag n A} {p : Multi.Fun A B}

theorem seed_trivial (h : Seed e B F v p) (hz : v 0 = 0) : p = 1 := by
  induction h with
  | one => rfl
  | major => contradiction
  | minor => simp [strip] at hz
  | mul _ _ ih jh =>
    rw [Pi.add_apply,Nat.add_eq_zero_iff] at hz
    rw [ih hz.1,jh hz.2,one_mul]

theorem seed_strip {r : Height n} (h : Seed e B F v p) (hz : v = strip r) :
    ∃ V, p = minor F r V := by
  induction h with
  | one => simpa [strip] using congrFun hz 0
  | major =>
    have h := congrFun hz (tailRow n)
    simp [tailRow,strip] at h
    omega
  | minor s V =>
    have h1 := congrFun hz r.castSucc
    have h2 := congrFun hz s.castSucc
    simp [strip] at h1 h2
    have : s = r := Fin.ext (by omega)
    subst r
    exact ⟨V,rfl⟩
  | @mul u v p q hp hq ih jh =>
    have h := congrFun hz 0
    simp [strip] at h
    by_cases hu : u 0 = 0
    · rw [seed_trivial hp hu,one_mul]
      have : u = 0 := funext fun i => Nat.eq_zero_of_le_zero
        ((seed_anti hp (Fin.zero_le i)).trans_eq hu)
      exact jh (by simpa [this] using hz)
    · have hv : v 0 = 0 := by omega
      rw [seed_trivial hq hv,mul_one]
      have : v = 0 := funext fun i => Nat.eq_zero_of_le_zero
        ((seed_anti hq (Fin.zero_le i)).trans_eq hv)
      exact ih (by simpa [this] using hz)

def exterior (U : Fin k → A → ℚ) (V : Fin k → B → ℚ) : Multi.Fun A B :=
  fun X => (Matrix.of fun i j => U i ⬝ᵥ (X *ᵥ V j)).det

def coordinate (ρ : Fin k → A) (V : Fin k → B → ℚ) : Multi.Fun A B :=
  fun X => (Matrix.of fun i j => (X *ᵥ V j) (ρ i)).det

omit [Fintype A] in
theorem repeated {ρ : Fin k → A} (h : ¬Function.Injective ρ) (V : Fin k → B → ℚ) :
    coordinate ρ V = 0 := by
  unfold Function.Injective at h
  push Not at h
  obtain ⟨i,j,he,hn⟩ := h
  funext X
  apply det_zero_of_row_eq hn
  funext l
  simp [he]

theorem exterior_sum (U : Fin k → A → ℚ) (V : Fin k → B → ℚ) :
    exterior U V = ∑ ρ : Fin k → A, (∏ i, U i (ρ i)) • coordinate ρ V := by
  funext X
  let f := (detRowAlternating (R := ℚ) (n := Fin k)).toMultilinearMap
  have h : exterior U V X = f (fun i => ∑ a : A, U i a • (fun j => (X *ᵥ V j) a)) := by
    unfold exterior
    change f _ = _
    congr 1
    funext i j
    simp [dotProduct]
  rw [h,f.map_sum (α := fun _ => A) (fun i a => U i a • (fun j => (X *ᵥ V j) a)),
    Finset.sum_apply]
  refine sum_congr rfl fun ρ _ => ?_
  exact f.map_smul_univ (fun i => U i (ρ i)) (fun i j => (X *ᵥ V j) (ρ i))

def mark (I : Finset (Row n)) (i : Row n) := if i ∈ I then 1 else (0 : ℕ)

def indices (e : A ≃ Row n) (ρ : Fin k → A) := univ.image (e ∘ ρ)

def level (e : A ≃ Row n) (ρ : Fin k → A) := ∑ i, (e (ρ i)).val

def Vertical (k : ℕ) (v w : ShapeIndex n) : Prop :=
  ∃ I : Finset (Row n), #I = k ∧ w = v + mark I

omit [Fintype A] in
theorem vertical (e : A ≃ Row n) {ρ : Fin k → A} (h : Function.Injective ρ) :
    Vertical k v (v + mark (indices e ρ)) :=
  ⟨_,(card_image_of_injective _ (e.injective.comp h)).trans (by simp),rfl⟩

omit [Fintype A] in
theorem character_mark (e : A ≃ Row n) {ρ : Fin k → A} (h : Function.Injective ρ)
    (L : Matrix A A ℚ) :
    character e (v + mark (indices e ρ)) L = character e v L * ∏ i, L (ρ i) (ρ i) := by
  have he (a : ℚ) (i : Row n) : a ^ mark (indices e ρ) i =
      if i ∈ indices e ρ then a else 1 := by unfold mark; split <;> simp
  simp only [character,Pi.add_apply,pow_add,prod_mul_distrib,he,← prod_filter]
  rw [show univ.filter (fun i => i ∈ indices e ρ) = indices e ρ by ext; simp,
    indices,prod_image (e.injective.comp h).injOn]
  simp

omit [Fintype A] in
theorem level_lt {ρ σ : Fin k → A} {L : Matrix A A ℚ} (h : lower e L) (hs : σ ≠ ρ)
    (hc : (∏ i, L (ρ i) (σ i)) ≠ 0) : level e σ < level e ρ := by
  have hi (i) : e (σ i) ≤ e (ρ i) := le_of_not_gt (fun hh =>
    hc (prod_eq_zero (mem_univ i) (h _ _ hh)))
  obtain ⟨i,hh⟩ := Function.ne_iff.mp hs
  exact sum_lt_sum (fun i _ => (hi i : (e (σ i)).val ≤ (e (ρ i)).val))
    ⟨i,mem_univ _,lt_of_le_of_ne (hi i) (fun he => hh (e.injective (Fin.ext he)))⟩

variable [DecidableEq A] [DecidableEq B]

omit [DecidableEq B] in
theorem coordinate_real (ρ : Fin k → A) (V : Fin k → B → ℚ) :
    Realized k (coordinate ρ V) := by
  unfold coordinate
  simpa only [single_dotProduct,one_mul] using
    real_det (fun i => Pi.single (ρ i) (1:ℚ)) V

omit [DecidableEq A] in
theorem coordinate_translate (ρ : Fin k → A) (V : Fin k → B → ℚ) (L : Matrix A A ℚ) :
    translate L 1 (coordinate ρ V) = ∑ σ : Fin k → A, (∏ i, L (ρ i) (σ i)) • coordinate σ V := by
  rw [← exterior_sum (fun i => L (ρ i)) V]
  funext X
  simp only [translate,coordinate,exterior,Matrix.mul_one,← mulVec_mulVec]
  rfl

theorem coordinate_step (hv : Seed e B (standardFlag e) v p) (V : Fin k → B → ℚ)
    {L : Matrix A A ℚ} (hl : lower e L) {ρ : Fin k → A} (hρ : Function.Injective ρ)
    (W : Submodule ℚ (Multi.Fun A B))
    (ih : ∀ σ, level e σ < level e ρ → coordinate σ V * p ∈ W) :
    translate L 1 (coordinate ρ V * p) -
      character e (v + mark (indices e ρ)) L • (coordinate ρ V * p) ∈ W := by
  let f (σ : Fin k → A) := (∏ i, L (ρ i) (σ i)) • coordinate σ V
  change translate L 1 (coordinate ρ V) * translate L 1 p - _ ∈ _
  rw [coordinate_translate,seed_character hl hv,character_mark e hρ]
  change (∑ σ, f σ) * _ - _ ∈ _
  rw [← add_sum_erase _ _ (mem_univ ρ),add_mul]
  have he : f ρ * (character e v L • p) =
      (character e v L * ∏ i, L (ρ i) (ρ i)) • (coordinate ρ V * p) := by
    funext X
    simp [f,mul_mul_mul_comm,mul_comm]
  rw [he,add_sub_cancel_left,sum_mul]
  refine W.sum_mem (fun σ hσ => ?_)
  by_cases hz : (∏ i, L (ρ i) (σ i)) = 0
  · rw [show f σ = 0 by simp [f,hz],zero_mul]; exact W.zero_mem
  unfold f
  rw [smul_mul_assoc,mul_smul_comm]
  exact W.smul_mem _ (W.smul_mem _ (ih _ (level_lt hl (mem_erase.mp hσ).1 hz)))

end OsculatingCongruences.Schur
