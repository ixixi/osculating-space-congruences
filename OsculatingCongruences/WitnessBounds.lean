module

public import OsculatingCongruences.JetCutoff
public import OsculatingCongruences.ManyGrowth

/-! Quantitative ranks on full word matrices and an explicit count of words. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences

namespace Many
open Finset

/-- The last distinguished letter occurs exactly u times more than the first. -/
abbrev Excess (I : Type) [Fintype I] {A : Type} [DecidableEq A] (first last : A) (u : ℕ) :=
  {w : I → A // Fintype.card {i // w i = last} = Fintype.card {i // w i = first} + u}

abbrev DifferenceWords (D I : Type) [Fintype I] [DecidableEq D] (u : ℕ) :=
  Excess I (none : Letter D) (some none) u

variable {D I : Type} [DecidableEq D] [Fintype I] {u : ℕ}

/-- Erase both active letters, retaining the middle letters. -/
def middleTag (w : Words D I) : I → Option D := fun i => (w i).join

def firstPositions (w : Words D I) := univ.filter (fun i => w i = none)

omit [DecidableEq D] in
theorem first_count (w : Words D I) :
    (firstPositions w).card = Fintype.card {i // w i = none} :=
  (Fintype.card_subtype _).symm

variable [DecidableEq I]

theorem tag_active (w : Words D I) :
    firstPositions w ⊆ active (middleTag w) ∧
      (active (middleTag w)).card =
        Fintype.card {i // w i = none} + Fintype.card {i // w i = some none} := by
  have he : active (middleTag w) =
      firstPositions w ∪ univ.filter (fun i => w i = some none) := by
    ext i
    rw [active,mem_filter]
    simp only [middleTag, firstPositions, mem_filter, mem_univ, true_and, mem_union]
    rcases w i with _ | (_|d) <;> simp
  have hd : Disjoint (firstPositions w) (univ.filter (fun i => w i = some none)) := by
    rw [disjoint_left]
    intro i hi hj
    simp [firstPositions] at hi
    simp [hi] at hj
  rw [he, card_union_of_disjoint hd, first_count, ← Fintype.card_subtype]
  exact ⟨subset_union_left,rfl⟩

theorem recover_input (x : Weight D I u) :
    middleTag (inputWord x) = x.val.1 ∧ firstPositions (inputWord x) = x.val.2 := by
  constructor
  · funext i
    by_cases hi : i ∈ x.val.2
    · have ha := (mem_filter.mp (x.property.1 hi)).2
      simp [middleTag,inputWord,hi,ha]
    · simp [middleTag,inputWord,hi]
  · ext i
    by_cases hi : i ∈ x.val.2 <;> simp [firstPositions,inputWord,hi]

theorem input_excess (x : Weight D I u) :
    Fintype.card {i // inputWord x i = some none} =
      Fintype.card {i // inputWord x i = none} + u := by
  have he := (tag_active (inputWord x)).2
  have hf := first_count (inputWord x)
  obtain ⟨hg,hs⟩ := recover_input x
  rw [hg,x.property.2] at he
  rw [hs] at hf
  omega

def encodeWord (w : DifferenceWords D I u) : Weight D I u :=
  ⟨(middleTag w.val,firstPositions w.val), (tag_active w.val).1, by
    rw [(tag_active w.val).2, w.property, first_count]
    omega⟩

theorem encodeWord_inputWord (x : Weight D I u) :
    encodeWord ⟨inputWord x,input_excess x⟩ = x :=
  Subtype.ext (Prod.ext (recover_input x).1 (recover_input x).2)

theorem inputWord_encodeWord (w : DifferenceWords D I u) : inputWord (encodeWord w) = w.val := by
  funext i
  simp only [inputWord,encodeWord,middleTag,firstPositions,mem_filter,mem_univ,true_and]
  cases w.val i <;> simp

/-- The compression uses all words of the prescribed excess, with no repetitions. -/
def inputWordEquiv (D I : Type) [DecidableEq D] [Fintype I] [DecidableEq I] (u : ℕ) :
    Weight D I u ≃ DifferenceWords D I u where
  toFun x := ⟨inputWord x,input_excess x⟩
  invFun := encodeWord
  left_inv := encodeWord_inputWord
  right_inv w := Subtype.ext (inputWord_encodeWord w)

theorem weight_card (D I : Type) [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I] (u : ℕ) :
    Fintype.card (Weight D I u) = Fintype.card (DifferenceWords D I u) :=
  Fintype.card_congr (inputWordEquiv D I u)

/-- Relabelling the alphabet preserves the two counts separately. -/
def excessEquiv (I : Type) [Fintype I] {A B : Type} [DecidableEq A] [DecidableEq B]
    (e : A ≃ B) (a b : A) (u : ℕ) : Excess I a b u ≃ Excess I (e a) (e b) u where
  toFun w := ⟨e ∘ w.val, by
    simpa only [Fintype.card_subtype,Function.comp_apply,Equiv.apply_eq_iff_eq] using w.property⟩
  invFun w := ⟨e.symm ∘ w.val, by
    simpa only [Fintype.card_subtype,Function.comp_apply,Equiv.symm_apply_eq] using w.property⟩
  left_inv w := Subtype.ext (funext fun i => e.symm_apply_apply (w.val i))
  right_inv w := Subtype.ext (funext fun i => e.apply_symm_apply (w.val i))

theorem weight_card_of_equiv [Fintype D] (I : Type) [Fintype I] [DecidableEq I]
    {A : Type} [Fintype A] [DecidableEq A] (e : Letter D ≃ A) {first last : A}
    (hf : e none = first) (hl : e (some none) = last) (u : ℕ) :
    Fintype.card (Weight D I u) = Fintype.card (Excess I first last u) := by
  subst first last
  exact Fintype.card_congr ((inputWordEquiv D I u).trans (excessEquiv I e _ _ u))

theorem inputWord_injective (D I : Type) [DecidableEq D] [Fintype I] [DecidableEq I] (u : ℕ) :
    Function.Injective (inputWord (D := D) (I := I) (u := u)) :=
  fun _ _ h => (inputWordEquiv D I u).injective (Subtype.ext h)

theorem output_eq_swap (x : Weight D I u) (i : I) :
    outputWord x i = Equiv.swap none (some none) (inputWord x i) := by
  by_cases hi : i ∈ x.val.2
  · have ha := (mem_filter.mp (x.property.1 hi)).2
    simp [outputWord,inputWord,hi,ha]
  · cases h : x.val.1 i with
    | none => simp [outputWord,inputWord,hi,h]
    | some d => simp [outputWord,inputWord,hi,h,Equiv.swap_apply_def]

theorem outputWord_injective (D I : Type) [DecidableEq D] [Fintype I] [DecidableEq I] (u : ℕ) :
    Function.Injective (outputWord (D := D) (I := I) (u := u)) := by
  intro x y h
  apply inputWord_injective D I u
  funext i
  exact (Equiv.swap none (some none)).injective
    ((output_eq_swap x i).symm.trans ((congrFun h i).trans (output_eq_swap y i)))

theorem compression_words (D I : Type) [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
    (u : ℕ) :
    (kernel (active (D := D) (I := I)) u).rank = Fintype.card (DifferenceWords D I u) ∧
    ∀ x y : Weight D I u, curve D I (outputWord x) (inputWord y) =
      Polynomial.C (kernel active u x y) * Polynomial.X^u :=
  ⟨(kernel_rank _ _).trans (weight_card D I u),curve_entry⟩

theorem term_rank_words (D I : Type) [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
    (u : ℕ) : Fintype.card (DifferenceWords D I u) ≤ (term D I u).rank := by
  rw [← weight_card]
  exact term_rank D I u

theorem blend_rank_words (D I : Type) [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
    {n : ℕ} (hn : u ≤ n) :
    Fintype.card (DifferenceWords D I u) ≤ (blend D I n u).rank := by
  rw [← weight_card]
  exact blend_rank D I hn

theorem word_bound_words {E : Type} [Fintype E] [DecidableEq E] {a b c K M : ℕ}
    (p : E → ℕ) (hs : a+b+c + ∑ i, p i = Fintype.card I) (hk : a = c+K)
    (hm : a+1 ≤ M*b) (hb : 144*M*M ≤ b-1) (hc : 144*M*M ≤ c) :
    Nat.multinomial univ (histogram a b c p) ≤
      Fintype.card (DifferenceWords (Option E) I (K+1)) := by
  rw [← weight_card]
  exact word_bound p hs hk hm hb hc

end Many

namespace Two
open Finset Witness

variable {N m T : ℕ}

/-- The first block below m gives this rank contribution to the whole matrix. -/
theorem mixed_rank_lower (e : Coordinates N) (hpos : 0 < m) (hm : 2*m ≤ N) :
    (N-2*m+2) * mult N (m-1) ≤ (mixed N (N-2*m+1)).rank := by
  let p : Shape N := ⟨m-1, by omega⟩
  rw [mixed_eq e, e.rankSum]
  apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ p))
  change _ ≤ (symMixed (N-2*(m-1)) (N-2*m+1)).rank * mult N (m-1)
  rw [show N-2*(m-1) = N-2*m+2 by omega]
  exact Nat.mul_le_mul_right _ (symMixed_rank (r := N-2*m+2) (by omega))

theorem mixed_rank_chain (e : Coordinates N) (hpos : 0 < m) (hm : 2*m ≤ N)
    (ht : T < mult N m) :
    T < (N-2*m+2) * mult N (m-1) ∧
    (N-2*m+2) * mult N (m-1) ≤ (mixed N (N-2*m+1)).rank := by
  refine ⟨?_,mixed_rank_lower e hpos hm⟩
  cases m with
  | zero => omega
  | succ h =>
    rw [Nat.add_sub_cancel]
    exact ht.trans_le ((mult_bound hm).trans (Nat.mul_le_mul_right _ (by omega)))

/-- The explicit mixed coefficient, with both memberships and the quantitative rank bound. -/
theorem mixed_quantitative (e : Coordinates N) (hf : ∀ p a b, Fixed Orbit (e.unit p a b))
    (hpos : 0 < m) (hm : 2*m ≤ N) (ht : T < mult N m)
    (he : ∀ i : ℕ, i < m → mult N i ≤ T) :
    mixed N (N-2*m+1) ∈ jet (Fin N) (1 : Matrix (Fin 2) (Fin 2) ℚ) (N-2*m+1) ∧
    mixed N (N-2*m+1) ∈ lowSpan Orbit T ∧
    T < (N-2*m+2) * mult N (m-1) ∧
    (N-2*m+2) * mult N (m-1) ≤ (mixed N (N-2*m+1)).rank := by
  refine ⟨mixed_mem _ ?_, mixed_low e _ ?_ he hm, mixed_rank_chain e hpos hm ht⟩
  · intro E
    have h : directional N (N-2*m+1) E =
        layer (Fin N) (1 : Matrix (Fin 2) (Fin 2) ℚ) (Matrix.of E) (N-2*m+1) := by
      ext x y
      simp [directional, layer, power, pencil, Matrix.one_apply]
    rw [h]
    exact layer_mem _ _ _ le_rfl
  · intro p a b hr
    exact Submodule.subset_span ⟨hf _ _ _,hr⟩

end Two

namespace Witness
open Many

variable {I D Γ : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Fintype Γ]
  {K T : ℕ}

/-- Both memberships and the word-count rank estimate need no comparison with T. -/
theorem term_quantitative (e : Expansion D I (lowSpan Orbit T) T K Γ) :
    term D I (K+1) ∈ jet I (1 : Matrix (Letter D) (Letter D) ℚ) (K+1) ∧
    term D I (K+1) ∈ lowSpan Orbit T ∧
    Fintype.card (DifferenceWords D I (K+1)) ≤ (term D I (K+1)).rank := by
  refine ⟨?_,?_,term_rank_words D I _⟩
  · rw [term_layer]
    exact layer_mem _ _ _ le_rfl
  · rw [← blend_eq_term _ _ (le_max_left (Fintype.card I) K)]
    exact blend_low e (le_max_right _ _) (Nat.lt_succ_self _)

end Witness

namespace Jet
open Witness Many Hook

variable {I D B Γ : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Fintype Γ]
  {k n N K T : ℕ}

/-- The finite cutoff with the number of words as input. -/
theorem many_cutoff_words [Fintype B] [DecidableEq B] (F : Tests I (Letter D) B n)
    (hc : F.capacity = K) (hg : F.gap)
    (s : Profile (n+2) N)
    (hs : ∀ a, F.support a → s.occurs (F.split.width a))
    (ht : Real.log T < Real.log N.factorial + logHook (pairs (n+2)) s.row)
    (S : SplitBlocks (Orbit (I := I) (A := Letter D) (B := B)))
    (e : Expansion D I (lowSpan Orbit T) T K Γ)
    (hw : T < Fintype.card (DifferenceWords D I (K+1)))
    {M : Matrix (Letter D) B ℚ} (hr : M.rank = Fintype.card (Letter D)) :
    BoundedRatio Orbit T (jet I M k) ↔ k ≤ K :=
  many_cutoff F hc hg s hs ht S e (hw.trans_eq (weight_card _ _ _).symm) hr

theorem pure_failure_words (F : Tests I (Letter D) (Letter D) n)
    (hg : F.gap) (ht : F.high T)
    (S : SplitBlocks (Orbit (I := I) (A := Letter D) (B := Letter D)))
    (e : Expansion D I (lowSpan Orbit T) T K Γ)
    (hw : T < Fintype.card (DifferenceWords D I (K+1))) :
    ¬ BoundedRatio Orbit T (pureSpace D I K) :=
  pure_failure F hg ht S e (hw.trans_eq (weight_card _ _ _).symm)

end Jet
end OsculatingCongruences
