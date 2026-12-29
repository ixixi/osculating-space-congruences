module
public import OsculatingCongruences.JetChart
public import OsculatingCongruences.Witness
public import OsculatingCongruences.GeneralBlocks
public import OsculatingCongruences.JetHook

/-! The separation result on word matrices, with precise rational block inputs. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Jet
open Matrix Witness Rect Chart

variable {A B E I α : Type} {n k T K : ℕ}

theorem reindexed_model (e : A ≃ Row n) (E : Type) :
    model ((standard n E).submatrix e id) ((center n E).submatrix e id) := by
  intro D
  obtain ⟨g,v,hv,he⟩ := standard_model n E (D.submatrix e.symm id)
  exact ⟨g,v,hv,fun i j => by simpa using he (e i) j⟩

theorem represented [Fintype I] {Z : Matrix A B (Poly α)} {U : Matrix A B ℚ}
    (hz : model Z U) {Y : Matrix (I → A) (I → B) ℚ} (hy : Y ∈ jet I U k) :
    ∃ y : Functional α, OrderLE k y ∧ Y = represent I Z y := by
  induction hy using Submodule.span_induction with
  | mem Y hy =>
    obtain ⟨l, hl, D, rfl⟩ := hy
    obtain ⟨y, hy, he⟩ := directional (I := I) _ U D hz hl
    exact ⟨y,hy,Matrix.ext fun i j => (he i j).symm⟩
  | zero => exact ⟨0,fun _ _ => rfl,Matrix.ext fun _ _ => rfl⟩
  | add X Y _ _ hx hy =>
    obtain ⟨x,hx,rfl⟩ := hx
    obtain ⟨y,hy,rfl⟩ := hy
    exact ⟨x+y,fun s hs => by simp [hx s hs,hy s hs],Matrix.ext fun _ _ => rfl⟩
  | smul c X _ hx =>
    obtain ⟨x,hx,rfl⟩ := hx
    exact ⟨c • x,fun s hs => by simp [hx s hs],Matrix.ext fun _ _ => rfl⟩

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- Embed the column space into a larger one without choosing a basis of the kernel. -/
theorem pad (e : A ≃ Row n) {M : Matrix A B ℚ} (hm : M.rank = Fintype.card A) :
    ∃ (U : Matrix B (Row n ⊕ B) ℚ) (V : Matrix (Row n ⊕ B) B ℚ),
      M * U = (center n B).submatrix e id ∧ U * V = 1 := by
  obtain ⟨P, hp⟩ := mulVec_surjective_iff_exists_right_inverse.mp
    (mulVec_surjective_iff_rank_eq_card.mpr hm)
  let U : Matrix B (Row n ⊕ B) ℚ := of fun i j =>
    Sum.elim (fun a => P i (e.symm a)) (fun b => ((1 : Matrix B B ℚ) - P*M) i b) j
  let V : Matrix (Row n ⊕ B) B ℚ := of fun i j =>
    Sum.elim (fun a => M (e.symm a) j) (fun b => (1 : Matrix B B ℚ) b j) i
  refine ⟨U,V,?_,?_⟩
  · ext i j
    rcases j with j|j
    · change (M*P) i (e.symm j) = if j = e i then 1 else 0
      rw [hp]
      simp [Matrix.one_apply, Equiv.eq_symm_apply, eq_comm]
    · change (M*((1 : Matrix B B ℚ) - P*M)) i j = 0
      rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hp, Matrix.one_mul, sub_self]
      rfl
  · ext i j
    simp only [mul_apply, Fintype.sum_sum_type, U, V, of_apply, Sum.elim_inl, Sum.elim_inr]
    rw [Equiv.sum_comp e.symm (fun a => P i a * M a j)]
    change (P*M) i j + (((1 : Matrix B B ℚ) - P*M)*(1 : Matrix B B ℚ)) i j = _
    rw [Matrix.mul_one, ← Matrix.add_apply, add_sub_cancel]

variable [Fintype I] [DecidableEq I]

theorem transfer (e : A ≃ Row n) {M : Matrix A B ℚ} (hm : M.rank = Fintype.card A)
    (h : ∀ Y ∈ jet I ((center n B).submatrix e id) k, Y ∈ lowSpan Orbit T → Y = 0)
    (Y) (hy : Y ∈ jet I M k) (hl : Y ∈ lowSpan Orbit T) : Y = 0 := by
  obtain ⟨U,V,hu,hv⟩ := pad e hm
  have h' := jet_mul U hy
  rw [hu] at h'
  have hz := h _ h' (low_mul _ hl)
  have hw := congrArg (fun C => C * power I V) hz
  simpa only [Matrix.mul_assoc, ← power_mul, hv, power_one, Matrix.mul_one, Matrix.zero_mul] using hw

/-- Coefficient of an extracted rational block against a specified linear form. -/
def pairingBlock {w : ℕ} (c V : Matrix (Fin w) (Fin w) ℚ) : ℚ :=
  ∑ i, ∑ j, c i j * V i j

/-- A finite representation input. The support rule is independent of the threshold. -/
structure Tests (I A B : Type) [Fintype I] [DecidableEq I] [Fintype A] [Fintype B]
    (n : ℕ) where
  rows : A ≃ Row n
  c : ℕ
  free : List (Fin (n+1))
  mid : List (Fin (n+1))
  split : SplitBlocks (Orbit (I := I) (A := A) (B := Row n ⊕ B))
  support : Fin split.count → Prop
  expand : ∀ p, (frame B c free mid).Test p →
    ∃ w : (a : Fin split.count) → Matrix (Fin (split.width a)) (Fin (split.width a)) ℚ,
      (∀ a, w a ≠ 0 → support a) ∧
      ∀ y : Functional (Letter n B), OrderLE (free.length + mid.length) y →
        y p = ∑ a, pairingBlock (w a)
          (split.left a * represent I ((standard n B).submatrix rows id) y * split.right a)

def Tests.capacity (F : Tests I A B n) : ℕ := F.free.length + F.mid.length
def Tests.gap (F : Tests I A B n) : Prop :=
  ((n+2)^2-1) * (F.mid.length-1) ≤ F.free.length
def Tests.high (F : Tests I A B n) (T : ℕ) : Prop :=
  ∀ a, F.support a → T < F.split.width a

omit [DecidableEq A] [DecidableEq B] in
theorem Tests.standard_zero (F : Tests I A B n) (hg : F.gap) (ht : F.high T)
    (Y) (hy : Y ∈ jet I ((center n B).submatrix F.rows id) F.capacity)
    (hl : Y ∈ lowSpan Orbit T) : Y = 0 := by
  obtain ⟨y,ho,rfl⟩ := represented (reindexed_model F.rows B) hy
  have hz : y = 0 := by
    apply Rect.separate (c := F.c) (free := F.free) (mid := F.mid) hg le_rfl ho
    intro p hp
    obtain ⟨w, hw, hex⟩ := F.expand p hp
    rw [hex y ho]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases ha : w a = 0
    · simp [pairingBlock, ha]
    · rw [F.split.high_zero hl a (ht a (hw a ha))]
      simp [pairingBlock]
  rw [hz]
  exact Matrix.ext fun _ _ => rfl

theorem Tests.intersection (F : Tests I A B n) (hg : F.gap) (ht : F.high T)
    {M : Matrix A B ℚ} (hm : M.rank = Fintype.card A) (hk : k ≤ F.capacity)
    (Y) (hy : Y ∈ jet I M k) (hl : Y ∈ lowSpan Orbit T) : Y = 0 :=
  transfer F.rows hm (F.standard_zero hg ht) Y (jet_mono _ _ hk hy) hl

theorem Tests.outside (F : Tests I A B n) (hg : F.gap) (ht : F.high T)
    {M : Matrix A B ℚ} (hm : M.rank = Fintype.card A) :
    power I M ∉ lowSpan Orbit T := by
  intro h
  have hz := F.intersection hg ht hm le_rfl _ (power_mem I M _) h
  have hr := power_full I hm
  rw [hz, Matrix.rank_zero] at hr
  let : Nonempty A := ⟨F.rows.symm 0⟩
  exact (Fintype.card_pos_iff.mpr (show Nonempty (I → A) from inferInstance)).ne hr

theorem Tests.bounded (F : Tests I A B n) (hg : F.gap) (ht : F.high T)
    {M : Matrix A B ℚ} (hm : M.rank = Fintype.card A) (hk : k ≤ F.capacity) :
    BoundedRatio Orbit T (jet I M k) := by
  apply bounded_of_intersection (jet_fixed I M k)
  intro Y hy hl
  rw [F.intersection hg ht hm hk Y hy hl, Matrix.rank_zero]
  exact Nat.zero_le _

theorem Tests.cutoff (F : Tests I A B n) (hg : F.gap) (ht : F.high T)
    {M : Matrix A B ℚ} (hm : M.rank = Fintype.card A)
    (S : SplitBlocks (Orbit (I := I) (A := A) (B := B)))
    (bad : ∃ V ∈ jet I (1 : Matrix A A ℚ) (F.capacity+1), V ∈ lowSpan Orbit T ∧ T < V.rank) :
    BoundedRatio Orbit T (jet I M k) ↔ k ≤ F.capacity := by
  refine ⟨fun h => le_of_not_gt fun hk => ?_, F.bounded hg ht hm⟩
  exact unbounded hm (F.outside hg ht hm) (S.localSpan T) bad hk h

end OsculatingCongruences.Jet
