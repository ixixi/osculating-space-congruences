module
public import OsculatingCongruences.MultiFill

/-! Interpolation and directness modulo the original low-rank span. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Jet.Multi
open Matrix Rect Chart Witness MvPolynomial

variable {A B E I ι : Type} {n c T : ℕ} [Fintype A] [Fintype B] [Fintype E]
variable [Fintype ι] [DecidableEq B] [DecidableEq E] [Fintype I] [DecidableEq I]
variable {e : A ≃ Row n} {X : ι → Matrix A B ℚ} {s : ι → ℕ}
variable {free mid : List (Height n)} {Y : ι → Mat I A B}

def Interpolates {α : Type} (Z : ι → Matrix A B (Poly α)) (s : ι → ℕ)
    (P : Fun A B → Prop) : Prop :=
  ∀ y : ι → Functional α, (∀ i, Below (s i) (y i)) →
    (∀ p u, P p → Lift Z p u → ∑ i, y i (u i) = 0) → ∀ i, y i = 0

theorem interpolate (D : ∀ i, Change e (X i) E) (hd : Distinct X)
    (hs : ∑ i, s i ≤ free.length + mid.length + 1) (hg : Gap free mid) (c : ℕ) :
    Interpolates (charts D) s (Test e c free mid) := by
  classical
  intro y hy hk a
  by_cases ha : s a = 0
  · exact Below.zero (ha ▸ hy a)
  apply triangular (k := s a - 1) (fun t ht => hy a t (by omega))
  intro t ht
  obtain ⟨p,u,hp,hu,hl,hz⟩ := simultaneous D a hd hg c hs t (by omega)
  have h := hk p u hp hu
  rw [Finset.sum_eq_single_of_mem a (Finset.mem_univ a) (fun i _ hi => hz i hi _ (hy i))] at h
  exact ⟨_,hl,h⟩

omit [Fintype ι] [Fintype A] in
theorem distributions (D : ∀ i, Change e (X i) E)
    (hy : ∀ i, Y i ∈ jet I (X i) (s i - 1)) (hz : ∀ i, s i = 0 → Y i = 0) :
    ∃ y : ι → Functional (Letter n E), (∀ i, Below (s i) (y i)) ∧
      ∀ i, Y i = represent I (charts D i) (y i) := by
  have h (i : ι) : ∃ y : Functional (Letter n E), Below (s i) y ∧
      Y i = represent I (charts D i) y := by
    by_cases hi : s i = 0
    · exact ⟨0,fun _ _ => rfl,(hz i hi).trans (Matrix.ext fun _ _ => rfl)⟩
    obtain ⟨y,ho,he⟩ := (D i).represented (hy i)
    exact ⟨y,fun _ ht => ho _ (by omega),he⟩
  choose y ho he using h
  exact ⟨y,ho,he⟩

variable [DecidableEq A]

omit [Fintype E] [DecidableEq E] in
theorem annihilate {p : Fun A B} {u : ι → P n E} {y : ι → Functional (Letter n E)}
    {Z : ι → Matrix A B (P n E)}
    (he : ∀ i, Y i = represent I (Z i) (y i)) (hl : ∑ i, Y i ∈ lowSpan Orbit T)
    (hp : High I T p) (hu : Lift Z p u) : ∑ i, y i (u i) = 0 := by
  obtain ⟨φ,hφ,hv⟩ := hp
  have h := hφ _ hl
  rw [map_sum] at h
  exact (Finset.sum_congr rfl fun i _ => by rw [he,hu.pairing φ hv y i]).trans h

theorem independent_jets (hr : ∀ i, (X i).rank = Fintype.card A) (hd : Distinct X)
    (hs : ∑ i, s i ≤ free.length + mid.length + 1) (hg : Gap free mid)
    (hp : Support I T e c free mid B) (hy : ∀ i, Y i ∈ jet I (X i) (s i - 1))
    (hz : ∀ i, s i = 0 → Y i = 0) (hl : ∑ i, Y i ∈ lowSpan Orbit T) : ∀ i, Y i = 0 := by
  let D := fun i => Classical.choice (change_exists e (hr i))
  obtain ⟨y,ho,he⟩ := distributions D hy hz
  have hw := interpolate D hd hs hg c y ho (fun p _ ht hu => annihilate he hl (hp p ht) hu)
  intro i
  rw [he,hw]
  exact Matrix.ext fun _ _ => rfl

omit [DecidableEq A] [DecidableEq B] [DecidableEq I] [Fintype A] [Fintype B] in
theorem decompose {V : Mat I A B} (h : V ∈ space I X s) :
    ∃ Y : ι → Mat I A B, (∀ i, Y i ∈ jet I (X i) (s i - 1)) ∧ ∑ i, Y i = V := by
  obtain ⟨f,hf,he⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp h
  rw [Finsupp.sum_fintype _ _ (by simp)] at he
  exact ⟨f,hf,he⟩

theorem intersection (hr : ∀ i, (X i).rank = Fintype.card A) (hd : Distinct X)
    (hs : ∑ i, s i ≤ free.length + mid.length + 1) (hg : Gap free mid)
    (hp : Support I T e c free mid B) (hpos : ∀ i, 0 < s i) :
    space I X s ⊓ lowSpan Orbit T = ⊥ := by
  rw [eq_bot_iff]
  rintro V ⟨hv,hl⟩
  obtain ⟨Y,hy,rfl⟩ := decompose hv
  exact Finset.sum_eq_zero fun i _ =>
    independent_jets hr hd hs hg hp hy (fun j hj => False.elim ((hpos j).ne' hj)) hl i

theorem bounded (hr : ∀ i, (X i).rank = Fintype.card A) (hd : Distinct X)
    (hs : ∑ i, s i ≤ free.length + mid.length + 1) (hg : Gap free mid)
    (hp : Support I T e c free mid B) (hpos : ∀ i, 0 < s i) :
    BoundedRatio Orbit T (space I X s) := by
  apply bounded_of_intersection (iSup_le fun i => jet_fixed I (X i) (s i - 1))
  intro V hv hl
  have he : V ∈ space I X s ⊓ lowSpan Orbit T := ⟨hv,hl⟩
  rw [intersection hr hd hs hg hp hpos,Submodule.mem_bot] at he
  rw [he,Matrix.rank_zero]
  exact Nat.zero_le _

end OsculatingCongruences.Jet.Multi
