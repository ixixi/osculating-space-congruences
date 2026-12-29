module
public import OsculatingCongruences.MultiJet

/-! Removing a linear factor at the first order beyond interpolation. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Jet.Multi
open Matrix Rect Chart Witness MvPolynomial

variable {A B I ι α : Type} {n c T : ℕ} [Fintype A] [Fintype B] [Fintype ι]
variable [DecidableEq A] [DecidableEq B] [Fintype I] [DecidableEq I]
variable {e : A ≃ Row n} {X : ι → Matrix A B ℚ} {s : ι → ℕ}
variable {free mid : List (Height n)} {Y : ι → Mat I A B}

omit [DecidableEq A] [DecidableEq B] in
theorem prepend (a : A) (b : B) {p : Fun A B} (ht : Test e c free mid p) :
    Test e c (0 :: free) mid (fun X => X a b * p X) := by
  classical
  obtain ⟨V,F,q,r,hq,hr,rfl⟩ := ht
  have h : independent (0 : Height n) (fun X : Matrix A B ℚ => X a b) := by
    refine ⟨fun _ => Pi.single a 1,fun _ => Pi.single b 1,?_⟩
    ext M
    simp [minor,mulVec_single]
    exact (Matrix.det_fin_one (of fun _ _ => M a b)).symm
  refine ⟨V,F,q,_,hq,.cons h hr,?_⟩
  ext M
  simp only [Pi.mul_apply]
  ring

theorem prepend_linear (hp : Support I T e c (0::free) mid B)
    (f : Matrix A B ℚ →ₗ[ℚ] ℚ) {p : Fun A B} (ht : Test e c free mid p) :
    High I T (fun X => f X * p X) := by
  have h (a : A) (b : B) := hp _ (prepend a b ht)
  unfold High at h
  choose φ hφ he using h
  refine ⟨∑ i, ∑ j, f (Matrix.single i j 1) • φ i j,fun W hw => ?_,fun X => ?_⟩
  · simp [LinearMap.sum_apply,hφ _ _ W hw]
  · change _ = f X * p X
    rw [apply_matrix f]
    simp [LinearMap.sum_apply,he,Finset.sum_mul,mul_assoc]

theorem Below.lower {y : Functional α} {k : ℕ} (hy : Below k y)
    (p : Poly α) (h : 0 < k) :
    Below (k - (if constantCoeff p = 0 then 1 else 0))
      (y.comp (LinearMap.mulLeft ℚ p)) := by
  intro t ht
  have hv : Vanish t.card (mono t) := fun _ ho => ho _ le_rfl
  change y (p * mono t) = 0
  split at ht
  · rename_i hp
    exact ((Vanish.first hp).mul hv) y (fun _ hs => hy _ (by omega))
  · exact ((Vanish.zero p).mul hv) y (fun _ hs => hy _ (by omega))

omit [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B] in
theorem reduced_sum {K : ℕ} (hs : ∑ i, s i ≤ K+2) (hpos : ∀ i, 0 < s i)
    (u : ι → Poly α) {a b : ι} (hab : a ≠ b)
    (ha : constantCoeff (u a) = 0) (hb : constantCoeff (u b) = 0) :
    ∑ i, (s i - (if constantCoeff (u i) = 0 then 1 else 0)) ≤ K := by
  classical
  let w (i : ι) := if constantCoeff (u i) = 0 then 1 else 0
  have hh : (∑ i, (s i - w i)) + (∑ i, w i) = ∑ i, s i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (by
      have := hpos i
      unfold w
      split <;> omega)
  have hl : 2 ≤ ∑ i, w i := by
    calc
      2 = ∑ i ∈ ({a,b} : Finset ι), w i := by rw [Finset.sum_pair hab];simp [w,ha,hb]
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  change ∑ i, (s i - w i) ≤ K
  omega

theorem reduction (hr : ∀ i, (X i).rank = Fintype.card A) (hd : Distinct X)
    (hs : ∑ i, s i ≤ free.length + mid.length + 3) (hg : Gap free mid)
    (hp : Support I T e c (0::free) mid B) (hpos : ∀ i, 0 < s i)
    (hy : ∀ i, Y i ∈ jet I (X i) (s i - 1)) (hl : ∑ i, Y i ∈ lowSpan Orbit T)
    (f : I → Matrix A B ℚ →ₗ[ℚ] ℚ) (φ : Mat I A B →ₗ[ℚ] ℚ)
    (hφ : ∀ X, φ (power I X) = ∏ j, f j X)
    (h : ∃ a b j, a ≠ b ∧ f j (X a) = 0 ∧ f j (X b) = 0) : ∀ i, φ (Y i) = 0 := by
  obtain ⟨a,b,j,hab,ha,hb⟩ := h
  let D := fun i => Classical.choice (change_exists e (hr i))
  obtain ⟨y,ho,he⟩ := distributions D hy (fun i hi => False.elim ((hpos i).ne' hi))
  let u (l : I) (i : ι) := applyPoly (f l) (charts D i)
  have hu (l : I) : Lift (charts D) (f l) (u l) := Lift.apply_matrix _
  have hv (i : ι) : constantCoeff (u j i) = f j (X i) := by
    rw [(hu j).origin,charts,(D i).origin]
  have hr' := reduced_sum (K := free.length + mid.length + 1) hs hpos (u j) hab
    ((hv a).trans ha) ((hv b).trans hb)
  let z (i : ι) := (y i).comp (LinearMap.mulLeft ℚ (u j i))
  have hz := interpolate D hd hr' hg c z (fun i => (ho i).lower _ (hpos i))
    (fun p v ht ht' => annihilate (y := y) (Z := charts D) (u := u j * v) he hl (prepend_linear hp (f j) ht) ((hu j).mul ht'))
  have heval : Lift (charts D) (fun X => ∏ l, f l X)
      (fun i => u j i * ∏ l ∈ Finset.univ.erase j, u l i) := by
    intro i x
    change _ = ∏ l, f l ((charts D i).map (eval x))
    rw [map_mul,map_prod,Finset.mul_prod_erase _ (fun l => eval x (u l i)) (Finset.mem_univ j)]
    simp only [hu _ i x]
  intro i
  rw [he, heval.pairing φ hφ y]
  change z i _ = _
  rw [hz]
  rfl

end OsculatingCongruences.Jet.Multi
