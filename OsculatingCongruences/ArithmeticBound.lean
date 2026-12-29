module
public import OsculatingCongruences.ArithmeticTriangle

/-! A denominator for a right inverse is enough for the arithmetic bound. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Arithmetic
open Matrix Jet Rect Chart Jet.Multi Witness MvPolynomial

variable {I A B E : Type} {n k T c δ m : ℕ} [Fintype A] [Fintype B] [Fintype I]
  [DecidableEq I] [DecidableEq B] [DecidableEq A] [Fintype E] [DecidableEq E]

def content (Y : Matrix A B ℤ) : ℕ := Finset.univ.gcd fun i : A × B => (Y i.1 i.2).natAbs

omit [DecidableEq B] [DecidableEq A] in
theorem content_dvd (Y : Matrix A B ℤ) (a : A) (b : B) : (content Y : ℤ) ∣ Y a b := by
  rw [Int.natCast_dvd]
  exact Finset.gcd_dvd (Finset.mem_univ (a,b))

omit [DecidableEq B] [DecidableEq A] in
theorem content_pos {Y : Matrix A B ℤ} (hy : Y ≠ 0) : 0 < content Y := by
  by_contra! h
  apply hy
  ext a b
  have h' := content_dvd Y a b
  simpa [Nat.eq_zero_of_le_zero h] using h'

omit [DecidableEq B] [DecidableEq A] in
theorem content_dvd_F {Y : Matrix A B ℤ} (R : A → B → A → B → Prop)
    (hy : Y ≠ 0) (hr : T < (ratMat Y).rank) : content Y ∣ F R T Y := by
  apply dvd_F _ (content_pos hy) hr
  apply integer_approximation (A := 0)
  · intro _ _ _ _ _;rfl
  · rw [show ratMat (0 : Matrix A B ℤ) = 0 by ext; simp,rank_zero]; exact Nat.zero_le _
  · intro a b
    simpa using content_dvd Y a b

omit [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [DecidableEq I] in
theorem scale_power (s : ℚ) (M : Matrix A B ℚ) :
    power I (s • M) = (s ^ Fintype.card I) • power I M := by
  ext x y
  simp [power,smul_eq_mul,Finset.prod_mul_distrib]

theorem pad_integer (e : A ≃ Row n) {M : Matrix A B ℤ} {R : Matrix B A ℤ}
    (hr : M * R = (δ:ℤ) • (1 : Matrix A A ℤ)) :
    ∃ (U : Matrix B (Col n B) ℤ) (V : Matrix (Col n B) B ℤ),
      ratMat M * ratMat U = (δ:ℚ) • norm e B ∧ ratMat U * ratMat V = (δ:ℚ) • 1 := by
  let U : Matrix B (Col n B) ℤ := of fun i j =>
    Sum.elim (fun a => R i (e.symm a)) (fun b => ((δ:ℤ) • (1 : Matrix B B ℤ)-R*M) i b) j
  let V : Matrix (Col n B) B ℤ := of fun i j =>
    Sum.elim (fun a => M (e.symm a) j) (fun b => (1 : Matrix B B ℤ) b j) i
  refine ⟨U,V,?_,?_⟩
  · unfold ratMat
    rw [← Matrix.map_mul]
    ext i j
    cases j with
    | inl j =>
      change ((M*R) i (e.symm j) : ℚ) = _
      rw [hr]
      simp [norm,center,Matrix.one_apply,Equiv.eq_symm_apply,eq_comm]
    | inr j =>
      change ((M*((δ:ℤ) • (1 : Matrix B B ℤ)-R*M)) i j : ℚ) = _
      rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc,hr,
        Matrix.smul_mul,Matrix.one_mul,sub_self]
      simp [norm,center]
  · unfold ratMat
    rw [← Matrix.map_mul]
    have hu : U * V = (δ:ℤ) • 1 := by
      ext i j
      simp only [mul_apply,Fintype.sum_sum_type,U,V,of_apply,Sum.elim_inl,Sum.elim_inr]
      rw [Equiv.sum_comp e.symm (fun a => R i a * M a j)]
      change (R*M) i j + (((δ:ℤ) • (1 : Matrix B B ℤ)-R*M)*(1 : Matrix B B ℤ)) i j = _
      rw [Matrix.mul_one,← Matrix.add_apply,add_sub_cancel]
    rw [hu]
    ext i j
    simp only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,Int.coe_castRingHom,Int.cast_mul,Int.cast_natCast,Matrix.one_apply]
    split <;> simp

variable {e : A ≃ Row n} {M : Matrix A B ℤ} {R : Matrix B A ℤ}
  {free mid : List (Height n)} {Y : Matrix (I → A) (I → B) ℤ}

theorem padded_values (hg : Gap free mid) (hp : Support I T e c free mid (Col n E))
    (hk : k ≤ free.length + mid.length) (hY : Fixed Orbit Y)
    (hG : CommonDivisor (lowSpan Orbit T) Y m)
    (U : Matrix B (Col n E) ℤ) (hj : ratMat Y * power I (ratMat U) ∈ jet I (norm e E) k) :
    ∀ i j, (ratMat Y * power I (ratMat U)) i j ∈ multiples m := by
  obtain ⟨y,ho,he⟩ := represented (reindexed_model e E) hj
  have h (t : Multiset (Letter n E)) (ht : t.card ≤ k) :
      ∃ p ∈ polyInts (Letter n E), Leads t p ∧ y p ∈ multiples m := by
    let : Nonempty (Color n) := ⟨.inl ⟨0,other 0⟩⟩
    obtain ⟨p,hp',hl⟩ := (frame E c free mid).realize
      (by rw [Rect.count];simpa [frame,Gap] using hg) t (by simpa [frame] using ht.trans hk)
    obtain ⟨h1,h2⟩ := test_value hp U Y hY hG y he hp'
    exact ⟨p,h1,hl,h2⟩
  intro i j
  rw [he]
  exact integer_linear (H := fun _ => True) (y := y)
    (Subring.prod_mem _ fun a _ => std_integral e (i a) (j a))
    (fun t _ => triangular_int ho h t) (fun _ _ => trivial)

theorem transfer_dvd (hg : Gap free mid) (hp : Support I T e c free mid (Col n B))
    (hk : k ≤ free.length + mid.length) (hδ : 0 < δ)
    (hr : M * R = (δ:ℤ) • 1) (hy : ratMat Y ∈ jet I (ratMat M) k)
    (hG : CommonDivisor (lowSpan Orbit T) Y m) :
    m ∣ δ ^ Fintype.card I * content Y := by
  obtain ⟨U,V,hu,hv⟩ := pad_integer e hr
  have hn : (δ:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hδ.ne'
  have hj : ratMat Y * power I (ratMat U) ∈ jet I (norm e B) k := by
    have h := jet_mul ((δ:ℚ)⁻¹ • ratMat U) hy
    rw [Matrix.mul_smul,hu,inv_smul_smul₀ hn,scale_power,Matrix.mul_smul] at h
    exact ((jet I (norm e B) k).smul_mem_iff (pow_ne_zero _ (inv_ne_zero hn))).mp h
  have hf := (fixed_ratMat_iff _).mp (show Fixed Orbit (ratMat Y) from jet_fixed I _ _ hy)
  have h := padded_values hg hp hk hf hG U hj
  have hv' (i j) : (ratMat Y * power I (ratMat U) * power I (ratMat V)) i j ∈ multiples m := by
    rw [mul_apply]
    refine Submodule.sum_mem _ fun t _ => ?_
    have he : power I (ratMat V) t j = ((power I V t j : ℤ) : ℚ) := by simp [power]
    rw [he,mul_comm,← zsmul_eq_mul]
    exact Submodule.smul_mem _ _ (h i t)
  simp only [Matrix.mul_assoc,← power_mul,hv,scale_power,power_one,Matrix.mul_smul,
    Matrix.mul_one,Matrix.smul_apply,smul_eq_mul,ratMat_apply] at hv'
  unfold content
  rw [← show normalize (δ ^ Fintype.card I) = δ ^ Fintype.card I by simp,← Finset.gcd_mul_left]
  refine Finset.dvd_gcd fun ij _ => ?_
  have h' := hv' ij.1 ij.2
  rw [← Nat.cast_pow,← Int.cast_natCast,← Int.cast_mul,mem_multiples_int,Int.natCast_dvd] at h'
  simpa only [Int.natAbs_mul,Int.natAbs_natCast] using h'

/-- Any positive integer clearing a rational right inverse gives the bound. -/
theorem chain (hg : Gap free mid) (hp : Support I T e c free mid (Col n B))
    (hk : k ≤ free.length + mid.length) (hδ : 0 < δ)
    (hr : M * R = (δ:ℤ) • 1) (hy : ratMat Y ∈ jet I (ratMat M) k) (hne : Y ≠ 0) :
    ratMat Y ∉ lowSpan Orbit T ∧ content Y ∣ F Orbit T Y ∧
      F Orbit T Y ∣ G (lowSpan Orbit T) Y ∧
      G (lowSpan Orbit T) Y ∣ δ ^ Fintype.card I * content Y := by
  have hf : Fixed Orbit (ratMat Y) := jet_fixed I _ _ hy
  have ho : ratMat Y ∉ lowSpan Orbit T := by
    intro hl
    have hz : CommonDivisor (lowSpan Orbit T) Y 0 := by
      intro C hC
      have he := hC _ hl
      rw [pairing_ratMat,Int.cast_eq_zero] at he
      simp [he]
    have h := transfer_dvd hg hp hk hδ hr hy hz
    exact (Nat.mul_pos (pow_pos hδ _) (content_pos hne)).ne' (zero_dvd_iff.mp h)
  exact ⟨ho,content_dvd_F _ hne (rank_gt_of_outside hf ho),Descent.divisibility hf ho,
    transfer_dvd hg hp hk hδ hr hy (G_commonDivisor ho)⟩

theorem right_inverse (hg : Gap free mid) (hp : Support I T e c free mid (Col n B))
    (hk : k ≤ free.length + mid.length)
    (hr : M * R = 1) (hy : ratMat Y ∈ jet I (ratMat M) k) (hne : Y ≠ 0) :
    ratMat Y ∉ lowSpan Orbit T ∧ F Orbit T Y = content Y ∧ G (lowSpan Orbit T) Y = content Y := by
  obtain ⟨ho,h₁,h₂,h₃⟩ := chain hg hp hk (δ := 1) one_pos (by simpa using hr) hy hne
  simp only [one_pow,one_mul] at h₃
  exact ⟨ho,Nat.dvd_antisymm (h₂.trans h₃) h₁,Nat.dvd_antisymm h₃ (h₁.trans h₂)⟩

theorem ratio_dvd (hg : Gap free mid) (hp : Support I T e c free mid (Col n B))
    (hk : k ≤ free.length + mid.length) (hδ : 0 < δ)
    (hr : M * R = (δ:ℤ) • 1) (hy : ratMat Y ∈ jet I (ratMat M) k) (hne : Y ≠ 0) :
    G (lowSpan Orbit T) Y / F Orbit T Y ∣ δ ^ Fintype.card I := by
  obtain ⟨ho,h₁,h₂,h₃⟩ := chain hg hp hk hδ hr hy hne
  have hf : Fixed Orbit (ratMat Y) := jet_fixed I _ _ hy
  apply Nat.dvd_of_mul_dvd_mul_right (F_pos Orbit (rank_gt_of_outside hf ho))
  rw [Nat.div_mul_cancel h₂]
  exact h₃.trans (mul_dvd_mul_left _ h₁)

end OsculatingCongruences.Arithmetic
