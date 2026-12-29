module
public import OsculatingCongruences.ArithmeticEvaluation

/-! Highest weight products over the integers attain the least possible weight. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Arithmetic
open Matrix Jet Jet.Multi Jet.Rect Representation Witness Finset

variable {n N T : ℕ} {v : ShapeIndex n}

def principalFlag (n : ℕ) : Flag n (Row n) :=
  fun i => Pi.single i.castSucc 1

def Attained (v : ShapeIndex n) : Prop :=
  ∃ f : Multi.Fun (Row n) (Row n),
    Seed (Equiv.refl _) (Row n) (principalFlag n) v f ∧ OverZ f ∧
    ∀ d : Row n → ℚ, f (diagonal d) = ∏ i, d i ^ v i

theorem attained_strip (h : Height n) : Attained (strip h) := by
  let w (j : Size h) := (pre h j).castSucc
  let V (j : Size h) : Row n → ℚ := Pi.single (w j) 1
  refine ⟨_,.minor h V, overZ_minor (fun _ _ => singles _ _) (fun _ _ => singles _ _),fun d => ?_⟩
  have hdet : (Matrix.of fun i j => principalFlag n (pre h i) ⬝ᵥ (diagonal d *ᵥ V j)) =
      diagonal fun i => d (w i) := by
    ext i j
    have hw : Function.Injective w := by
      intro x y e
      exact Fin.ext (congrArg (fun z : Row n => z.val) e)
    by_cases he : i = j
    · subst j
      simp [principalFlag,V,w,mulVec_single]
    have hn : w i ≠ w j := fun e => he (hw e)
    change Pi.single (w i) (1:ℚ) ⬝ᵥ (diagonal d *ᵥ Pi.single (w j) 1) = _
    simp [he,hn,mulVec_single]
  rw [minor,hdet,det_diagonal]
  have eq (i : Row n) : d i ^ strip h i = if i.val ≤ h.val then d i else 1 := by
    unfold strip
    split <;> simp
  simp_rw [eq]
  rw [← prod_filter]
  refine prod_bij (fun i _ => w i) (fun i _ => ?_) (fun i _ j _ e => ?_) ?_ (fun _ _ => rfl)
  · rw [mem_filter_univ]
    exact Nat.le_of_lt_succ i.isLt
  · exact Fin.ext (congrArg (fun z : Row n => z.val) e)
  · intro i hi
    rw [mem_filter_univ] at hi
    exact ⟨⟨i.val,Nat.lt_succ_of_le hi⟩,mem_univ _,rfl⟩

theorem attained_full : Attained (n := n) (fun _ => 1) := by
  refine ⟨_,.major 1,?_,fun d => ?_⟩
  · intro α Z hz
    refine ⟨Z.det,int_det hz,fun x => ?_⟩
    rw [RingHom.map_det,major,mul_one]
    rfl
  · simp [major,det_diagonal]

theorem attained_add {u : ShapeIndex n} (hu : Attained u) (hv : Attained v) :
    Attained (u+v) := by
  obtain ⟨f,hf,hF,ef⟩ := hu
  obtain ⟨g,hg,hG,eg⟩ := hv
  exact ⟨_,.mul hf hg,hF.mul hG,by simp [ef,eg,pow_add,prod_mul_distrib]⟩

theorem attained {v : ShapeIndex n} (hv : Antitone v) : Attained v := by
  by_cases hz : v 0 = 0
  · have he : v = 0 := funext fun i => Nat.eq_zero_of_le_zero (hz ▸ hv (Fin.zero_le i))
    rw [he]
    exact ⟨_,.one,OverZ.one,by simp⟩
  let S := univ.filter fun i => 0 < v i
  have hs : S.Nonempty := ⟨0,mem_filter.mpr ⟨mem_univ _,Nat.pos_of_ne_zero hz⟩⟩
  let b := S.max' hs
  let u : ShapeIndex n := fun i => v i - 1
  have hu : Antitone u := fun _ _ h => Nat.sub_le_sub_right (hv h) _
  have hr : Attained u := attained hu
  have he : v = u + (fun i => if i.val ≤ b.val then 1 else 0) := by
    funext i
    have hi : i.val ≤ b.val ↔ 0 < v i := by
      constructor
      · exact fun h => ((mem_filter.mp (max'_mem S hs)).2).trans_le (hv (show i ≤ b from h))
      · exact fun h => le_max' S i (mem_filter.mpr ⟨mem_univ i,h⟩)
    simp only [Pi.add_apply,u]
    split <;> omega
  rw [he]
  apply attained_add hr
  by_cases h : b.val < n+1
  · exact attained_strip ⟨b.val,h⟩
  rw [show (fun i : Row n => if i.val ≤ b.val then 1 else 0 : ShapeIndex n) =
    (fun _ => 1) by funext i; split <;> omega]
  exact attained_full
termination_by v 0
decreasing_by omega


variable {m : SquareModel n N} {d q : Row n → ℤ} {a : ShapeIndex n} {p : ℕ}

/-- The upper bound holds for every high shape, integrally. -/
theorem envelope (hv : Antitone v) (hs : (∑ i, v i) = N) (ht : T < m.size v)
    (hn : ∀ i, d i ≠ 0) :
    ratMat (power (Fin N) (diagonal d)) ∉ lowSpan Orbit T ∧
    G (lowSpan Orbit T) (power (Fin N) (diagonal d)) ∣ (∏ i, d i ^ v i).natAbs := by
  obtain ⟨f,hf,hF,he⟩ := attained hv
  obtain ⟨φ,hφ,hp⟩ := valid_seed m hv hs ht
    (show f ∈ Columns (Equiv.refl _) (Row n) v from Submodule.subset_span ⟨_,hf⟩)
  have hv' : φ (ratMat (power (Fin N) (diagonal d))) = ((∏ i, d i ^ v i : ℤ):ℚ) := by
    rw [power_rat,diagonal_rat,hp,he,Int.cast_prod]
    simp
  have ho : ratMat (power (Fin N) (diagonal d)) ∉ lowSpan Orbit T := by
    intro h
    have hc := hφ _ h
    rw [hv',Int.cast_eq_zero] at hc
    exact (prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hn i)) hc
  refine ⟨ho,?_⟩
  have h := int_form_dvd _ (power_fixed _ _) (G_commonDivisor ho) φ hφ (hF.coefficients φ hp)
  rwa [hv',mem_multiples_int,Int.natCast_dvd] at h

theorem principal_factor [hp : Fact p.Prime]
    (hd : ∀ i, d i = (p:ℤ)^a i * q i) (hu : ∀ i, (q i : ZMod p) ≠ 0) :
    ¬ p^(cost a v+1) ∣ (∏ i, d i ^ v i).natAbs := by
  have he : (∏ i, d i ^ v i) = (p:ℤ) ^ cost a v * ∏ i, q i ^ v i := by
    simp [hd,mul_pow,← pow_mul,prod_mul_distrib,prod_pow_eq_pow_sum,cost]
  rw [he,← Int.natCast_dvd,Nat.cast_pow,pow_succ]
  intro h
  have hpn : (p:ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    ((mul_dvd_mul_iff_left (pow_ne_zero _ hpn)).mp h)
  rw [Int.cast_prod] at h0
  exact (prod_ne_zero_iff.mpr fun i _ => by rw [Int.cast_pow]; exact pow_ne_zero _ (hu i)) h0

theorem pure_cost [hp : Fact p.Prime]
    (ha : Monotone a) (hd : ∀ i, d i = (p:ℤ)^a i * q i) (hu : ∀ i, (q i : ZMod p) ≠ 0)
    (hv : Antitone v) (hs : (∑ i, v i) = N) (ht : T < m.size v)
    (hl : ∀ u, Antitone u → (∑ i, u i) = N → T < m.size u → cost a v ≤ cost a u) :
    (G (lowSpan Orbit T) (power (Fin N) (diagonal d))).factorization p = cost a v := by
  have hn (i) : d i ≠ 0 := by
    rw [hd]
    exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero))
      (fun h => hu i (by simp [h]))
  obtain ⟨ho,hg⟩ := envelope hv hs ht hn
  exact factor_eq (G_pos ho).ne' (dvd_G ho (cost_lower ha hd hl))
    (fun h => principal_factor hd hu (h.trans hg))

end OsculatingCongruences.Arithmetic
