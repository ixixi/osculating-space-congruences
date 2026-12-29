module

public import OsculatingCongruences.CriticalGain

/-! Turning an interval of tests on the pencil into separation of all jets. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Critical
open Matrix Finset Witness Polynomial Jet

variable {A B I ι : Type} [Fintype I] [DecidableEq I]
  {T K k : ℕ} {s : ι → ℕ} {Z : ι → Mat A B} {M E : Mat A B} {z r : ι → ℚ}

/-- Restrictions of the original high tests, with a common linear functional for every z. -/
def restrictions (I : Type) [Fintype I] [DecidableEq I] [Fintype B] (T : ℕ) (M E : Mat A B) :
    SeriesSpace where
  carrier := {p | ∃ φ : Form (I → A) (I → B), (∀ V ∈ lowSpan Orbit T, φ V = 0) ∧
    ∀ z : ℚ, φ (power I (M + z • E)) = p.eval z}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro p q ⟨φ,hφ,hp⟩ ⟨ψ,hψ,hq⟩
    exact ⟨φ+ψ,fun _ hv => by simp [hφ _ hv,hψ _ hv],fun z => by simp [hp,hq]⟩
  smul_mem' := by
    rintro c p ⟨φ,hφ,hp⟩
    exact ⟨c • φ,fun _ hv => by simp [hφ _ hv],fun z => by simp [hp]⟩

variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem restriction_layer {φ : Form (I → A) (I → B)} {p : ℚ[X]}
    (hp : ∀ z : ℚ, φ (power I (M + z • E)) = p.eval z) (a : ℚ) (j : ℕ) :
    φ (layer I (M + a • E) E j) = (taylor a p).coeff j := by
  apply test_layer
  intro x
  rw [add_assoc,← add_smul,hp,taylor_apply,eval_comp,eval_add,eval_X,eval_C,add_comm x]

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [DecidableEq I] in
theorem line_annihilate {φ : Form (I → A) (I → B)} {V : Tensor I A B}
    (hy : V ∈ lineJet I M E k) (h : ∀ l ≤ k, φ (layer I M E l) = 0) :
    φ V = 0 := by
  induction hy using Submodule.span_induction with
  | mem Y hy => obtain ⟨l,hl,rfl⟩ := hy; exact h l hl
  | zero => exact map_zero _
  | add _ _ _ _ hx hy => rw [map_add,hx,hy,add_zero]
  | smul _ _ _ hx => rw [map_smul,hx,smul_zero]

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [DecidableEq I] in
theorem line_remove {φ : Form (I → A) (I → B)} {V : Tensor I A B}
    (hy : V ∈ lineJet I M E k) (h : ∀ l < k, φ (layer I M E l) = 0)
    (hk : φ (layer I M E k) ≠ 0) (hv : φ V = 0) :
    (k = 0 → V = 0) ∧ V ∈ jet I M (k-1) := by
  have ha : ∃ c : ℚ, (k = 0 → V - c • layer I M E k = 0) ∧
      V - c • layer I M E k ∈ lineJet I M E (k-1) ∧
      φ V = c * φ (layer I M E k) := by
    clear hv
    induction hy using Submodule.span_induction with
    | mem Y hy =>
      obtain ⟨l,hl,rfl⟩ := hy
      rcases hl.eq_or_lt with h'|h'
      · subst l
        exact ⟨1,by simp⟩
      refine ⟨0,fun h0 => by omega,?_,by simp [h _ h']⟩
      rw [zero_smul,sub_zero]
      exact Submodule.subset_span ⟨l,by omega,rfl⟩
    | zero => exact ⟨0,by simp⟩
    | add V W _ _ hV hW =>
      obtain ⟨a,ha,hv,hv'⟩ := hV
      obtain ⟨b,hb,hw,hw'⟩ := hW
      refine ⟨a+b,?_⟩
      rw [add_smul, add_sub_add_comm]
      exact ⟨fun h => by rw [ha h,hb h,add_zero], Submodule.add_mem _ hv hw,
        by rw [map_add,hv',hw',add_mul]⟩
    | smul c V _ hV =>
      obtain ⟨a,ha,hv,hv'⟩ := hV
      refine ⟨c*a,?_⟩
      rw [← smul_smul, ← smul_sub]
      exact ⟨fun h => by rw [ha h,smul_zero], Submodule.smul_mem _ _ hv,
        by rw [map_smul,smul_eq_mul,hv',mul_assoc]⟩
  obtain ⟨c,hc,hm,he⟩ := ha
  have hc0 : c = 0 := (mul_eq_zero.mp (he.symm.trans hv)).resolve_right hk
  rw [hc0,zero_smul,sub_zero] at hm
  exact ⟨fun h0 => by simpa [hc0] using hc h0,line_le _ _ _ hm⟩

variable [Fintype ι]

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [DecidableEq I] in
theorem line_isolate {S : SeriesSpace} {a : ι}
    (hs : ∑ i, s i = K+2) (ha : 0 < s a) (hz : Function.Injective z) (hza : z a = 0)
    (h : Interval S (K+1)) :
    ∃ p ∈ S, (∀ i, i ≠ a → ∀ l < s i, (taylor (z i) p).coeff l = 0) ∧
      (∀ l < s a-1, p.coeff l = 0) ∧ p.coeff (s a-1) ≠ 0 := by
  classical
  obtain ⟨g,hg,h⟩ := h
  let D := ∏ i ∈ univ.erase a, (X - C (z i)) ^ s i
  have hd : D.natDegree ≤ ∑ i ∈ univ.erase a, s i := by
    apply (natDegree_prod_le _ _).trans
    simp [natDegree_pow]
  have he := Finset.add_sum_erase univ s (mem_univ a)
  rw [hs] at he
  have hm : (D * X^(s a-1)).natDegree ≤ K+1 := by
    apply natDegree_mul_le.trans
    rw [natDegree_X_pow]
    omega
  have h0 : D.coeff 0 ≠ 0 := by
    rw [coeff_zero_eq_eval_zero,show D = _ from rfl,eval_prod]
    refine prod_ne_zero_iff.mpr fun i hi => ?_
    have hn : z i ≠ 0 := hza ▸ hz.ne (mem_erase.mp hi).1
    simp [hn]
  refine ⟨g * (D * X^(s a-1)),interval_mem h hm,fun i hi => ?_,?_,?_⟩
  · have hdv : (X - C (z i)) ^ s i ∣ D :=
      Finset.dvd_prod_of_mem (fun j => (X - C (z j)) ^ s j) (mem_erase.mpr ⟨hi,mem_univ _⟩)
    exact X_pow_dvd_iff.mp (X_sub_C_pow_dvd_iff.mp
      (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hdv _) _))
  · exact X_pow_dvd_iff.mp (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
  rw [← mul_assoc,coeff_mul_X_pow',ite_eq_left le_rfl,Nat.sub_self,mul_coeff_zero]
  exact mul_ne_zero hg h0

theorem Boundary.separate (h : Boundary I Z s K T) {a b : ι} (hab : a ≠ b)
    (hz : Function.Injective z) (hza : z a = 0)
    (hr : ∀ i, r i ≠ 0) (he : ∀ i, Z i = r i • (M + z i • E))
    (hp : Interval (restrictions I T M E) (K+1)) :
    Multi.space I Z s ⊓ lowSpan Orbit T = ⊥ := by
  classical
  obtain ⟨p,⟨φ,hφ,hp⟩,ho,hq,ht⟩ := line_isolate h.total (h.pos a) hz hza hp
  rw [eq_bot_iff]
  rintro V ⟨hv,hl⟩
  obtain ⟨Y,hy,rfl⟩ := decompose h.pos hv
  have hs (i : ι) : Y i ∈ lineJet I (M + z i • E) E (s i-1) := by
    have hm : Z a ∈ Submodule.span ℚ {M + z i • E,E} ∧ Z b ∈ Submodule.span ℚ {M + z i • E,E} := by
      have hmem (j : ι) : Z j ∈ Submodule.span ℚ {M + z i • E,E} := by
        rw [he]
        apply Submodule.smul_mem
        exact Submodule.mem_span_pair.mpr ⟨1,z j-z i,by rw [one_smul,sub_smul,add_assoc]; abel⟩
      exact ⟨hmem a,hmem b⟩
    have hsub : Submodule.span ℚ {Z a,Z b} ≤ Submodule.span ℚ {M + z i • E,E} :=
      Submodule.span_le.mpr (by
        rintro W (rfl|hw)
        · exact hm.1
        exact (show W = Z b from hw).symm ▸ hm.2)
    have hsup : Supported (Submodule.span ℚ {M + z i • E,E}) (Y i) := by
      rintro f ψ hψ ⟨j,hj⟩
      exact h.contraction _ hy hl i a b hab f ψ hψ ⟨j,fun W hw => hj W (hsub hw)⟩
    exact hsup.on_line (r := r i) (he i ▸ hy.1 i)
  have hy0 := hφ _ hl
  rw [map_sum, Finset.sum_eq_single_of_mem a (mem_univ a) (fun i _ hi =>
    line_annihilate (hs i) fun l hli => (restriction_layer hp (z i) l).trans
      (ho i hi l (by have := h.pos i; omega)))] at hy0
  have hpa (l : ℕ) : φ (layer I (M + z a • E) E l) = p.coeff l := by
    rw [restriction_layer hp,hza,taylor_zero]
  obtain ⟨hz',hj⟩ := line_remove (hs a) (fun l hli => (hpa l).trans (hq l hli))
    (by rw [hpa]; exact ht) hy0
  exact h.drop hy hl a (fun h1 => hz' (by omega)) (fun _ => by
    rw [he a]
    exact jet_scale _ _ (hr a) _ hj)

end OsculatingCongruences.Critical
