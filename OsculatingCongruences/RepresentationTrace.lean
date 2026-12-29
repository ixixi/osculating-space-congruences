module
public import OsculatingCongruences.RepresentationCauchy

/-! The orthogonal complement of low rank is precisely the high part. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Arithmetic
open Matrix Jet Jet.Multi Jet.Rect Representation Witness Finset

variable {A B I : Type} [Fintype A] [Fintype B] [Fintype I]
  [DecidableEq I] [DecidableEq A] [DecidableEq B] {n N T : ℕ} {e : A ≃ Row n}

/-- A linear equation on word powers is an equation on all simultaneous
permutation invariants. Here coefficients and vectors are rational. -/
theorem on_invariants (φ : Mat I A B →ₗ[ℚ] ℚ) (h : ∀ X, φ (power I X) = 0)
    (M : Mat I A B) (hf : Fixed Orbit M) : φ M = 0 := by
  obtain ⟨D,hD,Y,hY⟩ := integerMultiple M
  have hy : Fixed Orbit Y := by
    intro i j k l he
    have h' : Fixed Orbit (ratMat Y) := by
      rw [hY]
      exact (fixedSpace Orbit).smul_mem _ hf
    exact Int.cast_injective (α := ℚ) (h' i j k l he)
  have he := Lift.pairing (Z := fun _ : Unit => generic A B) φ (p := 0) h
    (u := 0) (by intro i x; simp) (fun _ => read Y) ()
  have hr : Chart.represent I (generic A B) (read Y) = ratMat Y := by
    ext x y
    change read Y (power I (generic A B) x y) = _
    simp [generic_power,read_monomial,weights_apply hy,ratMat_apply]
  rw [hr,hY,map_smul,Pi.zero_apply,map_zero,smul_eq_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (by positivity)

omit [DecidableEq A] [DecidableEq B] in
theorem simple_trace {r : ℕ} {s : Simple I r} (P : Projection s A) (E : Inclusion s B)
    (i : Fin r) (M : Mat I A B) (h : Fixed Orbit M) :
    entry P E i M = trace (((r:ℚ)⁻¹ • (E.val * P.val)) * M) := by
  obtain ⟨q,hq⟩ := acts P E M h
  have hr : (r:ℚ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt).ne'
  change (P.val * M * E.val) i i = _
  rw [Matrix.smul_mul,trace_smul,Matrix.mul_assoc E.val,trace_mul_comm,hq,trace_smul,trace_one,
    Fintype.card_fin]
  simp
  field_simp

variable (m : Model e B N)
variable {f : Multi.Fun A B} {v : ShapeIndex n}

theorem one_factor (a : A) (b : B) :
    independent (0 : Height n) (fun X : Matrix A B ℚ => X a b) := by
  refine ⟨fun _ => Pi.single a 1,fun _ => Pi.single b 1,?_⟩
  funext X
  simp [Multi.minor,Size,Matrix.mulVec_single]
  rfl

theorem factor_word (a : Fin N → A) (b : Fin N → B) :
    Factors independent (free n N 0)
      (fun X : Matrix A B ℚ => power (Fin N) X a b) := by
  induction N with
  | zero =>
    rw [show (fun X : Matrix A B ℚ => power (Fin 0) X a b) = 1 by ext; simp [power]]
    exact .one
  | succ k ih =>
    have he : (fun X : Matrix A B ℚ => power (Fin (k+1)) X a b) =
        (fun X => X (a 0) (b 0)) *
          (fun X => power (Fin k) X (a ∘ Fin.succ) (b ∘ Fin.succ)) := by
      ext X
      simp [power,Fin.prod_univ_succ]
    rw [free,List.replicate_succ,List.cons_append,he]
    exact .cons (one_factor _ _) (ih _ _)

include m in
theorem powers_mem (φ : Mat (Fin N) A B →ₗ[ℚ] ℚ) :
    (fun X => φ (power (Fin N) X)) ∈ reached e B 0 N 0 := by
  have hh (a : Fin N → A) (b : Fin N → B) :
      (fun X => power (Fin N) X a b) ∈ reached e B 0 N 0 := by
    have h1 : (1 : Multi.Fun A B) ∈ Columns e B 0 := Submodule.subset_span ⟨0,Seed.one⟩
    simpa using (free_mem m.toPieriSteps (factor_word a b) h1)
  have he : (fun X => φ (power (Fin N) X)) =
      ∑ i, ∑ j, φ (Matrix.single i j 1) • (fun X => power (Fin N) X i j) := by
    funext X
    simpa [Finset.sum_apply] using Multi.apply_matrix φ (power (Fin N) X)
  rw [he]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (hh i j)

omit [DecidableEq A] [DecidableEq B] in
theorem low_trace {r : ℕ} {s : Simple (Fin N) r} (hr : r ≤ T) (h : f ∈ entries s A B) :
    ∃ C ∈ lowSpan (Orbit (I := Fin N) (A := B) (B := A)) T,
      f = fun X => trace (C * power (Fin N) X) := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨P,E,i,rfl⟩ := hx
    refine ⟨(r:ℚ)⁻¹ • (E.val * P.val),Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨unit_fixed _ _,?_⟩),funext fun X => simple_trace _ _ _ _ (power_fixed _ _)⟩
    exact (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans
      (by rw [Fintype.card_fin]; exact hr))
  | zero => exact ⟨0,Submodule.zero_mem _,by ext; simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨P,hp,rfl⟩ := hx
    obtain ⟨Q,hq,rfl⟩ := hy
    exact ⟨P+Q,Submodule.add_mem _ hp hq,by ext; simp [Matrix.add_mul]⟩
  | smul a x _ hx =>
    obtain ⟨P,hp,rfl⟩ := hx
    exact ⟨a • P,Submodule.smul_mem _ _ hp,by ext; simp [Matrix.smul_mul]⟩

omit [DecidableEq A] [DecidableEq B] in
theorem decompose_types (T : ℕ) (h : f ∈ reached e B 0 N 0) :
    ∃ C ∈ lowSpan (Orbit (I := Fin N) (A := B) (B := A)) T,
      ∃ p ∈ highFamily m T, f = p + (fun X => trace (C * power (Fin N) X)) := by
  unfold reached at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v,hv,hx⟩ := hx
    obtain ⟨i,j,hi,hj,he⟩ := hv
    have hg := sum_congr (s₁ := univ) rfl (fun k _ => he k)
    have hn : (∑ k, v k) = N := by simpa [sum_add_distrib,hi,hj] using hg
    by_cases ha : Antitone v
    · rcases lt_or_ge T (m.size v) with ht|ht
      · exact ⟨0,Submodule.zero_mem _,x,Submodule.subset_span ⟨v,⟨ha,hn,ht⟩,hx⟩,
          by ext; simp⟩
      obtain ⟨C,hC,hx'⟩ := low_trace ht (m.cauchy v ha hn hx)
      exact ⟨C,hC,0,Submodule.zero_mem _,by rw [zero_add,hx']⟩
    have he : Columns e B v = ⊥ := by
      rw [eq_bot_iff,Columns,Submodule.span_le]
      rintro f ⟨F,hf⟩
      exact False.elim (ha (seed_anti hf))
    rw [he,Submodule.mem_bot] at hx
    exact ⟨0,Submodule.zero_mem _,0,Submodule.zero_mem _,by ext; simp [hx]⟩
  | zero => exact ⟨0,Submodule.zero_mem _,0,Submodule.zero_mem _,by ext; simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨C,hC,f,hf,rfl⟩ := hx
    obtain ⟨D,hD,g,hg,rfl⟩ := hy
    refine ⟨C+D,Submodule.add_mem _ hC hD,f+g,Submodule.add_mem _ hf hg,?_⟩
    funext X
    simp only [Pi.add_apply,Matrix.add_mul,trace_add]
    ring
  | smul a x _ hx =>
    obtain ⟨C,hC,f,hf,rfl⟩ := hx
    exact ⟨a • C,Submodule.smul_mem _ _ hC,a • f,Submodule.smul_mem _ _ hf,
      by ext; simp [Matrix.smul_mul,mul_add]⟩

omit [DecidableEq A] [DecidableEq B] in
theorem family_high (h : f ∈ highFamily m T) : High (Fin N) T f := by
  refine high_span ?_ h
  rintro p ⟨v,⟨ha,hs,ht⟩,hp⟩
  exact valid_seed m ha hs ht hp

omit [DecidableEq A] [DecidableEq B] in
theorem low_transpose {Y : Mat I A B} (hy : Y ∈ lowSpan Orbit T) :
    Yᵀ ∈ lowSpan Orbit T ∧ Fixed Orbit Y := by
  induction hy using Submodule.span_induction with
  | mem x hx =>
    exact ⟨Submodule.subset_span ⟨Descent.fixed_transpose hx.1,by rw [rank_transpose]; exact hx.2⟩,hx.1⟩
  | zero => exact ⟨Submodule.zero_mem _,(fixedSpace Orbit).zero_mem⟩
  | add x y _ _ hx hy =>
    rw [transpose_add]
    exact ⟨Submodule.add_mem _ hx.1 hy.1,(fixedSpace Orbit).add_mem hx.2 hy.2⟩
  | smul a x _ hx =>
    rw [transpose_smul]
    exact ⟨Submodule.smul_mem _ _ hx.1,(fixedSpace Orbit).smul_mem _ hx.2⟩

theorem cauchy_of_model (m : Model e B N) (T : ℕ) : Cauchy m T := by
  rintro p ⟨φ,hφ,hp⟩
  obtain ⟨C,hC,q,hq,he⟩ := decompose_types m T (powers_mem m φ)
  obtain ⟨ψ,hψ,eq⟩ := family_high m hq
  let tr : Mat (Fin N) A B →ₗ[ℚ] ℚ :=
    { toFun := fun X => trace (C * X)
      map_add' := by intro U V; simp [Matrix.mul_add]
      map_smul' := by intro a X; simp [Matrix.mul_smul] }
  have h (X) : (φ-ψ-tr) (power (Fin N) X) = 0 := by
    simp only [LinearMap.sub_apply,eq]
    exact sub_eq_zero.mpr (sub_eq_iff_eq_add'.mpr (congrFun he X))
  obtain ⟨hy,hf⟩ := low_transpose hC
  have h0 := on_invariants _ h _ (Descent.fixed_transpose hf)
  rw [LinearMap.sub_apply,LinearMap.sub_apply,hφ _ hy,hψ _ hy,sub_self,zero_sub,neg_eq_zero] at h0
  have hz : C = 0 := Descent.trace_sq _ h0
  have h' : p = q := by
    ext X
    simpa [hp,hz] using congrFun he X
  rwa [h']

end OsculatingCongruences.Arithmetic
