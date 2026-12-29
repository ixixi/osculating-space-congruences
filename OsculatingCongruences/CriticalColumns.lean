module

public import OsculatingCongruences.CriticalPencil

/-! Passing from a list of height spaces to the original high pencil tests. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Critical
open Matrix Finset Witness Polynomial Jet Jet.Rect
open scoped Pointwise

variable {A B I : Type} {n a b c m K T : ℕ} {M E : Mat A B}

/-- The linear span of a family after restriction to the fixed pencil. -/
def pieces (M E : Mat A B) (P : Multi.Fun A B → Prop) : Set ℚ[X] :=
  {p | ∃ f, P f ∧ ∀ t : ℚ, p.eval t = f (M + t • E)}

def columns (M E : Mat A B) (P : Multi.Height n → Multi.Fun A B → Prop)
    (h : Multi.Height n) : SeriesSpace :=
  Submodule.span ℚ (pieces M E (P h))

def system (M E : Mat A B) (P : Multi.Height n → Multi.Fun A B → Prop)
    (l : List (Multi.Height n)) : SeriesSpace :=
  Submodule.span ℚ (pieces M E (Multi.Factors P l))

theorem product_le (P : Multi.Height n → Multi.Fun A B → Prop)
    (l : List (Multi.Height n)) :
    (l.map (columns M E P)).prod ≤ system M E P l := by
  induction l with
  | nil =>
    rw [List.map_nil,List.prod_nil,Submodule.one_le]
    exact Submodule.subset_span ⟨1,.one,by simp⟩
  | cons h l ih =>
    rw [List.map_cons,List.prod_cons]
    refine le_trans (b := columns M E P h * system M E P l) ?_ ?_
    · exact Submodule.mul_le.mpr fun _ hp _ hq => Submodule.mul_mem_mul hp (ih hq)
    rw [columns,system,Submodule.span_mul_span,system]
    apply Submodule.span_mono
    rintro p ⟨q,⟨f,hf,hq⟩,r,⟨g,hg,hr⟩,rfl⟩
    exact ⟨f*g,.cons hf hg,fun z => by simp [hq z,hr z]⟩

theorem Interval.columns {S : SeriesSpace} {C : Multi.Height n → SeriesSpace}
    (hS : Interval S m) (hc : ∀ h, Simple (C h) (h.val+1))
    (hm : n ≤ m) (l : List (Multi.Height n)) :
    Interval (S * (l.map C).prod) (m + l.length) := by
  induction l generalizing S m with
  | nil => simpa using hS
  | cons h l ih =>
    rw [List.map_cons,List.prod_cons,← mul_assoc,List.length_cons,show m+(l.length+1) =
      m+1+l.length by omega]
    exact ih (hS.step (hc h) (by omega)) (by omega)

theorem Interval.extra {S : SeriesSpace} {C : Multi.Height n → SeriesSpace}
    (hS : Interval S m) (hc : ∀ h, Simple (C h) (h.val+1))
    (hm : n ≤ m) {l : List (Multi.Height n)}
    (he : ∃ h ∈ l, Double (C h) (h.val+1)) :
    Interval (S * (l.map C).prod) (m + l.length+1) := by
  induction l generalizing S m with
  | nil => simp at he
  | cons h l ih =>
    rw [List.map_cons,List.prod_cons,← mul_assoc,List.length_cons]
    obtain ⟨u,hu,hd⟩ := he
    rcases List.mem_cons.mp hu with rfl|hu
    · rw [show m+(l.length+1)+1 = m+2+l.length by omega]
      exact (hS.double_step hd (by omega)).columns hc (by omega) l
    rw [show m+(l.length+1)+1 = m+1+l.length+1 by omega]
    exact ih (hS.step (hc h) (by omega)) (by omega) ⟨u,hu,hd⟩

theorem linear_columns {C : Multi.Height n → SeriesSpace}
    (hc : Simple (C 0) 1) (a : ℕ) :
    Interval ((List.replicate a (0 : Multi.Height n)).map C).prod a := by
  induction a with
  | zero => exact ⟨1,by simp,by simp [Submodule.one_eq_span]⟩
  | succ a ih =>
    rw [List.replicate_succ,List.map_cons,List.prod_cons,Submodule.mul_comm]
    exact ih.step hc (by omega)

variable [Fintype A] [Fintype B] {e : A ≃ Row n} {free mid : List (Multi.Height n)}

abbrev flex (M E : Mat A B) (n : ℕ) := columns M E (Multi.independent (n := n))
abbrev flag (M E : Mat A B) (F : Multi.Flag n A) := columns M E (Multi.shared F)

theorem flag_le (F : Multi.Flag n A) (h : Multi.Height n) :
    flag M E F h ≤ flex M E n h := by
  apply Submodule.span_mono
  rintro p ⟨q,hq,he⟩
  exact ⟨q,⟨F,hq⟩,he⟩

theorem Simple.mono {P Q : SeriesSpace} (hp : Simple P m) (h : P ≤ Q) : Simple Q m := by
  obtain ⟨⟨p,hp,he⟩,q,hq,hf⟩ := hp
  exact ⟨⟨_,h hp,he⟩,_,h hq,hf⟩

variable [Fintype I] [DecidableEq I]

theorem high_product (hp : Multi.Support I T e c free mid B)
    {p : ℚ[X]} (F : Multi.Flag n A) (V : Mat B (Row n))
    (he : ∀ z : ℚ, p.eval z = Multi.major e V (M + z • E) ^ c) :
    ((free.map (flex M E n)).prod * (mid.map (flag M E F)).prod) *
      Submodule.span ℚ {p} ≤ restrictions I T M E := by
  refine le_trans (b := (system M E Multi.independent free * system M E (Multi.shared F) mid) *
    Submodule.span ℚ {p}) ?_ ?_
  · have ha : (free.map (flex M E n)).prod * (mid.map (flag M E F)).prod ≤
        system M E Multi.independent free * system M E (Multi.shared F) mid := by
      refine Submodule.mul_le.mpr (fun _ hs _ ht => ?_)
      exact Submodule.mul_mem_mul ((product_le _ free) hs) ((product_le _ mid) ht)
    exact Submodule.mul_le.mpr fun _ hx _ hy => Submodule.mul_mem_mul (ha hx) hy
  simp only [system,Submodule.span_mul_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨u,⟨f,hf,hu⟩,v,⟨g,hg,hv⟩,rfl⟩,_,rfl,rfl⟩
  obtain ⟨φ,hφ,hx⟩ := hp _ ⟨V,F,g,f,hg,hf,rfl⟩
  exact ⟨φ,hφ,fun z => by simp [hx,hu z,hv z,he z];ring⟩

theorem full_column [DecidableEq A] (e : A ≃ Row n)
    (hm : M.rank = Fintype.card A) (E : Mat A B) (c : ℕ) :
    ∃ (V : Mat B (Row n)) (p : ℚ[X]), p.coeff 0 ≠ 0 ∧
      ∀ z : ℚ, p.eval z = Multi.major e V (M + z • E) ^ c := by
  obtain ⟨U,hu⟩ := mulVec_surjective_iff_exists_right_inverse.mp
    (mulVec_surjective_iff_rank_eq_card.mpr hm)
  let V := U.submatrix id e.symm
  let p := (pencil (1 : Mat A A) (E * U)).det ^ c
  have he (z : ℚ) : p.eval z = Multi.major e V (M + z • E) ^ c := by
    change evalRingHom z ((pencil _ _).det ^ c) = _
    rw [map_pow,RingHom.map_det]
    have hg (Q : Mat A B) : Multi.major e V Q = (Q * U).det :=
      Matrix.det_submatrix_equiv_self e.symm (Q*U)
    rw [hg,Matrix.add_mul,Matrix.smul_mul,hu]
    congr 2
    ext
    simp [pencil];ring
  refine ⟨V,p,?_,he⟩
  rw [coeff_zero_eq_eval_zero,he,zero_smul,add_zero]
  have hh : Multi.major e V M = (M * U).det :=
    Matrix.det_submatrix_equiv_self e.symm (M*U)
  rw [hh,hu,det_one,one_pow]
  exact one_ne_zero

theorem extra_column [DecidableEq A] (hm : M.rank = Fintype.card A)
    (hs : Multi.Support I T e c (List.replicate a 0 ++ free) mid B)
    (ha : n ≤ a) (hk : a + free.length + mid.length = K)
    (F : Multi.Flag n A) (hf : ∀ h, Simple (flag M E F h) (h.val+1))
    (hex : (∃ h ∈ free, Double (flex M E n h) (h.val+1)) ∨
      (∃ h ∈ mid, Double (flag M E F h) (h.val+1))) :
    Interval (restrictions I T M E) (K+1) := by
  obtain ⟨V,p,hp,he⟩ := full_column e hm E c
  apply Interval.mono _ (high_product hs F V he)
  rw [List.map_append,List.prod_append,← hk]
  apply Interval.unit_mul _ (Submodule.subset_span (Set.mem_singleton p)) hp
  have hfree (h) := (hf h).mono (flag_le F h)
  have h0 := linear_columns (C := flex M E n) (hfree 0) a
  rcases hex with hex|hex
  · rw [show a+free.length+mid.length+1 = a+free.length+1+mid.length by omega]
    exact (h0.extra hfree ha hex).columns hf (by omega) mid
  exact (h0.columns hfree ha free).extra hf (by omega) hex

end OsculatingCongruences.Critical
