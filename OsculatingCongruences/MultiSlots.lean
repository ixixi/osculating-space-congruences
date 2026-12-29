module
public import OsculatingCongruences.MultiLift

/-! Four possible uses of a minor: padding, a local variable, a shared variable,
or a zero at a prescribed different point. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Jet.Multi
open Matrix Rect Chart MvPolynomial

variable {A B E ι : Type} {n : ℕ} [Fintype A] [Fintype B] [Fintype E]
variable [DecidableEq B] [DecidableEq E]
variable {e : A ≃ Row n} {M : Matrix A B ℚ} (D : Change e M E)

def pull (e : A ≃ Row n) (F : Flag n (Row n)) : Flag n A :=
  fun i => F i ∘ e

def transform (X : Matrix A B ℚ) := (X * D.U).submatrix e.symm id

omit [Fintype A] in
theorem transform_ne {X : Matrix A B ℚ} (h : ∀ c : ℚ, X ≠ c • M) (c : ℚ) :
    transform D X ≠ c • center n E := by
  intro he
  have hc : X * D.U = c • (M * D.U) := by
    rw [D.norm]
    ext i j
    simpa [transform] using congrArg (fun Q : Matrix _ _ ℚ => Q (e i) j) he
  apply h c
  simpa [Matrix.mul_assoc,D.uv,Matrix.smul_mul] using congrArg (· * D.V) hc

omit [Fintype A] in
theorem transform_eval (x : Letter n E → ℚ) :
    transform D (D.chart.map (eval x)) = (standard n E).map (eval x) := by
  have ht := congrArg (fun Q : Matrix _ _ (P n E) => Q.map (eval x)) D.standard_at
  ext i j
  simpa [transform,Matrix.mul_apply] using congrArg (fun Q : Matrix _ _ ℚ => Q i j) ht

def probe (F : Flag n (Row n)) (h : Height n) (V : Size h → Col n E → ℚ) : Fun A B :=
  minor (pull e F) h (fun j => D.U *ᵥ V j)

theorem probe_is (F : Flag n (Row n)) (h : Height n) (V : Size h → Col n E → ℚ) :
    shared (pull e F) h (probe D F h V) := ⟨_,rfl⟩

theorem probe_eval (F : Flag n (Row n)) (h : Height n) (V : Size h → Col n E → ℚ)
    (X : Matrix A B ℚ) :
    probe D F h V X =
    (Matrix.of fun i j => paired (transform D X) (F (pre h i)) (V j)).det := by
  unfold probe minor
  congr 1
  ext i j
  simp only [of_apply,pull,paired,mulVec_mulVec,dotProduct]
  rw [← Equiv.sum_comp e.symm]
  simp [transform,mulVec]

def basicFlag (g : Color n) : Flag n (Row n) :=
  Fin.cases (match g with
    | .inl a => Pi.single a.1 1
    | .inr i => Pi.single i.1 1 + Pi.single 0 1) (fun k => Pi.single (tailRow g k) 1)

def colVec : Letter n E → Col n E → ℚ
  | .inl (.inl a) => Pi.single (.inl a.2.val) 1
  | .inl (.inr i) => Pi.single (.inl i.val) 1 - Pi.single (.inl 0) 1
  | .inr (_,j) => Pi.single (.inr j) 1

omit [Fintype A] [DecidableEq B] in
theorem colVec_eval (l : Letter n E) (x : Letter n E → ℚ) (i : Row n) :
    ((standard n E).map (eval x) *ᵥ colVec l) i = eval x (Rect.column l i) := by
  rcases l with (⟨a,b,h⟩|⟨i,h⟩)|⟨a,e⟩ <;>
    simp [colVec,Rect.column,mulVec_sub,mulVec_single,standard]

theorem probe_compressed (g : Color n) (h : Height n) (v : Col n E → ℚ)
    (u : Row n → P n E)
    (hv : ∀ (x : Letter n E → ℚ) i, ((standard n E).map (eval x) *ᵥ v) i = eval x (u i))
    (x : Letter n E → ℚ) :
    probe D (basicFlag g) h
      (Fin.cases v (fun t => Pi.single (.inl (cut g h t)) 1)) (D.chart.map (eval x)) =
      eval x (compressed g h u).det := by
  rw [probe_eval,transform_eval,RingHom.map_det]
  congr 1
  ext i j
  let w : Row n → P n E := Fin.cases u (fun t i => square i (cut g h t)) j
  have hw (a : Row n) :
      ((standard n E).map (eval x) *ᵥ
        (Fin.cases v (fun t => Pi.single (.inl (cut g h t)) 1) j)) a = eval x (w a) := by
    cases j using Fin.cases with
    | zero => simpa [w] using hv x a
    | succ j => simp [w,mulVec_single,standard]
  cases i using Fin.cases with
  | zero =>
    change paired _ (basicFlag g 0) _ = eval x (fromHead g w)
    cases g <;> simp [basicFlag,paired,add_dotProduct,hw,fromHead]
  | succ i =>
    change paired _ (basicFlag g (Fin.castLE (Nat.le_of_lt_succ h.isLt) i).succ) _ =
      eval x (w (cut g h i))
    simp [basicFlag,paired]
    exact hw _

variable {X : ι → Matrix A B ℚ} (D' : ∀ i, Change e (X i) E) (a : ι)
def charts := fun i => (D' i).chart

theorem slot_lift (g : Color n) (h : Height n) {p : P n E} (hp : p ∈ slot g h) :
    ∃ q u, shared (pull e (basicFlag g)) h q ∧ Lift (charts D') q u ∧ u a = p := by
  obtain ⟨v,u,hv,he⟩ : ∃ (v : Col n E → ℚ) (u : Row n → P n E),
      (∀ (x : Letter n E → ℚ) i, ((standard n E).map (eval x) *ᵥ v) i = eval x (u i)) ∧
      p = (compressed g h u).det := by
    rcases hp with hp|⟨l,hg,hp⟩
    · exact ⟨Pi.single (.inl (src g)) 1,_,by simp [mulVec_single,standard],hp⟩
    · subst g
      exact ⟨_,_,colVec_eval l,hp⟩
  let V : Size h → Col n E → ℚ := Fin.cases v (fun t => Pi.single (.inl (cut g h t)) 1)
  obtain ⟨z,hz⟩ := minor_lift (charts D') (pull e (basicFlag g)) h (fun j => (D' a).U *ᵥ V j)
  refine ⟨_,_,probe_is (D' a) (basicFlag g) h V,hz,?_⟩
  apply MvPolynomial.funext
  intro x
  rw [he,hz]
  exact probe_compressed _ g h v u hv x

omit [Fintype A] in
theorem full_lift (c : ℕ) :
    ∃ (V : Matrix B (Row n) ℚ), ∃ u, Lift (charts D') (major e V ^ c) u ∧ Leads 0 (u a) := by
  let V := (D' a).U.submatrix id Sum.inl
  obtain ⟨u,hu⟩ := major_lift (charts D') e V c
  refine ⟨V,u,hu,leads_one ?_⟩
  rw [hu.origin,charts,(D' a).origin,Pi.pow_apply,major]
  have he : ((X a * V).submatrix e.symm id) = 1 := by
    ext i j
    change (X a * (D' a).U) (e.symm i) (.inl j) = _
    rw [(D' a).norm]
    simp [center,Matrix.one_apply,eq_comm]
  rw [he,det_one,one_pow]

theorem separate_lift [Fintype ι] (hd : Distinct X) :
    ∃ F : Flag n A, ∀ h : Height n, ∀ i, i ≠ a →
      ∃ p u, shared F h p ∧ Lift (charts D') p u ∧ Leads 0 (u a) ∧ constantCoeff (u i) = 0 := by
  classical
  let Y := fun i : {j // j ≠ a} => transform (D' a) (X i)
  obtain ⟨F,hF⟩ := flag_separation Y (fun i => transform_ne (D' a) (hd _ _ i.property))
  refine ⟨pull e F,fun h i hi => ?_⟩
  obtain ⟨W,hw,hz⟩ := hF ⟨i,hi⟩
  let V := W ∘ pre h
  obtain ⟨u,hu⟩ := minor_lift (charts D') (pull e F) h (fun j => (D' a).U *ᵥ V j)
  change Lift _ (probe (D' a) F h V) u at hu
  refine ⟨_,_,probe_is _ _ _ _,hu,leads_one ?_,?_⟩
  · rw [hu.origin,charts,(D' a).origin,probe_eval]
    have he : transform (D' a) (X a) = center n E := by
      unfold transform
      rw [(D' a).norm]
      ext j k
      simp
    rw [he]
    convert det_one (R := ℚ) (n := Size h) using 2
    ext j k
    simp [V,hw,Matrix.one_apply,pre]
  · rw [hu.origin,charts,(D' i).origin,probe_eval]
    apply det_eq_zero_of_row_eq_zero 0
    exact fun j => hz (pre h j)

end OsculatingCongruences.Jet.Multi
