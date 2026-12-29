module
public import OsculatingCongruences.ArithmeticLattice

/-! The standard chart tests use only integral row and column operations. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Arithmetic
open Matrix Jet Rect Chart Jet.Multi Witness MvPolynomial

variable {I A B E α : Type} {n : ℕ} [Fintype A] [Fintype B] [Fintype E]
variable [DecidableEq E]

theorem int_det {D : Type} [Fintype D] [DecidableEq D] {M : Matrix D D (Poly α)}
    (h : ∀ i j, M i j ∈ polyInts α) : M.det ∈ polyInts α := by
  change ∀ i j, ∃ p, MvPolynomial.map (Int.castRingHom ℚ) p = M i j at h
  choose p hp using h
  refine ⟨(Matrix.of p).det,?_⟩
  rw [RingHom.map_det]
  congr 1
  ext i j : 1
  exact hp i j

def OverZ (p : Multi.Fun A B) : Prop :=
  ∀ (α : Type) (Z : Matrix A B (Poly α)), (∀ i j, Z i j ∈ polyInts α) →
    ∃ u ∈ polyInts α, ∀ x, eval x u = p (Z.map (eval x))

omit [Fintype A] [Fintype B] in
theorem OverZ.one : OverZ (1 : Multi.Fun A B) :=
  fun _ _ _ => ⟨1,one_mem _,by simp⟩

omit [Fintype A] [Fintype B] in
theorem OverZ.mul {p q : Multi.Fun A B} (hp : OverZ p) (hq : OverZ q) : OverZ (p*q) := by
  intro α Z hz
  obtain ⟨u,hu,he⟩ := hp α Z hz
  obtain ⟨v,hv,hf⟩ := hq α Z hz
  exact ⟨u*v,mul_mem hu hv,by simp [he,hf]⟩

omit [Fintype A] [Fintype B] in
theorem OverZ.pow {p : Multi.Fun A B} (hp : OverZ p) (c : ℕ) : OverZ (p^c) := by
  intro α Z hz
  obtain ⟨u,hu,he⟩ := hp α Z hz
  exact ⟨u^c,pow_mem hu _,by simp [he]⟩

theorem overZ_minor {F : Flag n A} {h : Height n} {V : Size h → B → ℚ}
    (hf : ∀ i a, F i a ∈ ints) (hv : ∀ j b, V j b ∈ ints) : OverZ (minor F h V) := by
  intro α Z hz
  let R : Matrix (Size h) (Size h) (Poly α) := of fun i j =>
    ∑ a, C (F (pre h i) a) * ∑ b, Z a b * C (V j b)
  refine ⟨R.det,int_det ?_,fun x => ?_⟩
  · intro i j
    exact Subring.sum_mem _ fun a _ => mul_mem (polyInts_C (hf _ _))
      (Subring.sum_mem _ fun b _ => mul_mem (hz a b) (polyInts_C (hv _ _)))
  · rw [RingHom.map_det,minor]
    congr 1
    ext i j
    simp [R,dotProduct,mulVec]

variable (e : A ≃ Row n)

def norm (e : A ≃ Row n) (E : Type) := (center n E).submatrix e id
def std (e : A ≃ Row n) (E : Type) := (standard n E).submatrix e id

def unitChange (e : A ≃ Row n) (E : Type) [Fintype E] [DecidableEq E] :
    Change e (norm e E) E where
  U := 1
  V := 1
  uv := Matrix.one_mul _
  vu := Matrix.one_mul _
  norm := Matrix.mul_one _

omit [Fintype A] in
theorem unit_chart : (unitChange e E).chart = std e E := by
  rw [Change.chart,unitChange]
  simp [Matrix.map_one _ (map_zero _) (map_one _),std]

def Matches (q : Multi.Fun A (Col n E)) (p : P n E) : Prop :=
  OverZ q ∧ ∀ x, eval x p = q ((std e E).map (eval x))

omit [Fintype A] [Fintype E] [DecidableEq E] in
theorem Matches.one : Matches e (1 : Multi.Fun A (Col n E)) 1 := ⟨OverZ.one,by simp⟩

omit [Fintype A] [Fintype E] [DecidableEq E] in
theorem Matches.mul {q r : Multi.Fun A (Col n E)} {p z : P n E}
    (hq : Matches e q p) (hr : Matches e r z) : Matches e (q*r) (p*z) :=
  ⟨hq.1.mul hr.1,by simp [hq.2,hr.2]⟩

def front (n : ℕ) (E : Type) [DecidableEq E] : Matrix (Col n E) (Row n) ℚ :=
  of fun i j => if i = Sum.inl j then 1 else 0

omit [Fintype A] in
theorem front_eq (M : Matrix A (Col n E) ℚ) :
    M * (front n E) = M.submatrix id Sum.inl := by
  ext i j
  simp [Matrix.mul_apply,front,mul_ite]

omit [Fintype A] in
theorem full_matches (c : ℕ) :
    Matches e ((major e (front n E)) ^ c) ((fullMinor n E)^c) := by
  constructor
  · apply OverZ.pow
    intro α Z hz
    refine ⟨(Z.submatrix e.symm Sum.inl).det,int_det (fun i j => hz _ _),fun x => ?_⟩
    rw [major,RingHom.map_det]
    have h := front_eq (n := n) (Z.map (eval x))
    rw [h]
    rfl
  · intro x
    have h := front_eq (n := n) ((std e E).map (eval x))
    rw [map_pow,Pi.pow_apply,major,h,fullMinor,RingHom.map_det]
    congr 2
    ext i j
    simp [std,standard]

theorem zeros : (0:ℚ) ∈ ints := Submodule.zero_mem _
theorem ones : (1:ℚ) ∈ ints := mem_multiples.mpr ⟨1,by simp⟩

theorem singles {D : Type} [DecidableEq D] (i j : D) : (Pi.single i 1 : D → ℚ) j ∈ ints := by
  rw [Pi.single_apply]
  split
  · exact ones
  · exact zeros

theorem basic_int (g : Color n) (i : Fin (n+1)) (a : Row n) : basicFlag g i a ∈ ints := by
  cases i using Fin.cases with
  | zero =>
    cases g with
    | inl l => exact singles _ _
    | inr l => exact ints.add_mem (singles _ _) (singles _ _)
  | succ i => exact singles _ _

omit [Fintype E] in
theorem colVec_int (l : Letter n E) (j : Col n E) : colVec l j ∈ ints := by
  rcases l with (a|b)|c
  · exact singles _ _
  · exact ints.sub_mem (singles _ _) (singles _ _)
  · exact singles _ _

theorem integral_slot (g : Color n) (h : Height n) {p : P n E} (hp : p ∈ slot g h) :
    ∃ q, shared (pull e (basicFlag g)) h q ∧ Matches e q p := by
  obtain ⟨v,u,hv,hz,he⟩ : ∃ (v : Col n E → ℚ) (u : Row n → P n E),
      (∀ (x : Letter n E → ℚ) i, ((standard n E).map (eval x) *ᵥ v) i = eval x (u i)) ∧
      (∀ j, v j ∈ ints) ∧ p = (compressed g h u).det := by
    rcases hp with hp|⟨l,hg,hp⟩
    · exact ⟨Pi.single (.inl (src g)) 1,_,by simp [mulVec_single,standard],singles _,hp⟩
    · subst g
      exact ⟨_,_,colVec_eval l,colVec_int l,hp⟩
  let V : Size h → Col n E → ℚ := Fin.cases v (fun t => Pi.single (.inl (cut g h t)) 1)
  refine ⟨_,probe_is (unitChange e E) (basicFlag g) h V,?_,fun x => ?_⟩
  · apply overZ_minor (fun i a => basic_int g i (e a))
    intro j b
    change ((1 : Matrix _ _ ℚ) *ᵥ V j) b ∈ _
    rw [one_mulVec]
    cases j using Fin.cases with
    | zero => exact hz _
    | succ j => exact singles _ _
  · rw [he,← unit_chart]
    exact (probe_compressed _ g h v u hv x).symm

omit [Fintype A] [Fintype E] [DecidableEq E] in
theorem matches_factors {R : Height n → Set (P n E)} {Q : Height n → Multi.Fun A (Col n E) → Prop}
    (h : ∀ h p, p ∈ R h → ∃ q, Q h q ∧ Matches e q p) (l : List (Height n))
    {p : P n E} (hp : Product (l.map R) p) :
    ∃ q, Factors Q l q ∧ Matches e q p := by
  induction l generalizing p with
  | nil => cases hp; exact ⟨1,.one,Matches.one e⟩
  | cons r l ih =>
    cases hp with
    | cons ha hb =>
      obtain ⟨q,hq,hq'⟩ := h r _ ha
      obtain ⟨z,hz,hz'⟩ := ih hb
      exact ⟨_,.cons hq hz,Matches.mul _ hq' hz'⟩

theorem tests_integral {free mid : List (Height n)} {c : ℕ} {p : P n E}
    (hp : (frame E c free mid).Test p) :
    ∃ q, Test e c free mid q ∧ Matches e q p := by
  obtain ⟨g,u,v,hu,hv,rfl⟩ := hp
  obtain ⟨q,hq,hq'⟩ := matches_factors e (R := slot g) (fun r _ h => integral_slot e g r h) mid hu
  have h (r : Height n) (z : P n E) (hz : z ∈ freeSlot r) :
      ∃ q, independent r q ∧ Matches e q z := by
    obtain ⟨g,hg⟩ := hz
    obtain ⟨q,hq,hq'⟩ := integral_slot e g r hg
    exact ⟨q,⟨_,hq⟩,hq'⟩
  obtain ⟨r,hr,hr'⟩ := matches_factors e h free hv
  exact ⟨_,⟨front n E,_,_,_,hq,hr,rfl⟩,Matches.mul _ (full_matches e c) (Matches.mul _ hq' hr')⟩

end OsculatingCongruences.Arithmetic
