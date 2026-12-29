module
public import OsculatingCongruences.ClassicalAverage

/-! Matrix units on a pair of alphabets. Only the output needs to be
exhausted by the given list of simple modules. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Schur.System
open Matrix Finset Representation Witness
variable {N : ℕ} {Λ A B : Type} (s : System N Λ) (p : Λ)
  [Fintype A] [Fintype B]

def Complete (A : Type) [Fintype A] : Prop :=
  ∀ M : Matrix (Fin N → A) (Fin N → A) ℚ,
    (∀ p (E : Inclusion (s.simple p) A), M * E.val = 0) → M = 0

def unit (i : Fin (s.mult p A)) (j : Fin (s.mult p B)) :=
  (s.inc p i).val * (s.proj p j).val

def component (i : Fin (s.mult p A)) (j : Fin (s.mult p B)) :=
  entry (s.proj p i) (s.inc p j) ⟨0,s.positive p⟩

theorem fixed (i : Fin (s.mult p A)) (j : Fin (s.mult p B)) :
    Fixed Orbit (s.unit p i j) := unit_fixed _ _

omit [Fintype B] in
theorem pull (P : Projection (s.simple p) A) (M : Matrix (Fin N → A) (Fin N → B) ℚ)
    (h : Fixed Orbit M) (g : Equiv.Perm (Fin N)) (j : Fin (s.width p)) (x : Fin N → B) :
    (P.val * M) j (x ∘ g) = ((s.simple p).act g.symm * (P.val * M)) j x := by
  rw [← Matrix.mul_assoc, mul_apply,mul_apply,
    ← Equiv.sum_comp (g.symm.arrowCongr (Equiv.refl A)) (fun z => P.val j z * M z (x ∘ g))]
  refine sum_congr rfl fun y _ => ?_
  rw [h y x _ _ ⟨g,rfl,rfl⟩,← P.equivariant]
  rfl

omit [Fintype A] in
theorem push (E : Inclusion (s.simple p) B) (M : Matrix (Fin N → A) (Fin N → B) ℚ)
    (h : Fixed Orbit M) (g : Equiv.Perm (Fin N)) (x : Fin N → A) (j : Fin (s.width p)) :
    (M * E.val) (x ∘ g) j = ((M * E.val) * (s.simple p).act g) x j := by
  rw [Matrix.mul_assoc,mul_apply,mul_apply,
    ← Equiv.sum_comp (g.symm.arrowCongr (Equiv.refl B)) (fun z => M (x ∘ g) z * E.val z j)]
  refine sum_congr rfl fun y _ => ?_
  rw [h x y _ _ ⟨g,rfl,rfl⟩,← E.equivariant]
  rfl

theorem component_mul (i : Fin (s.mult p A)) (j : Fin (s.mult p B))
    (M : Matrix (Fin N → A) (Fin N → B) ℚ) (h : Fixed Orbit M) :
    (s.proj p i).val * M * (s.inc p j).val = s.component p i j M • 1 := by
  obtain ⟨a,ha⟩ := acts (s.proj p i) (s.inc p j) M h
  simp [component,entry,ha]

theorem expand_row (i : Fin (s.mult p A)) (M : Matrix (Fin N → A) (Fin N → B) ℚ)
    (h : Fixed Orbit M) : (s.proj p i).val * M =
      ∑ j : Fin (s.mult p B), s.component p i j M • (s.proj p j).val := by
  apply s.proj_ext p ⟨_,s.pull p (s.proj p i) M h⟩ (s.linOut p (fun j => s.component p i j M))
  intro j
  exact (s.component_mul p i j M h).trans (s.evalOut p (fun k => s.component p i k M) j).symm

variable [Fintype Λ]

theorem resolution [DecidableEq A] (ha : s.Complete A) :
    ∑ p, ∑ i : Fin (s.mult p A), s.unit p i i = 1 := by
  apply sub_eq_zero.mp
  apply ha
  intro q E
  rw [Matrix.sub_mul, Matrix.one_mul]
  obtain ⟨c,hc⟩ := s.expandIn q E
  rw [hc,Matrix.mul_sum,sub_eq_zero]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_smul,Matrix.sum_mul,sum_eq_single q]
  · rw [Matrix.sum_mul,sum_eq_single j]
    · simp [unit,Matrix.mul_assoc,s.delta]
    · intro k _ hk
      simp [unit,Matrix.mul_assoc,s.delta,hk]
    · simp
  · intro p _ hp
    simp [unit,Matrix.sum_mul,Matrix.mul_assoc,s.cross p hp]
  · simp

theorem expand (ha : s.Complete A) (M : Matrix (Fin N → A) (Fin N → B) ℚ)
    (h : Fixed Orbit M) : M =
      ∑ p, ∑ i : Fin (s.mult p A), ∑ j : Fin (s.mult p B), s.component p i j M • s.unit p i j := by
  classical
  conv_lhs => rw [← Matrix.one_mul M, ← s.resolution ha]
  simp only [Matrix.sum_mul,unit,Matrix.mul_assoc,s.expand_row _ _ M h,Matrix.mul_sum,
    Matrix.mul_smul]

theorem expand_power (ha : s.Complete A) (X : Matrix A B ℚ) : power (Fin N) X =
    ∑ p, ∑ i : Fin (s.mult p A), ∑ j : Fin (s.mult p B),
      s.component p i j (power (Fin N) X) • s.unit p i j :=
  s.expand ha _ (power_fixed _ _)

abbrev Index (A B : Type) [Fintype A] [Fintype B] :=
  Σ p : Λ, Fin (s.mult p A) × Fin (s.mult p B)

def index (A B : Type) [Fintype A] [Fintype B] :=
  (Fintype.equivFin (s.Index A B)).symm

open scoped Classical in
omit [Fintype Λ] in
theorem extraction (a b : s.Index A B) :
    (s.proj a.1 a.2.1).val * s.unit b.1 b.2.1 b.2.2 * (s.inc a.1 a.2.2).val =
    if a = b then 1 else 0 := by
  rcases a with ⟨p,i,j⟩
  rcases b with ⟨q,u,v⟩
  simp only [unit, ← Matrix.mul_assoc]
  by_cases h : p = q
  · subst q
    by_cases hi : i = u
    · subst u
      by_cases hj : j = v
      · subst v
        simp [s.delta]
      · simp [s.delta,hj,Ne.symm hj]
    · simp [s.delta,hi]
  · simp [s.cross p h,h]

def singleUnit (a : s.Index A B) := s.unit a.1 a.2.1 a.2.2
def coeff (M : Matrix (Fin N → A) (Fin N → B) ℚ) (a : s.Index A B) :=
  s.component a.1 a.2.1 a.2.2 M

theorem expandIndex (ha : s.Complete A) (M : Matrix (Fin N → A) (Fin N → B) ℚ)
    (h : Fixed Orbit M) :
    M = ∑ i, s.coeff M (s.index A B i) • s.singleUnit (s.index A B i) := by
  refine Eq.trans ?_ ((s.index A B).sum_comp
    (fun a => s.coeff M a • s.singleUnit a)).symm
  rw [Fintype.sum_sigma]
  simp only [Fintype.sum_prod_type,coeff,singleUnit]
  exact s.expand ha _ h

def split (ha : s.Complete A) (B : Type) [Fintype B] :
    SplitBlocks (Orbit (I := Fin N) (A := A) (B := B)) where
  count := Fintype.card (s.Index A B)
  width := fun k => s.width (s.index A B k).1
  unit := fun k => s.singleUnit (s.index A B k)
  left := fun k => let a := s.index A B k; (s.proj a.1 a.2.1).val
  right := fun k => let a := s.index A B k; (s.inc a.1 a.2.2).val
  fixed := fun k => let a := s.index A B k; s.fixed a.1 a.2.1 a.2.2
  factor := fun k => let a := s.index A B k;
    ⟨(s.inc a.1 a.2.1).val,(s.proj a.1 a.2.2).val,rfl⟩
  expand := fun M h => ⟨fun i => s.coeff M (s.index A B i),s.expandIndex ha _ h⟩
  extract := by
    intro a b
    simpa only [Equiv.apply_eq_iff_eq] using! s.extraction (s.index A B a) (s.index A B b)

end OsculatingCongruences.Schur.System
