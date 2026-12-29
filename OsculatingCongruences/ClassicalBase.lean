module
public import OsculatingCongruences.RepresentationColumns
public import OsculatingCongruences.JetWidth

/-! Rational matrices for a family of absolutely simple factors. -/

@[expose] public section
noncomputable section

namespace OsculatingCongruences.Schur
open Matrix Finset Jet Jet.Rate Representation
variable {d N : ℕ} {Λ : Type}

/-- Ordinary partitions, padded by zero rows. -/
abbrev Label (d N : ℕ) := {v : Fin d → ℕ // Antitone v ∧ ∑ i, v i = N}

instance Label.fintype : Fintype (Label d N) := by
  let f : Label d N → Fin d → Fin (N+1) := fun p i => ⟨p.val i,
    Nat.lt_succ_of_le ((single_le_sum (f := p.val) (fun _ _ => Nat.zero_le _)
      (mem_univ i)).trans p.property.2.le)⟩
  exact Fintype.ofInjective f (fun p q h =>
    Subtype.ext (funext fun i => congrArg Fin.val (congrFun h i)))

def Label.rows (p : Label d N) (i : Fin d) := p.val i + (d-1-i.val)

theorem Label.full (p : Label d N) : FullSize N p.rows := by
  constructor
  · intro i j hij
    have := p.property.1 hij.le
    have : i.val < j.val := hij
    unfold rows
    omega
  · simp only [rows, sum_add_distrib, p.property.2, offset]

theorem Label.unshift (p : Label d N) : part p.rows = p.val := by
  ext i
  simp [part,rows]

/-- These are rational, unnormalised bases. The commutant conditions will
be obtained by restriction from the complex Specht modules. -/
structure System (N : ℕ) (Λ : Type) where
  width : Λ → ℕ
  positive : ∀ p, 0 < width p
  act : ∀ p, Equiv.Perm (Fin N) →* Matrix (Fin (width p)) (Fin (width p)) ℚ
  scalar : ∀ p (M : Matrix (Fin (width p)) (Fin (width p)) ℚ),
    (∀ g, act p g * M = M * act p g) → ∃ c : ℚ, M = c • 1
  orthogonal : ∀ p q, p ≠ q → ∀ M : Matrix (Fin (width p)) (Fin (width q)) ℚ,
    (∀ g, act p g * M = M * act q g) → M = 0

namespace System
variable (s : System N Λ) (p : Λ)

theorem inv (g : Equiv.Perm (Fin N)) : s.act p g * s.act p g.symm = 1 := by
  change s.act p g * s.act p g⁻¹ = 1
  rw [← map_mul, mul_inv_cancel, map_one]

def simple : Simple (Fin N) (s.width p) where
  act := s.act p
  inv := s.inv p
  schur := by
    intro M h
    refine s.scalar p M (fun g => ?_)
    have := congrArg (fun X => s.act p g * X) (h g)
    simpa only [← Matrix.mul_assoc, s.inv, Matrix.one_mul] using this.symm

def hom (A : Type) : Submodule ℚ (Matrix (Fin N → A) (Fin (s.width p)) ℚ) where
  carrier := {E | ∀ (g : Equiv.Perm (Fin N)) x j, E (x ∘ g) j = (E * s.act p g) x j}
  zero_mem' := by simp
  add_mem' := by
    intro X Y hx hy g x j
    simp only [Matrix.add_apply, Matrix.add_mul, hx g x j, hy g x j]
  smul_mem' := by
    intro a X hx g x j
    simp only [Matrix.smul_apply, Matrix.smul_mul, hx g x j]

def mult (A : Type) [Fintype A] := Module.finrank ℚ (s.hom p A)
def basis (A : Type) [Fintype A] : Module.Basis (Fin (s.mult p A)) ℚ (s.hom p A) :=
  Module.finBasis ℚ _
def inc {A : Type} [Fintype A] (i : Fin (s.mult p A)) : Inclusion (s.simple p) A :=
  ⟨s.basis p A i, (s.basis p A i).property⟩

end System

def oneSimple (N : ℕ) : Simple (Fin N) 1 where
  act := fun _ => 1
  inv := by simp
  schur := by
    intro M _
    refine ⟨M 0 0,?_⟩
    ext i j
    simp [Subsingleton.elim i 0,Subsingleton.elim j 0]

namespace System
variable (s : System N (Label d N))
open scoped Classical in
def extend (v : Fin d → ℕ) : Σ w, Simple (Fin N) w :=
  if h : Antitone v ∧ ∑ i, v i = N then ⟨_,s.simple ⟨v,h⟩⟩ else ⟨1,oneSimple N⟩

def extendSize (v : Fin d → ℕ) := (s.extend v).1

def extendSimple (v : Fin d → ℕ) : Simple (Fin N) (s.extendSize v) := (s.extend v).2

theorem extendSize_eq (p : Label d N) : s.extendSize p.val = s.width p := by
  simp [extendSize,extend,p.property]

theorem extendEntries (p : Label d N) (A B : Type) [Fintype A] [Fintype B] :
    entries (s.extendSimple p.val) A B = entries (s.simple p) A B := by
  unfold extendSimple extendSize extend
  rw [dite_eq_left p.property]

def Frobenius : Prop := ∀ p : Label d N,
  s.width p * (∏ i, (p.rows i).factorial) =
    N.factorial * (∏ z ∈ Shape.pairs d, (p.rows z.1 - p.rows z.2))

theorem logWidth (h : s.Frobenius) (p : Label d N) :
    Real.log (s.width p) = score N p.rows := by
  have hz (z) (hm : z ∈ Shape.pairs d) := p.full.1 (mem_filter.mp hm).2
  have he := congrArg (fun x : ℕ => Real.log x) (h p)
  simp only [Nat.cast_mul, Nat.cast_prod] at he
  have hn (i) : ((p.rows i).factorial : ℝ) ≠ 0 := by positivity
  have hp (z) (hm : z ∈ Shape.pairs d) : ((p.rows z.1 - p.rows z.2 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.sub_pos_of_lt (hz z hm)).ne'
  rw [Real.log_mul (by exact_mod_cast (s.positive p).ne') (prod_ne_zero_iff.mpr (fun i _ => hn i)),
    Real.log_mul (by positivity) (prod_ne_zero_iff.mpr hp),
    Real.log_prod (fun i _ => hn i), Real.log_prod hp] at he
  have hv : (∑ z ∈ Shape.pairs d, Real.log ((p.rows z.1 - p.rows z.2 : ℕ) : ℝ)) =
      ∑ z ∈ Shape.pairs d, Real.log ((p.rows z.1 : ℝ) - p.rows z.2) := by
    exact sum_congr rfl fun z hm => by rw [Nat.cast_sub (hz z hm).le]
  unfold score Hook.logHook
  rw [hv] at he
  linarith

theorem hook (h : s.Frobenius) (u : Fin d → ℕ) (hu : FullSize N u) :
    0 < s.extendSize (part u) ∧ Real.log (s.extendSize (part u)) = score N u := by
  let p : Label d N := ⟨part u,part_anti hu.1,hu.total⟩
  have he : p.rows = u := funext (part_eq hu.1)
  rw [show s.extendSize (part u) = s.width p from s.extendSize_eq p]
  exact ⟨s.positive p, by rw [s.logWidth h p,he]⟩

end System
end OsculatingCongruences.Schur
