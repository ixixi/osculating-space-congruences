module
public import OsculatingCongruences.ClassicalBase
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! Explicit rational projections dual to the multiplicity bases.
No completeness or multiplicity assertion is used on either alphabet. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Schur.System
open Matrix Finset Representation Witness
variable {N : ℕ} {Λ A : Type} (s : System N Λ) (p : Λ) {q : Λ}

def out (P : Matrix (Fin (s.width p)) (Fin N → A) ℚ) (g : Equiv.Perm (Fin N)) :=
  Matrix.of fun i x => (s.act p g * P) i (x ∘ g)

def into (E : Matrix (Fin N → A) (Fin (s.width p)) ℚ) (g : Equiv.Perm (Fin N)) :=
  Matrix.of fun x i => (E * s.act p g⁻¹) (x ∘ g) i

def averageOut (P : Matrix (Fin (s.width p)) (Fin N → A) ℚ) :
    Projection (s.simple p) A where
  val := ∑ g, s.out p P g
  equivariant := by
    intro g i x
    rw [Matrix.mul_sum,Matrix.sum_apply,Matrix.sum_apply,
      ← Equiv.sum_comp (Equiv.mulLeft g) (fun h => ((s.simple p).act g.symm * s.out p P h) i x)]
    refine sum_congr rfl fun h _ => ?_
    change (s.act p h * P) i ((x ∘ g) ∘ h) = (s.act p g⁻¹ * s.out p P (g*h)) i x
    conv_rhs => rw [mul_apply]; simp only [out,of_apply]
    rw [← mul_apply,← Matrix.mul_assoc,← map_mul,inv_mul_cancel_left]
    rfl

def averageIn (E : Matrix (Fin N → A) (Fin (s.width p)) ℚ) :
    Inclusion (s.simple p) A where
  val := ∑ g, s.into p E g
  equivariant := by
    intro g x i
    rw [Matrix.sum_mul,Matrix.sum_apply,Matrix.sum_apply,
      ← Equiv.sum_comp (Equiv.mulLeft g) (fun h => (s.into p E h * (s.simple p).act g) x i)]
    refine sum_congr rfl fun h _ => ?_
    change (E * s.act p h⁻¹) ((x ∘ g) ∘ h) i = (s.into p E (g*h) * s.act p g) x i
    conv_rhs => rw [mul_apply]; simp only [into,of_apply]
    rw [← mul_apply,Matrix.mul_assoc,← map_mul,_root_.mul_inv_rev,inv_mul_cancel_right]
    rfl

variable [Fintype A]

theorem averageOut_trace (P : Matrix (Fin (s.width p)) (Fin N → A) ℚ)
    (E : Inclusion (s.simple p) A) :
    trace ((s.averageOut p P).val * E.val) =
      (Fintype.card (Equiv.Perm (Fin N)) : ℚ) * trace (P * E.val) := by
  have he (g : Equiv.Perm (Fin N)) : s.out p P g * E.val =
      s.act p g * P * (E.val * s.act p g.symm) := by
    ext i j
    rw [mul_apply,mul_apply,← Equiv.sum_comp (g.symm.arrowCongr (Equiv.refl A))
      (fun x => (s.act p g * P) i x * (E.val * s.act p g.symm) x j)]
    refine sum_congr rfl fun x _ => ?_
    change _ = (s.act p g * P) i (x ∘ g) * (E.val * (s.simple p).act g.symm) (x ∘ g) j
    rw [← E.equivariant,Function.comp_assoc, Equiv.self_comp_symm,Function.comp_id]
    rfl
  have ht (g : Equiv.Perm (Fin N)) : trace (s.out p P g * E.val) = trace (P * E.val) := by
    rw [he,← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc,← map_mul, show (g.symm : Equiv.Perm _) * g = 1 from inv_mul_cancel g,map_one,Matrix.one_mul]
  simp only [averageOut, Matrix.sum_mul, trace_sum,ht,sum_const,card_univ,nsmul_eq_mul]

theorem averageIn_trace (P : Projection (s.simple p) A)
    (E : Matrix (Fin N → A) (Fin (s.width p)) ℚ) :
    trace (P.val * (s.averageIn p E).val) =
      (Fintype.card (Equiv.Perm (Fin N)) : ℚ) * trace (P.val * E) := by
  have he (g : Equiv.Perm (Fin N)) : P.val * s.into p E g =
      s.act p g * P.val * (E * s.act p g⁻¹) := by
    ext i j
    rw [mul_apply,mul_apply,← Equiv.sum_comp (g.symm.arrowCongr (Equiv.refl A))
      (fun x => (s.act p g * P.val) i x * (E * s.act p g⁻¹) x j)]
    refine sum_congr rfl fun x _ => ?_
    change _ = ((s.simple p).act g.symm.symm * P.val) i (x ∘ g) * (E * s.act p g⁻¹) (x ∘ g) j
    rw [← P.equivariant,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id]
    rfl
  have ht (g : Equiv.Perm (Fin N)) : trace (P.val * s.into p E g) = trace (P.val * E) := by
    rw [he,← Matrix.mul_assoc,trace_mul_cycle,← Matrix.mul_assoc,← map_mul,inv_mul_cancel,
      map_one,Matrix.one_mul]
  simp only [averageIn, Matrix.mul_sum, trace_sum,ht,sum_const,card_univ,nsmul_eq_mul]

theorem intertwines (P : Projection (s.simple p) A) (E : Inclusion (s.simple q) A)
    (g : Equiv.Perm (Fin N)) :
    s.act p g * (P.val * E.val) = (P.val * E.val) * s.act q g := by
  rw [← Matrix.mul_assoc, Matrix.mul_assoc P.val]
  ext i j
  rw [mul_apply,mul_apply,← Equiv.sum_comp (g.symm.arrowCongr (Equiv.refl A))
    (fun x => (s.act p g * P.val) i x * E.val x j)]
  refine sum_congr rfl fun x _ => ?_
  change ((s.simple p).act g.symm.symm * P.val) i (x ∘ g) * E.val (x ∘ g) j = _
  rw [← P.equivariant,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id,E.equivariant]
  rfl

theorem scalar_of_trace (P : Projection (s.simple p) A) (E : Inclusion (s.simple p) A)
    (a : ℚ) (ha : trace (P.val * E.val) = a * s.width p) : P.val * E.val = a • 1 := by
  obtain ⟨c,hc⟩ := s.scalar p _ (s.intertwines p P E)
  rw [hc,trace_smul,trace_one,Fintype.card_fin, smul_eq_mul] at ha
  rw [hc,mul_right_cancel₀ (by exact_mod_cast (s.positive p).ne') ha]

theorem linear_trace {X Y : Type} [Fintype X] [Fintype Y] (l : Matrix X Y ℚ →ₗ[ℚ] ℚ) :
    ∃ P : Matrix Y X ℚ, ∀ E, trace (P * E) = l E := by
  classical
  refine ⟨Matrix.of fun i x => l (Matrix.single x i 1),fun E => ?_⟩
  conv_rhs => rw [matrix_eq_sum_single E]
  simp only [Matrix.trace,diag_apply,mul_apply,of_apply,map_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
  rw [mul_comm, ← smul_eq_mul, ← map_smul]
  simp

theorem exists_proj (i : Fin (s.mult p A)) :
    ∃ P : Projection (s.simple p) A, ∀ j : Fin (s.mult p A),
      P.val * (s.inc p j).val = if i = j then 1 else 0 := by
  let r := (s.width p : ℚ) / Fintype.card (Equiv.Perm (Fin N))
  obtain ⟨l,hl⟩ := LinearMap.exists_extend (r • (s.basis p A).coord i)
  obtain ⟨P,hP⟩ := linear_trace l
  refine ⟨s.averageOut p P,fun j => ?_⟩
  have he : l (s.inc p j).val = r * (if i = j then 1 else 0) := by
    have h := DFunLike.congr_fun hl (s.basis p A j)
    simpa [inc, Module.Basis.coord_apply,eq_comm,Finsupp.single_apply] using h
  have hg : (Fintype.card (Equiv.Perm (Fin N)) : ℚ) ≠ 0 := by positivity
  have h := s.scalar_of_trace p (s.averageOut p P) (s.inc p j) (if i = j then 1 else 0)
    (by rw [averageOut_trace,hP,he, ← mul_assoc, mul_div_cancel₀ _ hg,mul_comm])
  split_ifs at h ⊢ <;> simpa using h

def proj (i : Fin (s.mult p A)) : Projection (s.simple p) A :=
  (s.exists_proj p i).choose

theorem delta (i j : Fin (s.mult p A)) :
    (s.proj p i).val * (s.inc p j).val = if i = j then 1 else 0 :=
  (s.exists_proj p i).choose_spec j

theorem cross (hne : p ≠ q) (i : Fin (s.mult p A)) (j : Fin (s.mult q A)) :
    (s.proj p i).val * (s.inc q j).val = 0 :=
  s.orthogonal p q hne _ (s.intertwines p _ _)

theorem expandIn (E : Inclusion (s.simple p) A) :
    ∃ c : Fin (s.mult p A) → ℚ, E.val = ∑ i, c i • (s.inc p i).val := by
  let M : s.hom p A := ⟨E.val,E.equivariant⟩
  refine ⟨fun i => (s.basis p A).repr M i,?_⟩
  have h := congrArg (s.hom p A).subtype ((s.basis p A).sum_repr M).symm
  simpa only [map_sum,map_smul] using! h

theorem proj_ext (P Q : Projection (s.simple p) A)
    (h : ∀ j : Fin (s.mult p A), P.val * (s.inc p j).val = Q.val * (s.inc p j).val) :
    P.val = Q.val := by
  rw [ext_iff_trace_mul_right]
  intro X
  apply mul_left_cancel₀ (show (Fintype.card (Equiv.Perm (Fin N)) : ℚ) ≠ 0 by positivity)
  rw [← s.averageIn_trace p P,← s.averageIn_trace p Q]
  obtain ⟨c,hc⟩ := s.expandIn p (s.averageIn p X)
  simp only [hc, Matrix.mul_sum, Matrix.mul_smul,h]

def linOut (c : Fin (s.mult p A) → ℚ) : Projection (s.simple p) A where
  val := ∑ i, c i • (s.proj p i).val
  equivariant := by
    intro g j x
    simp only [Matrix.mul_sum,Matrix.mul_smul,Matrix.sum_apply,Matrix.smul_apply,
      Projection.equivariant]

theorem evalOut (c : Fin (s.mult p A) → ℚ) (j : Fin (s.mult p A)) :
    (s.linOut p c).val * (s.inc p j).val = c j • 1 := by
  simp [linOut,Matrix.sum_mul,Matrix.smul_mul,s.delta,smul_ite]

theorem expandOut (P : Projection (s.simple p) A) :
    ∃ c : Fin (s.mult p A) → ℚ, P.val = ∑ i, c i • (s.proj p i).val := by
  choose c hc using fun j : Fin (s.mult p A) =>
    s.scalar p _ (s.intertwines p P (s.inc p j))
  exact ⟨c,s.proj_ext p P (s.linOut p c) (fun j => (hc j).trans (s.evalOut p c j).symm)⟩

end OsculatingCongruences.Schur.System
