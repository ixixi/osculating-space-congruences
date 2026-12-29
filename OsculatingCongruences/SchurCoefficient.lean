module
public import OsculatingCongruences.SchurTriangular
public import OsculatingCongruences.ClassicalTensor
public import OsculatingCongruences.ClassicalRank

/-! From highest weights on abstract tensor Hom spaces to rectangular coefficients. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Schur
open Matrix Finset Jet Jet.Multi Jet.Rect Representation Witness
variable {A B : Type} [Fintype A] [Fintype B] {n N : ℕ}
  {e : A ≃ Row n} {v : ShapeIndex n} {p : Multi.Fun A B}

namespace System
variable (s : System N (Label (n+2) N)) (a : Label (n+2) N)

/-- The usual highest-weight characterization on the dual of a Schur
module. A covector transforms by precomposition, with no inverse. -/
def Weights [DecidableEq A] (e : A ≃ Row n) : Prop :=
  ∀ (a : Label (n+2) N) (w : ShapeIndex n)
    (l : Module.Dual ℚ (s.tensorHom a (A → ℚ))), l ≠ 0 →
    (∀ L : Matrix A A ℚ, IsUnit L → lower e L →
      ∀ f g : s.tensorHom a (A → ℚ),
        (∀ x, g.val x = PiTensorProduct.map (fun _ => L.mulVecLin) (f.val x)) →
        l g = character e w L * l f) → w = a.val

def Off (p : Multi.Fun A B) :=
  ∃ φ : Mat (Fin N) A B →ₗ[ℚ] ℚ, (∀ X, φ (power (Fin N) X) = p X) ∧
    ∀ i : Fin (s.mult a A), ∀ j : Fin (s.mult a B), φ (s.unit a i j) = 0

def away (A B : Type) [Fintype A] [Fintype B] : Submodule ℚ (Multi.Fun A B) where
  carrier := {p | s.Off a p}
  zero_mem' := ⟨0,by simp⟩
  add_mem' := by
    rintro _ _ ⟨φ,hφ,zφ⟩ ⟨ψ,hψ,zψ⟩
    exact ⟨φ+ψ,by simp [hφ,hψ],by simp [zφ,zψ]⟩
  smul_mem' := by
    rintro c _ ⟨φ,hφ,zφ⟩
    exact ⟨c • φ,by simp [hφ],by simp [zφ]⟩

theorem away_of_mem {b : Label (n+2) N} (h : b ≠ a)
    (hp : p ∈ entries (s.simple b) A B) : p ∈ s.away a A B := by
  obtain ⟨φ,hφ,zφ⟩ := s.supported b hp
  exact ⟨φ,hφ,zφ a h⟩

variable [DecidableEq A] [DecidableEq B]

theorem away_eval (hp : p ∈ s.away a A B) (φ : Mat (Fin N) A B →ₗ[ℚ] ℚ)
    (hφ : ∀ X, φ (power (Fin N) X) = p X) (E : Inclusion (s.simple a) A)
    (j : Fin (s.mult a B)) : φ (E.val * (s.proj a j).val) = 0 := by
  obtain ⟨ψ,hψ,zψ⟩ := hp
  have h := Arithmetic.on_invariants (φ-ψ) (by simp [hφ,hψ]) _ (unit_fixed E (s.proj a j))
  rw [LinearMap.sub_apply,sub_eq_zero] at h
  rw [h]
  obtain ⟨c,hc⟩ := s.expandIn a E
  rw [hc,Matrix.sum_mul,map_sum]
  exact sum_eq_zero fun i _ => by rw [Matrix.smul_mul,map_smul,← unit,zψ i j,smul_zero]

def functional (φ : Mat (Fin N) A B →ₗ[ℚ] ℚ) (j : Fin (s.mult a B)) :
    Module.Dual ℚ (s.tensorHom a (A → ℚ)) where
  toFun f := φ ((s.homEquiv a A f).val * (s.proj a j).val)
  map_add' _ _ := by simp [Matrix.add_mul]
  map_smul' _ _ := by simp [Matrix.smul_mul]

theorem translate_away (hw : s.Weights e) (hv : v ≠ a.val) (hp : Realized N p)
    (ht : ∀ L : Matrix A A ℚ, IsUnit L → lower e L →
      translate L 1 p - character e v L • p ∈ s.away a A B) :
    p ∈ s.away a A B := by
  obtain ⟨φ,hφ⟩ := hp
  refine ⟨φ,hφ,fun i j => ?_⟩
  have hz : s.functional a φ j = 0 := by
    by_contra hn
    apply hv
    refine hw a v _ hn (fun L hu hl f g hg => ?_)
    have he : (s.homEquiv a A g).val = power (Fin N) L * (s.homEquiv a A f).val := by
      ext x y
      have hc := congrFun (s.homEquiv_apply a g (Pi.single y 1)) x
      rw [hg,power_map,← s.homEquiv_apply,mulVec_mulVec,mulVec_single_one,mulVec_single_one] at hc
      exact hc
    let ψ : Mat (Fin N) A B →ₗ[ℚ] ℚ :=
      { toFun := fun Y => φ (power (Fin N) L * Y) - character e v L * φ Y
        map_add' := by intro X Y; simp [Matrix.mul_add,mul_add]; ring
        map_smul' := by intro c X; simp [Matrix.mul_smul]; ring }
    have hh (X) : ψ (power (Fin N) X) =
        (translate L 1 p - character e v L • p) X := by
      simp [ψ,← power_mul,hφ,translate]
    have H := s.away_eval a (ht L hu hl) ψ hh
      ⟨_,(s.homEquiv a A f).property⟩ j
    simp only [functional,LinearMap.coe_mk,AddHom.coe_mk,he,Matrix.mul_assoc]
    exact sub_eq_zero.mp H
  have h := LinearMap.congr_fun hz ((s.homEquiv a A).symm (s.basis a A i))
  simpa [functional,unit,inc] using h

theorem sum_entries (ha : s.Complete A) (P : Label (n+2) N → Prop) (hp : Realized N p)
    (hz : ∀ b, ¬P b → p ∈ s.away b A B) :
    p ∈ Submodule.span ℚ {q | ∃ b, P b ∧ q ∈ entries (s.simple b) A B} := by
  classical
  obtain ⟨φ,hφ⟩ := hp
  have he : p = ∑ b, ∑ i : Fin (s.mult b A), ∑ j : Fin (s.mult b B),
      φ (s.unit b i j) • (fun X => s.component b i j (power (Fin N) X)) := by
    funext X
    rw [← hφ,s.expand_power ha]
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [he]
  refine Submodule.sum_mem _ (fun b _ => Submodule.sum_mem _ (fun i _ =>
    Submodule.sum_mem _ (fun j _ => ?_)))
  by_cases hb : P b
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b,hb,
      Submodule.subset_span ⟨s.proj b i,s.inc b j,⟨0,s.positive b⟩,rfl⟩⟩)
  rw [unit,s.away_eval b (hz b hb) φ hφ,zero_smul]
  exact Submodule.zero_mem _

theorem stable_away (ha : s.Complete A) : Invariant (s.away a A B) := by
  intro L R hu hv f hf
  obtain ⟨φ,hφ,zφ⟩ := hf
  have h := s.sum_entries ha (· ≠ a) (p := f) ⟨φ,hφ⟩ (by
    intro b hb
    rw [not_not] at hb
    subst b
    exact ⟨φ,hφ,zφ⟩)
  clear hφ
  induction h using Submodule.span_induction with
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ ih jh => exact Submodule.add_mem _ ih jh
  | smul c _ _ ih => exact Submodule.smul_mem _ c ih
  | mem f h =>
    obtain ⟨b,hb,hf⟩ := h
    exact s.away_of_mem a hb (s.stable_entries b _ _ hu hv _ hf)

theorem standard_entries (ha : s.Complete A) (hw : s.Weights e)
    (hp : Seed e B (standardFlag e) a.val p) : p ∈ entries (s.simple a) A B := by
  have hr : Realized N p := a.property.2 ▸ real_seed hp
  refine Submodule.span_le.mpr ?_
    (s.sum_entries ha (a = ·) hr ?_)
  · rintro q ⟨b,rfl,h⟩
    exact h
  · intro b hb
    apply s.translate_away b hw (fun h => hb (Subtype.ext h)) hr
    intro L _ hl
    rw [seed_character hl hp,sub_self]
    exact Submodule.zero_mem _

theorem columns_le (ha : s.Complete A) (hw : s.Weights e) :
    Columns e B a.val ≤ entries (s.simple a) A B := by
  apply Submodule.span_le.mpr
  rintro p ⟨F,hp⟩
  by_cases h : p = 0
  · rw [h]; exact Submodule.zero_mem _
  obtain ⟨L,hL,hs⟩ := standardize (B := B) e F
  obtain ⟨q,c,hq,rfl⟩ := hs hp h
  exact Submodule.smul_mem _ _ (s.stable_entries a _ _ hL isUnit_one _
    (s.standard_entries a ha hw hq))

end System
end OsculatingCongruences.Schur
