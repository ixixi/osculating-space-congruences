module
public import OsculatingCongruences.SchurBranch
public import OsculatingCongruences.ModelProof.Frobenius
public import OsculatingCongruences.ModelProof.SchurLift
public import OsculatingCongruences.ModelProof.WordTransfer

/-! Construction of the rational Specht family and verification of all its laws. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Schur
namespace Word
open Matrix Finset Witness
variable (d N : ℕ)

def family : Specht d N where
  space a := high N a.val
  nonzero a := by
    obtain ⟨v,hv,hn⟩ := high_exists N a
    exact ⟨⟨⟨v,hv⟩,0,fun h => hn (congrArg Subtype.val h)⟩⟩
  act a := rep N a.val

theorem family_split : (family d N).Split := by
  intro a f hf
  obtain ⟨c,hc⟩ := (high_hom (w := a.val) (z := a.val) f hf).1 rfl
  exact ⟨c,LinearMap.ext fun v => Subtype.ext (hc v)⟩

theorem family_distinct : (family d N).Distinct := by
  intro a b hab f hf
  exact (high_hom (w := b.val) (z := a.val) f hf).2 (fun h => hab (Subtype.ext h.symm))

theorem family_dimensions : (family d N).Dimensions :=
  Frobenius.formula multiplicity multiplicity_zero (fun _ => branching) N

theorem family_weights : (family d N).WordWeights := by
  intro a w f he hn hw
  let F : high N a.val →ₗ[ℚ] high N w := f.codRestrict _ (fun x M ht hm =>
    hw M hm (fun i j h => ht j i h) x)
  have hf : ∀ g, rep N w g ∘ₗ F = F ∘ₗ rep N a.val g :=
    fun g => LinearMap.ext fun v => Subtype.ext (funext fun y => (he g v y).symm)
  by_contra h
  have hz := (high_hom F hf).2 (Ne.symm h)
  apply hn
  exact LinearMap.ext fun v => congrArg Subtype.val (LinearMap.congr_fun hz v)

theorem family_evaluation : (family d N).WordEvaluation := by
  intro v
  let S := Submodule.span ℚ {v : V d N | ∃ a : Label d N, ∃ f : high N a.val →ₗ[ℚ] V d N,
    (∀ g x y, f (rep N a.val g x) y = f x (y ∘ g)) ∧ ∃ t, v = f t}
  change v ∈ S
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := S), Submodule.mem_dualCoannihilator]
  intro φ hφ
  let u : V d N := fun x => φ (Pi.single x 1)
  have hu (y : V d N) : φ y = u ⬝ᵥ y := by
    have hy : y = ∑ x, y x • (Pi.single x (1:ℚ) : V d N) := by
      funext x
      simp [Finset.sum_apply,Pi.single_apply]
    conv_lhs => rw [hy,map_sum]
    exact sum_congr rfl fun x _ => by rw [map_smul,smul_eq_mul,mul_comm]
  by_cases h : u = 0
  · rw [hu,h,zero_dotProduct]
  obtain ⟨a,M,hm,hv,hn⟩ := high_minimum u h
  let f : high N a.val →ₗ[ℚ] V d N := Mᵀ.mulVecLin.comp (high N a.val).subtype
  have he (g : Equiv.Perm (Fin N)) (x : high N a.val) (y : W d N) :
      f (rep N a.val g x) y = f x (y ∘ g) :=
    congrFun (fixed_act (Descent.fixed_transpose hm) g x.val).symm y
  have hz : φ (Mᵀ *ᵥ (M *ᵥ u)) = 0 :=
    (Submodule.mem_dualAnnihilator φ).mp hφ _ (Submodule.subset_span
      ⟨a,f,he,⟨M *ᵥ u,hv⟩,rfl⟩)
  rw [hu,dotProduct_mulVec,vecMul_transpose,dotProduct_self_eq_zero] at hz
  exact (hn hz).elim

theorem family_laws : (family d N).Laws :=
  (family d N).laws_of_rational (family_split d N) (family_distinct d N) (family_dimensions d N)
    ((family d N).evaluation_of_words (family_evaluation d N))
    ((family d N).weights_of_words (family_weights d N))

end Word

/-- The representation properties used by the polynomial construction. -/
def SpechtTheorem (d : ℕ) := ∀ N, ∃ s : Specht d N, s.Laws

/-- Rational Schur--Weyl decomposition, highest weights, Schur's lemma
and the Frobenius dimensions, in every dimension and every degree. -/
theorem spechtTheorem (d : ℕ) : SpechtTheorem d :=
  fun N => ⟨Word.family d N,Word.family_laws d N⟩

end OsculatingCongruences.Schur
