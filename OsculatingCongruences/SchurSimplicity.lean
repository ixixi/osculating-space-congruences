module
public import OsculatingCongruences.SchurWeights

/-! Equivariant retractions and Schur's lemma on the highest weight spaces. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Schur.Word
open Matrix Finset Witness
variable {d N : ℕ} {w z : Fin d → ℕ}

theorem act_mul (g h : Equiv.Perm (Fin N)) (v : V d N) :
    act g (act h v) = act (g*h) v := rfl

def rep (N : ℕ) (w : Fin d → ℕ) : Equiv.Perm (Fin N) →* Module.End ℚ (high N w) where
  toFun g := (act g).restrict (fun _ h => high_act h g)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem rep_apply (g : Equiv.Perm (Fin N)) (v : high N w) :
    (rep N w g v).val = act g v.val := rfl

def Stable (T : Submodule ℚ (V d N)) : Prop :=
  ∀ g : Equiv.Perm (Fin N), ∀ v ∈ T, act g v ∈ T

def average (P : End d N) : End d N :=
  Matrix.of fun x y => ∑ g : Equiv.Perm (Fin N), P (x ∘ g) (y ∘ g)

theorem average_fixed (P : End d N) : Fixed Orbit (average P) := by
  rintro x y _ _ ⟨g,rfl,rfl⟩
  exact (Equiv.sum_comp (Equiv.mulLeft g)
    (fun h : Equiv.Perm (Fin N) => P (x ∘ h) (y ∘ h))).symm

theorem average_apply (P : End d N) (v : V d N) :
    average P *ᵥ v = ∑ g : Equiv.Perm (Fin N), act g (P *ᵥ act g⁻¹ v) := by
  funext x
  simp only [average,mulVec,dotProduct,Matrix.of_apply,sum_mul,Finset.sum_apply]
  rw [sum_comm]
  refine sum_congr rfl fun g _ => ?_
  change _ = ∑ y, P (x ∘ g) y * v (y ∘ g.symm)
  rw [← Equiv.sum_comp (g.symm.arrowCongr (Equiv.refl (Fin d)))
    (fun y => P (x ∘ g) y * v (y ∘ g.symm))]
  refine sum_congr rfl fun y _ => ?_
  change _ = P (x ∘ g) (y ∘ g) * v ((y ∘ g) ∘ g.symm)
  rw [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id]

theorem averaged_extension (S T : Submodule ℚ (V d N)) (hs : Stable S) (ht : Stable T)
    (f : S →ₗ[ℚ] T)
    (he : ∀ g (v : S), (f ⟨act g v.val,hs g _ v.property⟩).val = act g (f v).val) :
    ∃ M : End d N, Fixed Orbit M ∧ (∀ v, M *ᵥ v ∈ T) ∧ ∀ v : S, M *ᵥ v.val = (f v).val := by
  obtain ⟨p,hp⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
  let P := LinearMap.toMatrix' (T.subtype ∘ₗ f ∘ₗ p)
  have hP (v : V d N) : P *ᵥ v = (f (p v)).val := by
    change Matrix.toLin' (LinearMap.toMatrix' _) v = _
    rw [Matrix.toLin'_toMatrix']
    rfl
  let r : ℚ := Fintype.card (Equiv.Perm (Fin N))
  have hr : r ≠ 0 := by unfold r; positivity
  refine ⟨r⁻¹ • average P,(fixedSpace Orbit).smul_mem _ (average_fixed P),?_,?_⟩
  · intro v
    rw [smul_mulVec,average_apply]
    exact T.smul_mem _ (T.sum_mem fun g _ => ht g _ (by rw [hP]; exact Subtype.property _))
  intro v
  have hh (g : Equiv.Perm (Fin N)) : act g (P *ᵥ act g⁻¹ v.val) = (f v).val := by
    have hv : p (act g⁻¹ v.val) = ⟨_,hs g⁻¹ _ v.property⟩ :=
      LinearMap.congr_fun hp ⟨_,hs g⁻¹ _ v.property⟩
    rw [hP,hv,he,act_mul,mul_inv_cancel]
    rfl
  rw [smul_mulVec,average_apply]
  simp only [hh,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℚ]
  exact inv_smul_smul₀ hr _

theorem high_scalar {M : End d N} (hm : Fixed Orbit M) (w : Fin d → ℕ)
    (ht : ∀ v, M *ᵥ v ∈ high N w) :
    ∃ c : ℚ, ∀ v ∈ high N w, M *ᵥ v = c • v := by
  obtain ⟨c,hc⟩ := scalar_pair hm w w
  refine ⟨c,fun v hv => ?_⟩
  let y := M *ᵥ v - c • v
  have hy : y ∈ high N w := (high N w).sub_mem (ht _) ((high N w).smul_mem c hv)
  apply sub_eq_zero.mp
  apply dotProduct_self_eq_zero.mp
  change y ⬝ᵥ (M *ᵥ v - c • v) = 0
  rw [dotProduct_sub,hc v hv y hy,dotProduct_smul,smul_eq_mul,sub_self]

theorem high_simple (T : Submodule ℚ (V d N)) (ht : Stable T) (hle : T ≤ high N w)
    {x : V d N} (hx : x ∈ T) (hn : x ≠ 0) : T = high N w := by
  obtain ⟨M,hm,hT,he⟩ := averaged_extension T T ht ht LinearMap.id (fun _ _ => rfl)
  obtain ⟨c,hc⟩ := high_scalar hm w (fun v => hle (hT v))
  have h : c ≠ 0 := by
    intro hz
    have h' : M *ᵥ x = x := he ⟨x,hx⟩
    rw [hc x (hle hx),hz,zero_smul] at h'
    exact hn h'.symm
  exact le_antisymm hle fun v hv => (T.smul_mem_iff h).mp ((hc v hv) ▸ hT v)

theorem high_stable (N : ℕ) (w : Fin d → ℕ) : Stable (high N w) := fun g _ h => high_act h g

theorem high_hom (f : high N w →ₗ[ℚ] high N z)
    (he : ∀ g, rep N z g ∘ₗ f = f ∘ₗ rep N w g) :
    (w = z → ∃ c : ℚ, ∀ v : high N w, (f v).val = c • v.val) ∧
    (w ≠ z → f = 0) := by
  obtain ⟨M,hm,hT,hf⟩ := averaged_extension _ _ (high_stable N w) (high_stable N z) f
    (fun g v => congrArg Subtype.val (LinearMap.congr_fun (he g).symm v))
  constructor
  · rintro rfl
    obtain ⟨c,hc⟩ := high_scalar hm w hT
    exact ⟨c,fun v => (hf v).symm.trans (hc _ v.property)⟩
  intro h
  obtain ⟨c,hc⟩ := scalar_pair hm w z
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change (f v).val = 0
  apply dotProduct_self_eq_zero.mp
  have hh := hc v.val v.property _ (f v).property
  rwa [hf,orthogonal v.property (f v).property h,mul_zero] at hh

end OsculatingCongruences.Schur.Word
