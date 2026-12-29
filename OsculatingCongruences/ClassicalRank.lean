module
public import OsculatingCongruences.ClassicalUnits

/-! Rectangular rank and functoriality, including singular matrices. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Schur.System
open Matrix Finset Representation Witness
variable {N : ℕ} {Λ A B C : Type} (s : System N Λ) (p : Λ)
  [Fintype A] [Fintype B] [Fintype C]

def block (M : Matrix (Fin N → A) (Fin N → B) ℚ) :=
  Matrix.of fun (i : Fin (s.mult p A)) (j : Fin (s.mult p B)) => s.component p i j M

def schurMap (X : Matrix A B ℚ) := s.block p (power (Fin N) X)

/-- Postcomposition on each Hom space in the chosen bases. -/
theorem post (M : Matrix (Fin N → A) (Fin N → B) ℚ) (h : Fixed Orbit M)
    (j : Fin (s.mult p B)) :
    M * (s.inc p j).val =
      ∑ i : Fin (s.mult p A), s.block p M i j • (s.inc p i).val := by
  obtain ⟨c,hc⟩ := s.expandIn p (A := A) ⟨_, s.push p (s.inc p j) M h⟩
  change M * (s.inc p j).val = _ at hc
  rw [hc]
  refine sum_congr rfl fun i _ => ?_
  have he := s.component_mul p i j M h
  rw [Matrix.mul_assoc,hc,Matrix.mul_sum,sum_eq_single i] at he
  · rw [Matrix.mul_smul,s.delta,ite_eq_left rfl] at he
    have he' := congrArg (fun Z : Matrix (Fin (s.width p)) (Fin (s.width p)) ℚ =>
      Z ⟨0,s.positive p⟩ ⟨0,s.positive p⟩) he
    simp only [Matrix.smul_apply,Matrix.one_apply_eq,smul_eq_mul,mul_one] at he'
    rw [he']
    rfl
  · intro k _ hk
    simp [Matrix.mul_smul,s.delta,Ne.symm hk]
  · simp

theorem block_mul (M : Matrix (Fin N → A) (Fin N → B) ℚ) (L : Matrix (Fin N → B) (Fin N → C) ℚ)
    (h : Fixed Orbit M) : s.block p (M * L) = s.block p M * s.block p L := by
  ext i j
  change ((s.proj p i).val * (M * L) * (s.inc p j).val) _ _ = _
  rw [← Matrix.mul_assoc,s.expand_row p i M h]
  simp only [Matrix.sum_mul, Matrix.smul_mul, Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  conv_rhs => rw [mul_apply]
  rfl

theorem schurMap_mul (X : Matrix A B ℚ) (Y : Matrix B C ℚ) :
    s.schurMap p (X * Y) = s.schurMap p X * s.schurMap p Y := by
  rw [schurMap,power_mul]
  exact s.block_mul p _ _ (power_fixed _ _)

theorem schurMap_one [DecidableEq A] : s.schurMap p (1 : Matrix A A ℚ) = 1 := by
  rw [schurMap,power_one]
  ext i j
  by_cases hij : i = j <;> simp [block,component,entry,s.delta,Matrix.one_apply,hij]

abbrev Fibre (A : Type) [Fintype A] :=
  ∀ p : Λ, Fin (s.width p) → Fin (s.mult p A) → ℚ

def readVec (A : Type) [Fintype A] : ((Fin N → A) → ℚ) →ₗ[ℚ] s.Fibre A where
  toFun v := fun p r i => ((s.proj p i).val *ᵥ v) r
  map_add' := by intro v w; ext p i j; simp [mulVec_add]
  map_smul' := by intro c v; ext p i j; simp [mulVec_smul]

theorem readVec_block (M : Matrix (Fin N → A) (Fin N → B) ℚ) (h : Fixed Orbit M)
    (v : (Fin N → B) → ℚ) (r : Fin (s.width p)) :
    s.readVec A (M *ᵥ v) p r = s.block p M *ᵥ s.readVec B v p r := by
  funext i
  change ((s.proj p i).val *ᵥ M *ᵥ v) r = _
  rw [mulVec_mulVec,s.expand_row p i M h,Matrix.sum_mulVec]
  simp only [Finset.sum_apply,smul_mulVec,Pi.smul_apply,smul_eq_mul]
  rfl

variable [Fintype Λ]

def writeVec (v : s.Fibre A) : (Fin N → A) → ℚ :=
  ∑ p, ∑ i : Fin (s.mult p A), (s.inc p i).val *ᵥ (fun r => v p r i)

theorem read_write (v : s.Fibre A) : s.readVec A (s.writeVec v) = v := by
  funext p r i
  change ((s.proj p i).val *ᵥ s.writeVec v) r = _
  rw [writeVec,mulVec_sum,sum_eq_single p]
  · rw [mulVec_sum,sum_eq_single i]
    · simp [mulVec_mulVec,s.delta]
    · intro j _ hj
      simp [mulVec_mulVec,s.delta,Ne.symm hj]
    · simp
  · intro q _ hq
    simp [mulVec_sum,mulVec_mulVec,s.cross p (Ne.symm hq)]
  · simp

theorem write_read (ha : s.Complete A) (v : (Fin N → A) → ℚ) :
    s.writeVec (s.readVec A v) = v := by
  classical
  conv_rhs => rw [← one_mulVec v, ← s.resolution ha]
  simp only [writeVec,readVec, LinearMap.coe_mk,AddHom.coe_mk,mulVec_mulVec,unit,Matrix.sum_mulVec]

def imageEquiv (ha : s.Complete A) (M : Matrix (Fin N → A) (Fin N → B) ℚ) (h : Fixed Orbit M) :
    LinearMap.range M.mulVecLin ≃ₗ[ℚ]
      ∀ p, Fin (s.width p) → LinearMap.range (s.block p M).mulVecLin := by
  let F : LinearMap.range M.mulVecLin →ₗ[ℚ]
      (∀ p, Fin (s.width p) → LinearMap.range (s.block p M).mulVecLin) :=
    { toFun := fun v p r => ⟨s.readVec A v.val p r,by
        rcases v with ⟨_,w,rfl⟩
        exact ⟨s.readVec B w p r,(s.readVec_block p M h w r).symm⟩⟩
      map_add' := by
        intro x y
        funext p r
        apply Subtype.ext
        simp
      map_smul' := by
        intro c x
        funext p r
        apply Subtype.ext
        simp }
  refine LinearEquiv.ofBijective F ⟨?_,?_⟩
  · intro v w hF
    have he : s.readVec A v.val = s.readVec A w.val := funext fun p => funext fun r =>
      congrArg Subtype.val (congrFun (congrFun hF p) r)
    apply Subtype.ext
    rw [← s.write_read ha v.val,he,s.write_read ha]
  · intro y
    choose w hw using fun p r => (y p r).property
    refine ⟨⟨_,s.writeVec w,rfl⟩,?_⟩
    funext p r
    apply Subtype.ext
    change s.readVec A (M *ᵥ s.writeVec w) p r = (y p r).val
    rw [s.readVec_block p M h,s.read_write]
    exact hw p r

theorem rank_sum (ha : s.Complete A) (M : Matrix (Fin N → A) (Fin N → B) ℚ)
    (h : Fixed Orbit M) :
    M.rank = ∑ p, s.width p * (s.block p M).rank := by
  have he := (s.imageEquiv ha M h).finrank_eq
  simp only [Module.finrank_pi_fintype,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at he
  exact he

end OsculatingCongruences.Schur.System
