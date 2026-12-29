module
public import OsculatingCongruences.TwoRealizationGenerated

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Two.Pieri
open Matrix Finset Witness Jet Jet.Rect Jet.Chart

variable {N : ℕ}

variable {B : Type} {m T : ℕ}

abbrev Matrix2 (B : Type) := Matrix (Fin 2) (Col B) ℚ

def front (M : Matrix2 B) := (M.submatrix id Sum.inl).det

def Alt (N m : ℕ) (p : Matrix2 B → ℚ) : Prop :=
  ∃ L : Dual B N, (∀ M : Matrix2 B, L (power (Fin N) M) = p M) ∧
    ∀ U x c, ones x < m → L (probe U x c) = 0

variable {p : Matrix2 B → ℚ}

theorem Alt.determinant (h : Alt N m p) : Alt (N+2) (m+1) (front * p) := by
  obtain ⟨L,hL,hz⟩ := h
  let D (a b : Fin 2) : Dual B (N+2) :=
    (L.comp (headMap b (.inl 1))).comp (headMap a (.inl 0))
  have hh (a : Fin 2) (b : Col B) (M : Matrix2 B) (n : ℕ) :
      headMap a b (power (Fin (n+1)) M) = M a b • power (Fin n) M := by
    ext i j
    simp [headMap_apply,power,Fin.prod_univ_succ]
  refine ⟨D 0 1 - D 1 0,?_,?_⟩
  · intro M
    simp only [D,LinearMap.sub_apply,LinearMap.comp_apply,hh,map_smul,smul_eq_mul,hL,
      Pi.mul_apply,front,det_fin_two,submatrix_apply,id_eq]
    ring
  intro U x c h
  simp only [D,LinearMap.sub_apply,LinearMap.comp_apply,headMap_probe,map_smul,smul_eq_mul]
  rw [ones_tail,ones_tail] at h
  by_cases ha : x 0 = Fin.tail x 0
  · rw [ha]; ring
  have he : ones (Fin.tail (Fin.tail x)) < m := by
    have hv : (x 0).val ≠ (Fin.tail x 0).val := fun e => ha (Fin.ext e)
    omega
  rw [hz _ _ _ he]
  ring

theorem Alt.dets (h : Alt N 0 p) (m : ℕ) : Alt (N+2*m) m (front ^ m * p) := by
  induction m with
  | zero => simpa
  | succ m ih =>
    rw [pow_succ',mul_assoc,Nat.mul_succ,← Nat.add_assoc]
    exact ih.determinant

variable [Fintype B]

theorem alt_product (hm : 2*m ≤ N) (f : Fin (N-2*m) → (Matrix2 B →ₗ[ℚ] ℚ)) :
    Alt N m (fun M => front M ^ m * ∏ i, f i M) := by
  classical
  have h : Alt (N-2*m) 0 (fun M => ∏ i, f i M) :=
    ⟨Critical.productForm f,Critical.productForm_power f,fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
  have hd := h.dets m
  rw [Nat.sub_add_cancel hm] at hd
  exact hd

theorem annihilate (d : Data B N) (L : Dual B N)
    (hz : ∀ U x c, ones x < m → L (probe U x c) = 0)
    (ht : ∀ i, m ≤ i → 2*i ≤ N → T < mult N i)
    (Y : Mat B N) (hY : Y ∈ lowSpan Orbit T) : L Y = 0 := by
  rw [d.pairing L Y (lowSpan_le_fixedSpace Orbit T hY)]
  refine sum_eq_zero fun a _ => ?_
  by_cases h : d.label a < m
  · simp [Data.coeff,d.kill L hz a h,pairingBlock]
  have hw : T < d.split.width a := by
    rw [d.width]
    exact ht _ (le_of_not_gt h) (d.valid _)
  rw [d.split.high_zero hY a hw]
  simp [pairingBlock]

/-- The same functional realizes the unrestricted polynomial and its
restriction to the enlarged chart against every chart functional. -/
theorem product_realization [DecidableEq B] (hm : 2*m ≤ N)
    (ht : ∀ i, m ≤ i → 2*i ≤ N → T < mult N i)
    (f : Fin (N-2*m) → (Matrix2 B →ₗ[ℚ] ℚ)) :
    ∃ L : Dual B N, (∀ M, L (power (Fin N) M) = front M ^ m * ∏ i, f i M) ∧
      (∀ Y ∈ lowSpan Orbit T, L Y = 0) ∧
      (∀ U x c, ones x < m → L (probe U x c) = 0) ∧
      ∀ y : Functional (Letter 0 B), L (represent (Fin N) (standard 0 B) y) =
        y ((fullMinor 0 B)^m * ∏ i, Multi.applyPoly (f i) (standard 0 B)) := by
  classical
  obtain ⟨L,hL,hz⟩ := alt_product hm f
  refine ⟨L,hL,annihilate (realization B N) L hz ht,hz,fun y => ?_⟩
  let Z := fun _ : Unit => standard 0 B
  refine Multi.Lift.pairing (Z := Z) L hL (u := fun _ =>
    (fullMinor 0 B)^m * ∏ i, Multi.applyPoly (f i) (standard 0 B)) ?_ (fun _ => y) ()
  intro u x
  have he (i) := Multi.Lift.apply_matrix (Z := Z) (f i) u x
  simp only [Z] at he ⊢
  rw [map_mul,map_pow,map_prod]
  simp_rw [he]
  congr 2
  rw [fullMinor,front,RingHom.map_det]
  rfl

theorem front_high (hm : 2*m ≤ N)
    (ht : ∀ i, m ≤ i → 2*i ≤ N → T < mult N i)
    (f : Fin (N-2*m) → (Matrix2 B →ₗ[ℚ] ℚ)) :
    Multi.High (Fin N) T (fun M => front M ^ m * ∏ i, f i M) := by
  classical
  obtain ⟨L,hL,hY,_⟩ := product_realization hm ht f
  exact ⟨L,hY,hL⟩

end OsculatingCongruences.Two.Pieri
