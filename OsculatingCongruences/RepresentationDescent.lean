module
public import OsculatingCongruences.RepresentationCorner

/-! Rank descent on word modules, independent of a choice of simple modules. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Descent
open Matrix Finset Witness

variable {I A B K : Type} [Fintype I] [DecidableEq I] [Fintype A] [Fintype B]
  [Field K] [CharZero K] {T : ℕ}

theorem trace_sq {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℚ)
    (h : trace (A * Aᵀ) = 0) : A = 0 := by
  have e : (∑ i, ∑ j, A i j * A i j) = 0 := by simpa [trace,mul_apply] using h
  have f (i : m) := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg
    (fun j _ => mul_self_nonneg (A i j)))).mp e i (mem_univ _)
  ext i j
  have g := (sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg (A i j))).mp
    (f i) j (mem_univ _)
  exact (mul_eq_zero.mp g).elim id id

theorem rank_extension (K : Type) [Field K] [CharZero K] {m n : Type}
    [Fintype m] [Fintype n] (A : Matrix m n ℚ) : A.rank ≤ (A.map (Rat.castHom K)).rank := by
  obtain ⟨r,c,h⟩ := existsRankMinor A
  apply minorLeRank _ (r := r) (c := c)
  change ((Rat.castHom K).mapMatrix (A.submatrix r c)).det ≠ 0
  rw [← RingHom.map_det]
  exact (map_ne_zero_iff _ (Rat.cast_injective (α := K))).mpr h

/-- A rational functional vanishing on low-rank intertwiners vanishes after any
characteristic-zero scalar extension, even before composing with the final trace. -/
theorem descend (C : Matrix (I → B) (I → A) ℚ)
    (hc : Fixed Orbit C)
    (hz : ∀ D : Matrix (I → A) (I → B) ℚ, Fixed Orbit D → D.rank ≤ T → trace (C * D) = 0)
    (M : Matrix (I → A) (I → B) K) (hf : Fixed Orbit M) (hr : M.rank ≤ T) :
    M * C.map (Rat.castHom K) = 0 := by
  by_contra h
  obtain ⟨X,Y,P,hX,hY,hP,hn,t,ht,e⟩ := compress _ (Descent.fixed_mul hf (fixed_map _ hc)) h
  have hp : P.rank ≤ T := by
    apply (rank_extension K P).trans
    rw [← rank_smul_of_mem_nonZeroDivisors (P.map _) (mem_nonZeroDivisors_of_ne_zero ht),← e]
    exact (rank_mul_le_left _ _).trans
      ((rank_mul_le_right _ _).trans ((rank_mul_le_left _ _).trans hr))
  let D := Y * Pᵀ * X
  have hD : Fixed Orbit D := Witness.fixed_mul (Witness.fixed_mul hY (fixed_transpose hP)) hX
  have h0 : C * D = 0 := by
    apply trace_sq
    rw [Matrix.mul_assoc]
    apply hz _ (Witness.fixed_mul hD (fixed_transpose (Witness.fixed_mul hc hD)))
    apply (rank_mul_le_left _ _).trans
    unfold D
    exact (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans (P.rank_transpose ▸ hp))
  have h1 : C.map (Rat.castHom K) * D.map (Rat.castHom K) = 0 := by
    rw [← Matrix.map_mul,h0]
    exact Matrix.map_zero _ (map_zero _)
  let f := Rat.castHom K
  have he : trace (X.map f * (M * C.map f) * Y.map f * Pᵀ.map f) = 0 := by
    simp only [Matrix.mul_assoc]
    rw [trace_mul_comm]
    simp only [Matrix.mul_assoc]
    have h0' : C.map f * (Y.map f * (Pᵀ.map f * X.map f)) = 0 := by
      unfold D at h1
      rw [Matrix.map_mul,Matrix.map_mul,Matrix.mul_assoc (Y.map _)] at h1
      exact h1
    rw [h0', Matrix.mul_zero,trace_zero]
  rw [e,Matrix.smul_mul,trace_smul,smul_eq_mul,← Matrix.map_mul] at he
  have ht' : f (trace (P * Pᵀ)) = 0 := by
    simpa [trace] using (mul_eq_zero.mp he).resolve_left ht
  exact hn (trace_sq P ((map_eq_zero_iff f (Rat.cast_injective (α := K))).mp ht'))

/-- Sum, without division, over simultaneous permutations to replace an arbitrary
integral annihilator by an invariant one. -/
def averageSum (C : Matrix (I → A) (I → B) ℤ) : Matrix (I → B) (I → A) ℚ :=
  of fun y x => ∑ σ : Equiv.Perm I, (C (x ∘ σ) (y ∘ σ) : ℚ)

omit [Fintype A] [Fintype B] in
theorem averageSum_fixed (C : Matrix (I → A) (I → B) ℤ) : Fixed Orbit (averageSum C) := by
  rintro y x _ _ ⟨σ,rfl,rfl⟩
  exact (Equiv.sum_comp (Equiv.mulLeft σ) (fun τ : Equiv.Perm I =>
    (C (x ∘ τ) (y ∘ τ) : ℚ))).symm

theorem trace_averageSum (C : Matrix (I → A) (I → B) ℤ)
    (M : Matrix (I → A) (I → B) K) (hf : Fixed Orbit M) :
    trace (M * (averageSum C).map (Rat.castHom K)) =
      (Fintype.card (Equiv.Perm I) : K) * pairing C M := by
  have he (σ : Equiv.Perm I) :
      (∑ x, ∑ y, M x y * (C (x ∘ σ) (y ∘ σ) : K)) = pairing C M := by
    unfold pairing
    rw [← Equiv.sum_comp (σ.symm.arrowCongr (Equiv.refl A))
      (fun x => ∑ y, (C x y : K) * M x y)]
    refine sum_congr rfl fun x _ => ?_
    change _ = ∑ y, (C (x ∘ σ) y : K) * M (x ∘ σ) y
    rw [← Equiv.sum_comp (σ.symm.arrowCongr (Equiv.refl B))
      (fun y => (C (x ∘ σ) y : K) * M (x ∘ σ) y)]
    refine sum_congr rfl fun y _ => ?_
    rw [mul_comm,hf x y _ _ ⟨σ,rfl,rfl⟩]
    rfl
  simp only [trace,diag_apply,mul_apply,Matrix.map_apply,averageSum,of_apply,map_sum,
    map_intCast,Finset.mul_sum]
  conv_lhs => enter [2,x]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  simp only [he,sum_const,card_univ,nsmul_eq_mul]

theorem annihilator_extension (C : Matrix (I → A) (I → B) ℤ)
    (hc : Annihilates (lowSpan Orbit T) C) (M : Matrix (I → A) (I → B) K)
    (hf : Fixed Orbit M) (hr : M.rank ≤ T) : pairing C M = 0 := by
  have hz (D : Matrix (I → A) (I → B) ℚ) (hd : Fixed Orbit D) (hl : D.rank ≤ T) :
      trace (averageSum C * D) = 0 := by
    rw [trace_mul_comm]
    have h := trace_averageSum C D hd
    rw [hc _ (Submodule.subset_span ⟨hd,hl⟩),mul_zero] at h
    simpa using h
  have e := descend (averageSum C) (averageSum_fixed C) hz M hf hr
  have h := trace_averageSum C M hf
  rw [e,trace_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')

/-- No block or representation-theoretic assumption is needed for word orbits. -/
theorem localSpan (I A B : Type) [Fintype I] [DecidableEq I] [Fintype A] [Fintype B] (T : ℕ) :
    LocalSpan (Orbit (I := I) (A := A) (B := B)) T := by
  intro p hp M hf hr C hc
  have h := annihilator_extension C hc _ (fixed_map (algebraMap ℤ_[p] ℚ_[p]) hf) hr
  rw [← pairing_map, PadicInt.algebraMap_apply] at h
  exact PadicInt.coe_eq_zero.mp h

theorem criterion (T : ℕ) (W : Submodule ℚ (Matrix (I → A) (I → B) ℚ))
    (hw : W ≤ fixedSpace Orbit) (hfull : ∃ X ∈ W, X.rank = Fintype.card (I → A))
    (hout : ∃ X ∈ W, X ∉ lowSpan Orbit T) :
    BoundedRatio Orbit T W ↔ ∀ V ∈ W, V ∈ lowSpan Orbit T → V.rank ≤ T :=
  bounded_iff Orbit T W hw hfull hout (localSpan I A B T)

theorem divisibility {Y : Matrix (I → A) (I → B) ℤ}
    (hf : Fixed Orbit (ratMat Y)) (ho : ratMat Y ∉ lowSpan Orbit T) :
    F Orbit T Y ∣ G (lowSpan Orbit T) Y :=
  F_dvd_G (localSpan I A B T) ho (rank_gt_of_outside hf ho)

end OsculatingCongruences.Descent
