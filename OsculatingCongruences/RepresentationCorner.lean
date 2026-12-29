module
public import OsculatingCongruences.RepresentationOrbit

/-! A nonzero equivariant endomorphism over any characteristic-zero field can
be compressed by two rational equivariant matrices to a rational line. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Descent
open Matrix Finset Witness
variable {I A K : Type} [Fintype I] [DecidableEq I] [Fintype A] [Field K] [CharZero K]

theorem diagonal_mask (x : I → A) (M : Matrix (I → A) (I → A) K) (u v : I → A) :
    ((orbital x x).map (Rat.castHom K) * M) u v =
      (Rat.castHom K) (orbital x x u u) * M u v := by
  classical
  rw [mul_apply,sum_eq_single_of_mem u (mem_univ u)]
  · rfl
  intro w _ hn
  have he : ¬Orbit x x u w := by
    rintro ⟨_,hu,hw⟩
    exact hn (hw.trans hu.symm)
  simp [orbital,he]

theorem diagonal_nonzero {x y : I → A} {M : Matrix (I → A) (I → A) K}
    (hf : Fixed Orbit M) (h : M x y ≠ 0) :
    (M * (orbital y x).map (Rat.castHom K)) x x ≠ 0 := by
  classical
  let s := univ.filter (fun u => Orbit y x u x)
  have hy : y ∈ s := mem_filter.mpr ⟨mem_univ _,⟨1,rfl,rfl⟩⟩
  have e : (M * (orbital y x).map (Rat.castHom K)) x x = ∑ _ ∈ s, M x y := by
    rw [mul_apply,sum_filter]
    refine sum_congr rfl fun u _ => ?_
    by_cases hu : Orbit y x u x
    · have hh : M x y = M x u := by
        obtain ⟨σ,e,g⟩ := hu
        exact hf x y x u ⟨σ,g,e⟩
      simp [orbital,hu,hh]
    simp [orbital,hu]
  rw [e,sum_const,nsmul_eq_mul]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (card_pos.mpr ⟨y,hy⟩).ne') h

theorem compress (M : Matrix (I → A) (I → A) K) (hf : Fixed Orbit M) (hn : M ≠ 0) :
    ∃ X Y P : Matrix (I → A) (I → A) ℚ, Fixed Orbit X ∧ Fixed Orbit Y ∧ Fixed Orbit P ∧
      P ≠ 0 ∧ ∃ t : K, t ≠ 0 ∧
        X.map (Rat.castHom K) * M * Y.map (Rat.castHom K) = t • P.map (Rat.castHom K) := by
  classical
  let a (z : A) := (Fintype.equivFin A z).val
  have ha : Function.Injective a := Fin.val_injective.comp (Fintype.equivFin A).injective
  let hit (m : ℕ) := ∃ (W : Matrix (I → A) (I → A) ℚ) (x y : I → A),
      Fixed Orbit W ∧ mass a x = m ∧ (W.map (Rat.castHom K) * M) x y ≠ 0
  have hex : ∃ m, hit m := by
    obtain ⟨x,y,h⟩ : ∃ x y, M x y ≠ 0 := by
      by_contra! h
      exact hn (Matrix.ext fun x y => h x y)
    refine ⟨mass a x,orbital x x,x,y,orbital_fixed _ _,rfl,?_⟩
    have he : Orbit x x x x := ⟨1,rfl,rfl⟩
    rw [diagonal_mask]
    simpa [orbital,he] using h
  obtain ⟨W,x,y,hW,hx,hxy⟩ := Nat.find_spec hex
  let X := orbital x x * W
  let Y := orbital y x
  let U := X.map (Rat.castHom K) * M
  let Q := U * Y.map (Rat.castHom K)
  have hX : Fixed Orbit X := Witness.fixed_mul (orbital_fixed _ _) hW
  have hY : Fixed Orbit Y := orbital_fixed _ _
  have hU : Fixed Orbit U := Descent.fixed_mul (fixed_map _ hX) hf
  have hQ : Fixed Orbit Q := Descent.fixed_mul hU (fixed_map _ hY)
  have ht : Q x x ≠ 0 := by
    apply diagonal_nonzero hU
    have he : Orbit x x x x := ⟨1,rfl,rfl⟩
    unfold U X
    rw [Matrix.map_mul,Matrix.mul_assoc,diagonal_mask]
    simpa [orbital,he] using hxy
  have hrows (u v : I → A) (h : Q u v ≠ 0) : Orbit x x u u ∧ Orbit x x v v := by
    constructor
    · by_contra e
      apply h
      unfold Q U X
      rw [Matrix.map_mul,Matrix.mul_assoc,Matrix.mul_assoc,diagonal_mask]
      simp [orbital,e]
    · by_contra e
      apply h
      unfold Q
      rw [mul_apply]
      refine sum_eq_zero fun w _ => ?_
      have en : ¬ Orbit y x w v := by
        rintro ⟨σ,_,hw⟩
        exact e ⟨σ,hw,hw⟩
      simp [Y,orbital,en]
  have hd (u : I → A) (h : Q u u ≠ 0) : Q u u = Q x x := (hQ _ _ _ _ (hrows u u h).1).symm
  have hp (u : I → A) (h : Orbit x x u u) : mass a u = Nat.find hex := by
    obtain ⟨σ,rfl,_⟩ := h
    exact (Equiv.sum_comp σ (fun i => a (x i))).trans hx
  have hs (u v : I → A) (h : Q u v ≠ 0) : mass a u = Nat.find hex ∧ mass a v = Nat.find hex :=
    ⟨hp u (hrows u v h).1,hp v (hrows u v h).2⟩
  have hm (z u v : I → A) (hz : mass a z < Nat.find hex) :
      ((orbital z u).map (Rat.castHom K) * Q) z v = 0 := by
    unfold Q U
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.map_mul,mul_apply]
    refine sum_eq_zero fun w _ => mul_eq_zero_of_left ?_ _
    by_contra he
    exact (Nat.find_min hex hz) ⟨orbital z u * X,z,w,Witness.fixed_mul (orbital_fixed _ _) hX,rfl,he⟩
  choose p he using rational_line ha Q hQ (Q x x) hd hs hm
  let P := Matrix.of p
  have hP : Fixed Orbit P := by
    intro u v w l h
    have he' := (he u v).symm.trans ((hQ u v w l h).trans (he w l))
    exact Rat.cast_injective (α := K) (mul_right_cancel₀ ht he')
  have hnP : P ≠ 0 := by
    intro h
    have he' : p x x = 0 := congrArg (fun A => A x x) h
    exact ht (by simpa [he'] using he x x)
  refine ⟨X,Y,P,hX,hY,hP,hnP,Q x x,ht,?_⟩
  ext u v
  exact (he u v).trans (mul_comm _ _)

end OsculatingCongruences.Descent
