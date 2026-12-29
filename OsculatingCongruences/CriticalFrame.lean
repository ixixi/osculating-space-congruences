module

public import OsculatingCongruences.CriticalQuadratic

/-! Rational flags adapted to one moving row and, optionally, two independent moving rows. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Critical
open Matrix Finset Witness Polynomial Jet Jet.Rect
open scoped Pointwise


variable {A : Type} [Fintype A] {R : Mat A A} {m n : ℕ}

theorem extend_rows {u : Fin m → A → ℚ} (h : LinearIndependent ℚ u)
    (hm : m ≤ n) (hn : n ≤ Fintype.card A) :
    ∃ v : Fin n → A → ℚ, LinearIndependent ℚ v ∧ ∀ i, v (Fin.castLE hm i) = u i := by
  induction n, hm using Nat.le_induction with
  | base => exact ⟨u,h,fun _ => rfl⟩
  | succ n hn' ih =>
    obtain ⟨v,hv,he⟩ := ih (by omega)
    obtain ⟨x,hx⟩ := exists_linearIndependent_snoc_of_lt_finrank hv
      (by rw [Module.finrank_pi];omega)
    refine ⟨_,hx,fun i => ?_⟩
    exact (Fin.snoc_castSucc (α := fun _ => A → ℚ) x v (Fin.castLE hn' i)).trans (he i)

structure Frame (R : Mat A A) (F : Multi.Flag n A) where
  W : Fin (n+1) → A → ℚ
  v : A → ℚ
  dual : ∀ i j, F i ⬝ᵥ W j = if i = j then 1 else 0
  kill : ∀ i, F i ⬝ᵥ v = 0
  lead : F 0 ⬝ᵥ (R *ᵥ v) = 1
  rest : ∀ j, F 0 ⬝ᵥ (R *ᵥ W j) = 0

theorem get_frame {u : Fin (n+2) → A → ℚ} (h : LinearIndependent ℚ u)
    (hu : u 0 = u 1 ᵥ* R) : Nonempty (Frame R (fun i : Fin (n+1) => u i.succ)) := by
  let P : Mat (Fin (n+2)) A := Matrix.of u
  have hs : Function.Surjective P.mulVec := LinearIndependent.mulVec_surjective h
  choose V hV using fun j => hs (fun i => if i = j then 1 else 0)
  have he (i j) : u i ⬝ᵥ V j = if i = j then 1 else 0 := congrFun (hV j) i
  refine ⟨fun j => V j.succ,V 0,fun i j => ?_,fun i => ?_,?_,fun j => ?_⟩
  · simp [he]
  · simp [he]
  · change u 1 ⬝ᵥ (R *ᵥ V 0) = 1
    rw [dotProduct_mulVec,← hu,he,ite_eq_left rfl]
  · change u 1 ⬝ᵥ (R *ᵥ V j.succ) = 0
    rw [dotProduct_mulVec,← hu,he,ite_eq_right (Fin.succ_ne_zero _).symm]

theorem frame_exists (hd : n+2 ≤ Fintype.card A)
    {x} (hx : LinearIndependent ℚ ![x,x ᵥ* R]) :
    ∃ F : Multi.Flag n A, Nonempty (Frame R F) := by
  have hx' : LinearIndependent ℚ ![x ᵥ* R,x] := by
    rw [LinearIndependent.pair_iff]
    intro a b h
    exact (LinearIndependent.pair_iff.mp hx b a ((add_comm _ _).trans h)).symm
  have h : 2 ≤ n+2 := by omega
  obtain ⟨u,hu,he⟩ := extend_rows hx' h hd
  have h0 : u 0 = x ᵥ* R := he 0
  have h1 : u 1 = x := he 1
  exact ⟨_,get_frame hu (by rw [h0,h1])⟩

theorem wedge_frame (hd : n+3 ≤ Fintype.card A)
    {x y} (hx : LinearIndependent ℚ ![x,y,x ᵥ* R,y ᵥ* R]) :
    ∃ F : Multi.Flag (n+1) A, Nonempty (Frame R F) ∧
      LinearIndependent ℚ ![F 0,F 1,F 0 ᵥ* R,F 1 ᵥ* R] := by
  have hx' : LinearIndependent ℚ ![x ᵥ* R,x,y] := by
    have hi : Function.Injective (![2,0,1] : Fin 3 → Fin 4) := by decide
    convert hx.comp _ hi using 1
    funext i
    fin_cases i <;> rfl
  have h : 3 ≤ n+3 := by omega
  obtain ⟨u,hu,he⟩ := extend_rows hx' h hd
  have h0 : u 0 = x ᵥ* R := he 0
  have h1 : u 1 = x := he 1
  have h2 : u 2 = y := he 2
  refine ⟨_,get_frame hu (by rw [h0,h1]),?_⟩
  change LinearIndependent ℚ ![u 1,u 2,u 1 ᵥ* R,u 2 ᵥ* R]
  rwa [h1,h2]

end OsculatingCongruences.Critical
