module
public import OsculatingCongruences.BinaryBand

/-! Direct rectangular interpolation with two nonempty rows. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Binary
open Matrix Jet Jet.Multi Jet.Rect Jet.Chart Representation Witness Finset MvPolynomial

variable {B α : Type} [Fintype B] {N m r T j k : ℕ} {M : RectModel B N}

theorem Band.row_high (hd : Sizes M) (h : Band N T m r) (V : Matrix B (Row 0) ℚ)
    (x z : B → ℚ) (hj : j ≤ N-2*m) (hc : j < r+1-m ∨ N-2*m-j < r+1-m) :
    High (Fin N) T (major (Equiv.refl (Row 0)) V ^ m *
      (rowForm 0 x ^ (N-2*m-j) * rowForm 1 z ^ j)) := by
  rcases hc with hl|hr
  · exact h.support hd hl hj _ ⟨V,_,_,_,row_repeat _,row_free _,rfl⟩
  · apply h.support hd hr (Nat.sub_le _ _)
    rw [mul_comm (rowForm 0 x ^ _)]
    refine ⟨V,(fun _ => Pi.single 1 1),_,_,?_,row_free _,rfl⟩
    rw [Nat.sub_sub_self hj]
    exact row_repeat _

/-- The end ranges suffice for interpolation. Either rectangular Pieri
inclusions or the square binary coordinates can give this support. -/
def RowSupport (B : Type) [Fintype B] (N T m r : ℕ) : Prop :=
  ∀ (V : Matrix B (Row 0) ℚ) (x z : B → ℚ) (j : ℕ), j ≤ N-2*m →
    j < r+1-m ∨ N-2*m-j < r+1-m →
    High (Fin N) T (major (Equiv.refl (Row 0)) V ^ m *
      (rowForm 0 x ^ (N-2*m-j) * rowForm 1 z ^ j))

theorem Band.row_support (hd : Sizes M) (h : Band N T m r) : RowSupport B N T m r :=
  fun V x z _ => h.row_high hd V x z

variable [DecidableEq B] {Z : Matrix (Fin 2) B (Poly α)} {y : Functional α}

theorem RowSupport.rows_zero (hsup : RowSupport B N T m r)
    (hk : k < 2*(r+1-m)) (hr : (Z.map constantCoeff).rank = 2)
    (hy : Below (k+1) y) (hl : represent (Fin N) Z y ∈ lowSpan Orbit T)
    (V : Matrix B (Row 0) ℚ) (D : Poly α)
    (hD : ∀ x, eval x D = (major (Equiv.refl (Row 0)) V ^ m) (Z.map (eval x))) :
    ∀ w ∈ rows Z 0 ⊔ rows Z 1, y (D * w^(N-2*m)) = 0 := by
  apply combine_rows (row_one hr 0) (row_one hr 1)
  rintro u ⟨x,hx⟩ hu v ⟨z,hz⟩ hv
  apply both_ends D hu hv hy hk
  intro j hj hc
  obtain ⟨φ,hφ,hp⟩ := hsup V x z j hj hc
  have he : Lift (fun _ : Unit => Z) (major (Equiv.refl (Row 0)) V ^ m *
      (rowForm 0 x ^ (N-2*m-j) * rowForm 1 z ^ j))
      (fun _ => D * u^(N-2*m-j) * v^j) := by
    intro i a
    simp only [hD,hx,hz,map_mul,map_pow,Pi.mul_apply,Pi.pow_apply,mul_assoc]
  exact (he.pairing φ hp (fun _ => y) ()).symm.trans (hφ _ hl)

theorem RowSupport.test_zero (hsup : RowSupport B N T m r)
    (hk : k < 2*(r+1-m)) (hr : (Z.map constantCoeff).rank = 2)
    (hy : Below (k+1) y) (hl : represent (Fin N) Z y ∈ lowSpan Orbit T)
    {f : Multi.Fun (Fin 2) B} {u : Poly α}
    (ht : Test (Equiv.refl (Row 0)) m (List.replicate (N-2*m) 0) [] f)
    (hu : ∀ x, eval x u = f (Z.map (eval x))) : y u = 0 := by
  obtain ⟨V,F,q,p,hq,hp,rfl⟩ := ht
  cases hq
  obtain ⟨D,hD⟩ := major_lift (fun _ : Unit => Z) (Equiv.refl (Row 0)) V m
  obtain ⟨w,hw,hz⟩ := product_zero (hsup.rows_zero hk hr hy hl V (D ()) (hD ())) hp
  have he : u = D () * w := by
    apply MvPolynomial.funext
    intro x
    rw [hu,map_mul,hD,hw,one_mul,Pi.mul_apply]
  rw [he]
  exact hz

omit [DecidableEq B] in
theorem RowSupport.lower (hsup : RowSupport B N T m r) (hm : m ≤ r) (hk : k ≤ cutoff N m r)
    {X : Matrix (Fin 2) B ℚ} (hr : X.rank = 2) {Y : Mat (Fin N) (Fin 2) B}
    (hy : Y ∈ jet (Fin N) X k) (hl : Y ∈ lowSpan Orbit T) : Y = 0 := by
  classical
  rw [cutoff,le_min_iff] at hk
  have hr' : X.rank = Fintype.card (Fin 2) := by simpa using hr
  obtain ⟨D⟩ := change_exists (Equiv.refl (Row 0)) hr'
  obtain ⟨y,ho,he⟩ := D.represented hy
  subst Y
  have hd' : Distinct (fun _ : Unit => X) := fun i j h => (h (Subsingleton.elim _ _)).elim
  have hs : (∑ _i : Unit, (k+1)) ≤
      (List.replicate (N-2*m) (0 : Height 0)).length + ([] : List (Height 0)).length + 1 := by
    simp [hk.1]
  have h' : y = 0 := by
    refine interpolate (X := fun _ : Unit => X) (s := fun _ => k+1) (fun _ => D) hd' hs
      (by simp [Gap]) m (fun _ => y) (fun _ => ho) ?_ ()
    intro p u hp hu
    rw [Fintype.sum_unique]
    exact hsup.test_zero (k := k) (by omega) (by rw [D.origin];exact hr) ho hl hp (hu default)
  rw [h']
  exact Matrix.ext fun _ _ => rfl

omit [DecidableEq B] in
theorem RowSupport.bounded (hsup : RowSupport B N T m r) (hm : m ≤ r) (hk : k ≤ cutoff N m r)
    {X : Matrix (Fin 2) B ℚ} (hr : X.rank = 2) : BoundedRatio Orbit T (jet (Fin N) X k) := by
  apply bounded_of_intersection (jet_fixed _ _ _)
  intro Y hy hl
  rw [hsup.lower hm hk hr hy hl,rank_zero]
  exact Nat.zero_le _

theorem rows_zero (hd : Sizes M) (h : Band N T m r)
    (hk : k < 2*(r+1-m)) (hr : (Z.map constantCoeff).rank = 2)
    (hy : Below (k+1) y) (hl : represent (Fin N) Z y ∈ lowSpan Orbit T)
    (V : Matrix B (Row 0) ℚ) (D : Poly α)
    (hD : ∀ x, eval x D = (major (Equiv.refl (Row 0)) V ^ m) (Z.map (eval x))) :
    ∀ w ∈ rows Z 0 ⊔ rows Z 1, y (D * w^(N-2*m)) = 0 :=
  (h.row_support hd).rows_zero hk hr hy hl V D hD

theorem test_zero (hd : Sizes M) (h : Band N T m r)
    (hk : k < 2*(r+1-m)) (hr : (Z.map constantCoeff).rank = 2)
    (hy : Below (k+1) y) (hl : represent (Fin N) Z y ∈ lowSpan Orbit T)
    {f : Multi.Fun (Fin 2) B} {u : Poly α}
    (ht : Test (Equiv.refl (Row 0)) m (List.replicate (N-2*m) 0) [] f)
    (hu : ∀ x, eval x u = f (Z.map (eval x))) : y u = 0 :=
  (h.row_support hd).test_zero hk hr hy hl ht hu

omit [DecidableEq B] in
theorem lower (hd : Sizes M) (h : Band N T m r) (hk : k ≤ cutoff N m r)
    {X : Matrix (Fin 2) B ℚ} (hr : X.rank = 2) {Y : Mat (Fin N) (Fin 2) B}
    (hy : Y ∈ jet (Fin N) X k) (hl : Y ∈ lowSpan Orbit T) : Y = 0 :=
  (h.row_support hd).lower h.le hk hr hy hl

omit [DecidableEq B] in
theorem bounded (hd : Sizes M) (h : Band N T m r) (hk : k ≤ cutoff N m r)
    {X : Matrix (Fin 2) B ℚ} (hr : X.rank = 2) : BoundedRatio Orbit T (jet (Fin N) X k) :=
  (h.row_support hd).bounded h.le hk hr

end OsculatingCongruences.Binary
