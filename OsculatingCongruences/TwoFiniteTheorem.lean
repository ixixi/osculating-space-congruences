module

public import OsculatingCongruences.TwoFiniteNodes

/-! The exact rank and boundedness test for each binary critical line. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.TwoFinite
open Matrix Finset Witness Polynomial Jet Jet.Rect
open scoped Pointwise


open Critical Binary Representation
variable {F ι B : Type} [Field F] [CharZero F] [Fintype ι] [Fintype B]
  {s : ι → ℕ} {m N T : ℕ} {Z : ι → Mat (Fin 2) B} {α β : F}

omit [CharZero F] in
theorem rootsList_swap (s : ι → ℕ) (z : ι → ℚ) (α β : F) :
    rootsList s z β α = (rootsList s z α β).map (·⁻¹) := by
  simp [rootsList,List.map_map,Function.comp_def,inv_div]

def diagonalRank [DecidableEq F] (s : ι → ℕ) (z : ι → ℚ) (α β : F) (N m : ℕ) :=
  ∑ i ∈ range m,
    ((if complete (rootsList s z β α) (m-1-i) = 0 then 0 else N.choose i) +
      (if complete (rootsList s z α β) (m-1-i) = 0 then 0 else N.choose i))

theorem Chart.rank_formula [DecidableEq F] (c : Chart Z)
    (hp : ∀ i, (Z i).rank = 2) (hm : 0 < m) (hm' : 2*m ≤ N)
    (hs : ∑ i, s i = N-2*m+2) (hr : Roots c.R α β)
    (h : Relation s c.z (N-2*m) ((pencil 1 c.R).det ^ m)) :
    (applyTo (power (Fin N) (pencil 1 c.R)) h.action).rank = diagonalRank s c.z α β N m := by
  rw [hr.rank_formula c.nonscalar h,
    split_tails hm' _ (fun i hi hj => by rw [hr.middle h hi hj,ite_eq_left rfl])]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  have he : moment (lin α) (lin β) (extend F h) N i =
      moment (lin β) (lin α) (extend F h) N (N-i) := by
    rw [moment,moment,Nat.sub_sub_self (by omega : i ≤ N),mul_comm ((lin α)^(N-i))]
  rw [he,Nat.choose_symm (show i ≤ N by omega)]
  simp only [c.moments hp hm hm' hs hr.swap h hi',c.moments hp hm hm' hs hr h hi']

variable [DecidableEq B]

theorem Chart.binary_split [DecidableEq F] (c : Chart Z) (hr : Roots c.R α β)
    (d : Data N) (hi : Two.Interval N T m)
    (hb : Boundary (Fin N) Z s (N-2*m) T) {a b : ι} (hab : a ≠ b)
    (hp : ∀ i, (Z i).rank = 2) :
    let W := Multi.space (Fin N) Z s
    let r := diagonalRank s c.z α β N m
    (∀ V ∈ W ⊓ lowSpan Orbit T, V ≠ 0 → V.rank = r) ∧
      (BoundedRatio Orbit T W ↔ r ≤ T) := by
  obtain ⟨h⟩ := relation_exists c.nodes hb.total ((pencil 1 c.R).det^m)
  have hh := (c.test d hi hb hab hp h).2.2
  rw [c.rank_formula hp hi.1 hi.2.1 hb.total hr h] at hh
  exact hh

theorem Chart.binary_double (c : Chart Z) {x : ℚ}
    (hx : (c.R-x • (1 : Base)) * (c.R-x • (1 : Base)) = 0)
    (d : Data N) (hi : Two.Interval N T m)
    (hb : Boundary (Fin N) Z s (N-2*m) T) {a b : ι} (hab : a ≠ b)
    (hp : ∀ i, (Z i).rank = 2) (hd : Multi.Distinct Z) :
    let W := Multi.space (Fin N) Z s
    let r := 2 * ∑ j ∈ range m, N.choose j
    (∀ V ∈ W ⊓ lowSpan Orbit T, V ≠ 0 → V.rank = r) ∧
      (BoundedRatio Orbit T W ↔ r ≤ T) := by
  obtain ⟨u,hu⟩ := c.shift hp hd hx
  obtain ⟨V,hv,hr⟩ := shear_chart u hu hb.total d hi
  obtain ⟨h⟩ := relation_exists c.nodes hb.total ((pencil 1 c.R).det^m)
  have hh := (c.test d hi hb hab hp h).2.2
  have hn : V ≠ 0 := by
    intro h
    rw [h,rank_zero,binary_telescope hi.2.1] at hr
    have hp : 0 < ∑ i ∈ range m, N.choose i :=
      Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨0,mem_range.mpr hi.1,by simp⟩
    omega
  rw [← hh.1 V hv hn,hr,binary_telescope hi.2.1] at hh
  exact hh

theorem binary_contrast {e : Fin 2 ≃ Row 0} (l : Model e B 8)
    (hw : ∀ v, Antitone v → (∑ j, v j) = 8 → l.size v = Two.mult 8 (v 1))
    (d : Data 8) (hr : ∀ i, (Z i).rank = 2) (hd : Multi.Distinct Z)
    (hp : ∀ i, 0 < s i) (hs : ∑ i, s i = 8)
    {a b : ι} (hab : a ≠ b) :
    BoundedRatio Orbit 2 (Multi.space (Fin 8) Z s) ∧
      ∀ M : Mat (Fin 2) B, M.rank = 2 → ¬ BoundedRatio Orbit 2 (jet (Fin 8) M 7) := by
  refine ⟨binary_example l hw d hr hd hp hs hab, fun _ hf => ?_⟩
  exact (Mixed.binary_obstruction l hw (by decide : 1 ≤ 2) (by decide : 2*1 ≤ 8)
    (by decide) (fun j hj => by interval_cases j; decide)
    d.toCoordinates d.fixed hf (by decide : 8-2*1 < 7)).2

omit [DecidableEq B] in
theorem shear_family {M : Mat (Fin 2) B} (hM : M.rank = 2)
    (hs : ∑ i, s i = N-2*m+2) (d : Data N) (hi : Two.Interval N T m) :
    ∃ Z : ι → Mat (Fin 2) B, (∀ i, (Z i).rank = 2) ∧ Multi.Distinct Z ∧
      ∃ V ∈ Multi.space (Fin N) Z s ⊓ lowSpan Orbit T,
        V.rank = 2 * ∑ i ∈ range m, N.choose i := by
  let z : ι → ℚ := fun i => ((Fintype.equivFin ι) i).val
  have hz : Function.Injective z := by
    intro i j h
    exact (Fintype.equivFin ι).injective (Fin.ext (by unfold z at h;exact_mod_cast h))
  let Z := fun i => (1 + z i • J) * M
  have hr (i) : (Z i).rank = 2 := by
    have he : (1 + z i • J).det = 1 := by rw [← Critical.eval_det,J_det,eval_one]
    rw [show Z i = _ from rfl,rank_mul_eq_right_of_isUnit_det _ _ (he ▸ isUnit_one)]
    exact hM
  obtain ⟨Q,hQ⟩ := mulVec_surjective_iff_exists_right_inverse.mp
    (mulVec_surjective_iff_rank_eq_card.mpr (by simpa using hM : M.rank = Fintype.card (Fin 2)))
  have hd : Multi.Distinct Z := by
    intro i j hij a ha
    have he := congrArg (fun X => X * Q) ha
    simp only [Z,Matrix.smul_mul,Matrix.mul_assoc,hQ,Matrix.mul_one] at he
    have ha' := congrArg (fun X => X 0 0) he
    have hb := congrArg (fun X => X 0 1) he
    simp [J] at ha'
    apply hij
    exact hz (by simpa [J,ha'.symm] using hb)
  have hn (a : ℚ) : J ≠ a • (1 : Base) := by
    intro h
    have he := congrArg (fun X => X 0 1) h
    simp [J] at he
  let c : Chart Z := ⟨M,J,z,fun _ => 1,hM,hn,hz,fun _ => one_ne_zero,
    fun i => by simp [Z,Matrix.add_mul]⟩
  have hj : c.R * c.R = 0 := by
    ext i j
    simp [c,J,Matrix.mul_apply,Fin.sum_univ_two]
  obtain ⟨V,hv,he⟩ := shear_chart c hj hs d hi
  exact ⟨Z,hr,hd,V,hv,he.trans (binary_telescope hi.2.1)⟩

theorem all_bounded {e : Fin 2 ≃ Row 0} (l : Model e B N)
    (hw : ∀ v, Antitone v → (∑ j, v j) = N → l.size v = Two.mult N (v 1))
    (d : Data N) (hi : Two.Interval N T m) (hk : 0 < N-2*m)
    {M : Mat (Fin 2) B} (hM : M.rank = 2)
    (hp : ∀ i, 0 < s i) (hs : ∑ i, s i = N-2*m+2) {a b : ι} (hab : a ≠ b) :
    (∀ Z : ι → Mat (Fin 2) B, (∀ i, (Z i).rank = 2) → Multi.Distinct Z →
      BoundedRatio Orbit T (Multi.space (Fin N) Z s)) ↔
      2 * ∑ i ∈ range m, N.choose i ≤ T := by
  constructor
  · intro hh
    obtain ⟨Z,hr,hd,V,hv,he⟩ := shear_family hM hs d hi
    have hb := binary_boundary l hw hi hk hr hd hp hs
    exact he.ge.trans ((hb.criterion a (by simpa using hr a)).mp (hh Z hr hd) V hv)
  intro ht Z hr hd
  have hb := binary_boundary l hw hi hk hr hd hp hs
  apply (hb.criterion a (by simpa using hr a)).mpr
  exact fun V hv => (rank_upper l hw d hi hk hr hd hp hs hab V hv).trans
    ((binary_telescope hi.2.1).trans_le ht)

end OsculatingCongruences.TwoFinite
