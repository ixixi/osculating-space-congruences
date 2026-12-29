module

public import OsculatingCongruences.TwoFiniteRecurrence

/-! The nonzero diagonal parameters, factored recurrence and its two nonzero endpoints. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.TwoFinite
open Matrix Finset Witness Polynomial Jet Jet.Rect
open scoped Pointwise


open Critical Binary
variable {F ι B : Type} [Field F] [CharZero F] [Fintype ι] [Fintype B]
  {s : ι → ℕ} {m N : ℕ} {Z : ι → Mat (Fin 2) B} {α β : F} {R : Base}

def rootsList (s : ι → ℕ) (z : ι → ℚ) (α β : F) :=
  (univ : Finset (Slot s)).toList.map fun t =>
    (lin β).eval (z t.1 : F) / (lin α).eval (z t.1 : F)

omit [CharZero F] in
theorem rootsList_length (s : ι → ℕ) (z : ι → ℚ) (α β : F) :
    (rootsList s z α β).length = ∑ i, s i := by
  simp [rootsList,Slot,Fintype.card_sigma]

omit [CharZero F] in
theorem Roots.swap (h : Roots R α β) : Roots R β α :=
  ⟨(add_comm _ _).trans h.sum,(mul_comm _ _).trans h.product,h.ne.symm⟩

omit [Fintype ι] in
theorem Chart.units (c : Chart Z) (hp : ∀ i, (Z i).rank = 2)
    (hr : Roots c.R α β) (i : ι) : (lin α).eval (c.z i : F) ≠ 0 := by
  let U := 1+c.z i • c.R
  have he : Z i = U * (c.r i • c.M) := by
    rw [c.equation,Matrix.mul_smul]
    simp [U,Matrix.add_mul]
  have hs := hp i
  rw [he] at hs
  have hh : U.rank = Fintype.card (Fin 2) := by
    refine le_antisymm U.rank_le_card_height ?_
    exact (Fintype.card_fin 2).trans_le (hs.ge.trans (Matrix.rank_mul_le_left _ _))
  have hn : U.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp
    (mulVec_surjective_iff_isUnit.mp (mulVec_surjective_iff_rank_eq_card.mpr hh))).ne_zero
  have hd := congrArg (Polynomial.eval (c.z i : F)) hr.det
  rw [eval_mul] at hd
  have hf : ((pencil 1 c.R).det.map (Rat.castHom F)).eval (c.z i : F) = (U.det : F) := by
    rw [eval_map]
    exact (eval₂_at_apply (Rat.castHom F) (c.z i)).trans (congrArg (Rat.castHom F)
      (Critical.eval_det 1 c.R (c.z i)))
  rw [hf] at hd
  exact fun h => hn (by rw [h,zero_mul] at hd; exact_mod_cast hd)

theorem Chart.recurrence (c : Chart Z) (hp : ∀ i, (Z i).rank = 2)
    (hr : Roots c.R α β)
    (h : Relation s c.z (N-2*m) ((pencil 1 c.R).det ^ m)) :
    annihilates (lin α) (lin β) (extend F h) (rootsList s c.z α β) := by
  intro q
  apply extend_root
  intro i
  rw [rootsList,List.map_map,Finset.prod_map_toList]
  change (X - C (c.z i : F))^s i ∣
    (∏ t : Σ j, Fin (s j), (lin β - C ((lin β).eval (c.z t.1 : F) /
      (lin α).eval (c.z t.1 : F)) * lin α)) * q
  rw [Fintype.prod_sigma]
  apply dvd_mul_of_dvd_left
  refine dvd_trans ?_ (dvd_prod_of_mem _ (mem_univ i))
  simp only [prod_const,card_univ,Fintype.card_fin]
  apply pow_dvd_pow_of_dvd
  rw [dvd_iff_isRoot,IsRoot.def,eval_sub,eval_mul,eval_C,div_mul_cancel₀ _ (c.units hp hr i),
    sub_self]

theorem mat_zero_of_rank {A : Type} [Fintype A] [DecidableEq A] (Y : Mat A A)
    (h : Y.rank = 0) : Y = 0 := by
  have hh : LinearMap.range Y.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp h
  have he := LinearMap.range_eq_bot.mp hh
  ext i j
  have hi := LinearMap.congr_fun he (Pi.single j 1)
  simpa using congrFun hi i

theorem Chart.edge (c : Chart Z) (hp : ∀ i, (Z i).rank = 2) (hm : 0 < m) (hm' : 2*m ≤ N)
    (hs : ∑ i, s i = N-2*m+2) (hr : Roots c.R α β)
    (h : Relation s c.z (N-2*m) ((pencil 1 c.R).det ^ m)) :
    moment (lin α) (lin β) (extend F h) N (N-m+1) ≠ 0 := by
  classical
  intro he
  have hn : ∀ y ∈ rootsList s c.z α β, y ≠ 0 := by
    intro y hy
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hy
    exact div_ne_zero (c.units hp hr.swap t.1) (c.units hp hr t.1)
  have hh : ∀ i ≤ N, moment (lin α) (lin β) (extend F h) N i = 0 := by
    refine vanish_all (a := m) (c.recurrence hp hr h) hn
      (by rw [rootsList_length,hs];omega) (fun i hi hj => ?_)
    rw [rootsList_length,hs] at hj
    rcases eq_or_ne i (N-m+1) with rfl|h'
    · exact he
    exact hr.middle h hi (by omega)
  apply relation_matrix_ne c.nonscalar h (by omega : N-2*m+1 ≤ N)
  apply mat_zero_of_rank
  rw [hr.rank_formula c.nonscalar h]
  exact sum_eq_zero fun i hi => ite_eq_left (hh i (Nat.le_of_lt_succ (mem_range.mp hi)))

theorem Chart.moments (c : Chart Z) (hp : ∀ i, (Z i).rank = 2) (hm : 0 < m) (hm' : 2*m ≤ N)
    (hs : ∑ i, s i = N-2*m+2) (hr : Roots c.R α β)
    (h : Relation s c.z (N-2*m) ((pencil 1 c.R).det ^ m)) {i : ℕ} (hi : i < m) :
    moment (lin α) (lin β) (extend F h) N (N-i) = 0 ↔
      complete (rootsList s c.z α β) (m-1-i) = 0 := by
  have hv := complete_moments (a := N-m+1) (N := N) (c.recurrence hp hr h)
    (by rw [rootsList_length,hs];omega) (by omega)
    (fun j hj hj' => by rw [rootsList_length,hs] at hj; exact hr.middle h (by omega) (by omega))
    (m-1-i) (by omega)
  rw [show N-m+1+(m-1-i)=N-i by omega] at hv
  rw [hv,mul_eq_zero,or_iff_left (c.edge hp hm hm' hs hr h)]

end OsculatingCongruences.TwoFinite
