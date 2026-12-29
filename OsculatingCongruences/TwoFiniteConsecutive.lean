module
public import OsculatingCongruences.TwoFiniteTheorem

/-! Hermite evaluation on a shifted interval of powers over the splitting field. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.TwoFinite
open Matrix Polynomial Critical Finset Binary Witness
variable {F ι B : Type} [Field F] [Fintype ι] [Fintype B] {s : ι → ℕ} {z : ι → F}

def jets (z : ι → F) (s : ι → ℕ) (g : F[X]) :
    degreeLT F (∑ i, s i) →ₗ[F] (Slot s → F) :=
  LinearMap.pi fun t => (lcoeff F t.2.val).comp ((taylor (z t.1)).comp
    ((LinearMap.mul F _ g).comp (degreeLT F _).subtype))

theorem jets_bijective (s : ι → ℕ) (hz : Function.Injective z) (g : F[X])
    (hg : ∀ i, g.eval (z i) ≠ 0) : Function.Bijective (jets z s g) := by
  have inj : Function.Injective (jets z s g) := by
    refine (injective_iff_map_eq_zero _).mpr fun p hp => ?_
    have hd : (∏ i, (X - C (z i))^s i) ∣ p.val := by
      apply Fintype.prod_dvd_of_coprime (fun _ _ hne => (pairwise_coprime_X_sub_C hz hne).pow)
      intro i
      have hcp : IsCoprime (X - C (z i)) g :=
        ((irreducible_X_sub_C _).isCoprime_or_dvd _).resolve_right
          (fun h => hg i (dvd_iff_isRoot.mp h))
      apply hcp.pow_left.dvd_of_dvd_mul_left
      rw [X_sub_C_pow_dvd_iff, X_pow_dvd_iff]
      exact fun j hj => congrFun hp ⟨i,j,hj⟩
    apply Subtype.ext
    change p.val = 0
    by_contra he
    have hn := natDegree_le_of_dvd hd he
    rw [natDegree_prod _ _ (fun i _ => ((monic_X_sub_C _).pow (s i)).ne_zero)] at hn
    simp only [natDegree_pow, natDegree_X_sub_C, mul_one] at hn
    have hb := mem_degreeLT.mp p.property
    rw [degree_eq_natDegree he] at hb
    exact (show p.val.natDegree < ∑ i, s i by exact_mod_cast hb).not_ge hn
  have : FiniteDimensional F (degreeLT F (∑ i, s i)) :=
    Module.Finite.equiv (degreeLTEquiv F _).symm
  have hd : Module.finrank F (degreeLT F (∑ i, s i)) = Module.finrank F (Slot s → F) := by
    rw [(degreeLTEquiv F _).finrank_eq, Module.finrank_pi, Module.finrank_pi]
    simp [Slot,Fintype.card_sigma]
  exact ⟨inj,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp inj⟩

theorem consecutive (s : ι → ℕ) (hz : Function.Injective z) (hn : ∀ i, z i ≠ 0) (a : ℕ) :
    Function.Bijective (jets z s (X^a)) :=
  jets_bijective s hz _ (fun i => by simpa using pow_ne_zero a (hn i))

variable [CharZero F] {Z : ι → Mat (Fin 2) B} {α β : F}

theorem Chart.local_unit (c : Chart Z) (hp : ∀ i, (Z i).rank = 2)
    (s : ι → ℕ) (m : ℕ) : Function.Bijective (jets c.z s ((pencil 1 c.R).det^m)) := by
  apply jets_bijective s c.nodes
  intro i
  rw [eval_pow, Critical.eval_det]
  apply pow_ne_zero
  let U := 1+c.z i • c.R
  have he : Z i = U * (c.r i • c.M) := by
    rw [c.equation,Matrix.mul_smul]
    simp [U, Matrix.add_mul]
  have hs := hp i
  rw [he] at hs
  have hh : U.rank = Fintype.card (Fin 2) := by
    refine le_antisymm U.rank_le_card_height ?_
    exact (Fintype.card_fin 2).trans_le (hs.ge.trans (Matrix.rank_mul_le_left _ _))
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (mulVec_surjective_iff_isUnit.mp (mulVec_surjective_iff_rank_eq_card.mpr hh))).ne_zero

theorem Chart.consecutive (c : Chart Z) (hp : ∀ i, (Z i).rank = 2)
    (hr : Roots c.R α β) (s : ι → ℕ) (a : ℕ) :
    let y := fun i => (lin β).eval (c.z i : F) / (lin α).eval (c.z i : F)
    Function.Bijective (jets y s (X^a)) := by
  intro y
  have hi : Function.Injective y := by
    intro i j h
    have he := (div_eq_div_iff (c.units hp hr i) (c.units hp hr j)).mp h
    simp only [lin,eval_add,eval_one,eval_mul,eval_C,eval_X] at he
    apply c.nodes
    have hh : (β-α) * ((c.z i : F) - (c.z j : F)) = 0 := by linear_combination he
    exact_mod_cast (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hr.ne.symm)))
  exact TwoFinite.consecutive s hi (fun i => div_ne_zero (c.units hp hr.swap i)
    (c.units hp hr i)) a

end OsculatingCongruences.TwoFinite
