module
public import OsculatingCongruences.MultiDirectional
public import Mathlib.Data.Sym.Card

/-! Count the local jet coordinates by unordered lists of fixed size. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Jet.Multi
open Matrix Rect MvPolynomial Module

variable {α : Type} {k : ℕ}

def localDual (α : Type) (k : ℕ) : Submodule ℚ (Functional α) where
  carrier := {y | Below k y}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {y z} hy hz s hs => by
    change y (mono s) + z (mono s) = 0
    rw [hy s hs,hz s hs,add_zero]
  smul_mem' := fun a y hy s hs => by
    change a • y (mono s) = 0
    rw [hy s hs,smul_zero]

theorem monomial_eq [DecidableEq α] (s : Multiset α) :
    mono s = monomial (Multiset.toFinsupp s) 1 := by
  induction s using Multiset.induction_on with
  | empty => simp [mono]
  | cons x s ih =>
    rw [mono_cons,ih,mul_comm,show x ::ₘ s = s + {x} by rw [add_comm]; rfl,
      Multiset.toFinsupp_add,Multiset.toFinsupp_singleton,monomial_add_single,pow_one]

abbrev Index (α : Type) (k : ℕ) := Σ i : Fin k, Sym α i.val

def indexMono (t : Index α k) : Multiset α := t.2.val

theorem index_card (t : Index α k) : (indexMono t).card < k :=
  by rw [indexMono,t.2.property]; exact t.1.isLt

theorem index_inj : Function.Injective (indexMono (α := α) (k := k)) := by
  rintro ⟨i,s⟩ ⟨j,t⟩ h
  change s.val = t.val at h
  have hij : i = j := Fin.ext (s.property.symm.trans ((congrArg Multiset.card h).trans t.property))
  subst j
  rw [show s = t from Subtype.ext h]

def values (α : Type) (k : ℕ) : localDual α k →ₗ[ℚ] (Index α k → ℚ) where
  toFun := fun y t => y.val (mono (indexMono t))
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

theorem values_inj : Function.Injective (values α k) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro y hy
  apply Subtype.ext
  apply separated
  intro t
  by_cases h : k ≤ t.card
  · exact y.property t h
  · exact congrFun hy ⟨⟨_,lt_of_not_ge h⟩,t,rfl⟩

variable [Fintype α] [DecidableEq α]

theorem values_surj : Function.Surjective (values α k) := by
  intro f
  let y : Functional α := ∑ t, f t • lcoeff ℚ (Multiset.toFinsupp (indexMono t))
  have he (s : Multiset α) :
      y (mono s) = ∑ t, if s = indexMono t then f t else 0 := by
    simp [y,monomial_eq,coeff_monomial,Multiset.toFinsupp.injective.eq_iff,mul_ite]
  have hy : Below k y := by
    intro s hs
    rw [he]
    apply Finset.sum_eq_zero
    intro t _
    exact ite_eq_right (fun h : s = indexMono t => (index_card t).not_ge (h ▸ hs))
  refine ⟨⟨y,hy⟩,funext fun s => ?_⟩
  change y (mono (indexMono s)) = f s
  simp [he,index_inj.eq_iff]

instance localFinite : Module.Finite ℚ (localDual α k) :=
  Module.Finite.of_injective (values α k) values_inj

theorem local_finrank (ha : 0 < Fintype.card α) (hk : 0 < k) :
    finrank ℚ (localDual α k) = (Fintype.card α + k - 1).choose (Fintype.card α) := by
  rw [(LinearEquiv.ofBijective _ ⟨values_inj,values_surj⟩ :
    localDual α k ≃ₗ[ℚ] (Index α k → ℚ)).finrank_eq,finrank_pi,Fintype.card_sigma]
  simp only [Sym.card_sym_eq_choose]
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  subst k
  rw [hm,Fin.sum_univ_eq_sum_range (fun i => (m.succ + i - 1).choose i)]
  have he (i : ℕ) : (m.succ + i - 1).choose i = (i + m).choose m := by
    rw [show m.succ + i - 1 = i + m by omega, ← Nat.choose_symm (by omega : i ≤ i + m)]
    simp
  simp_rw [he]
  rw [Nat.sum_range_add_choose]
  congr 1
  omega

end OsculatingCongruences.Jet.Multi
