module

public import OsculatingCongruences.Many
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Multinomial

/-! Multinomial lower bounds for the input weight space. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Many

open Finset

section Words

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

/-- A prescribed histogram. -/
abbrev Class (I : Type) [Fintype I] (n : A → ℕ) :=
  {w : I → A // ∀ a, Fintype.card {i // w i = a} = n a}

private def fibre (n : A → ℕ) (e : (Σ a, Fin (n a)) ≃ I) (a : A) :
    Fin (n a) ≃ {i // (e.symm i).1 = a} where
  toFun j := ⟨e ⟨a,j⟩,by simp⟩
  invFun i := ⟨(e.symm i.val).2.val, (e.symm i.val).2.isLt.trans_eq (congrArg n i.property)⟩
  left_inv j := by apply Fin.ext; exact congrArg (fun s : (Σ a, Fin (n a)) => s.2.val) (e.symm_apply_apply ⟨a,j⟩)
  right_inv i := by
    obtain ⟨i,hi⟩ := i
    change (e.symm i).1 = a at hi
    subst a
    exact Subtype.ext (e.apply_symm_apply i)

theorem class_lower (n : A → ℕ) (hn : ∑ a, n a = Fintype.card I) :
    Nat.multinomial univ n ≤ Fintype.card (Class I n) := by
  let F := fun w : Class I n => (a : A) → Fin (n a) ≃ {i // w.val i = a}
  let encode : ((Σ a, Fin (n a)) ≃ I) → Sigma F := fun e =>
    ⟨⟨fun i => (e.symm i).1,fun a => by
      simpa using (Fintype.card_congr (fibre n e a)).symm⟩,fibre n e⟩
  let decode := fun y : Sigma F => fun j : (Σ a, Fin (n a)) => (y.2 j.1 j.2).val
  have hi : Function.Injective encode := by
    intro e f h
    ext j
    exact congrFun (congrArg decode h) j
  have h := Fintype.card_le_of_injective encode hi
  have he : Fintype.card (Σ a, Fin (n a)) = Fintype.card I := by
    simpa using hn
  have hf (w : Class I n) : Fintype.card (F w) = ∏ a, (n a).factorial := by
    unfold F
    rw [Fintype.card_pi]
    refine prod_congr rfl fun a _ => ?_
    have hea : Fintype.card (Fin (n a)) = Fintype.card {i // w.val i = a} := by
      rw [w.property, Fintype.card_fin]
    rw [Fintype.card_equiv (Fintype.equivOfCardEq hea), Fintype.card_fin]
  rw [Fintype.card_equiv (Fintype.equivOfCardEq he), he, ← hn, ← Nat.multinomial_spec,
    Fintype.card_sigma] at h
  simp only [hf, sum_const, card_univ, smul_eq_mul] at h
  rw [mul_comm (Fintype.card _)] at h
  exact Nat.le_of_mul_le_mul_left h (Finset.prod_pos fun _ _ => Nat.factorial_pos _)

end Words

section Weight

variable {I D J : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
  [Fintype J] {u : ℕ}

private def record (w : Words D I) : I → Option D := fun i => (w i).join
private def firsts (w : Words D I) : Finset I := univ.filter (fun i => w i = none)

omit [Fintype D] in
private theorem record_class (n : Letter D → ℕ) (hu : n (some none) = n none + u)
    (w : Class I n) :
    firsts w.val ⊆ active (record w.val) ∧
      (active (record w.val)).card = 2 * (firsts w.val).card + u := by
  constructor
  · intro i hi
    simp only [firsts, mem_filter] at hi
    exact mem_filter.mpr ⟨mem_univ _,by simp [record,hi.2]⟩
  have he : active (record w.val) =
      firsts w.val ∪ univ.filter (fun i => w.val i = some none) := by
    ext i
    rw [active,mem_filter]
    simp only [record, firsts, mem_filter, mem_univ, true_and, mem_union]
    rcases w.val i with _ | (_|d) <;> simp
  have hd : Disjoint (firsts w.val) (univ.filter (fun i => w.val i = some none)) := by
    rw [disjoint_left]
    intro i hi hj
    simp [firsts] at hi
    simp [hi] at hj
  rw [he,card_union_of_disjoint hd, firsts, ← Fintype.card_subtype,
    ← Fintype.card_subtype, w.property, w.property, hu]
  omega

private def encodeClass {n : Letter D → ℕ} (hu : n (some none) = n none + u)
    (w : Class I n) : Weight D I u :=
  ⟨(record w.val,firsts w.val),record_class n hu w⟩

omit [Fintype D] in
private theorem decodeClass {n : Letter D → ℕ} (hu : n (some none) = n none + u)
    (w : Class I n) : inputWord (encodeClass hu w) = w.val := by
  funext i
  simp only [inputWord, encodeClass, record, firsts, mem_filter, mem_univ, true_and]
  cases w.val i <;> simp

theorem weight_lower (n : J → Letter D → ℕ) (hi : Function.Injective n)
    (hs : ∀ j, ∑ a, n j a = Fintype.card I)
    (hu : ∀ j, n j (some none) = n j none + u) :
    ∑ j, Nat.multinomial univ (n j) ≤ Fintype.card (Weight D I u) := by
  let f : (Σ j, Class I (n j)) → Weight D I u := fun w => encodeClass (hu w.1) w.2
  have h : Function.Injective f := by
    rintro ⟨i,v⟩ ⟨j,w⟩ he
    have hw := congrArg inputWord he
    simp only [f,decodeClass] at hw
    have hij : i = j := by
      apply hi
      ext a
      rw [← v.property, ← w.property, hw]
    subst j
    exact congrArg (Sigma.mk i) (Subtype.ext hw)
  have hl := Fintype.card_le_of_injective _ h
  rw [Fintype.card_sigma] at hl
  exact (sum_le_sum fun j _ => class_lower (n j) (hs j)).trans hl

end Weight
end OsculatingCongruences.Many
