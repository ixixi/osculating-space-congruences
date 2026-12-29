module
public import OsculatingCongruences.BinarySharp

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Binary.Construction
open Matrix Polynomial Finset Two Witness

variable {N : ℕ}

abbrev Invariants (N : ℕ) := fixedSpace (Orbit (I := Fin N) (A := Fin 2) (B := Fin 2))

def cell (x y : Binary N) (a b : Fin 2) := (Arithmetic.typeOf x y).count (a,b)

theorem cell_total (x y : Binary N) :
    cell x y 0 0 + cell x y 0 1 + (cell x y 1 0 + cell x y 1 1) = N := by
  have h := Multiset.sum_count_eq_card (m := Arithmetic.typeOf x y)
    (fun a _ => mem_univ a)
  rw [Fintype.sum_prod_type,Fin.sum_univ_two,Fin.sum_univ_two,Fin.sum_univ_two] at h
  simpa only [cell,Arithmetic.typeOf,Multiset.card_map,Finset.card_val,card_univ,
    Fintype.card_fin] using h

/-- The diagonal minimum and the two margins encode all four cell counts. -/
def fits (p : Shape N) (a b : Index N p) (x y : Binary N) : Prop :=
  p.val = min (cell x y 0 0) (cell x y 1 1) ∧
  a.val+p.val = cell x y 1 0 + cell x y 1 1 ∧
  b.val+p.val = cell x y 0 1 + cell x y 1 1

theorem fits_orbit {p : Shape N} {a b : Index N p} {x y z w : Binary N}
    (h : fits p a b x y) (g : fits p a b z w) : Orbit x y z w := by
  have := cell_total x y
  have hg := cell_total z w
  unfold fits at h g
  apply Arithmetic.same_orbit
  apply Multiset.ext'
  rintro ⟨i,j⟩
  change cell x y i j = cell z w i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta,Fin.mk_one] <;> omega

theorem fits_exists (x y : Binary N) :
    ∃ (p : Shape N) (a b : Index N p), fits p a b x y := by
  have := cell_total x y
  let p : Shape N := ⟨min (cell x y 0 0) (cell x y 1 1),by omega⟩
  refine ⟨p,⟨cell x y 1 0 + cell x y 1 1-p.val,by dsimp [p]; omega⟩,
    ⟨cell x y 0 1 + cell x y 1 1-p.val,by dsimp [p];omega⟩,rfl,?_,?_⟩ <;> dsimp [p] <;> omega

def sample (p : Shape N) (a b : Index N p) : Invariants N →ₗ[ℚ] ℚ := by
  classical
  exact if h : ∃ q : Binary N × Binary N, fits p a b q.1 q.2 then
    (entryLinearMap ℚ ℚ h.choose.1 h.choose.2).comp (Invariants N).subtype else 0

def encode (N : ℕ) : Invariants N →ₗ[ℚ] Blocks N where
  toFun Y p := Matrix.of fun a b => sample p a b Y
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

theorem dimension_bound (N : ℕ) :
    Module.finrank ℚ (Invariants N) ≤ Module.finrank ℚ (Blocks N) := by
  apply LinearMap.finrank_le_finrank_of_injective (f := encode N)
  intro Y Z h
  apply Subtype.ext
  ext x y
  obtain ⟨p,a,b,hm⟩ := fits_exists x y
  have he := congrArg (fun F => F p a b) h
  have hp : ∃ q : Binary N × Binary N, fits p a b q.1 q.2 := ⟨(x,y),hm⟩
  change sample p a b Y = sample p a b Z at he
  rw [sample,dite_eq_left hp] at he
  exact (Y.property x y _ _ (fits_orbit hm hp.choose_spec)).trans (he.trans
    (Z.property x y _ _ (fits_orbit hm hp.choose_spec)).symm)

end OsculatingCongruences.Binary.Construction
