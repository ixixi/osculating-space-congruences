module

public import OsculatingCongruences.TwoFiniteExtension

/-! The rational repeated-root case and the diagonal form over a splitting field. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.TwoFinite
open Matrix Finset Witness Polynomial Jet Jet.Rect
open scoped Pointwise


open Critical Binary
variable {F ι B : Type} [Field F] [CharZero F] [Fintype ι] [Fintype B]
    {R : Base} {Z : ι → Mat (Fin 2) B} {α β : F}

structure Roots (R : Base) (α β : F) : Prop where
  sum : α + β = ↑(R 0 0 + R 1 1)
  product : α * β = ↑R.det
  ne : α ≠ β

theorem roots_or_square (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (R : Base) :
    (∃ a : ℚ, (R - a • (1 : Base)) * (R - a • (1 : Base)) = 0) ∨
    ∃ α β : F, Roots R α β := by
  let t := R 0 0 + R 1 1
  let δ := t^2 - 4*R.det
  by_cases hd : δ = 0
  · left
    refine ⟨t/2,?_⟩
    simp only [δ,t,det_fin_two] at hd
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Fin.sum_univ_two,t] <;> linarith
  right
  obtain ⟨q,hq⟩ := IsAlgClosed.exists_pow_nat_eq (δ : F) (by decide : 0 < 2)
  have hn : q ≠ 0 := fun h => hd (by simpa [h] using hq.symm)
  simp only [δ,Rat.cast_sub,Rat.cast_pow,Rat.cast_mul,Rat.cast_ofNat] at hq
  refine ⟨((t:F)+q)/2,((t:F)-q)/2,by unfold t;ring,?_,?_⟩
  · linear_combination -hq/4
  intro he
  apply hn
  linear_combination he

omit [Fintype ι] in
theorem Chart.shift (c : Chart Z) (hr : ∀ i, (Z i).rank = 2) (hd : Multi.Distinct Z)
    {a : ℚ} (ha : (c.R-a • (1 : Base)) * (c.R-a • (1 : Base)) = 0) :
    ∃ u : Chart Z, u.R * u.R = 0 := by
  let H := c.R - a • (1 : Base)
  have hn (t : ℚ) : H ≠ t • (1 : Base) := by
    intro he
    exact c.nonscalar (t+a) (by rw [add_smul]; exact sub_eq_iff_eq_add.mp he)
  have hsq : H*H = 0 := ha
  have hne : H ≠ 0 := by simpa using hn 0
  let L (i) := 1+c.z i*a
  have he (i) : Z i = c.r i • (L i • c.M + c.z i • (H * c.M)) := by
    rw [c.equation]
    unfold H L
    rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,smul_sub,
      add_smul,one_smul,mul_smul]
    abel_nf
  have hl (i) : L i ≠ 0 := by
    intro h0
    obtain ⟨U,hu⟩ := mulVec_surjective_iff_exists_right_inverse.mp
      (mulVec_surjective_iff_rank_eq_card.mpr (by simpa using hr i :
        (Z i).rank = Fintype.card (Fin 2)))
    have hz : H * Z i = 0 := by
      rw [he,h0,zero_smul,zero_add,Matrix.mul_smul,Matrix.mul_smul,
        ← Matrix.mul_assoc,hsq,Matrix.zero_mul,smul_zero,smul_zero]
    exact hne (by rw [← Matrix.mul_one H,← hu,← Matrix.mul_assoc,hz,Matrix.zero_mul])
  let w (i) := c.z i / L i
  let t (i) := c.r i * L i
  have ht (i) : t i ≠ 0 := mul_ne_zero (c.scale i) (hl i)
  have he' (i) : Z i = t i • (c.M + w i • (H*c.M)) := by
    rw [he i,show t i = c.r i * L i from rfl,mul_smul,smul_add (L i),smul_smul (L i),
      show L i * w i = c.z i from mul_div_cancel₀ _ (hl i)]
  refine ⟨⟨c.M,H,w,t,c.full,hn,?_,ht,he'⟩,hsq⟩
  intro i j hij
  by_contra h
  apply hd i j h (t i / t j)
  rw [he' i,he' j,hij,smul_smul,div_mul_cancel₀ _ (ht j)]

def lin (a : F) : F[X] := 1 + C a * X

theorem Roots.det (h : Roots R α β) :
    (pencil 1 R).det.map (Rat.castHom F) = lin α * lin β := by
  have hh := congrArg (C : F →+* F[X]) h.product
  have he := congrArg (C : F →+* F[X]) h.sum
  simp only [det_fin_two,Rat.cast_sub,Rat.cast_add,Rat.cast_mul,map_sub,map_add,map_mul] at hh he
  simp [det_fin_two,lin,pencil]
  linear_combination -X * he - X^2 * hh

theorem companion (R : Base) (hn : ∀ a : ℚ, R ≠ a • (1 : Base)) :
    ∃ P : Base, IsUnit P ∧ P * R = !![0,1; -R.det,R 0 0+R 1 1] * P := by
  obtain ⟨x,hx⟩ := nonscalar_pair hn
  let P : Base := Matrix.of ![x,x ᵥ* R]
  refine ⟨P,mulVec_surjective_iff_isUnit.mp (LinearIndependent.mulVec_surjective hx),?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P,Matrix.mul_apply,vecMul,dotProduct,Fin.sum_univ_two,det_fin_two] <;> ring

theorem Roots.diagonalize (h : Roots R α β) (hn : ∀ a : ℚ, R ≠ a • (1 : Base)) :
    ∃ U : Matrix (Fin 2) (Fin 2) F, IsUnit U ∧
      U.map C * (pencil 1 R).map (Polynomial.map (Rat.castHom F)) =
        Matrix.diagonal ![lin α,lin β] * U.map C := by
  obtain ⟨P,hu,hp⟩ := companion R hn
  let Q : Matrix (Fin 2) (Fin 2) F := !![-β,1; -α,1]
  let f := Rat.castHom F
  have hq : IsUnit Q := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hh : Q.det = α-β := by simp [Q,det_fin_two]; ring
    exact hh ▸ (sub_ne_zero.mpr h.ne).isUnit
  have hh : IsUnit (P.map f) := by
    change IsUnit (f.mapMatrix P)
    rw [Matrix.isUnit_iff_isUnit_det,← RingHom.map_det]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).map f
  let U := Q * P.map f
  have hc : Q * (!![0,1;-R.det,R 0 0+R 1 1] : Base).map f =
      Matrix.diagonal ![α,β] * Q := by
    ext i j
    have ha := h.sum
    have hb := h.product
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply,Q,Fin.sum_univ_two,f] <;> simp at ha hb <;> grind
  have hv : U * R.map f = Matrix.diagonal ![α,β] * U := by
    unfold U
    rw [Matrix.mul_assoc,← Matrix.map_mul,hp,Matrix.map_mul,← Matrix.mul_assoc,hc,Matrix.mul_assoc]
  refine ⟨U,hq.mul hh,?_⟩
  ext i j : 1
  have hw := congrArg (fun A => A i j) hv
  simp only [Matrix.mul_apply,Matrix.map_apply,Fin.sum_univ_two] at hw
  have hw' := congrArg (C : F →+* F[X]) hw
  fin_cases i <;> fin_cases j <;>
    simp [pencil,lin,Matrix.mul_apply,Fin.sum_univ_two,f,Matrix.diagonal_apply] at hw' ⊢ <;>
    linear_combination (X : F[X]) * hw'

end OsculatingCongruences.TwoFinite
