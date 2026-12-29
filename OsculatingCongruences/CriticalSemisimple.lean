module

public import OsculatingCongruences.CriticalShift

/-! A second partition separates the nonnilpotent rank-one lines. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.Critical
open Matrix Finset Witness Polynomial Jet Jet.Rect
open scoped Pointwise


variable {A B I ι : Type} [Fintype A] [Fintype B] [DecidableEq A] [Fintype I] [DecidableEq I]
  {n c T K : ℕ} {R : Mat A A} {M : Mat A B} {e : A ≃ Row n}
  {free mid alt : List (Multi.Height n)}

theorem polynomial_product {P : Multi.Height n → SeriesSpace}
    (hp : ∀ h, 1 ∈ P h ∧ X ∈ P h) (l : List (Multi.Height n)) :
    ∀ j ≤ l.length, X^j ∈ (l.map P).prod := by
  induction l with
  | nil =>
    intro j hj
    simp [show j = 0 by simpa using hj,Submodule.one_eq_span]
  | cons h l ih =>
    rw [List.length_cons,List.map_cons,List.prod_cons]
    rintro (_|j) hj
    · rw [← one_mul (X^0 : ℚ[X])]
      exact Submodule.mul_mem_mul (hp h).1 (ih 0 (by omega))
    rw [pow_succ']
    exact Submodule.mul_mem_mul (hp h).2 (ih j (by omega))

theorem rank_one_columns (hp : Multi.Support I T e c free mid B)
    (hm : M.rank = Fintype.card A) (hr : R.rank = 1)
    {F : Multi.Flag n A} (D : Frame R F) {ρ : ℚ} {V : Mat B (Row n)}
    (hv : ∀ z : ℚ, Multi.major e V (M + z • (R*M)) = 1 + ρ*z) :
    ∀ j ≤ free.length + mid.length, (1+C ρ*X)^c * X^j ∈ restrictions I T M (R*M) := by
  intro j hj
  have hl (h) : 1 ∈ flex M (R*M) n h ∧ X ∈ flex M (R*M) n h :=
    ⟨flag_le F _ (D.linear hr hm h).1,flag_le F _ (D.linear hr hm h).2⟩
  apply high_product hp F V (p := (1+C ρ*X)^c) (fun z => by simp [hv])
  rw [mul_comm ((1+C ρ*X)^c) (X^j),show j = min j free.length + (j - free.length) by omega,pow_add]
  exact Submodule.mul_mem_mul
    (Submodule.mul_mem_mul (polynomial_product hl free (min j free.length) (by omega))
      (polynomial_product (D.linear hr hm) mid (j-free.length) (by omega)))
    (Submodule.subset_span (Set.mem_singleton _))

theorem recover_interval {S : SeriesSpace} {ρ : ℚ} (hρ : ρ ≠ 0) (hc : 0 < c)
    (hm : (1+C ρ*X)^(c-1) ∈ S) (hp : ∀ j ≤ K, (1+C ρ*X)^c * X^j ∈ S) :
    Interval S (K+1) := by
  refine ⟨(1+C ρ*X)^(c-1),by simp [coeff_zero_eq_eval_zero],?_⟩
  intro j hj
  induction j with
  | zero => simpa using hm
  | succ j ih =>
    apply (S.smul_mem_iff hρ).mp
    have he : ρ • ((1+C ρ*X)^(c-1) * X^(j+1)) =
        (1+C ρ*X)^c * X^j - (1+C ρ*X)^(c-1) * X^j := by
      have hh : (1+C ρ*X)^c = (1+C ρ*X)^(c-1) * (1+C ρ*X) := by
        rw [← pow_succ,Nat.sub_add_cancel hc]
      rw [Polynomial.smul_eq_C_mul,hh]
      ring
    rw [he]
    exact S.sub_mem (hp j (by omega)) (ih (by omega))

theorem semisimple_interval (hp : Multi.Support I T e c free mid B)
    (hμ : Multi.Support I T e (c-1) [] alt B)
    (hc : 0 < c) (hk : free.length + mid.length = K)
    (hm : M.rank = Fintype.card A) (hr : R.rank = 1)
    (hn : ∀ α : ℚ, R ≠ α • (1 : Mat A A)) (hs : R * R ≠ 0) :
    Interval (restrictions I T M (R*M)) (K+1) := by
  obtain ⟨x,hx⟩ := nonscalar_pair hn
  obtain ⟨F,⟨D⟩⟩ := frame_exists (n := n) (by
    rw [Fintype.card_congr e,Fintype.card_fin]) hx
  obtain ⟨V,ρ,hρ,hv⟩ := major_rank_one e hm hr hs
  refine recover_interval hρ hc ?_ (by rw [← hk]; exact rank_one_columns hp hm hr D hv)
  simpa using rank_one_columns hμ hm hr D hv 0 (by omega)

theorem rank_one_chart {Z : ι → Mat A B} (hd : 1 < Fintype.card A)
    (hr : ∀ i, (Z i).rank = Fintype.card A) (hdist : Multi.Distinct Z)
    {a : ι} {r z : ι → ℚ} (ha : z a = 0) (ht : ∀ i, r i ≠ 0)
    (he : ∀ i, Z i = r i • (Z a + z i • (R * Z a)))
    {α : ℚ} {H : Mat A A} (hh : H = R - α • (1 : Mat A A)) (hh' : H.rank = 1) :
    ∃ w t : ι → ℚ, Function.Injective w ∧ w a = 0 ∧ (∀ i, t i ≠ 0) ∧
      ∀ i, Z i = t i • (Z a + w i • (H * Z a)) := by
  let L (i) := 1 + z i * α
  have hi (i) : Z i = r i • (L i • Z a + z i • (H * Z a)) := by
    rw [hh,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,smul_sub,
      show L i = _ from rfl,add_smul,one_smul,mul_smul,he i]
    abel_nf
  have hl (i) : L i ≠ 0 := by
    intro h0
    have h : Z i = H * (r i • (z i • Z a)) := by
      rw [hi,h0,zero_smul,zero_add,Matrix.mul_smul,Matrix.mul_smul]
    have hi' := hr i
    rw [h] at hi'
    have := Matrix.rank_mul_le_left H (r i • (z i • Z a))
    omega
  let w (i) := z i / L i
  let t (i) := r i * L i
  have hte (i) : t i ≠ 0 := mul_ne_zero (ht i) (hl i)
  have he' (i) : Z i = t i • (Z a + w i • (H * Z a)) := by
    rw [hi i,show t i = _ from rfl,mul_smul,smul_add (L i),smul_smul (L i),
      show L i * w i = z i from mul_div_cancel₀ _ (hl i)]
  refine ⟨w,t,?_,by simp [w,ha],hte,he'⟩
  intro i j hij
  by_contra h
  apply hdist i j h (t i / t j)
  rw [he' i,he' j,hij,smul_smul,div_mul_cancel₀ _ (hte j)]

end OsculatingCongruences.Critical
