module
public import OsculatingCongruences.CriticalRank
public import OsculatingCongruences.BinaryRealization

/-! Pure powers at the first failure budget, for every rectangular input. -/
@[expose] public section
noncomputable section
namespace OsculatingCongruences.Critical
open Matrix Finset Witness Polynomial Jet Jet.Rect Many Rate Uniform Representation Filter

variable {A B I ι D : Type} [Fintype I] [Fintype B] [DecidableEq B]
  [Fintype D] [DecidableEq D] {K n T N : ℕ}

omit [Fintype B] [DecidableEq B] in
theorem jet_zero (I : Type) [Fintype I] (M : Mat A B) :
    jet I M 0 = Submodule.span ℚ {power I M} := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ((Submodule.span_singleton_le_iff_mem ..).mpr
    (power_mem _ _ _))
  rintro _ ⟨l,hl,E,rfl⟩
  have h : layer I M E l = power I M := by
    ext x y
    simp [show l = 0 by omega,layer,power,pencil,coeff_zero_eq_eval_zero,eval_prod]
  exact Submodule.subset_span h

def powersSpan (N : ℕ) (Z : ι → Mat A B) :=
  Submodule.span ℚ (Set.range (fun i => power (Fin N) (Z i)))

omit [Fintype B] [DecidableEq B] in
theorem unit_space (N : ℕ) (Z : ι → Mat A B) :
    Multi.space (Fin N) Z (fun _ => 1) = powersSpan N Z := by
  simp only [Multi.space, Nat.sub_self, jet_zero,powersSpan,Submodule.span_range_eq_iSup]

theorem rectangular_family (K : ℕ) (hB : Fintype.card (Many.Letter D) ≤ Fintype.card B) :
    ∃ Z : Fin (K+2) → Mat (Many.Letter D) B,
      (∀ i, (Z i).rank = Fintype.card (Many.Letter D)) ∧ Multi.Distinct Z ∧
      Shear Z ∧ (∀ i, ∃ Y : Matrix (Many.Letter D) B ℤ, ratMat Y = Z i) := by
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le hB
  let P : Matrix (Many.Letter D) B ℤ := Matrix.of fun i b => if j i = b then 1 else 0
  let M := ratMat P
  have hM : M.submatrix id j = 1 := by
    ext a b
    simp [M,P,ratMat,Matrix.one_apply]
  have hsub (L : Mat (Many.Letter D) (Many.Letter D)) :
      (L*M).submatrix id j = L := by
    change L * M.submatrix id j = L
    rw [hM, Matrix.mul_one]
  let Z := fun i : Fin (K+2) => centre D (node i) * M
  have hr (i) : (Z i).rank = Fintype.card (Many.Letter D) := by
    refine le_antisymm (rank_le_card_height _) ?_
    have h := rank_submatrix_le (Z i) id j
    rwa [show Z i = _ from rfl,hsub,centre_full] at h
  have hd : Multi.Distinct Z := by
    intro i k hik c h
    have he := congrArg (fun X => X.submatrix id j) h
    change (centre D (node i) * M).submatrix id j = c • (centre D (node k) * M).submatrix id j at he
    rw [hsub,hsub] at he
    have hc := congrArg (fun Y => Y none none) he
    simp [centre,raise] at hc
    apply hik
    apply node_injective (K+1)
    apply centre_injective D
    simpa [hc.symm] using he
  have h1 : (raise (D := D)).rank = 1 := by
    have he : Mixed.turn D 0 = raise (D := D) := by
      ext a b
      rcases a with _|(_|a) <;> rcases b with _|(_|b) <;>
        simp [Mixed.turn,vecMulVec_apply,Mixed.left,Mixed.right,raise]
    rw [← he]
    exact Mixed.turn_rank 0
  have hf : M.rank = Fintype.card (Many.Letter D) := by
    have h := rank_submatrix_le M id j
    rw [hM,rank_one] at h
    exact le_antisymm (rank_le_card_height _) h
  refine ⟨Z,hr,hd,⟨raise,M,node,fun _ => 1,h1,raise_sq _,hf,node_injective (K+1),
    fun _ => one_ne_zero,fun i => by rw [one_smul]; rfl⟩,fun i => ?_⟩
  obtain ⟨Y,hY⟩ := integral_centre D i
  refine ⟨Y*P,?_⟩
  change ratMat (Y*P) = centre D (node i) * ratMat P
  rw [← hY]
  ext a b
  simp [ratMat,Matrix.mul_apply]

def Failures (n N T : ℕ) (B : Type) [Fintype B] : Set ℕ :=
  {r | ∃ Z : Fin r → Mat (Alphabet n) B, (∀ i, (Z i).rank = Fintype.card (Alphabet n)) ∧
    Multi.Distinct Z ∧ ¬ BoundedRatio Orbit T (powersSpan N Z)}

def PureMinimum (n N T K : ℕ) (B : Type) [Fintype B] :=
  IsLeast (Failures n N T B) (K+2) ∧
  (∃ Z : Fin (K+2) → Mat (Alphabet n) B, (∀ i, (Z i).rank = Fintype.card (Alphabet n)) ∧
    Multi.Distinct Z ∧ (∀ i, ∃ Y : Matrix (Alphabet n) B ℤ, ratMat Y = Z i) ∧
    ¬ BoundedRatio Orbit T (powersSpan N Z)) ∧
  ∀ Z : Fin (K+2) → Mat (Alphabet n) B, (∀ i, (Z i).rank = Fintype.card (Alphabet n)) →
    Multi.Distinct Z → (¬ BoundedRatio Orbit T (powersSpan N Z) ↔ Shear Z)

theorem adjacent_minimum {t : ℝ} (a : Adjacent n N t) {e : Alphabet n ≃ Row (n+1)}
    (m : Model e B N) (he : m.HookSizes) (H : Highest n N)
    (hB : Fintype.card (Alphabet n) ≤ Fintype.card B) :
    PureMinimum n N (cutoffT t N) a.main.K B := by
  let K := a.main.K
  have hc (Z : Fin (K+2) → Mat (Alphabet n) B)
      (hr : ∀ i, (Z i).rank = Fintype.card (Alphabet n)) (hd : Multi.Distinct Z) :
      ¬ BoundedRatio Orbit (cutoffT t N) (powersSpan N Z) ↔ Shear Z := by
    rw [← unit_space]
    exact (adjacent_classification a m he H hr hd (by simp) (by simp [K])
      (show (0 : Fin (K+2)) ≠ 1 by simp)).1
  obtain ⟨Z,hr,hd,hz,hi⟩ := rectangular_family K hB
  have hu := (hc Z hr hd).mpr hz
  refine ⟨⟨⟨Z,hr,hd,hu⟩,?_⟩,⟨Z,hr,hd,hi,hu⟩,hc⟩
  rintro r ⟨Y,hY,hD,hb⟩
  by_contra! h
  let d := positive a.main (by have := a.short;omega)
  have hs : ∑ _i : Fin r, 1 ≤ d.K + 1 := by
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
    exact (show r ≤ a.main.K + 1 by omega)
  apply hb
  rw [← unit_space]
  exact (d.separate m he hY hD hs (by simp)).2.1

open Topology in
theorem varying_minimum (n : ℕ) {t : ℝ} (ht : 0 < t) (ht' : t < Real.log ((n+3:ℕ):ℝ))
    {T : ℕ → ℕ} (hT : ∀ᶠ N in atTop, 1 ≤ T N)
    (hl : Tendsto (fun N => Real.log (T N)/N) atTop (𝓝 t)) :
    ∀ᶠ N : ℕ in atTop, ∃ K, ∀ (B : Type) [Fintype B] [DecidableEq B]
      (e : Alphabet n ≃ Row (n+1)) (m : Model e B N), m.HookSizes → Highest n N →
      Fintype.card (Alphabet n) ≤ Fintype.card B →
      IsMaximum n N (T N) K (fun v => m.size (part v)) ∧ PureMinimum n N (T N) K B := by
  filter_upwards [adjacent_varying n ht ht' hl,hT,eventually_gt_atTop 0] with N h hn hN
  obtain ⟨a⟩ := h
  refine ⟨a.main.K,?_⟩
  intro B _ _ e m he H hB
  have hc : cutoffT (Real.log (T N)/N) N = T N := by
    rw [cutoffT,mul_div_cancel₀ _ (show (N:ℝ) ≠ 0 by positivity),
      Real.exp_log (by exact_mod_cast hn : (0:ℝ) < T N),Nat.floor_natCast]
  let d := positive a.main (by have := a.short;omega)
  have h1 := d.maximum (fun v => m.size (part v)) he
  have h2 := adjacent_minimum a m he H hB
  rw [hc] at h1 h2
  exact ⟨h1,h2⟩

end OsculatingCongruences.Critical
