module

public import OsculatingCongruences.TwoFiniteChart
public import OsculatingCongruences.TwoFiniteTheorem
public import OsculatingCongruences.BinarySquareTail

/-! Critical binary configurations over rectangular matrices from square binary data. -/

@[expose] public section
noncomputable section
namespace OsculatingCongruences.TwoFinite

open Matrix Finset Witness Jet Jet.Rect Critical Binary

variable {ι B : Type} [Fintype ι] [Fintype B] {Z : ι → Mat (Fin 2) B}
  {s : ι → ℕ} {m N T : ℕ}

/-- Only the one-sided assumption on the high indices is needed for interpolation. -/
theorem direct_boundary (d : Data N) (hm : 2*m ≤ N)
    (ht : ∀ i, m ≤ i → 2*i ≤ N → T < Two.mult N i) (hk : 0 < N-2*m)
    (hr : ∀ i, (Z i).rank = 2) (hd : Multi.Distinct Z)
    (hp : ∀ i, 0 < s i) (hs : ∑ i, s i = N-2*m+2) :
    Boundary (Fin N) Z s (N-2*m) T := by
  classical
  have h := tail_support (B := B) d hm ht (Equiv.refl (Row 0))
  let f := List.replicate (N-2*m-1) (0 : Multi.Height 0)
  have he : 0 :: f = Representation.free 0 (N-2*m) 0 := by
    simp only [f,Representation.free,List.replicate_zero,List.append_nil,← List.replicate_succ,
      Nat.sub_add_cancel hk]
  exact boundary_of_support (fun i => by simpa using hr i) hd hp hs
    (by simp [f];omega) (by simp [Multi.Gap]) (he.symm ▸ h)

/-- The converse geometric obstruction needs a full column, but no upper bound on
the dimensions of the lower indices. -/
theorem necessary_geometry (d : Data N) (hpos : 0 < m) (hm : 2*m ≤ N)
    (ht : ∀ i, m ≤ i → 2*i ≤ N → T < Two.mult N i) (hk : 0 < N-2*m)
    (hr : ∀ i, (Z i).rank = 2) (hd : Multi.Distinct Z)
    (hp : ∀ i, 0 < s i) (hs : ∑ i, s i = N-2*m+2)
    (hn : Multi.space (Fin N) Z s ⊓ lowSpan Orbit T ≠ ⊥) :
    Collinear Z ∧ CommonRows Z := by
  classical
  have hb := direct_boundary d hm ht hk hr hd hp hs
  have h := boundary_geometry hb (fun i => by simpa using hr i) hd
    (by rw [Fintype.card_fin];omega) (by simp [Representation.free]) (by simp [Multi.Gap])
    (tail_support d hm ht (Equiv.refl (Row 0))) hn
  exact ⟨h.1,h.2 hpos⟩

/-- The geometric classification, dimension, rank bound and test for each nonzero
relation. The only representation data refer to square matrices. -/
theorem direct_binary_line (d : Data N) (hi : Two.Interval N T m) (hk : 0 < N-2*m)
    (hr : ∀ i, (Z i).rank = 2) (hd : Multi.Distinct Z)
    (hp : ∀ i, 0 < s i) (hs : ∑ i, s i = N-2*m+2)
    {a b : ι} (hab : a ≠ b) :
    let W := Multi.space (Fin N) Z s
    let U := W ⊓ lowSpan Orbit T
    (U ≠ ⊥ ↔ Collinear Z ∧ CommonRows Z) ∧
    (Collinear Z ∧ CommonRows Z → Module.finrank ℚ ↥U = 1) ∧
    (∀ V ∈ U, V ≠ 0 → V.rank ≤ 2 * ∑ i ∈ range m, N.choose i ∧
      (BoundedRatio Orbit T W ↔ V.rank ≤ T)) := by
  classical
  intro W U
  have hb := direct_boundary d hi.2.1 hi.2.2.1 hk hr hd hp hs
  have hgeom : U ≠ ⊥ → Collinear Z ∧ CommonRows Z :=
    necessary_geometry d hi.1 hi.2.1 hi.2.2.1 hk hr hd hp hs
  have hdim (h : Collinear Z ∧ CommonRows Z) : U ≠ ⊥ ∧ Module.finrank ℚ ↥U = 1 := by
    obtain ⟨c⟩ := (chart_iff hr hd hab).mpr h
    obtain ⟨w⟩ := relation_exists c.nodes hs ((pencil 1 c.R).det^m)
    have ht := c.test d hi hb hab hr w
    exact ⟨ht.1,ht.2.1⟩
  refine ⟨⟨hgeom,fun h => (hdim h).1⟩,fun h => (hdim h).2,?_⟩
  intro V hv hn
  have hu : U ≠ ⊥ := fun h => hn (show V ∈ (⊥ : Submodule ℚ _) from h ▸ hv)
  obtain ⟨c⟩ := (chart_iff hr hd hab).mpr (hgeom hu)
  obtain ⟨w⟩ := relation_exists c.nodes hs ((pencil 1 c.R).det^m)
  obtain ⟨he,ht⟩ := (c.test d hi hb hab hr w).2.2
  obtain ⟨Y,hy,hy',hh⟩ := c.upper hr hd hb d hi
  rw [he V hv hn]
  exact ⟨(he Y hy hy').ge.trans (hh.trans_eq (binary_telescope hi.2.1)),ht⟩

theorem direct_all_bounded (d : Data N) (hi : Two.Interval N T m) (hk : 0 < N-2*m)
    {M : Mat (Fin 2) B} (hM : M.rank = 2)
    (hp : ∀ i, 0 < s i) (hs : ∑ i, s i = N-2*m+2) {a b : ι} (hab : a ≠ b) :
    (∀ Z : ι → Mat (Fin 2) B, (∀ i, (Z i).rank = 2) → Multi.Distinct Z →
      BoundedRatio Orbit T (Multi.space (Fin N) Z s)) ↔
      2 * ∑ i ∈ range m, N.choose i ≤ T := by
  constructor
  · intro hh
    obtain ⟨Z,hr,hd,V,hv,he⟩ := shear_family hM hs d hi
    have hb := direct_boundary d hi.2.1 hi.2.2.1 hk hr hd hp hs
    exact he.ge.trans ((hb.criterion a (by simpa using hr a)).mp (hh Z hr hd) V hv)
  intro ht Z hr hd
  have hb := direct_boundary d hi.2.1 hi.2.2.1 hk hr hd hp hs
  apply (hb.criterion a (by simpa using hr a)).mpr
  intro V hv
  by_cases hn : V = 0
  · rw [hn,rank_zero];omega
  exact ((direct_binary_line d hi hk hr hd hp hs hab).2.2 V hv hn).1.trans ht

theorem direct_contrast (d : Data 8) (hr : ∀ i, (Z i).rank = 2) (hd : Multi.Distinct Z)
    (hp : ∀ i, 0 < s i) (hs : ∑ i, s i = 8) {a b : ι} (hab : a ≠ b) :
    BoundedRatio Orbit 2 (Multi.space (Fin 8) Z s) ∧
      ∀ M : Mat (Fin 2) B, M.rank = 2 → ¬ BoundedRatio Orbit 2 (jet (Fin 8) M 7) := by
  have hi : Two.Interval 8 2 1 := by
    refine ⟨by decide,by decide,?_,?_⟩
    · intro i hi he
      have h : i ≤ 4 := by omega
      interval_cases i <;> decide
    intro i hi
    interval_cases i
    decide
  refine ⟨(direct_all_bounded d hi (by decide) (hr a) hp hs hab).mpr (by simp) Z hr hd,?_⟩
  intro M hm
  have hf : M.rank = Fintype.card (Fin 2) := by simpa using hm
  have ho := Representation.outside (tail_support d hi.2.1 hi.2.2.1 (Equiv.refl (Row 0))) hf
  have hv := binary_witness d.toCoordinates d.fixed hi.1 hi.2.1
    (hi.2.2.1 _ le_rfl hi.2.1) hi.2.2.2
  exact Witness.unbounded hf ho (Descent.localSpan _ _ _ _) hv (by decide)

end OsculatingCongruences.TwoFinite
