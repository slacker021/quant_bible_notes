import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3, Chapter 3 - Matrices
# Target: Proposition 1 (Nonzero-Entry Lower Bound) & Proposition 2 (Canonical Rank-Normal Form)
# Markdown Proof: [[Proof of Canonical Rank-Normal Form and Nonzero-Entry Lower Bound]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, 3D Exercises
  (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is generalized from ℝ and ℂ to an arbitrary `[Field 𝔽]`.
  Additional Lean-only technical typeclasses: `[Field 𝔽]`, `[DecidableEq 𝔽]` (in Proposition 1
  for the decidable `Finset.filter` count of nonzero entries), `[AddCommGroup V]`, `[Module 𝔽 V]`,
  `[FiniteDimensional 𝔽 V]`, `[AddCommGroup W]`, `[Module 𝔽 W]`, and `[FiniteDimensional 𝔽 W]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter3

section Proposition1

/--
Proposition 1 (Nonzero-Entry Lower Bound):
For any finite bases `bV` of `V` and `bW` of `W` and any linear map `T : V →ₗ[𝔽] W`,
the matrix `A = LinearMap.toMatrix bV bW T` has at least `finrank 𝔽 (LinearMap.range T)`
nonzero entries.
-/
theorem rank_le_card_nonzero_entries
    {𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    {W : Type*} [AddCommGroup W] [Module 𝔽 W] [FiniteDimensional 𝔽 W]
    {n m : ℕ}
    (bV : Module.Basis (Fin n) 𝔽 V)
    (bW : Module.Basis (Fin m) 𝔽 W)
    (T : V →ₗ[𝔽] W) :
    Module.finrank 𝔽 (LinearMap.range T) ≤
      (Finset.univ.filter fun p : Fin m × Fin n =>
        LinearMap.toMatrix bV bW T p.1 p.2 ≠ 0).card := by
  classical
  let A : Matrix (Fin m) (Fin n) 𝔽 := LinearMap.toMatrix bV bW T
  -- K is the set of column indices with at least one nonzero entry.
  let K : Finset (Fin n) := Finset.univ.filter fun k : Fin n => ∃ j : Fin m, A j k ≠ 0
  -- Step 1: Every nonzero column contributes at least one distinct nonzero entry.
  have hK_le_entries :
      K.card ≤ (Finset.univ.filter fun p : Fin m × Fin n => A p.1 p.2 ≠ 0).card := by
    cases m with
    | zero =>
      have hK_empty : K = ∅ := by
        ext k
        simp [K]
      simp [hK_empty]
    | succ m' =>
      let f : Fin n → Fin (m' + 1) × Fin n := fun k =>
        if h : ∃ j : Fin (m' + 1), A j k ≠ 0 then (Classical.choose h, k) else (0, k)
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro k hk
        simp only [K, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        simp only [f, dite_eq_left hk]
        exact Classical.choose_spec hk
      · intro k₁ hk₁ k₂ hk₂ hEq
        simp only [K, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
        simp only [f, dite_eq_left hk₁, dite_eq_left hk₂, Prod.mk.injEq] at hEq
        exact hEq.2
  -- Step 2: For any column index k ∉ K, T (bV k) = 0.
  have h_zero_col : ∀ k : Fin n, k ∉ K → T (bV k) = 0 := by
    intro k hk
    simp only [K, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_not] at hk
    apply bW.repr.injective
    ext j
    have h_entry : A j k = bW.repr (T (bV k)) j := LinearMap.toMatrix_apply bV bW T j k
    rw [← h_entry, hk j, map_zero]
    rfl
  -- Step 3: range T is spanned by { T (bV k) | k ∈ K }.
  have h_range_le_span :
      LinearMap.range T ≤ Submodule.span 𝔽 ((K.image fun k => T (bV k)) : Set W) := by
    rintro y ⟨v, rfl⟩
    have hv : v = ∑ k : Fin n, bV.repr v k • bV k := (bV.sum_repr v).symm
    rw [hv, map_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    by_cases hk : k ∈ K
    · rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr
        (Finset.mem_image_of_mem _ hk)))
    · rw [map_smul, h_zero_col k hk, smul_zero]
      exact Submodule.zero_mem _
  -- Step 4: finrank (range T) ≤ finrank (span ...) ≤ card (K.image ...) ≤ K.card.
  have h_rank_le_K : Module.finrank 𝔽 (LinearMap.range T) ≤ K.card := by
    calc Module.finrank 𝔽 (LinearMap.range T)
        ≤ Module.finrank 𝔽 (Submodule.span 𝔽 ((K.image fun k => T (bV k)) : Set W)) :=
          Submodule.finrank_mono h_range_le_span
      _ ≤ (K.image fun k => T (bV k)).card := by
          simpa using finrank_span_le_card (R := 𝔽) (s := ((K.image fun k => T (bV k)) : Set W))
      _ ≤ K.card := Finset.card_image_le
  exact le_trans h_rank_le_K hK_le_entries

end Proposition1

section Proposition2

/--
Proposition 2 (Canonical Rank-Normal Form):
For any linear map `T : V →ₗ[𝔽] W` between finite-dimensional vector spaces, there exist
bases `bV` of `V` and `bW` of `W` such that the matrix of `T` has `1` on the first
`finrank 𝔽 (LinearMap.range T)` diagonal entries and `0` everywhere else.
-/
theorem exists_bases_canonical_rank_normal_form
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    {W : Type*} [AddCommGroup W] [Module 𝔽 W] [FiniteDimensional 𝔽 W]
    (T : V →ₗ[𝔽] W) :
    ∃ (bV : Module.Basis (Fin (Module.finrank 𝔽 V)) 𝔽 V)
      (bW : Module.Basis (Fin (Module.finrank 𝔽 W)) 𝔽 W),
      ∀ (j : Fin (Module.finrank 𝔽 W)) (k : Fin (Module.finrank 𝔽 V)),
        LinearMap.toMatrix bV bW T j k =
          if j.val = k.val ∧ k.val < Module.finrank 𝔽 (LinearMap.range T) then 1 else 0 := by
  set r := Module.finrank 𝔽 (LinearMap.range T) with hr_def
  set d := Module.finrank 𝔽 (LinearMap.ker T) with hd_def
  set n := Module.finrank 𝔽 V with hn_def
  set m := Module.finrank 𝔽 W with hm_def
  have hr_add_d : r + d = n := LinearMap.finrank_range_add_finrank_ker T
  -- Basis of range T and preimages in V.
  let bR : Module.Basis (Fin r) 𝔽 (LinearMap.range T) := Module.finBasis 𝔽 (LinearMap.range T)
  let v : Fin r → V := fun i => Classical.choose (bR i).property
  have hv : ∀ i : Fin r, T (v i) = (bR i : W) := fun i => Classical.choose_spec (bR i).property
  -- Basis of ker T.
  let bK : Module.Basis (Fin d) 𝔽 (LinearMap.ker T) := Module.finBasis 𝔽 (LinearMap.ker T)
  -- Combined family for V indexed by Fin r ⊕ Fin d.
  let fV : Fin r ⊕ Fin d → V := Sum.elim v (fun i => (bK i : V))
  have hfV_li : LinearIndependent 𝔽 fV := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fintype.sum_sum_type] at hg
    simp only [fV, Sum.elim_inl, Sum.elim_inr] at hg
    have hT : ∑ i : Fin r, g (Sum.inl i) • (bR i : W) = 0 := by
      have h0 := congr_arg T hg
      rw [map_zero, map_add, map_sum, map_sum] at h0
      have hker : ∑ j : Fin d, T (g (Sum.inr j) • (bK j : V)) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [map_smul, (bK j).property, smul_zero]
      rw [hker, add_zero] at h0
      convert h0 using 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, hv i]
    have hT_sub : ∑ i : Fin r, g (Sum.inl i) • bR i = 0 :=
      Subtype.ext (by simpa using hT)
    have h_inl : ∀ i : Fin r, g (Sum.inl i) = 0 :=
      Fintype.linearIndependent_iff.mp bR.linearIndependent (fun i => g (Sum.inl i)) hT_sub
    have hK_eq : ∑ j : Fin d, g (Sum.inr j) • (bK j : V) = 0 := by
      have h1 : ∑ i : Fin r, g (Sum.inl i) • v i = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [h_inl i, zero_smul]
      rw [h1, zero_add] at hg
      exact hg
    have hK_sub : ∑ j : Fin d, g (Sum.inr j) • bK j = 0 :=
      Subtype.ext (by simpa using hK_eq)
    have h_inr : ∀ j : Fin d, g (Sum.inr j) = 0 :=
      Fintype.linearIndependent_iff.mp bK.linearIndependent (fun j => g (Sum.inr j)) hK_sub
    intro x
    cases x with
    | inl i => exact h_inl i
    | inr j => exact h_inr j
  have hcardV : Fintype.card (Fin r ⊕ Fin d) = Module.finrank 𝔽 V := by
    simp [Fintype.card_sum, hr_add_d, hn_def]
  have hspanV : ⊤ ≤ Submodule.span 𝔽 (Set.range fV) := by
    have h_finrank : Module.finrank 𝔽 (Submodule.span 𝔽 (Set.range fV)) = Module.finrank 𝔽 V := by
      rw [finrank_span_eq_card hfV_li, hcardV]
    exact (Submodule.eq_top_of_finrank_eq h_finrank).ge
  let bV_sum : Module.Basis (Fin r ⊕ Fin d) 𝔽 V := Module.Basis.mk hfV_li hspanV
  let eV : (Fin r ⊕ Fin d) ≃ Fin n := finSumFinEquiv.trans (finCongr hr_add_d)
  let bV : Module.Basis (Fin n) 𝔽 V := bV_sum.reindex eV
  -- Complement of range T in W and combined basis for W.
  obtain ⟨S, hS⟩ := Submodule.exists_isCompl (LinearMap.range T)
  set s := Module.finrank 𝔽 S with hs_def
  have hr_add_s : r + s = m := by
    simpa [hr_def, hs_def, hm_def] using Submodule.finrank_add_eq_of_isCompl hS
  let bS : Module.Basis (Fin s) 𝔽 S := Module.finBasis 𝔽 S
  let fW : Fin r ⊕ Fin s → W := Sum.elim (fun i => (bR i : W)) (fun j => (bS j : W))
  have hfW_li : LinearIndependent 𝔽 fW := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fintype.sum_sum_type] at hg
    simp only [fW, Sum.elim_inl, Sum.elim_inr] at hg
    set x : W := ∑ i : Fin r, g (Sum.inl i) • (bR i : W)
    set y : W := ∑ j : Fin s, g (Sum.inr j) • (bS j : W)
    have hx_mem : x ∈ LinearMap.range T :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (bR i).property
    have hy_mem : y ∈ S :=
      Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (bS j).property
    have hxy : x + y = 0 := hg
    have hx0 : x = 0 := by
      have hx_in_S : x ∈ S := by
        have : x = -y := eq_neg_of_add_eq_zero_left hxy
        rw [this]
        exact Submodule.neg_mem S hy_mem
      have : x ∈ LinearMap.range T ⊓ S := ⟨hx_mem, hx_in_S⟩
      rw [hS.inf_eq_bot] at this
      exact this
    have hy0 : y = 0 := by
      rw [hx0, zero_add] at hxy
      exact hxy
    have h_inl : ∀ i : Fin r, g (Sum.inl i) = 0 :=
      Fintype.linearIndependent_iff.mp bR.linearIndependent (fun i => g (Sum.inl i))
        (Subtype.ext (by simpa [x] using hx0))
    have h_inr : ∀ j : Fin s, g (Sum.inr j) = 0 :=
      Fintype.linearIndependent_iff.mp bS.linearIndependent (fun j => g (Sum.inr j))
        (Subtype.ext (by simpa [y] using hy0))
    intro z
    cases z with
    | inl i => exact h_inl i
    | inr j => exact h_inr j
  have hcardW : Fintype.card (Fin r ⊕ Fin s) = Module.finrank 𝔽 W := by
    simp [Fintype.card_sum, hr_add_s, hm_def]
  have hspanW : ⊤ ≤ Submodule.span 𝔽 (Set.range fW) := by
    have h_finrank : Module.finrank 𝔽 (Submodule.span 𝔽 (Set.range fW)) = Module.finrank 𝔽 W := by
      rw [finrank_span_eq_card hfW_li, hcardW]
    exact (Submodule.eq_top_of_finrank_eq h_finrank).ge
  let bW_sum : Module.Basis (Fin r ⊕ Fin s) 𝔽 W := Module.Basis.mk hfW_li hspanW
  let eW : (Fin r ⊕ Fin s) ≃ Fin m := finSumFinEquiv.trans (finCongr hr_add_s)
  let bW : Module.Basis (Fin m) 𝔽 W := bW_sum.reindex eW
  refine ⟨bV, bW, ?_⟩
  intro j k
  rw [LinearMap.toMatrix_apply]
  by_cases hk : k.val < r
  · -- First r columns: T (bV k) = bW ⟨k.val, ...⟩
    have h_eV_symm : eV.symm k = Sum.inl ⟨k.val, hk⟩ := by
      apply eV.injective
      ext
      simp [eV, finSumFinEquiv_apply_left]
    have h_bV : bV k = v ⟨k.val, hk⟩ := by
      simp [bV, bV_sum, h_eV_symm, fV]
    have hk_lt_m : k.val < m := by omega
    have h_eW : eW (Sum.inl ⟨k.val, hk⟩) = ⟨k.val, hk_lt_m⟩ := by
      ext
      simp [eW, finSumFinEquiv_apply_left]
    have h_bW : bW ⟨k.val, hk_lt_m⟩ = (bR ⟨k.val, hk⟩ : W) := by
      have : eW.symm ⟨k.val, hk_lt_m⟩ = Sum.inl ⟨k.val, hk⟩ := by
        apply eW.injective
        simp [h_eW]
      simp [bW, bW_sum, this, fW]
    rw [h_bV, hv ⟨k.val, hk⟩, ← h_bW, bW.repr_self]
    by_cases hjk : j.val = k.val
    · have hj_eq : j = ⟨k.val, hk_lt_m⟩ := Fin.ext hjk
      rw [hj_eq]
      simp [hk]
    · have hj_ne : j ≠ ⟨k.val, hk_lt_m⟩ := fun h => hjk (congr_arg Fin.val h)
      simp [hj_ne, hjk]
  · -- Remaining d columns: bV k ∈ ker T, so T (bV k) = 0.
    have hk_sub : k.val - r < d := by omega
    have h_eV_symm : eV.symm k = Sum.inr ⟨k.val - r, hk_sub⟩ := by
      apply eV.injective
      ext
      simp only [Equiv.apply_symm_apply, eV, Equiv.trans_apply, finCongr_apply,
        Fin.val_cast, finSumFinEquiv_apply_right, Fin.val_natAdd]
      omega
    have h_bV : bV k = (bK ⟨k.val - r, hk_sub⟩ : V) := by
      simp [bV, bV_sum, h_eV_symm, fV]
    rw [h_bV, (bK ⟨k.val - r, hk_sub⟩).property, map_zero]
    simp [hk]

end Proposition2

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `rank_le_card_nonzero_entries` and
`exists_bases_canonical_rank_normal_form` are jointly satisfiable on `ℝ³ → ℝ²`
with `T(x₁, x₂, x₃) = (x₁, x₂)`.
-/
lemma canonical_rank_normal_form_witness :
    ∃ (T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)),
      T ≠ 0 ∧
      Module.finrank ℝ (LinearMap.range T) ≤
        (Finset.univ.filter fun p : Fin 2 × Fin 3 =>
          LinearMap.toMatrix (Pi.basisFun ℝ (Fin 3)) (Pi.basisFun ℝ (Fin 2)) T p.1 p.2 ≠ 0).card ∧
      ∃ (bV : Module.Basis (Fin (Module.finrank ℝ (Fin 3 → ℝ))) ℝ (Fin 3 → ℝ))
        (bW : Module.Basis (Fin (Module.finrank ℝ (Fin 2 → ℝ))) ℝ (Fin 2 → ℝ)),
        ∀ (j : Fin (Module.finrank ℝ (Fin 2 → ℝ)))
          (k : Fin (Module.finrank ℝ (Fin 3 → ℝ))),
          LinearMap.toMatrix bV bW T j k =
            if j.val = k.val ∧ k.val < Module.finrank ℝ (LinearMap.range T) then 1 else 0 := by
  let T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x => ![x 0, x 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun r x => by ext i; fin_cases i <;> simp }
  refine ⟨T, ?_,
    rank_le_card_nonzero_entries (Pi.basisFun ℝ (Fin 3)) (Pi.basisFun ℝ (Fin 2)) T,
    exists_bases_canonical_rank_normal_form T⟩
  intro hT
  have h0 := congr_arg (fun f => f ![1, 0, 0] 0) hT
  simp [T] at h0

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter3.rank_le_card_nonzero_entries' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rank_le_card_nonzero_entries

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter3.exists_bases_canonical_rank_normal_form' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_bases_canonical_rank_normal_form

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter3.canonical_rank_normal_form_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms canonical_rank_normal_form_witness

end QuantBible.LinearAnalysis1.Module3.Chapter3
