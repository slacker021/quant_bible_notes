-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 9 - Multilinearity and Determinants
# Chapter: Chapter 2 - Alternating Multilinear Forms
# Target: Theorem: Combinatorial Dimension Formula for Alternating Multilinear Forms
# Markdown Proof: [[Proof of Combinatorial Dimension Formula for Alternating Multilinear Forms]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field `F` generalizes `ℝ` and `ℂ` (both are fields of characteristic ≠ 2).
  We prove the formula `Module.finrank F (V [⋀^Fin m]→ₗ[F] F) = (Module.finrank F V).choose m`
  for any finite-dimensional vector space `V` over `F` and any `m : ℕ` (including `m > dim V`,
  where both sides are `0`).
  Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`, `[Module F V]`,
  `[FiniteDimensional F V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter2

-- Zone 4: Helper Definitions and Lemmas
private lemma orderEmb_eq_of_range_eq {n m : ℕ} {I K : Fin m ↪o Fin n}
    (h : Set.range I = Set.range K) : I = K := by
  have hmem : ∀ x, x ∈ Finset.univ.image I ↔ x ∈ Finset.univ.image K := by
    intro x
    simpa [Finset.mem_image] using Set.ext_iff.mp h x
  have hs : (Finset.univ.image I).card = m := by
    simp [Finset.card_image_of_injective _ I.injective]
  have hI : ⇑I = ⇑((Finset.univ.image I).orderEmbOfFin hs) :=
    Finset.orderEmbOfFin_unique hs (fun x => Finset.mem_image_of_mem I (Finset.mem_univ x))
      I.strictMono
  have hK : ⇑K = ⇑((Finset.univ.image I).orderEmbOfFin hs) :=
    Finset.orderEmbOfFin_unique hs
      (fun x => (hmem (K x)).mpr (Finset.mem_image_of_mem K (Finset.mem_univ x)))
      K.strictMono
  ext x
  exact congrArg Fin.val (congrFun (hI.trans hK.symm) x)
private def stdAltForm
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {n m : ℕ}
    (b : Module.Basis (Fin n) F V)
    (I : Fin m ↪o Fin n) : V [⋀^Fin m]→ₗ[F] F :=
  (Matrix.detRowAlternating (R := F) (n := Fin m)).compLinearMap
    { toFun := fun v c => b.repr v (I c)
      map_add' := fun u v => by ext c; simp
      map_smul' := fun r v => by ext c; simp }

open Classical in
private lemma stdAltForm_eval_basis
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {n m : ℕ}
    (b : Module.Basis (Fin n) F V)
    (I K : Fin m ↪o Fin n) :
    stdAltForm b I (b ∘ K) = if I = K then 1 else 0 := by
  change Matrix.det (Matrix.of fun r c => b.repr (b (K r)) (I c)) = if I = K then 1 else 0
  split_ifs with h
  · subst h
    have hmat : Matrix.of (fun r c : Fin m => b.repr (b (I r)) (I c)) = 1 := by
      ext r c
      simp [Module.Basis.repr_self, Finsupp.single_apply, Matrix.one_apply, I.injective.eq_iff]
    rw [hmat, Matrix.det_one]
  · have h_not_subset : ¬ Set.range I ⊆ Set.range K := by
      intro hsub
      have hcard : (Finset.univ.image I).card = (Finset.univ.image K).card := by
        simp [Finset.card_image_of_injective _ I.injective,
          Finset.card_image_of_injective _ K.injective]
      have hsub_fin : Finset.univ.image I ⊆ Finset.univ.image K := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨c, _, rfl⟩
        rcases hsub ⟨c, rfl⟩ with ⟨r, hr⟩
        exact Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩
      have heq_fin : Finset.univ.image I = Finset.univ.image K :=
        Finset.eq_of_subset_of_card_le hsub_fin hcard.ge
      have heq_range : Set.range I = Set.range K := by
        ext x
        simpa [Finset.mem_image] using Finset.ext_iff.mp heq_fin x
      exact h (orderEmb_eq_of_range_eq heq_range)
    rw [Set.not_subset] at h_not_subset
    rcases h_not_subset with ⟨x, ⟨c, rfl⟩, hxK⟩
    apply Matrix.det_eq_zero_of_column_eq_zero c
    intro r
    have hne : K r ≠ I c := fun heq => hxK ⟨r, heq⟩
    simp [Module.Basis.repr_self, Finsupp.single_apply, hne]

private lemma linearIndependent_stdAltForm
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {n m : ℕ}
    (b : Module.Basis (Fin n) F V) :
    LinearIndependent F (stdAltForm b (m := m)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg K
  classical
  have h0 : (∑ I : Fin m ↪o Fin n, g I • stdAltForm b I) (b ∘ K) = 0 := by
    rw [hg]; simp
  simpa [stdAltForm_eval_basis, Finset.sum_ite_eq'] using h0

private lemma span_stdAltForm
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {n m : ℕ}
    (b : Module.Basis (Fin n) F V) :
    ⊤ ≤ Submodule.span F (Set.range (stdAltForm b (m := m))) := by
  intro α _
  classical
  let γ : V [⋀^Fin m]→ₗ[F] F :=
    α - ∑ I : Fin m ↪o Fin n, α (b ∘ I) • stdAltForm b I
  have hγ_ord : ∀ K : Fin m ↪o Fin n, γ (b ∘ K) = 0 := by
    intro K
    simp [γ, stdAltForm_eval_basis]
  have hγ_all : ∀ j : Fin m → Fin n, γ (b ∘ j) = 0 := by
    intro j
    by_cases hinj : Function.Injective j
    · let s : Finset (Fin n) := Finset.univ.image j
      have hs : s.card = m := by
        simp [s, Finset.card_image_of_injective _ hinj]
      let K : Fin m ↪o Fin n := s.orderEmbOfFin hs
      have hrange : ∀ r : Fin m, ∃ c : Fin m, K c = j r := by
        intro r
        have hmem : j r ∈ s := Finset.mem_image_of_mem j (Finset.mem_univ r)
        have hmem' : j r ∈ Set.range K := by
          simpa [K, Finset.range_orderEmbOfFin] using hmem
        exact hmem'
      let f : Fin m → Fin m := fun r => (hrange r).choose
      have hf : ∀ r : Fin m, K (f r) = j r := fun r => (hrange r).choose_spec
      have hf_inj : Function.Injective f := by
        intro r₁ r₂ hfeq
        exact hinj (by rw [← hf r₁, ← hf r₂, hfeq])
      let σ : Equiv.Perm (Fin m) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
      have hj_eq : b ∘ j = (b ∘ K) ∘ σ := by
        ext r
        change b (j r) = b (K (f r))
        rw [hf r]
      rw [hj_eq, γ.map_perm, hγ_ord K, smul_zero]
    · unfold Function.Injective at hinj
      push Not at hinj
      rcases hinj with ⟨r₁, r₂, hjeq, hne⟩
      exact γ.map_eq_zero_of_eq (b ∘ j) (by simp [hjeq]) hne
  have hγ_zero : γ = 0 := by
    ext v
    have hmul : γ.toMultilinearMap = 0 := by
      apply Module.Basis.ext_multilinear (fun _ => b)
      intro j
      exact hγ_all j
    exact congrArg (fun f => f v) hmul
  have hα_eq : α = ∑ I : Fin m ↪o Fin n, α (b ∘ I) • stdAltForm b I :=
    sub_eq_zero.mp hγ_zero
  rw [hα_eq]
  exact Submodule.sum_mem _ fun I _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨I, rfl⟩)

private def orderEmbEquivFinsetCard (n m : ℕ) :
    (Fin m ↪o Fin n) ≃ { s : Finset (Fin n) // s.card = m } where
  toFun I := ⟨Finset.univ.image I, by simp [Finset.card_image_of_injective _ I.injective]⟩
  invFun s := s.val.orderEmbOfFin s.property
  left_inv I := by
    apply orderEmb_eq_of_range_eq
    simp [Finset.range_orderEmbOfFin, Finset.coe_image]
  right_inv s := by
    ext x
    constructor
    · intro hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact Finset.orderEmbOfFin_mem s.val s.property i
    · intro hx
      have hx' : x ∈ Set.range (s.val.orderEmbOfFin s.property) := by
        simpa [Finset.range_orderEmbOfFin] using hx
      rcases hx' with ⟨i, rfl⟩
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)

-- Zone 5: Primary Target Theorem
/--
**Combinatorial Dimension Formula for Alternating Multilinear Forms**:
For any finite-dimensional vector space `V` over a field `F` and any natural number `m`,
the space `V [⋀^Fin m]→ₗ[F] F` of alternating `m`-linear forms on `V` has dimension
`Nat.choose (Module.finrank F V) m`.
-/
theorem combinatorial_dimension_formula_alternating
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    (m : ℕ) :
    Module.finrank F (V [⋀^Fin m]→ₗ[F] F) = (Module.finrank F V).choose m := by
  let b := Module.finBasis F V
  let αBasis : Module.Basis (Fin m ↪o Fin (Module.finrank F V)) F (V [⋀^Fin m]→ₗ[F] F) :=
    Module.Basis.mk (linearIndependent_stdAltForm b) (span_stdAltForm b)
  rw [Module.finrank_eq_card_basis αBasis,
    Fintype.card_congr (orderEmbEquivFinsetCard (Module.finrank F V) m),
    Fintype.card_finset_len, Fintype.card_fin]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies the formula on the concrete witness `V = Fin 3 → ℝ` (`n = 3`), `m = 2`:
`Module.finrank ℝ ((Fin 3 → ℝ) [⋀^Fin 2]→ₗ[ℝ] ℝ) = 3 = Nat.choose 3 2`.
-/
lemma combinatorial_dimension_formula_alternating_witness :
    Module.finrank ℝ ((Fin 3 → ℝ) [⋀^Fin 2]→ₗ[ℝ] ℝ) = 3 ∧
    (Module.finrank ℝ (Fin 3 → ℝ)).choose 2 = 3 := by
  have hdim : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by
    rw [Module.finrank_eq_card_basis (Pi.basisFun ℝ (Fin 3))]
    simp
  refine ⟨?_, by rw [hdim]; norm_num⟩
  rw [combinatorial_dimension_formula_alternating (F := ℝ) (V := Fin 3 → ℝ) 2, hdim]
  norm_num

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter2.combinatorial_dimension_formula_alternating' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms combinatorial_dimension_formula_alternating

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter2
