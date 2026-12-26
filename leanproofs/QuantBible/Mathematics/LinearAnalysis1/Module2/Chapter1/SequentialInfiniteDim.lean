import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Basic.Real.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 2 - Finite-Dimensional Vector Spaces, Chapter 1
# Target: Theorem: Sequential Characterization of Infinite-Dimensional Vector Spaces
# Markdown Proof: [[Proof of Sequential Characterization of Infinite-Dimensional Vector Spaces]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., Springer, 2024, Chapter 2A
# Signature Fidelity Note: The Markdown statement restricts the scalar field to `F ∈ {ℝ, ℂ}`.
  This Lean formalization generalizes `F` to any `[Field F]` over an arbitrary vector space
  `[AddCommGroup V] [Module F V]`, and indexes sequences from `0 : ℕ` via `Fin m → V`.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1

-- Zone 4: Private Helper Lemmas
/--
Given an infinite-dimensional vector space `V` over `F` and a finite tuple `s : Fin m → V`,
the complement of the span of `s` in `V` is non-empty.
-/
private lemma exists_not_mem_span
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (h_inf : ¬ Module.Finite F V)
    {m : ℕ}
    (s : Fin m → V) :
    ∃ x : V, x ∉ Submodule.span F (Set.range s) := by
  by_contra h_all
  push Not at h_all
  have h_span_eq_top : Submodule.span F (Set.range s) = ⊤ :=
    Submodule.eq_top_iff'.mpr h_all
  have h_fin : Module.Finite F V := by
    refine Module.Finite.of_fg_top ?_
    rw [← h_span_eq_top]
    exact Submodule.fg_span (Set.finite_range s)
  exact h_inf h_fin

/--
Appending a vector `x` outside the span of a linearly independent tuple `s : Fin m → V`
yields a linearly independent tuple of length `m + 1`.
-/
private lemma linearIndependent_snoc_of_not_mem_span
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {m : ℕ}
    {s : Fin m → V}
    (hs : LinearIndependent F s)
    {x : V}
    (hx : x ∉ Submodule.span F (Set.range s)) :
    LinearIndependent F (Fin.snoc s x) := by
  rw [Fintype.linearIndependent_iff] at hs ⊢
  intro g hg
  rw [Fin.sum_univ_castSucc] at hg
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hg
  have h_last : g (Fin.last m) = 0 := by
    by_contra h_ne
    have h_mem : x ∈ Submodule.span F (Set.range s) := by
      have h_eq : x = - ((g (Fin.last m))⁻¹ • ∑ i : Fin m, g i.castSucc • s i) := by
        have h1 : g (Fin.last m) • x = - ∑ i : Fin m, g i.castSucc • s i :=
          eq_neg_of_add_eq_zero_right hg
        calc
          x = (g (Fin.last m))⁻¹ • (g (Fin.last m) • x) := by
                rw [inv_smul_smul₀ h_ne]
          _ = (g (Fin.last m))⁻¹ • (- ∑ i : Fin m, g i.castSucc • s i) := by
                rw [h1]
          _ = - ((g (Fin.last m))⁻¹ • ∑ i : Fin m, g i.castSucc • s i) := by
                rw [smul_neg]
      rw [h_eq]
      refine Submodule.neg_mem _ (Submodule.smul_mem _ _ ?_)
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    exact hx h_mem
  have h_init : ∑ i : Fin m, g i.castSucc • s i = 0 := by
    simpa [h_last] using hg
  intro i
  refine Fin.lastCases h_last ?_ i
  intro j
  exact hs (fun k => g k.castSucc) h_init j

/--
Recursively constructs nested finite linearly independent tuples in an infinite-dimensional
vector space, extending each tuple of length `m` to length `m + 1` while preserving prior entries.
-/
private noncomputable def nestedIndepTuple
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    (h_inf : ¬ Module.Finite F V) :
    (m : ℕ) → { s : Fin m → V // LinearIndependent F s }
  | 0 => ⟨Fin.elim0, linearIndependent_empty_type⟩
  | m + 1 =>
    let prev := nestedIndepTuple h_inf m
    let x := Classical.choose (exists_not_mem_span h_inf prev.val)
    let hx : x ∉ Submodule.span F (Set.range prev.val) :=
      Classical.choose_spec (exists_not_mem_span h_inf prev.val)
    ⟨Fin.snoc prev.val x, linearIndependent_snoc_of_not_mem_span prev.property hx⟩

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
A vector space `V` over a field `F` is infinite-dimensional if and only if there exists
a sequence `v : ℕ → V` such that every finite initial segment `(v 0, ..., v (m - 1))`
is linearly independent.
-/
theorem sequential_infinite_dim
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V] :
    ¬ Module.Finite F V ↔
      ∃ v : ℕ → V, ∀ m : ℕ, LinearIndependent F (fun i : Fin m => v i) := by
  constructor
  · -- Forward Direction: Construct `v` from nested linearly independent prefixes.
    intro h_inf
    let v : ℕ → V := fun n => (nestedIndepTuple h_inf (n + 1)).val (Fin.last n)
    refine ⟨v, ?_⟩
    intro m
    have h_eq : (fun i : Fin m => v i) = (nestedIndepTuple h_inf m).val := by
      induction m with
      | zero =>
        funext i
        exact Fin.elim0 i
      | succ m ih =>
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp only [v, nestedIndepTuple, Fin.snoc_last]
        · intro j
          simp only [nestedIndepTuple, Fin.snoc_castSucc]
          exact congrFun ih j
    rw [h_eq]
    exact (nestedIndepTuple h_inf m).property
  · -- Converse Direction: Compare a linearly independent `(n + 1)`-tuple against a finite span.
    rintro ⟨v, h_lin⟩ h_fin
    have h_fg : (⊤ : Submodule F V).FG := Module.Finite.fg_top
    obtain ⟨s, hs⟩ := h_fg
    let n := s.card
    have h_indep_succ : LinearIndependent F (fun i : Fin (n + 1) => v i) := h_lin (n + 1)
    have h_finrank_le : Module.finrank F V ≤ s.card := by
      rw [← finrank_top F V, ← hs]
      exact finrank_span_finset_le_card s
    have h_indep_le : Fintype.card (Fin (n + 1)) ≤ Module.finrank F V :=
      LinearIndependent.fintype_card_le_finrank h_indep_succ
    have h_le : n + 1 ≤ n := by
      simpa [n] using le_trans h_indep_le h_finrank_le
    omega

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the polynomial space `Polynomial ℝ` over `ℝ` satisfies both sides of
`sequential_infinite_dim`, witnessed explicitly by the monomial sequence `k ↦ X ^ k`.
-/
lemma sequential_infinite_dim_witness :
    ∃ v : ℕ → Polynomial ℝ,
      ∀ m : ℕ, LinearIndependent ℝ (fun i : Fin m => v i) := by
  refine ⟨fun k => (Polynomial.X : Polynomial ℝ) ^ k, ?_⟩
  intro m
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h_coeff :
      (∑ j : Fin m, g j • (Polynomial.X : Polynomial ℝ) ^ (j : ℕ)).coeff (i : ℕ) = 0 := by
    rw [hg, Polynomial.coeff_zero]
  have h_sum_coeff : ∀ (t : Finset (Fin m)),
      (∑ j ∈ t, g j • (Polynomial.X : Polynomial ℝ) ^ (j : ℕ)).coeff (i : ℕ) =
        ∑ j ∈ t, (g j • (Polynomial.X : Polynomial ℝ) ^ (j : ℕ)).coeff (i : ℕ) := by
    intro t
    classical
    refine Finset.induction_on t ?_ ?_
    · simp
    · intro a t ha ih
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]
  rw [h_sum_coeff] at h_coeff
  simp only [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_pow,
    smul_eq_mul, mul_ite, mul_one, mul_zero] at h_coeff
  have h_eval : (∑ j : Fin m, if (i : ℕ) = (j : ℕ) then g j else 0) = g i := by
    simp [Fin.val_inj]
  rw [h_eval] at h_coeff
  exact h_coeff

-- Zone 7: Guarded Axiom Inspection (Every public theorem and witness lemma)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.sequential_infinite_dim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sequential_infinite_dim

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1.sequential_infinite_dim_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sequential_infinite_dim_witness

end QuantBible.Mathematics.LinearAnalysis1.Module2.Chapter1
