-- Zone 1: Targeted Imports
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Volume: Linear Analysis 1 (Module 2 - Finite-Dimensional Vector Spaces)
# Chapter: Chapter 3
# Target: Proposition 1 & Proposition 2: Geometric Classification of Subspaces of R2 and R3
# Markdown Proof: [[Proof of Geometric Classification of Subspaces of R2 and R3]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., Ch. 2C (ISBN: 978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module2.Chapter3

-- Zone 4: Private Algebraic Helper Lemmas
/--
Establishes that a subspace of dimension zero is the zero submodule.
-/
private lemma submodule_eq_bot_of_finrank_eq_zero {n : ℕ}
    (U : Submodule ℝ (Fin n → ℝ))
    (h_dim : Module.finrank ℝ U = 0) :
    U = ⊥ :=
  Submodule.finrank_eq_zero.mp h_dim

/--
Establishes that a subspace of dimension one is spanned by a single nonzero vector.
-/
private lemma submodule_is_line_of_finrank_eq_one {n : ℕ}
    (U : Submodule ℝ (Fin n → ℝ))
    (h_dim : Module.finrank ℝ U = 1) :
    ∃ v : Fin n → ℝ, v ≠ 0 ∧ U = Submodule.span ℝ {v} := by
  let b : Module.Basis (Fin 1) ℝ U := Module.finBasisOfFinrankEq ℝ U h_dim
  let v : Fin n → ℝ := (b 0 : Fin n → ℝ)
  have h_ne : v ≠ 0 := by
    intro h0
    have hb0 : b 0 = 0 := Subtype.ext h0
    exact b.ne_zero 0 hb0
  refine ⟨v, h_ne, ?_⟩
  ext x
  constructor
  · intro hx
    have h_repr : (⟨x, hx⟩ : U) = (b.repr ⟨x, hx⟩ 0) • b 0 := by
      have h_sum := (b.sum_repr ⟨x, hx⟩).symm
      simpa [Fin.sum_univ_one] using h_sum
    have hx_eq : x = (b.repr ⟨x, hx⟩ 0) • v := congrArg Subtype.val h_repr
    rw [hx_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v))
  · intro hx
    have h_le : Submodule.span ℝ {v} ≤ U := by
      rw [Submodule.span_le]
      intro y hy
      rw [Set.mem_singleton_iff] at hy
      rw [hy]
      exact (b 0).property
    exact h_le hx

/--
Establishes that a subspace of `Fin 3 → ℝ` of dimension two is spanned by a
linearly independent pair of vectors.
-/
private lemma submodule_is_plane_of_finrank_eq_two
    (U : Submodule ℝ (Fin 3 → ℝ))
    (h_dim : Module.finrank ℝ U = 2) :
    ∃ u w : Fin 3 → ℝ, LinearIndependent ℝ ![u, w] ∧ U = Submodule.span ℝ {u, w} := by
  let b : Module.Basis (Fin 2) ℝ U := Module.finBasisOfFinrankEq ℝ U h_dim
  let u : Fin 3 → ℝ := (b 0 : Fin 3 → ℝ)
  let w : Fin 3 → ℝ := (b 1 : Fin 3 → ℝ)
  have h_vec : ![u, w] = fun i => U.subtype (b i) := by
    funext i
    fin_cases i <;> rfl
  have h_ind : LinearIndependent ℝ ![u, w] := by
    rw [h_vec]
    exact b.linearIndependent.map' U.subtype (Submodule.ker_subtype U)
  refine ⟨u, w, h_ind, ?_⟩
  ext x
  constructor
  · intro hx
    have h_repr : (⟨x, hx⟩ : U) = (b.repr ⟨x, hx⟩ 0) • b 0 + (b.repr ⟨x, hx⟩ 1) • b 1 := by
      have h_sum := (b.sum_repr ⟨x, hx⟩).symm
      rw [Fin.sum_univ_two] at h_sum
      exact h_sum
    have hx_eq : x = (b.repr ⟨x, hx⟩ 0) • u + (b.repr ⟨x, hx⟩ 1) • w :=
      congrArg Subtype.val h_repr
    rw [hx_eq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · intro hx
    have h_le : Submodule.span ℝ {u, w} ≤ U := by
      rw [Submodule.span_le]
      intro y hy
      rcases hy with rfl | rfl
      · exact (b 0).property
      · exact (b 1).property
    exact h_le hx

-- Zone 5: Primary Target Theorems
section Proposition1

/--
Classifies every subspace of `ℝ²` as the zero subspace, a line through the
origin, or the entire ambient space `ℝ²`.
-/
theorem proposition_1 (U : Submodule ℝ (Fin 2 → ℝ)) :
    U = ⊥ ∨ (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ U = Submodule.span ℝ {v}) ∨ U = ⊤ := by
  have h_ambient : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by
    simp
  have h_le : Module.finrank ℝ U ≤ 2 := by
    calc
      Module.finrank ℝ U ≤ Module.finrank ℝ (Fin 2 → ℝ) := Submodule.finrank_le U
      _ = 2 := h_ambient
  have h_cases : Module.finrank ℝ U = 0 ∨ Module.finrank ℝ U = 1 ∨ Module.finrank ℝ U = 2 := by
    omega
  rcases h_cases with h0 | h1 | h2
  · left
    exact submodule_eq_bot_of_finrank_eq_zero U h0
  · right; left
    exact submodule_is_line_of_finrank_eq_one U h1
  · right; right
    exact Submodule.eq_top_of_finrank_eq (by rw [h2, h_ambient])

/--
Certifies that every homogeneous linear equation in `ℝ²` with nonzero
coefficients defines a line through the origin.
-/
theorem proposition_1_line_from_eq
    (a b : ℝ)
    (h_ne : a ≠ 0 ∨ b ≠ 0) :
    ∃ v : Fin 2 → ℝ, v ≠ 0 ∧
      ∀ p : Fin 2 → ℝ, p ∈ Submodule.span ℝ {v} ↔ a * p 0 + b * p 1 = 0 := by
  let v : Fin 2 → ℝ := ![-b, a]
  have hv_ne : v ≠ 0 := by
    intro h0
    rcases h_ne with ha | hb
    · have : a = 0 := by simpa [v] using congrFun h0 1
      exact ha this
    · have : -b = 0 := by simpa [v] using congrFun h0 0
      exact hb (neg_eq_zero.mp this)
  refine ⟨v, hv_ne, fun p => ?_⟩
  constructor
  · intro hp
    rw [Submodule.mem_span_singleton] at hp
    rcases hp with ⟨t, rfl⟩
    simp [v]
    ring
  · intro heq
    rw [Submodule.mem_span_singleton]
    rcases h_ne with ha | hb
    · refine ⟨p 1 / a, ?_⟩
      ext i
      fin_cases i
      · simp [v]
        field_simp [ha]
        linarith
      · simp [v]
        field_simp [ha]
    · refine ⟨-p 0 / b, ?_⟩
      ext i
      fin_cases i
      · simp [v]
        field_simp [hb]
      · simp [v]
        field_simp [hb]
        linarith

end Proposition1

section Proposition2

/--
Classifies every subspace of `ℝ³` as the zero subspace, a line through the
origin, a plane through the origin, or the entire ambient space `ℝ³`.
-/
theorem proposition_2 (U : Submodule ℝ (Fin 3 → ℝ)) :
    U = ⊥ ∨
      (∃ v : Fin 3 → ℝ, v ≠ 0 ∧ U = Submodule.span ℝ {v}) ∨
      (∃ u w : Fin 3 → ℝ, LinearIndependent ℝ ![u, w] ∧ U = Submodule.span ℝ {u, w}) ∨
      U = ⊤ := by
  have h_ambient : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by
    simp
  have h_le : Module.finrank ℝ U ≤ 3 := by
    calc
      Module.finrank ℝ U ≤ Module.finrank ℝ (Fin 3 → ℝ) := Submodule.finrank_le U
      _ = 3 := h_ambient
  have h_cases :
      Module.finrank ℝ U = 0 ∨
        Module.finrank ℝ U = 1 ∨
        Module.finrank ℝ U = 2 ∨
        Module.finrank ℝ U = 3 := by
    omega
  rcases h_cases with h0 | h1 | h2 | h3
  · left
    exact submodule_eq_bot_of_finrank_eq_zero U h0
  · right; left
    exact submodule_is_line_of_finrank_eq_one U h1
  · right; right; left
    exact submodule_is_plane_of_finrank_eq_two U h2
  · right; right; right
    exact Submodule.eq_top_of_finrank_eq (by rw [h3, h_ambient])

/--
Certifies that the explicit plane and line from the derivation exist as
non-degenerate witnesses in `ℝ²` and `ℝ³`.
-/
lemma geometric_classification_witness :
    ∃ (U₁ : Submodule ℝ (Fin 2 → ℝ)) (U₂ : Submodule ℝ (Fin 3 → ℝ)),
      (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ U₁ = Submodule.span ℝ {v}) ∧
      (∃ u w : Fin 3 → ℝ, LinearIndependent ℝ ![u, w] ∧ U₂ = Submodule.span ℝ {u, w}) := by
  let v : Fin 2 → ℝ := ![1, 2]
  let u : Fin 3 → ℝ := ![1, 0, 1]
  let w : Fin 3 → ℝ := ![0, 1, 1]
  have hv_ne : v ≠ 0 := by
    intro h0
    have : (1 : ℝ) = 0 := by simpa [v] using congrFun h0 0
    norm_num at this
  have h_ind : LinearIndependent ℝ ![u, w] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 : g 0 = 0 := by simpa [u, w, Fin.sum_univ_two] using congrFun hg 0
    have h1 : g 1 = 0 := by simpa [u, w, Fin.sum_univ_two] using congrFun hg 1
    fin_cases i
    · exact h0
    · exact h1
  exact ⟨Submodule.span ℝ {v}, Submodule.span ℝ {u, w}, ⟨v, hv_ne, rfl⟩, ⟨u, w, h_ind, rfl⟩⟩

end Proposition2

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module2.Chapter3.proposition_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms proposition_1

/--
info: 'QuantBible.LinearAnalysis1.Module2.Chapter3.proposition_1_line_from_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms proposition_1_line_from_eq

/--
info: 'QuantBible.LinearAnalysis1.Module2.Chapter3.proposition_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms proposition_2

/--
info: 'QuantBible.LinearAnalysis1.Module2.Chapter3.geometric_classification_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms geometric_classification_witness

end QuantBible.LinearAnalysis1.Module2.Chapter3
