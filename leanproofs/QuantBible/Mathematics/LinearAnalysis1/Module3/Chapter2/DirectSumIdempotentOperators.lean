-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Submodule.Range
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.NormNum

/-!
# Volume: Linear Analysis 1 - Module 3: Finite-Dimensional Linear Mappings
# Chapter: Chapter 2 - Null Spaces and Ranges
# Target: Proposition: Proof of Direct-Sum Decomposition Induced by Idempotent Operators
# Markdown Proof: [[Proof of Direct-Sum Decomposition Induced by Idempotent Operators]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
  Section 3B, Exercise 3B.11 (ISBN: 978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1,
  generalized from `𝔽 ∈ {ℝ, ℂ}` to any field `𝔽` with `[Field 𝔽]`.
  Additional Lean-only technical typeclasses: `[Field 𝔽]`, `[AddCommGroup V]`, `[Module 𝔽 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that an idempotent linear operator `P : V →ₗ[𝔽] V` (satisfying `P.comp P = P`)
induces the direct-sum decomposition `V = ker P ⊕ range P`, expressed via the intersection
criterion as `ker P ⊔ range P = ⊤` and `ker P ⊓ range P = ⊥`.
-/
theorem direct_sum_idempotent_operators
    {𝔽 V : Type*}
    [Field 𝔽]
    [AddCommGroup V]
    [Module 𝔽 V]
    (P : V →ₗ[𝔽] V)
    (h_idem : P.comp P = P) :
    LinearMap.ker P ⊔ LinearMap.range P = ⊤ ∧
      LinearMap.ker P ⊓ LinearMap.range P = ⊥ := by
  have h_idem_apply : ∀ u : V, P (P u) = P u := by
    intro u
    exact LinearMap.congr_fun h_idem u
  refine ⟨?_, ?_⟩
  · -- Milestone 1: Spanning sum (`ker P ⊔ range P = ⊤`).
    refine le_antisymm le_top ?_
    intro v _
    have h_decomp : v = (v - P v) + P v := by
      exact (sub_add_cancel v (P v)).symm
    have h_ker : v - P v ∈ LinearMap.ker P := by
      rw [LinearMap.mem_ker]
      calc
        P (v - P v) = P v - P (P v) := P.map_sub v (P v)
        _ = P v - P v := by rw [h_idem_apply v]
        _ = 0 := sub_self (P v)
    have h_range : P v ∈ LinearMap.range P := ⟨v, rfl⟩
    rw [h_decomp]
    exact Submodule.add_mem_sup h_ker h_range
  · -- Milestone 2: Zero intersection (`ker P ⊓ range P = ⊥`).
    refine le_antisymm ?_ bot_le
    intro v hv
    rw [Submodule.mem_inf] at hv
    obtain ⟨hv_ker, u, hu⟩ := hv
    rw [LinearMap.mem_ker] at hv_ker
    have h_zero : v = 0 := by
      calc
        v = P u := hu.symm
        _ = P (P u) := (h_idem_apply u).symm
        _ = P v := by rw [hu]
        _ = 0 := hv_ker
    exact h_zero

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all hypotheses of `direct_sum_idempotent_operators` are jointly satisfiable
by the first-coordinate projection `P(x₁, x₂) = (x₁, 0)` on `ℝ²`, with both `ker P` and
`range P` non-trivial.
-/
lemma direct_sum_idempotent_operators_witness :
    ∃ (P : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)),
      P.comp P = P ∧
      LinearMap.ker P ⊔ LinearMap.range P = ⊤ ∧
      LinearMap.ker P ⊓ LinearMap.range P = ⊥ ∧
      (∃ u ∈ LinearMap.ker P, u ≠ 0) ∧
      (∃ v ∈ LinearMap.range P, v ≠ 0) := by
  let P : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x i => if i = 0 then x 0 else 0
      map_add' := by
        intro x y
        ext i
        by_cases hi : i = 0 <;> simp [hi]
      map_smul' := by
        intro c x
        ext i
        by_cases hi : i = 0 <;> simp [hi] }
  have h_idem : P.comp P = P := by
    ext x i
    by_cases hi : i = 0 <;> simp [P, hi]
  obtain ⟨h_sup, h_inf⟩ := direct_sum_idempotent_operators P h_idem
  refine ⟨P, h_idem, h_sup, h_inf, ?_, ?_⟩
  · refine ⟨fun i => if i = 1 then 1 else 0, ?_, ?_⟩
    · rw [LinearMap.mem_ker]
      ext i
      by_cases hi : i = 0 <;> simp [P, hi]
    · intro h_eq
      have h_at_1 := congr_fun h_eq 1
      norm_num at h_at_1
  · refine ⟨P (fun _ => 1), ⟨fun _ => 1, rfl⟩, ?_⟩
    intro h_eq
    have h_at_0 := congr_fun h_eq 0
    simp [P] at h_at_0

-- Zone 7: Guarded Axiom Inspection (Every public theorem and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.direct_sum_idempotent_operators' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms direct_sum_idempotent_operators

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.direct_sum_idempotent_operators_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms direct_sum_idempotent_operators_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2
