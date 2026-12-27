-- Zone 1: Targeted Imports
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings, Chapter 5
# Target: Proposition: Equality and Disjointness Criterion for Translates
# Markdown Proof: [[Proof of Equality and Disjointness Criterion for Translates]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Sec. 3E, Prop. 3.85
  (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The Markdown statement restricts the scalar field to `ℝ` or `ℂ`; the formalization
  generalizes to an arbitrary field `𝔽` (`[Field 𝔽]`) and arbitrary vector space `V`
  over `𝔽` (`[AddCommGroup V] [Module 𝔽 V]`). Additional Lean-only technical
  typeclasses: `[Field 𝔽]`, `[AddCommGroup V]`, `[Module 𝔽 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter5

-- Zone 5: Primary Target Theorem
/--
Establishes the three-way equivalence between difference membership in a subspace,
equality of translates, and non-emptiness of the intersection of translates:
1. `v - w ∈ U`,
2. `{z | ∃ u ∈ U, z = v + u} = {z | ∃ u ∈ U, z = w + u}`,
3. `({z | ∃ u ∈ U, z = v + u} ∩ {z | ∃ u ∈ U, z = w + u}).Nonempty`.
-/
theorem equality_disjointness_translates
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (U : Submodule 𝔽 V)
    (v w : V) :
    (v - w ∈ U ↔
        {z : V | ∃ u ∈ U, z = v + u} = {z : V | ∃ u ∈ U, z = w + u}) ∧
    ({z : V | ∃ u ∈ U, z = v + u} = {z : V | ∃ u ∈ U, z = w + u} ↔
        ({z : V | ∃ u ∈ U, z = v + u} ∩ {z : V | ∃ u ∈ U, z = w + u}).Nonempty) ∧
    (({z : V | ∃ u ∈ U, z = v + u} ∩ {z : V | ∃ u ∈ U, z = w + u}).Nonempty ↔
        v - w ∈ U) := by
  -- Milestone 1: Implication (1) → (2).
  have h12 :
      v - w ∈ U →
        {z : V | ∃ u ∈ U, z = v + u} = {z : V | ∃ u ∈ U, z = w + u} := by
    intro h_diff
    have h_sub :
        ∀ a b : V, a - b ∈ U →
          {z : V | ∃ u ∈ U, z = a + u} ⊆ {z : V | ∃ u ∈ U, z = b + u} := by
      intro a b hab z hz
      rcases hz with ⟨u, hu, rfl⟩
      refine ⟨(a - b) + u, U.add_mem hab hu, ?_⟩
      calc
        a + u = (b + (a - b)) + u := by rw [add_sub_cancel]
        _ = b + ((a - b) + u) := by rw [add_assoc]
    have h_neg : w - v ∈ U := by
      have h_eq : w - v = -(v - w) := by rw [neg_sub]
      rw [h_eq]
      exact U.neg_mem h_diff
    exact Set.Subset.antisymm (h_sub v w h_diff) (h_sub w v h_neg)
  -- Milestone 2: Implication (2) → (3).
  have h23 :
      {z : V | ∃ u ∈ U, z = v + u} = {z : V | ∃ u ∈ U, z = w + u} →
        ({z : V | ∃ u ∈ U, z = v + u} ∩ {z : V | ∃ u ∈ U, z = w + u}).Nonempty := by
    intro h_eq
    have hv : v ∈ {z : V | ∃ u ∈ U, z = v + u} :=
      ⟨0, U.zero_mem, by rw [add_zero]⟩
    refine ⟨v, hv, ?_⟩
    rw [← h_eq]
    exact hv
  -- Milestone 3: Implication (3) → (1).
  have h31 :
      ({z : V | ∃ u ∈ U, z = v + u} ∩ {z : V | ∃ u ∈ U, z = w + u}).Nonempty →
        v - w ∈ U := by
    intro h_inter
    rcases h_inter with ⟨z, ⟨u₁, hu₁, hz₁⟩, ⟨u₂, hu₂, hz₂⟩⟩
    have h_eq : v + u₁ = w + u₂ := hz₁.symm.trans hz₂
    have h_diff_eq : v - w = u₂ + (-u₁) := by
      calc
        v - w = (v + u₁) + (-w) + (-u₁) := by abel
        _ = (w + u₂) + (-w) + (-u₁) := by rw [h_eq]
        _ = u₂ + (-u₁) := by abel
    rw [h_diff_eq]
    exact U.add_mem hu₂ (U.neg_mem hu₁)
  -- Milestone 4: Close the cycle (1) → (2) → (3) → (1).
  exact ⟨⟨h12, fun h => h31 (h23 h)⟩, ⟨h23, fun h => h12 (h31 h)⟩, ⟨h31, fun h => h23 (h12 h)⟩⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of `equality_disjointness_translates` are jointly
satisfiable by a non-trivial subspace of `ℝ × ℝ` and distinct vectors `v ≠ w`
satisfying `v - w ∈ U`.
-/
lemma equality_disjointness_translates_witness :
    ∃ (U : Submodule ℝ (ℝ × ℝ)) (v w : ℝ × ℝ),
      v ≠ w ∧
      v - w ∈ U ∧
      {z : ℝ × ℝ | ∃ u ∈ U, z = v + u} = {z : ℝ × ℝ | ∃ u ∈ U, z = w + u} ∧
      ({z : ℝ × ℝ | ∃ u ∈ U, z = v + u} ∩ {z : ℝ × ℝ | ∃ u ∈ U, z = w + u}).Nonempty := by
  let U : Submodule ℝ (ℝ × ℝ) :=
    { carrier := {p | p.2 = 2 * p.1}
      zero_mem' := by norm_num
      add_mem' := by
        intro a b ha hb
        change a.2 = 2 * a.1 at ha
        change b.2 = 2 * b.1 at hb
        change a.2 + b.2 = 2 * (a.1 + b.1)
        rw [ha, hb]
        ring
      smul_mem' := by
        intro c a ha
        change c * a.2 = 2 * (c * a.1)
        calc
          c * a.2 = c * (2 * a.1) := by rw [ha]
          _ = 2 * (c * a.1) := by ring }
  let v : ℝ × ℝ := (1, 2)
  let w : ℝ × ℝ := (0, 0)
  have h_diff : v - w ∈ U := by
    change (2 : ℝ) - 0 = 2 * (1 - 0)
    norm_num
  have h_ne : v ≠ w := by
    intro h
    have h1 : (1 : ℝ) = 0 := congrArg Prod.fst h
    norm_num at h1
  have h_equiv := equality_disjointness_translates U v w
  have h_eq := h_equiv.1.mp h_diff
  have h_nonempty := h_equiv.2.1.mp h_eq
  exact ⟨U, v, w, h_ne, h_diff, h_eq, h_nonempty⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter5.equality_disjointness_translates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equality_disjointness_translates

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter5.equality_disjointness_translates_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms equality_disjointness_translates_witness

end QuantBible.LinearAnalysis1.Module3.Chapter5
