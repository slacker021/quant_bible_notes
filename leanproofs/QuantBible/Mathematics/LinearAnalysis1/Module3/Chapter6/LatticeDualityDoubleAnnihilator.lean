-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings, Chapter 6
# Target: Lattice Duality and Double-Annihilator Recovery
# Markdown Proof: [[Proof of Lattice Duality and Double-Annihilator Recovery]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Section 3F
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The Markdown states the result over `𝔽 ∈ {ℝ, ℂ}`; the formalization generalizes
  to an arbitrary `[Field 𝔽]` without extra hypotheses. Additional Lean-only technical
  typeclasses: `[AddCommGroup V]`, `[Module 𝔽 V]`, `[FiniteDimensional 𝔽 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6

variable {𝔽 : Type*} [Field 𝔽]
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V]

-- Zone 3: Proposition 1 — Double-Annihilator Recovery
/--
Proposition 1, Part 1: Every subspace `U` of a vector space `V` over a field `𝔽`
is recovered as the dual coannihilator of its annihilator:
`{v ∈ V : φ(v) = 0 for all φ ∈ U⁰} = U`.
-/
theorem dualCoannihilator_dualAnnihilator_eq (U : Submodule 𝔽 V) :
    U.dualAnnihilator.dualCoannihilator = U := by
  exact Subspace.dualAnnihilator_dualCoannihilator_eq

/--
Proposition 1, Part 2: Every subspace `Ω` of the dual space `V'` of a
finite-dimensional vector space `V` over a field `𝔽` is recovered as the
annihilator of its dual coannihilator:
`{v ∈ V : φ(v) = 0 for all φ ∈ Ω}⁰ = Ω`.
-/
theorem dualAnnihilator_dualCoannihilator_eq [FiniteDimensional 𝔽 V]
    (Ω : Submodule 𝔽 (Module.Dual 𝔽 V)) :
    Ω.dualCoannihilator.dualAnnihilator = Ω := by
  exact Subspace.dualCoannihilator_dualAnnihilator_eq

-- Zone 4: Proposition 2 — Order Reversal and Injectivity of the Annihilator
/--
Proposition 2(a), reverse direction (valid without finite-dimensionality):
if `U ≤ W`, then `W⁰ ≤ U⁰`.
-/
theorem dualAnnihilator_anti {U W : Submodule 𝔽 V} (h : U ≤ W) :
    W.dualAnnihilator ≤ U.dualAnnihilator := by
  exact Submodule.dualAnnihilator_anti h

/--
Proposition 2(a): Inclusion reversal for annihilators.
For subspaces `U` and `W` of `V`, `W⁰ ≤ U⁰ ↔ U ≤ W`.
-/
theorem dualAnnihilator_le_dualAnnihilator_iff (U W : Submodule 𝔽 V) :
    W.dualAnnihilator ≤ U.dualAnnihilator ↔ U ≤ W := by
  constructor
  · intro h u hu
    have h_mem : u ∈ W.dualAnnihilator.dualCoannihilator := by
      rw [Submodule.mem_dualCoannihilator]
      intro φ hφ
      exact (Submodule.mem_dualAnnihilator _).mp (h hφ) u hu
    rwa [dualCoannihilator_dualAnnihilator_eq W] at h_mem
  · exact dualAnnihilator_anti

/--
Proposition 2(b): Equality criterion for annihilators.
For subspaces `U` and `W` of `V`, `W⁰ = U⁰ ↔ U = W`.
-/
theorem dualAnnihilator_eq_dualAnnihilator_iff (U W : Submodule 𝔽 V) :
    W.dualAnnihilator = U.dualAnnihilator ↔ U = W := by
  constructor
  · intro h
    apply le_antisymm
    · exact (dualAnnihilator_le_dualAnnihilator_iff U W).mp (le_of_eq h)
    · exact (dualAnnihilator_le_dualAnnihilator_iff W U).mp (le_of_eq h.symm)
  · intro h
    rw [h]

-- Zone 5: Proposition 3 — Annihilators of Sums and Intersections
/--
Proposition 3(a): The annihilator of a sum equals the intersection of the annihilators:
`(U + W)⁰ = U⁰ ∩ W⁰`.
-/
theorem dualAnnihilator_sup_eq (U W : Submodule 𝔽 V) :
    (U ⊔ W).dualAnnihilator = U.dualAnnihilator ⊓ W.dualAnnihilator := by
  exact Submodule.dualAnnihilator_sup_eq U W

/--
Proposition 3(b): In a finite-dimensional vector space `V`, the annihilator of an
intersection equals the sum of the annihilators:
`(U ∩ W)⁰ = U⁰ + W⁰`.
-/
theorem dualAnnihilator_inf_eq [FiniteDimensional 𝔽 V] (U W : Submodule 𝔽 V) :
    (U ⊓ W).dualAnnihilator = U.dualAnnihilator ⊔ W.dualAnnihilator := by
  exact Subspace.dualAnnihilator_inf_eq U W

-- Zone 6: Non-Degenerate Witness
/--
Explicit non-degenerate witness on `V = 𝔽³` with `U = span {e₁, e₂}`,
`W = span {e₂, e₃}`, and `Ω = span {φ₃}` satisfying all three propositions
simultaneously.
-/
theorem lattice_duality_witness_fin3 :
    let U : Submodule 𝔽 (Fin 3 → 𝔽) := Submodule.span 𝔽 {![1, 0, 0], ![0, 1, 0]}
    let W : Submodule 𝔽 (Fin 3 → 𝔽) := Submodule.span 𝔽 {![0, 1, 0], ![0, 0, 1]}
    let φ₃ : Module.Dual 𝔽 (Fin 3 → 𝔽) := LinearMap.proj 2
    let Ω : Submodule 𝔽 (Module.Dual 𝔽 (Fin 3 → 𝔽)) := Submodule.span 𝔽 {φ₃}
    U.dualAnnihilator.dualCoannihilator = U ∧
      Ω.dualCoannihilator.dualAnnihilator = Ω ∧
      (U ⊔ W).dualAnnihilator = U.dualAnnihilator ⊓ W.dualAnnihilator ∧
      (U ⊓ W).dualAnnihilator = U.dualAnnihilator ⊔ W.dualAnnihilator ∧
      φ₃ ∈ U.dualAnnihilator ∧
      φ₃ ≠ 0 := by
  intro U W φ₃ Ω
  refine ⟨dualCoannihilator_dualAnnihilator_eq U,
    dualAnnihilator_dualCoannihilator_eq Ω,
    dualAnnihilator_sup_eq U W,
    dualAnnihilator_inf_eq U W,
    ?_, ?_⟩
  · rw [Submodule.mem_dualAnnihilator]
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx
      · simp [φ₃]
      · simp [Set.mem_singleton_iff.mp hx, φ₃]
    · simp
    · intro x y _ _ hx hy
      simp [hx, hy]
    · intro a x _ hx
      simp [hx]
  · intro h
    have h_eval := LinearMap.congr_fun h ![0, 0, 1]
    simp [φ₃] at h_eval

-- Zone 7: Guarded Axiom Inspection
/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.dualCoannihilator_dualAnnihilator_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms dualCoannihilator_dualAnnihilator_eq

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.dualAnnihilator_dualCoannihilator_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms dualAnnihilator_dualCoannihilator_eq

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.dualAnnihilator_anti' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms dualAnnihilator_anti

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.dualAnnihilator_le_dualAnnihilator_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms dualAnnihilator_le_dualAnnihilator_iff

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.dualAnnihilator_eq_dualAnnihilator_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms dualAnnihilator_eq_dualAnnihilator_iff

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.dualAnnihilator_sup_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms dualAnnihilator_sup_eq

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.dualAnnihilator_inf_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms dualAnnihilator_inf_eq

/-- info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.lattice_duality_witness_fin3' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms lattice_duality_witness_fin3

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6
