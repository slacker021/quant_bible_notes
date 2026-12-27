-- Zone 1: Targeted Imports
import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.ProductSpaceDirectSums

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3 / Chapter 5 - Products and Quotients of Vector Spaces
# Target: Checks for Product-Space Characterization of Direct Sums
# Primary File: QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter5.ProductSpaceDirectSums
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter5.Checks

open QuantBible.LinearAnalysis1.Module3.Chapter5

/--
Hypothesis-sensitivity counterexample showing that when two subspaces overlap
nontrivially (`U 0 = U 1 = ⊤` in `ℝ`), the zero-representation criterion fails and
`directSumMap U` is not injective.
-/
theorem product_space_direct_sums_counterexample :
    ∃ (U : Fin 2 → Submodule ℝ ℝ),
      ¬ Function.Injective (directSumMap U) := by
  let U : Fin 2 → Submodule ℝ ℝ := fun _ => ⊤
  refine ⟨U, ?_⟩
  intro h_inj
  let u : ∀ k : Fin 2, U k := fun k =>
    if k = 0 then ⟨(1 : ℝ), trivial⟩ else ⟨(-1 : ℝ), trivial⟩
  have h_map : directSumMap U u = directSumMap U 0 := by
    apply Subtype.ext
    change ∑ k : Fin 2, (u k : ℝ) = ∑ k : Fin 2, (0 : ℝ)
    simp [u, Fin.sum_univ_two]
  have h_eq : u = 0 := h_inj h_map
  have h0 : (u 0 : ℝ) = 0 := congrArg Subtype.val (congrFun h_eq 0)
  change (1 : ℝ) = 0 at h0
  norm_num at h0

/--
Poison-pill smoke test confirming that automated solvers cannot derive the negation
of `product_space_direct_sums` from its premises.
-/
example
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    {m : ℕ} (hm : 0 < m)
    (U : Fin m → Submodule 𝔽 V) :
    Function.Surjective (directSumMap U) := by
  fail_if_success linarith
  exact (product_space_direct_sums hm U).1

-- Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter5.Checks.product_space_direct_sums_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms product_space_direct_sums_counterexample

end QuantBible.LinearAnalysis1.Module3.Chapter5.Checks
