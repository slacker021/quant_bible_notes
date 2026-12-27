-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Basic.Real.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings / Chapter 5
# Target: Proposition 1 & Proposition 2: Dimension of a Product of Vector Spaces
# Markdown Proof: [[Proof of Dimension of a Product of Vector Spaces]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 3E
  (Theorem 3.94, ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is generalized to any `[Field 𝔽]` (covering both `ℝ` and `ℂ`),
  and the finite product `V_1 × ⋯ × V_m` is represented as `∀ k : Fin m, V k`.
  Additional Lean-only technical typeclasses: `[Field 𝔽]`, `[∀ k, AddCommGroup (V k)]`,
  `[∀ k, Module 𝔽 (V k)]`, and `[∀ k, Module.Finite 𝔽 (V k)]` (in Proposition 2).
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter5

section Proposition1

/--
A finite product of vector spaces `∀ k : Fin m, V k` over a field `𝔽` (with `m > 0`)
is finite-dimensional if and only if each factor `V k` is finite-dimensional.
-/
theorem proposition_1
    {𝔽 : Type*} [Field 𝔽]
    {m : ℕ} (hm : 0 < m)
    (V : Fin m → Type*)
    [∀ k, AddCommGroup (V k)]
    [∀ k, Module 𝔽 (V k)] :
    Module.Finite 𝔽 (∀ k : Fin m, V k) ↔ ∀ k : Fin m, Module.Finite 𝔽 (V k) := by
  have _ : 0 < m := hm
  constructor
  · -- Forward direction: project onto each factor via the surjective linear map `LinearMap.proj k`.
    intro h_prod k
    have h_surj : Function.Surjective (LinearMap.proj k : (∀ i : Fin m, V i) →ₗ[𝔽] V k) := by
      intro w
      classical
      refine ⟨Pi.single k w, ?_⟩
      exact Pi.single_eq_same k w
    exact Module.Finite.of_surjective (LinearMap.proj k) h_surj
  · -- Converse direction: finite products of finite-dimensional spaces are finite-dimensional.
    intro h_each
    exact Module.Finite.pi

/--
Certifies that the hypotheses of `proposition_1` are jointly satisfiable by a
non-degenerate product of finite-dimensional real vector spaces (`m = 2`,
`V 0 = ℝ`, `V 1 = Fin 2 → ℝ`).
-/
lemma proposition_1_witness :
    let V : Fin 2 → Type := fun k => Fin (k.val + 1) → ℝ
    0 < (2 : ℕ) ∧
    (∃ (k : Fin 2), Nontrivial (V k)) ∧
    (Module.Finite ℝ (∀ k : Fin 2, V k) ↔ ∀ k : Fin 2, Module.Finite ℝ (V k)) := by
  let V : Fin 2 → Type := fun k => Fin (k.val + 1) → ℝ
  refine ⟨by norm_num, ?_, ?_⟩
  · refine ⟨0, ⟨0, fun _ => 1, fun h => ?_⟩⟩
    have h0 := congrFun h 0
    simp at h0
  · exact proposition_1 (𝔽 := ℝ) (by norm_num) V

end Proposition1

section Proposition2

/--
For finite-dimensional vector spaces `V 0, ..., V (m - 1)` over a field `𝔽`
(with `m > 0`), the dimension of their product equals the sum of their dimensions.
-/
theorem proposition_2
    {𝔽 : Type*} [Field 𝔽]
    {m : ℕ} (hm : 0 < m)
    (V : Fin m → Type*)
    [∀ k, AddCommGroup (V k)]
    [∀ k, Module 𝔽 (V k)]
    [∀ k, Module.Finite 𝔽 (V k)] :
    Module.finrank 𝔽 (∀ k : Fin m, V k) = ∑ k : Fin m, Module.finrank 𝔽 (V k) := by
  have _ : 0 < m := hm
  have h_finrank :
      Module.finrank 𝔽 (∀ k : Fin m, V k) = ∑ k : Fin m, Module.finrank 𝔽 (V k) :=
    Module.finrank_pi_fintype 𝔽
  exact h_finrank

/--
Certifies that the hypotheses of `proposition_2` are jointly satisfiable with
non-trivial factors (`V 0 = ℝ`, `V 1 = Fin 2 → ℝ`) whose product has dimension `3 = 1 + 2`.
-/
lemma proposition_2_witness :
    let V : Fin 2 → Type := fun k => Fin (k.val + 1) → ℝ
    0 < (2 : ℕ) ∧
    Module.finrank ℝ (∀ k : Fin 2, V k) = ∑ k : Fin 2, Module.finrank ℝ (V k) ∧
    Module.finrank ℝ (∀ k : Fin 2, V k) = 3 := by
  let V : Fin 2 → Type := fun k => Fin (k.val + 1) → ℝ
  have h_eq : Module.finrank ℝ (∀ k : Fin 2, V k) = ∑ k : Fin 2, Module.finrank ℝ (V k) :=
    proposition_2 (𝔽 := ℝ) (by norm_num) V
  have h_val : Module.finrank ℝ (∀ k : Fin 2, V k) = 3 := by
    calc
      Module.finrank ℝ (∀ k : Fin 2, V k)
          = ∑ k : Fin 2, Module.finrank ℝ (V k) := h_eq
      _ = ∑ k : Fin 2, (k.val + 1) := by
            congr 1
            funext k
            exact Module.finrank_fin_fun ℝ
      _ = 3 := by decide
  exact ⟨by norm_num, h_eq, h_val⟩

end Proposition2

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter5.proposition_1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms proposition_1

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter5.proposition_1_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms proposition_1_witness

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter5.proposition_2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms proposition_2

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter5.proposition_2_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms proposition_2_witness

end QuantBible.LinearAnalysis1.Module3.Chapter5
