-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Basic.Real.Basic

/-!
# Volume: Mathematics / Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings / Chapter 6
# Target: Theorem: The Dual Basis Is a Basis of the Dual Space
# Markdown Proof: [[Proof that the Dual Basis Is a Basis of the Dual Space]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Theorem 3.112
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The theorem is stated over an arbitrary field `𝔽` (generalizing `𝔽 ∈ {ℝ, ℂ}`) and an arbitrary
  finite-dimensional vector space `V` over `𝔽` with a basis indexed by `Fin n`.
  Additional Lean-only technical typeclasses: `[Field 𝔽]`, `[AddCommGroup V]`, `[Module 𝔽 V]`,
  `[FiniteDimensional 𝔽 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6

-- Zone 4: Private Algebraic Helper Lemmas
/--
Evaluates a linear combination of the dual basis functionals `b.coord j` at a basis vector `b k`,
recovering the `k`-th scalar coefficient `a k`.
-/
private lemma eval_sum_coord_at_basis
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    {n : ℕ} (b : Module.Basis (Fin n) 𝔽 V)
    (a : Fin n → 𝔽) (k : Fin n) :
    (∑ j : Fin n, a j • b.coord j) (b k) = a k := by
  calc
    (∑ j : Fin n, a j • b.coord j) (b k)
        = ∑ j : Fin n, (a j • b.coord j) (b k) := by
          simp
    _ = ∑ j : Fin n, a j * b.coord j (b k) := by
          simp [LinearMap.smul_apply]
    _ = ∑ j : Fin n, a j * (if j = k then (1 : 𝔽) else 0) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
          by_cases hjk : j = k
          · subst hjk
            simp [Module.Basis.coord_apply]
          · simp [Module.Basis.coord_apply, hjk]
    _ = a k := by
          simp

-- Zone 5: Primary Target Theorem
/--
For a finite-dimensional vector space `V` over a field `𝔽` with basis `b` indexed by `Fin n`,
the dual basis `fun j => b.coord j` is linearly independent in `Module.Dual 𝔽 V`.
-/
theorem dual_basis_linear_independent
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    {n : ℕ} (b : Module.Basis (Fin n) 𝔽 V) :
    LinearIndependent 𝔽 (fun j : Fin n => b.coord j) := by
  rw [Fintype.linearIndependent_iff]
  intro a ha k
  have h_eval : (∑ j : Fin n, a j • b.coord j) (b k) = (0 : Module.Dual 𝔽 V) (b k) := by
    rw [ha]
  calc
    a k = (∑ j : Fin n, a j • b.coord j) (b k) := (eval_sum_coord_at_basis b a k).symm
    _ = (0 : Module.Dual 𝔽 V) (b k) := h_eval
    _ = 0 := rfl

/--
For a finite-dimensional vector space `V` over a field `𝔽` with basis `b` indexed by `Fin n`,
the dual basis `fun j => b.coord j` spans `Module.Dual 𝔽 V` and is linearly independent, hence
forms a basis of `Module.Dual 𝔽 V` (with `finrank 𝔽 (Module.Dual 𝔽 V) = finrank 𝔽 V = n`).
-/
theorem dual_basis_is_a_basis
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    {n : ℕ} (b : Module.Basis (Fin n) 𝔽 V) :
    LinearIndependent 𝔽 (fun j : Fin n => b.coord j) ∧
      Submodule.span 𝔽 (Set.range (fun j : Fin n => b.coord j)) = ⊤ := by
  -- Milestone 1: Linear independence of the dual basis.
  have h_li : LinearIndependent 𝔽 (fun j : Fin n => b.coord j) :=
    dual_basis_linear_independent b
  -- Milestone 2: Dual-basis expansion shows the dual basis spans `Module.Dual 𝔽 V`.
  have h_span : Submodule.span 𝔽 (Set.range (fun j : Fin n => b.coord j)) = ⊤ := by
    rw [eq_top_iff]
    intro f _
    have h_decomp : f = ∑ j : Fin n, f (b j) • b.coord j := by
      apply b.ext
      intro k
      exact (eval_sum_coord_at_basis b (fun j => f (b j)) k).symm
    rw [h_decomp]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  exact ⟨h_li, h_span⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Explicit non-degenerate witness on `V = Fin 2 → ℝ` over `𝔽 = ℝ` with the standard basis `e₁, e₂`:
the dual basis is linearly independent, spans `(ℝ²)′`, and has two distinct basis elements.
-/
lemma dual_basis_is_a_basis_witness :
    let b : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) := Pi.basisFun ℝ (Fin 2)
    LinearIndependent ℝ (fun j : Fin 2 => b.coord j) ∧
      Submodule.span ℝ (Set.range (fun j : Fin 2 => b.coord j)) = ⊤ ∧
      b.coord 0 ≠ b.coord 1 := by
  dsimp only
  let b : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) := Pi.basisFun ℝ (Fin 2)
  refine ⟨(dual_basis_is_a_basis b).1, (dual_basis_is_a_basis b).2, ?_⟩
  intro h_eq
  have h_eval : b.coord 0 (b 0) = b.coord 1 (b 0) := congrArg (fun f => f (b 0)) h_eq
  simp [b, Module.Basis.coord_apply, Pi.basisFun_repr] at h_eval

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.dual_basis_linear_independent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dual_basis_linear_independent

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.dual_basis_is_a_basis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dual_basis_is_a_basis

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.dual_basis_is_a_basis_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dual_basis_is_a_basis_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6
