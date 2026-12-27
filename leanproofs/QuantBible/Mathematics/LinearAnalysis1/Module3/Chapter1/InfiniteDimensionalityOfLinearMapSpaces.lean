import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Volume: Mathematics
# Chapter: Linear Analysis 1 - Module 3: Finite-Dimensional Linear Mappings - Chapter 1
# Target: Theorem: Infinite-Dimensionality of Linear Map Spaces with
  Infinite-Dimensional Codomain
# Markdown Proof:
  [[Proof of Infinite-Dimensionality of Linear Map Spaces with Infinite-Dimensional Codomain]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th Edition, 2024,
  Exercise 3A.14 (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: The theorem generalizes the scalar field from ℝ or ℂ to an arbitrary
  field `F`, which includes both ℝ and ℂ as instances. The hypotheses
  `h_pos : 0 < Module.finrank F V` and `h_inf : ¬ Module.Finite F W` mirror the Markdown
  statement block 1-to-1. Additional Lean-only technical typeclasses: `[Field F]`,
  `[AddCommGroup V]`, `[Module F V]`, `[Module.Finite F V]`, `[AddCommGroup W]`, `[Module F W]`.
-/

-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that if `V` is a finite-dimensional vector space over a field `F` with
positive dimension and `W` is an infinite-dimensional vector space over `F`, then
the space of linear maps `V →ₗ[F] W` is infinite-dimensional.
-/
theorem infinite_dimensionality_of_linear_map_spaces
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    {W : Type*} [AddCommGroup W] [Module F W]
    (h_pos : 0 < Module.finrank F V)
    (h_inf : ¬ Module.Finite F W) :
    ¬ Module.Finite F (V →ₗ[F] W) := by
  intro h_fin
  -- Milestone 1: Select a basis of V and isolate its first vector v₁.
  let b : Module.Basis (Fin (Module.finrank F V)) F V := Module.finBasis F V
  let i₀ : Fin (Module.finrank F V) := ⟨0, h_pos⟩
  let v₁ : V := b i₀
  -- Milestone 2: Define the linear evaluation map T ↦ T v₁ from ℒ(V, W) to W.
  let eval_v₁ : (V →ₗ[F] W) →ₗ[F] W :=
    { toFun := fun T => T v₁
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  -- Milestone 3: Prove eval_v₁ is surjective using the Linear Map Lemma (Basis.constr).
  have h_surj : Function.Surjective eval_v₁ := by
    intro w
    classical
    let T : V →ₗ[F] W := b.constr F (fun i => if i = i₀ then w else 0)
    refine ⟨T, ?_⟩
    change T (b i₀) = w
    have h_eval : T (b i₀) = (if i₀ = i₀ then w else 0) :=
      Module.Basis.constr_basis b F (fun i => if i = i₀ then w else 0) i₀
    simpa using h_eval
  -- Milestone 4: A surjective linear image of a finite-dimensional space is finite-dimensional.
  have h_w_fin : Module.Finite F W := Module.Finite.of_surjective eval_v₁ h_surj
  exact h_inf h_w_fin

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `infinite_dimensionality_of_linear_map_spaces` are jointly
satisfiable using `F = ℝ`, `V = ℝ` (dimension 1), and `W = Polynomial ℝ` (infinite-dimensional).
-/
lemma infinite_dimensionality_of_linear_map_spaces_witness :
    0 < Module.finrank ℝ ℝ ∧
      ¬ Module.Finite ℝ (Polynomial ℝ) ∧
      Nontrivial ℝ ∧
      Nontrivial (Polynomial ℝ) := by
  refine ⟨?_, ?_, inferInstance, inferInstance⟩
  · simp [Module.finrank_self]
  · intro h_fin
    -- The family of monomials `n ↦ X^n` is linearly independent over ℝ.
    let f : ℕ → Polynomial ℝ := fun n => Polynomial.monomial n (1 : ℝ)
    have h_li : LinearIndependent ℝ f := by
      rw [linearIndependent_iff']
      intro s g h_sum i hi
      have h_coeff := congr_arg (fun p : Polynomial ℝ => p.coeff i) h_sum
      simpa [f, Finsupp.single_apply, Finset.sum_ite_eq', hi] using h_coeff
    have h_card : Fintype.card (Fin (Module.finrank ℝ (Polynomial ℝ) + 1)) ≤
        Module.finrank ℝ (Polynomial ℝ) := by
      exact (h_li.comp (fun k : Fin (Module.finrank ℝ (Polynomial ℝ) + 1) => k.val)
        Fin.val_injective).fintype_card_le_finrank
    simp at h_card

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1.infinite_dimensionality_of_linear_map_spaces' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms infinite_dimensionality_of_linear_map_spaces

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1.infinite_dimensionality_of_linear_map_spaces_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms infinite_dimensionality_of_linear_map_spaces_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1
