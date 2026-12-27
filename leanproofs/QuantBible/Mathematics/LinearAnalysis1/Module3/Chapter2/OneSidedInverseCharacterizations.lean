-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Module.Submodule.Ker
import Mathlib.Algebra.Module.Prod
import Mathlib.Basic.Real.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3, Chapter 2 — Null Spaces and Ranges
# Target: Propositions 1 & 2: One-Sided Inverse Characterizations of Injectivity and Surjectivity
# Markdown Proof: [[Proof of One-Sided Inverse Characterizations of Injectivity and Surjectivity]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 3B
  (ISBN 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1,
  generalized from `𝔽 ∈ {ℝ, ℂ}` to an arbitrary field `𝔽`.
  `V` is not assumed to be finite-dimensional; only `W` carries `[FiniteDimensional 𝔽 W]`.
  Additional Lean-only technical typeclasses: `[Field 𝔽]`, `[AddCommGroup V]`, `[Module 𝔽 V]`,
  `[AddCommGroup W]`, `[Module 𝔽 W]`, `[FiniteDimensional 𝔽 W]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter2

section Proposition1

/--
A linear map `T : V →ₗ[𝔽] W` into a finite-dimensional vector space `W` is injective if and
only if there exists a left inverse `S : W →ₗ[𝔽] V` satisfying `S.comp T = LinearMap.id`.
-/
theorem injective_iff_exists_left_inverse
    {𝔽 : Type*} [Field 𝔽]
    {V W : Type*} [AddCommGroup V] [Module 𝔽 V] [AddCommGroup W] [Module 𝔽 W]
    [FiniteDimensional 𝔽 W]
    (T : V →ₗ[𝔽] W) :
    Function.Injective T ↔ ∃ S : W →ₗ[𝔽] V, S.comp T = LinearMap.id := by
  constructor
  · -- Forward direction: T injective implies existence of a left inverse S.
    intro h_inj
    have h_ker : LinearMap.ker T = ⊥ := LinearMap.ker_eq_bot.mpr h_inj
    obtain ⟨S, h_left⟩ := LinearMap.exists_leftInverse_of_injective T h_ker
    exact ⟨S, h_left⟩
  · -- Converse direction: existence of S with S.comp T = id implies T is injective.
    rintro ⟨S, h_st⟩ u v h_eq
    have h_apply : ∀ x : V, S (T x) = x := by
      intro x
      have hx := congrArg (fun f : V →ₗ[𝔽] V => f x) h_st
      exact hx
    calc
      u = S (T u) := (h_apply u).symm
      _ = S (T v) := by rw [h_eq]
      _ = v := h_apply v

end Proposition1

section Proposition2

/--
A linear map `T : V →ₗ[𝔽] W` into a finite-dimensional vector space `W` is surjective if and
only if there exists a right inverse `S : W →ₗ[𝔽] V` satisfying `T.comp S = LinearMap.id`.
-/
theorem surjective_iff_exists_right_inverse
    {𝔽 : Type*} [Field 𝔽]
    {V W : Type*} [AddCommGroup V] [Module 𝔽 V] [AddCommGroup W] [Module 𝔽 W]
    [FiniteDimensional 𝔽 W]
    (T : V →ₗ[𝔽] W) :
    Function.Surjective T ↔ ∃ S : W →ₗ[𝔽] V, T.comp S = LinearMap.id := by
  constructor
  · -- Forward direction: T surjective implies existence of a right inverse S.
    intro h_surj
    classical
    let b := Module.Basis.ofVectorSpace 𝔽 W
    let v : Module.Basis.ofVectorSpaceIndex 𝔽 W → V :=
      fun i => Classical.choose (h_surj (b i))
    have hv : ∀ i, T (v i) = b i :=
      fun i => Classical.choose_spec (h_surj (b i))
    let S : W →ₗ[𝔽] V := b.constr 𝔽 v
    refine ⟨S, ?_⟩
    apply b.ext
    intro i
    calc
      (T.comp S) (b i) = T (S (b i)) := rfl
      _ = T (v i) := by rw [b.constr_basis 𝔽 v i]
      _ = b i := hv i
      _ = LinearMap.id (b i) := rfl
  · -- Converse direction: existence of S with T.comp S = id implies T is surjective.
    rintro ⟨S, h_ts⟩ w
    refine ⟨S w, ?_⟩
    have hw := congrArg (fun f : W →ₗ[𝔽] W => f w) h_ts
    exact hw

end Proposition2

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the hypotheses of both `injective_iff_exists_left_inverse` and
`surjective_iff_exists_right_inverse` are jointly satisfiable on the non-trivial finite-dimensional
space `ℝ × ℝ` by taking `T = S = LinearMap.id`.
-/
lemma one_sided_inverse_characterizations_witness :
    ∃ (T S : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ)),
      S.comp T = LinearMap.id ∧
      T.comp S = LinearMap.id ∧
      Function.Injective T ∧
      Function.Surjective T ∧
      Nontrivial (ℝ × ℝ) := by
  refine ⟨LinearMap.id, LinearMap.id, rfl, rfl, ?_, ?_, inferInstance⟩
  · exact (injective_iff_exists_left_inverse (LinearMap.id : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))).mpr
      ⟨LinearMap.id, rfl⟩
  · exact (surjective_iff_exists_right_inverse (LinearMap.id : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))).mpr
      ⟨LinearMap.id, rfl⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter2.injective_iff_exists_left_inverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms injective_iff_exists_left_inverse

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter2.surjective_iff_exists_right_inverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms surjective_iff_exists_right_inverse

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter2.one_sided_inverse_characterizations_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms one_sided_inverse_characterizations_witness

end QuantBible.LinearAnalysis1.Module3.Chapter2
