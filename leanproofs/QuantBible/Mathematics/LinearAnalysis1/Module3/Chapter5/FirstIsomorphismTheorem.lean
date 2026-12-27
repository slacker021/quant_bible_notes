-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Basic.Real.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3, Chapter 5 - Products and Quotients of Vector Spaces
# Target: Theorem: First Isomorphism Theorem for Vector Spaces
# Markdown Proof: [[Proof of the First Isomorphism Theorem for Vector Spaces]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Theorem 3.91
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1, generalized
  from `F ∈ {ℝ, ℂ}` to an arbitrary field `F` without any finite-dimensionality assumption on
  `V` or `W`. Additional Lean-only technical typeclasses: `[Field F]`, `[AddCommGroup V]`,
  `[Module F V]`, `[AddCommGroup W]`, and `[Module F W]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter5

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)

/--
Establishes the First Isomorphism Theorem for vector spaces without finite-dimensionality
assumptions: for any linear map `T : V →ₗ[F] W`, letting `π := (LinearMap.ker T).mkQ` and
`T_tilde := (LinearMap.ker T).liftQ T le_rfl`, the following hold simultaneously:
1. `T_tilde` is a well-defined linear map `V ⧸ ker T →ₗ[F] W` with `T_tilde (π v) = T v`.
2. `T_tilde.comp π = T`.
3. `ker T_tilde = ⊥` and `T_tilde` is injective.
4. `range T_tilde = range T`.
5. There is a canonical linear isomorphism `e : (V ⧸ ker T) ≃ₗ[F] range T` whose underlying
   function agrees with `T_tilde` on every coset `π v`.
-/
theorem first_isomorphism_theorem
    {F : Type*} [Field F]
    {V : Type*} [AddCommGroup V] [Module F V]
    {W : Type*} [AddCommGroup W] [Module F W]
    (T : V →ₗ[F] W) :
    let π : V →ₗ[F] V ⧸ LinearMap.ker T := (LinearMap.ker T).mkQ
    let T_tilde : (V ⧸ LinearMap.ker T) →ₗ[F] W := (LinearMap.ker T).liftQ T le_rfl
    (∀ v : V, T_tilde (π v) = T v) ∧
    T_tilde.comp π = T ∧
    LinearMap.ker T_tilde = ⊥ ∧
    Function.Injective T_tilde ∧
    LinearMap.range T_tilde = LinearMap.range T ∧
    ∃ e : (V ⧸ LinearMap.ker T) ≃ₗ[F] LinearMap.range T,
      ∀ v : V, (e (π v) : W) = T v := by
  intro π T_tilde
  -- Milestone 1: Verify the factorization identity `T_tilde (π v) = T v` and `T_tilde ∘ π = T`.
  have h_apply : ∀ v : V, T_tilde (π v) = T v := by
    intro v
    exact Submodule.liftQ_apply (LinearMap.ker T) T v
  have h_comp : T_tilde.comp π = T := by
    ext v
    exact h_apply v
  -- Milestone 2: Show `ker T_tilde = ⊥` and deduce injectivity of `T_tilde`.
  have h_ker : LinearMap.ker T_tilde = ⊥ := by
    ext q
    constructor
    · intro hq
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.ker T) q
      have h_tv : T v = 0 := by
        calc
          T v = T_tilde (π v) := (h_apply v).symm
          _ = 0 := hq
      have h_mem : v ∈ LinearMap.ker T := h_tv
      rw [Submodule.mem_bot]
      exact (Submodule.Quotient.mk_eq_zero (LinearMap.ker T)).mpr h_mem
    · intro hq
      rw [Submodule.mem_bot] at hq
      rw [hq, LinearMap.mem_ker, map_zero]
  have h_inj : Function.Injective T_tilde :=
    LinearMap.ker_eq_bot.mp h_ker
  -- Milestone 3: Show `range T_tilde = range T`.
  have h_range : LinearMap.range T_tilde = LinearMap.range T := by
    ext w
    constructor
    · rintro ⟨q, rfl⟩
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.ker T) q
      exact ⟨v, (h_apply v).symm⟩
    · rintro ⟨v, rfl⟩
      exact ⟨π v, h_apply v⟩
  -- Milestone 4: Construct the canonical linear equivalence `V ⧸ ker T ≃ₗ[F] range T`.
  refine ⟨h_apply, h_comp, h_ker, h_inj, h_range, T.quotKerEquivRange, ?_⟩
  intro v
  rfl

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that the hypotheses of `first_isomorphism_theorem` are jointly satisfiable on the
non-degenerate projection `T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)` given by
`T(x₁, x₂, x₃) = (x₁, x₂)`, where `ker T ≠ ⊥`, `ker T ≠ ⊤`, and `range T = ⊤`.
-/
lemma first_isomorphism_theorem_witness :
    ∃ T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ),
      Nontrivial (Fin 3 → ℝ) ∧
      Nontrivial (Fin 2 → ℝ) ∧
      LinearMap.ker T ≠ ⊥ ∧
      LinearMap.ker T ≠ ⊤ ∧
      LinearMap.range T = ⊤ ∧
      (LinearMap.ker T).liftQ T le_rfl ((LinearMap.ker T).mkQ ![1, 2, 3]) = ![1, 2] := by
  let T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x i => x ⟨i.val, by omega⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨T, inferInstance, inferInstance, ?_, ?_, ?_, ?_⟩
  · intro h_bot
    have h_mem : (![0, 0, 1] : Fin 3 → ℝ) ∈ LinearMap.ker T := by
      rw [LinearMap.mem_ker]
      ext i
      fin_cases i <;> rfl
    rw [h_bot, Submodule.mem_bot] at h_mem
    have h2 : (![0, 0, 1] : Fin 3 → ℝ) 2 = (0 : Fin 3 → ℝ) 2 := congrFun h_mem 2
    norm_num at h2
  · intro h_top
    have h_mem : (![1, 0, 0] : Fin 3 → ℝ) ∈ LinearMap.ker T := by
      rw [h_top]
      exact Submodule.mem_top
    rw [LinearMap.mem_ker] at h_mem
    have h0 : T (![1, 0, 0] : Fin 3 → ℝ) 0 = (0 : Fin 2 → ℝ) 0 := congrFun h_mem 0
    norm_num [T] at h0
  · rw [LinearMap.range_eq_top]
    intro y
    refine ⟨![y 0, y 1, 0], ?_⟩
    ext i
    fin_cases i <;> rfl
  · rw [Submodule.mkQ_apply, Submodule.liftQ_apply]
    ext i
    fin_cases i <;> rfl

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter5.first_isomorphism_theorem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms first_isomorphism_theorem

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter5.first_isomorphism_theorem_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms first_isomorphism_theorem_witness

end QuantBible.LinearAnalysis1.Module3.Chapter5
