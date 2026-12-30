-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7 - Operators on Inner Product Spaces, Chapter 1
# Target: Theorem: Zero-Operator Equivalence for the Adjoint and Gram Products
# Markdown Proof: [[Proof of Zero-Operator Equivalence for the Adjoint and Gram Products]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Sec. 7A
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]` models `𝕜 ∈ {ℝ, ℂ}`, and
  `[NormedAddCommGroup]`, `[InnerProductSpace 𝕜]`, and `[FiniteDimensional 𝕜]` provide
  the finite-dimensional inner product space structures on `V` and `W`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows that a zero linear map has a zero adjoint.
-/
private lemma zero_to_adjoint_zero
    {𝕜 : Type*} [RCLike 𝕜]
    {A : Type*} [NormedAddCommGroup A] [InnerProductSpace 𝕜 A] [FiniteDimensional 𝕜 A]
    {B : Type*} [NormedAddCommGroup B] [InnerProductSpace 𝕜 B] [FiniteDimensional 𝕜 B]
    (S : A →ₗ[𝕜] B)
    (hS : S = 0) :
    LinearMap.adjoint S = 0 := by
  ext b
  have h_inner : @inner 𝕜 A _ (LinearMap.adjoint S b) (LinearMap.adjoint S b) = 0 := by
    calc
      @inner 𝕜 A _ (LinearMap.adjoint S b) (LinearMap.adjoint S b)
          = @inner 𝕜 B _ (S (LinearMap.adjoint S b)) b := by
              exact LinearMap.adjoint_inner_right S (LinearMap.adjoint S b) b
      _ = @inner 𝕜 B _ 0 b := by simp [hS]
      _ = 0 := by simp
  exact inner_self_eq_zero.mp h_inner

/--
Shows that a zero adjoint implies a zero Gram operator `S* ∘ S`.
-/
private lemma adjoint_zero_to_gram_zero
    {𝕜 : Type*} [RCLike 𝕜]
    {A : Type*} [NormedAddCommGroup A] [InnerProductSpace 𝕜 A] [FiniteDimensional 𝕜 A]
    {B : Type*} [NormedAddCommGroup B] [InnerProductSpace 𝕜 B] [FiniteDimensional 𝕜 B]
    (S : A →ₗ[𝕜] B)
    (hAdj : LinearMap.adjoint S = 0) :
    LinearMap.adjoint S ∘ₗ S = 0 := by
  ext a
  simp [hAdj]

/--
Shows that a zero Gram operator `S* ∘ S` forces `S` to vanish.
-/
private lemma gram_zero_to_zero
    {𝕜 : Type*} [RCLike 𝕜]
    {A : Type*} [NormedAddCommGroup A] [InnerProductSpace 𝕜 A] [FiniteDimensional 𝕜 A]
    {B : Type*} [NormedAddCommGroup B] [InnerProductSpace 𝕜 B] [FiniteDimensional 𝕜 B]
    (S : A →ₗ[𝕜] B)
    (hG : LinearMap.adjoint S ∘ₗ S = 0) :
    S = 0 := by
  ext a
  have h_inner : @inner 𝕜 B _ (S a) (S a) = 0 := by
    calc
      @inner 𝕜 B _ (S a) (S a)
          = @inner 𝕜 A _ a (LinearMap.adjoint S (S a)) := by
              exact (LinearMap.adjoint_inner_right S a (S a)).symm
      _ = @inner 𝕜 A _ a ((LinearMap.adjoint S ∘ₗ S) a) := rfl
      _ = @inner 𝕜 A _ a 0 := by simp [hG]
      _ = 0 := by simp
  exact inner_self_eq_zero.mp h_inner

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes the mutual equivalence between the vanishing of a linear map `T`
between finite-dimensional inner product spaces, its adjoint `T*`, and the two
Gram operators `T*T` and `TT*`.
-/
theorem zero_operator_equivalence_adjoint_gram
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]
    (T : V →ₗ[𝕜] W) :
    (T = 0 ↔ LinearMap.adjoint T = 0) ∧
    (LinearMap.adjoint T = 0 ↔ LinearMap.adjoint T ∘ₗ T = 0) ∧
    (LinearMap.adjoint T ∘ₗ T = 0 ↔ T ∘ₗ LinearMap.adjoint T = 0) := by
  -- Milestone 1: Combine the cyclic implications for T.
  have h_t_iff_adj : T = 0 ↔ LinearMap.adjoint T = 0 :=
    ⟨zero_to_adjoint_zero T, fun h => gram_zero_to_zero T (adjoint_zero_to_gram_zero T h)⟩
  have h_adj_iff_gram : LinearMap.adjoint T = 0 ↔ LinearMap.adjoint T ∘ₗ T = 0 :=
    ⟨adjoint_zero_to_gram_zero T, fun h => zero_to_adjoint_zero T (gram_zero_to_zero T h)⟩
  -- Milestone 2: Apply the equivalence to T* and use (T*)* = T to obtain TT* = 0.
  have h_adj_iff_ttstar : LinearMap.adjoint T = 0 ↔ T ∘ₗ LinearMap.adjoint T = 0 := by
    have h_inv : LinearMap.adjoint (LinearMap.adjoint T) = T := LinearMap.adjoint_adjoint T
    constructor
    · intro hAdj
      have h_sub := adjoint_zero_to_gram_zero (LinearMap.adjoint T)
        (zero_to_adjoint_zero (LinearMap.adjoint T) hAdj)
      simpa [h_inv] using h_sub
    · intro hTT
      have h_sub : LinearMap.adjoint (LinearMap.adjoint T) ∘ₗ LinearMap.adjoint T = 0 := by
        simpa [h_inv] using hTT
      exact gram_zero_to_zero (LinearMap.adjoint T) h_sub
  exact ⟨h_t_iff_adj, h_adj_iff_gram, h_adj_iff_gram.symm.trans h_adj_iff_ttstar⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies non-vacuity and non-degeneracy on `EuclideanSpace ℝ (Fin 2)`: the zero
operator satisfies all four vanishing conditions, whereas the identity operator
satisfies none of them.
-/
lemma zero_operator_equivalence_adjoint_gram_witness :
    ∃ (T_zero T_id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      T_zero = 0 ∧
      LinearMap.adjoint T_zero = 0 ∧
      LinearMap.adjoint T_zero ∘ₗ T_zero = 0 ∧
      T_zero ∘ₗ LinearMap.adjoint T_zero = 0 ∧
      T_id ≠ 0 := by
  refine ⟨0, LinearMap.id, rfl, ?_, ?_, ?_, ?_⟩
  · exact (zero_operator_equivalence_adjoint_gram (0 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 2))).1.mp rfl
  · simp
  · simp
  · intro h_id
    have h_eval := congrArg (fun f => f (EuclideanSpace.single 0 (1 : ℝ))) h_id
    simp at h_eval

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.zero_operator_equivalence_adjoint_gram' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zero_operator_equivalence_adjoint_gram

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.zero_operator_equivalence_adjoint_gram_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms zero_operator_equivalence_adjoint_gram_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1
