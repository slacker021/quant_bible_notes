-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic.NormNum

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7 - Operators on Inner Product Spaces, Chapter 4
# Target: Theorem: Group Structure of the Unitary Group
# Markdown Proof: [[Proof of Group Structure of the Unitary Group]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Ch. 7
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field `𝕜` with `[RCLike 𝕜]` captures `ℝ` and `ℂ`. The space `V` carries
  `[NormedAddCommGroup V]`, `[InnerProductSpace 𝕜 V]`, and `[FiniteDimensional 𝕜 V]`.
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]`, `[NormedAddCommGroup V]`,
  `[InnerProductSpace 𝕜 V]`, `[FiniteDimensional 𝕜 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module7.Chapter4

-- Zone 3: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)

/--
Establishes that the set of unitary linear operators on a finite-dimensional inner product space
over `ℝ` or `ℂ` satisfies the four group axioms under operator composition: existence of the
identity element `1`, closure under composition, associativity, and existence of two-sided
inverses given by the adjoint.
-/
theorem group_structure_of_the_unitary_group
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V] :
    let U : Set (V →ₗ[𝕜] V) :=
      {S | LinearMap.adjoint S * S = 1 ∧ S * LinearMap.adjoint S = 1}
    -- 1. Identity element
    (1 : V →ₗ[𝕜] V) ∈ U ∧
    (∀ S ∈ U, S * 1 = S ∧ 1 * S = S) ∧
    -- 2. Closure under composition
    (∀ S ∈ U, ∀ T ∈ U, S * T ∈ U) ∧
    -- 3. Associativity
    (∀ R ∈ U, ∀ S ∈ U, ∀ T ∈ U, (R * S) * T = R * (S * T)) ∧
    -- 4. Existence of inverses
    (∀ S ∈ U, LinearMap.adjoint S ∈ U ∧
      S * LinearMap.adjoint S = 1 ∧ LinearMap.adjoint S * S = 1) := by
  intro U
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- Milestone 1: The identity operator satisfies 1* = 1, hence 1* 1 = 1 and 1 1* = 1.
    have h_adj_one : LinearMap.adjoint (1 : V →ₗ[𝕜] V) = 1 :=
      LinearMap.adjoint_id
    refine ⟨?_, ?_⟩
    · calc
        LinearMap.adjoint (1 : V →ₗ[𝕜] V) * 1 = 1 * 1 := by rw [h_adj_one]
        _ = 1 := mul_one 1
    · calc
        (1 : V →ₗ[𝕜] V) * LinearMap.adjoint 1 = 1 * 1 := by rw [h_adj_one]
        _ = 1 := mul_one 1
  · -- Milestone 1b: Right and left identity laws in L(V).
    intro S _hS
    exact ⟨mul_one S, one_mul S⟩
  · -- Milestone 2: Closure under composition using (ST)* = T* S*.
    intro S hS T hT
    have h_adj_mul : LinearMap.adjoint (S * T) = LinearMap.adjoint T * LinearMap.adjoint S :=
      LinearMap.adjoint_comp S T
    refine ⟨?_, ?_⟩
    · calc
        LinearMap.adjoint (S * T) * (S * T)
            = (LinearMap.adjoint T * LinearMap.adjoint S) * (S * T) := by rw [h_adj_mul]
        _ = LinearMap.adjoint T * (LinearMap.adjoint S * S) * T := by
            simp only [mul_assoc]
        _ = LinearMap.adjoint T * 1 * T := by rw [hS.1]
        _ = LinearMap.adjoint T * T := by rw [mul_one]
        _ = 1 := hT.1
    · calc
        (S * T) * LinearMap.adjoint (S * T)
            = (S * T) * (LinearMap.adjoint T * LinearMap.adjoint S) := by rw [h_adj_mul]
        _ = S * (T * LinearMap.adjoint T) * LinearMap.adjoint S := by
            simp only [mul_assoc]
        _ = S * 1 * LinearMap.adjoint S := by rw [hT.2]
        _ = S * LinearMap.adjoint S := by rw [mul_one]
        _ = 1 := hS.2
  · -- Milestone 3: Associativity of linear operator composition.
    intro R _hR S _hS T _hT
    exact mul_assoc R S T
  · -- Milestone 4: Existence of inverses via S⁻¹ = S*.
    intro S hS
    have h_adj_adj : LinearMap.adjoint (LinearMap.adjoint S) = S :=
      LinearMap.adjoint_adjoint S
    refine ⟨⟨?_, ?_⟩, hS.2, hS.1⟩
    · calc
        LinearMap.adjoint (LinearMap.adjoint S) * LinearMap.adjoint S
            = S * LinearMap.adjoint S := by rw [h_adj_adj]
        _ = 1 := hS.2
    · calc
        LinearMap.adjoint S * LinearMap.adjoint (LinearMap.adjoint S)
            = LinearMap.adjoint S * S := by rw [h_adj_adj]
        _ = 1 := hS.1

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that the unitary group on `ℝ²` with the Euclidean inner product is nonempty and
nontrivial: it contains both the identity operator and the 90-degree rotation
`S(x₁, x₂) = (-x₂, x₁)`, which is distinct from the identity.
-/
lemma group_structure_of_the_unitary_group_witness :
    let V := EuclideanSpace ℝ (Fin 2)
    let U : Set (V →ₗ[ℝ] V) :=
      {S | LinearMap.adjoint S * S = 1 ∧ S * LinearMap.adjoint S = 1}
    U.Nonempty ∧ ∃ S ∈ U, S ≠ 1 := by
  intro V U
  -- Define the 90-degree rotation S(x₀, x₁) = (-x₁, x₀) and its inverse S_inv(x₀, x₁) = (x₁, -x₀).
  let S : V →ₗ[ℝ] V :=
    { toFun := fun x => WithLp.toLp 2 ![-(x.ofLp 1), x.ofLp 0]
      map_add' := by
        intro x y
        ext i
        fin_cases i
        · change -(x.ofLp 1 + y.ofLp 1) = -x.ofLp 1 + -y.ofLp 1; ring
        · change x.ofLp 0 + y.ofLp 0 = x.ofLp 0 + y.ofLp 0; rfl
      map_smul' := by
        intro c x
        ext i
        fin_cases i
        · change -(c * x.ofLp 1) = c * -x.ofLp 1; ring
        · change c * x.ofLp 0 = c * x.ofLp 0; rfl }
  let S_inv : V →ₗ[ℝ] V :=
    { toFun := fun x => WithLp.toLp 2 ![x.ofLp 1, -(x.ofLp 0)]
      map_add' := by
        intro x y
        ext i
        fin_cases i
        · change x.ofLp 1 + y.ofLp 1 = x.ofLp 1 + y.ofLp 1; rfl
        · change -(x.ofLp 0 + y.ofLp 0) = -x.ofLp 0 + -y.ofLp 0; ring
      map_smul' := by
        intro c x
        ext i
        fin_cases i
        · change c * x.ofLp 1 = c * x.ofLp 1; rfl
        · change -(c * x.ofLp 0) = c * -x.ofLp 0; ring }
  -- Verify that S* = S_inv using the Euclidean inner product.
  have h_adj : LinearMap.adjoint S = S_inv := by
    apply LinearMap.ext
    intro x
    apply ext_inner_left ℝ
    intro y
    rw [LinearMap.adjoint_inner_right]
    simp only [S, S_inv, LinearMap.coe_mk, AddHom.coe_mk]
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Fin.sum_univ_two, star_trivial,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    ring
  have h_left : S_inv * S = 1 := by
    ext x i
    fin_cases i <;> simp [S, S_inv]
  have h_right : S * S_inv = 1 := by
    ext x i
    fin_cases i <;> simp [S, S_inv]
  have hS_mem : S ∈ U := ⟨by rw [h_adj]; exact h_left, by rw [h_adj]; exact h_right⟩
  have hS_ne_one : S ≠ 1 := by
    intro h_eq
    have h_val := congrArg (fun (T : V →ₗ[ℝ] V) => (T (WithLp.toLp 2 ![1, 0])).ofLp 0) h_eq
    simp [S] at h_val
  exact ⟨⟨S, hS_mem⟩, ⟨S, hS_mem, hS_ne_one⟩⟩

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.LinearAnalysis1.Module7.Chapter4.group_structure_of_the_unitary_group' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms group_structure_of_the_unitary_group

/--
info: 'QuantBible.LinearAnalysis1.Module7.Chapter4.group_structure_of_the_unitary_group_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms group_structure_of_the_unitary_group_witness

end QuantBible.LinearAnalysis1.Module7.Chapter4
