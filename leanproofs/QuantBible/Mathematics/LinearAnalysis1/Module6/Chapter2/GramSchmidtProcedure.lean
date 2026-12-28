-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 6 - Inner Product Spaces
# Chapter: Chapter 2
# Target: Theorem: Gram-Schmidt Procedure
# Markdown Proof: [[Proof of the Gram-Schmidt Procedure]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Theorem 6.32
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]` captures `𝔽 ∈ {ℝ, ℂ}`,
  and `[NormedAddCommGroup V] [InnerProductSpace 𝕜 V]` captures an arbitrary
  (not necessarily finite-dimensional) inner product space over `𝔽` with induced norm.
  Note that Mathlib's `gramSchmidt 𝕜 v` and `gramSchmidtNormed 𝕜 v` use Mathlib's
  conjugate-linear-in-first-slot inner product convention `⟪u, w⟫_𝕜`, which matches
  the orthogonal projection formula `((⟪f_j, v_k⟫_𝕜 / ‖f_j‖²) • f_j)`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2

open scoped InnerProductSpace

-- Zone 4: Private Algebraic Helper Lemmas
/--
Establishes that for any index `i : Fin m`, the span of the initial segment
`v_0, ..., v_i` equals the span of the normalized Gram-Schmidt vectors
`e_0, ..., e_i`.
-/
private lemma gram_schmidt_prefix_span
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {m : ℕ}
    (v : Fin m → V)
    (i : Fin m) :
    Submodule.span 𝕜 (v '' Set.Iic i) =
      Submodule.span 𝕜 (InnerProductSpace.gramSchmidtNormed 𝕜 v '' Set.Iic i) := by
  calc
    Submodule.span 𝕜 (v '' Set.Iic i)
        = Submodule.span 𝕜 (InnerProductSpace.gramSchmidt 𝕜 v '' Set.Iic i) :=
          (InnerProductSpace.span_gramSchmidt_Iic (𝕜 := 𝕜) v i).symm
    _ = Submodule.span 𝕜 (InnerProductSpace.gramSchmidtNormed 𝕜 v '' Set.Iic i) :=
          (InnerProductSpace.span_gramSchmidtNormed (𝕜 := 𝕜) v (Set.Iic i)).symm

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes the Gram-Schmidt orthogonalization theorem for any finite linearly
independent list `v : Fin m → V` in an arbitrary inner product space `V` over
`𝕜 ∈ {ℝ, ℂ}`:
1. The unnormalized Gram-Schmidt vectors `f := gramSchmidt 𝕜 v` are all nonzero.
2. The normalized Gram-Schmidt vectors `e := gramSchmidtNormed 𝕜 v` form an
   orthonormal list.
3. For every prefix index `i : Fin m`, `span(v_0, ..., v_i) = span(e_0, ..., e_i)`.
The boundary case `m = 0` holds vacuously since `Fin 0` is empty.
-/
theorem gram_schmidt_procedure
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    (m : ℕ)
    (v : Fin m → V)
    (h_lin : LinearIndependent 𝕜 v) :
    (∀ i : Fin m, InnerProductSpace.gramSchmidt 𝕜 v i ≠ 0) ∧
    Orthonormal 𝕜 (InnerProductSpace.gramSchmidtNormed 𝕜 v) ∧
    (∀ i : Fin m,
      Submodule.span 𝕜 (v '' Set.Iic i) =
        Submodule.span 𝕜 (InnerProductSpace.gramSchmidtNormed 𝕜 v '' Set.Iic i)) := by
  -- Milestone 1: Non-vanishing of every unnormalized Gram-Schmidt vector `f_i`.
  have h_nonzero : ∀ i : Fin m, InnerProductSpace.gramSchmidt 𝕜 v i ≠ 0 := by
    intro i
    exact InnerProductSpace.gramSchmidt_ne_zero i h_lin
  -- Milestone 2: Orthonormality of the normalized Gram-Schmidt list `e`.
  have h_ortho : Orthonormal 𝕜 (InnerProductSpace.gramSchmidtNormed 𝕜 v) := by
    exact InnerProductSpace.gramSchmidtNormed_orthonormal h_lin
  -- Milestone 3: Equality of prefix spans for every `i : Fin m`.
  have h_span : ∀ i : Fin m,
      Submodule.span 𝕜 (v '' Set.Iic i) =
        Submodule.span 𝕜 (InnerProductSpace.gramSchmidtNormed 𝕜 v '' Set.Iic i) := by
    intro i
    exact gram_schmidt_prefix_span v i
  exact ⟨h_nonzero, h_ortho, h_span⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `gram_schmidt_procedure` are jointly satisfiable
by the explicit non-degenerate list `v₁ = (1, 0), v₂ = (1, 1)` in `ℝ²`.
-/
lemma gram_schmidt_procedure_witness :
    ∃ (v : Fin 2 → EuclideanSpace ℝ (Fin 2)),
      LinearIndependent ℝ v ∧
      Nonempty (Fin 2) ∧
      v 0 ≠ v 1 := by
  let e0 : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
  let e1 : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 1]
  let v : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![e0, e1]
  have h_lin : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 : g 0 + g 1 = 0 := by
      have := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) hg
      simpa [v, e0, e1, Fin.sum_univ_two] using this
    have h1 : g 1 = 0 := by
      have := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) hg
      simpa [v, e0, e1, Fin.sum_univ_two] using this
    intro i
    fin_cases i
    · dsimp; linarith
    · exact h1
  have h_ne : v 0 ≠ v 1 := by
    intro h_eq
    have h1 := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h_eq
    norm_num [v, e0, e1] at h1
  exact ⟨v, h_lin, ⟨0⟩, h_ne⟩

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.gram_schmidt_procedure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gram_schmidt_procedure

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2.gram_schmidt_procedure_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gram_schmidt_procedure_witness

end QuantBible.Mathematics.LinearAnalysis1.Module6.Chapter2
