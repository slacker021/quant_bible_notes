-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation, Chapter 1 - Differentiable Functions
# Target: Theorem: Tangent Line as the Unique Best Linear Approximation
# Markdown Proof: [[Proof of the Tangent Line Best Linear Approximation Property]]
# Primary Source: Tao, *Analysis I*, 4th ed., 2022, Chapter 10 (DOI: 10.1007/978-981-19-7261-4)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The open neighborhood assumption `E ⊆ ℝ` with `x₀ ∈ E` and `IsOpen E` is stated explicitly
  alongside `DifferentiableAt ℝ f x₀`. The contact-of-order-one condition is expressed using
  Mathlib's canonical `Asymptotics.IsLittleO` filter predicate along `𝓝 x₀`.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1

open Filter Topology Asymptotics

-- Zone 4: Private Algebraic Helper Lemmas
/--
Rewrites the affine approximation error with coefficients `(c₀, c₁)` into the
canonical `HasDerivAt` remainder form when `c₀ = f x₀`.
-/
private lemma affine_error_eq_deriv_remainder
    (f : ℝ → ℝ)
    (x₀ c₁ : ℝ) :
    (fun x => f x - (f x₀ + c₁ * (x - x₀))) =
      (fun x => f x - f x₀ - (x - x₀) * c₁) := by
  funext x
  ring

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that for a function `f : ℝ → ℝ` differentiable at `x₀` inside an
open neighborhood `E`, an affine approximation `L(x) = c₀ + c₁(x - x₀)` achieves
contact of order at least one with `f` at `x₀` if and only if `c₀ = f x₀` and
`c₁ = deriv f x₀`.
-/
theorem tangent_line_best_linear_approximation
    (E : Set ℝ)
    (x₀ : ℝ)
    (f : ℝ → ℝ)
    (h_open : IsOpen E)
    (h_mem : x₀ ∈ E)
    (h_diff : DifferentiableAt ℝ f x₀) :
    ∀ c₀ c₁ : ℝ,
      (fun x => f x - (c₀ + c₁ * (x - x₀))) =o[𝓝 x₀] (fun x => x - x₀) ↔
        c₀ = f x₀ ∧ c₁ = deriv f x₀ := by
  -- Milestone 0: Certify that `E` is a neighborhood of `x₀`.
  have _ : E ∈ 𝓝 x₀ := h_open.mem_nhds h_mem
  intro c₀ c₁
  constructor
  · -- Necessity: contact of order at least one uniquely forces `(c₀, c₁) = (f x₀, deriv f x₀)`.
    intro h_o
    -- Milestone 1: Show that the displacement `x - x₀` vanishes as `x → x₀`.
    have h_dx_zero : Tendsto (fun x => x - x₀) (𝓝 x₀) (𝓝 0) := by
      have h_sub : Tendsto (fun x : ℝ => x - x₀) (𝓝 x₀) (𝓝 (x₀ - x₀)) :=
        tendsto_id.sub tendsto_const_nhds
      simpa using h_sub
    -- Milestone 2: Deduce that `f x - L x → 0` as `x → x₀` from the little-o bound.
    have h_err_zero : Tendsto (fun x => f x - (c₀ + c₁ * (x - x₀))) (𝓝 x₀) (𝓝 0) :=
      h_o.tendsto_zero_of_tendsto h_dx_zero
    -- Milestone 3: Compute the same limit by continuity of `f` and the affine function `L`.
    have h_f_cont : Tendsto f (𝓝 x₀) (𝓝 (f x₀)) := h_diff.continuousAt.tendsto
    have h_L_cont : Tendsto (fun x => c₀ + c₁ * (x - x₀)) (𝓝 x₀) (𝓝 c₀) := by
      have h_lin : Tendsto (fun x : ℝ => c₀ + c₁ * (x - x₀)) (𝓝 x₀)
          (𝓝 (c₀ + c₁ * (x₀ - x₀))) :=
        tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_id.sub tendsto_const_nhds))
      simpa using h_lin
    have h_err_lim : Tendsto (fun x => f x - (c₀ + c₁ * (x - x₀))) (𝓝 x₀) (𝓝 (f x₀ - c₀)) :=
      h_f_cont.sub h_L_cont
    -- Milestone 4: Uniqueness of limits determines the constant coefficient `c₀ = f x₀`.
    have h_c0_sub : f x₀ - c₀ = 0 := tendsto_nhds_unique h_err_lim h_err_zero
    have h_c0 : c₀ = f x₀ := by linarith
    -- Milestone 5: Substitute `c₀ = f x₀` and invoke the little-o characterization of `HasDerivAt`.
    have h_o_c1 : (fun x => f x - f x₀ - (x - x₀) * c₁) =o[𝓝 x₀] (fun x => x - x₀) := by
      rw [← affine_error_eq_deriv_remainder f x₀ c₁]
      simpa [h_c0] using h_o
    have h_has_deriv : HasDerivAt f c₁ x₀ := by
      rw [hasDerivAt_iff_isLittleO]
      simpa [smul_eq_mul] using h_o_c1
    have h_c1 : c₁ = deriv f x₀ := h_has_deriv.deriv.symm
    exact ⟨h_c0, h_c1⟩
  · -- Sufficiency: the tangent line achieves contact of order at least one at `x₀`.
    rintro ⟨rfl, rfl⟩
    rw [affine_error_eq_deriv_remainder f x₀ (deriv f x₀)]
    have h_has_deriv : HasDerivAt f (deriv f x₀) x₀ := h_diff.hasDerivAt
    rw [hasDerivAt_iff_isLittleO] at h_has_deriv
    simpa [smul_eq_mul] using h_has_deriv

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `tangent_line_best_linear_approximation` are
jointly satisfiable by a non-constant differentiable function `f(x) = x²` on the
open interval `(-1, 1)` around `x₀ = 0`.
-/
lemma tangent_line_best_linear_approximation_witness :
    ∃ (E : Set ℝ) (x₀ : ℝ) (f : ℝ → ℝ),
      IsOpen E ∧
      x₀ ∈ E ∧
      DifferentiableAt ℝ f x₀ ∧
      E.Nonempty ∧
      (∃ t₁ ∈ E, ∃ t₂ ∈ E, f t₁ ≠ f t₂) := by
  refine ⟨Set.Ioo (-1 : ℝ) 1, 0, fun x => x, isOpen_Ioo, ?_, ?_, ?_, ?_⟩
  · exact ⟨by norm_num, by norm_num⟩
  · exact differentiableAt_id
  · exact ⟨0, by norm_num, by norm_num⟩
  · refine ⟨0, ⟨by norm_num, by norm_num⟩, (1 / 2 : ℝ), ⟨by norm_num, by norm_num⟩, ?_⟩
    norm_num

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.tangent_line_best_linear_approximation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tangent_line_best_linear_approximation

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1.tangent_line_best_linear_approximation_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tangent_line_best_linear_approximation_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter1
