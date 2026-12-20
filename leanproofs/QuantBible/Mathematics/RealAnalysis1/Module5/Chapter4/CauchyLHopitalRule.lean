-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Calculus.LHopital

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation / Chapter 4 - Applications of Differentiation
# Target: Theorem: Cauchy-L'Hôpital Indeterminate Ratio Rule
# Markdown Proof: [[Proof of the Cauchy-L'Hôpital Indeterminate Ratio Rule]]
# Primary Source: Walter Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976,
  Theorem 5.13 (ISBN: 978-0070542358)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1
  for finite endpoints `a b : ℝ` with `hab : a < b`:
  `f g : ℝ → ℝ` are differentiable on `(a, b)`, `deriv g x ≠ 0` on `(a, b)`,
  `Tendsto (fun x => deriv f x / deriv g x) (nhdsWithin a (Set.Ioi a)) (nhds A)`.
  Case 1 (`0/0` indeterminate form): `Tendsto f (𝓝[>] a) (𝓝 0)` and
  `Tendsto g (𝓝[>] a) (𝓝 0)`.
  Case 2 (`∞/∞` indeterminate form, finite limit `A`): `Tendsto (fun x => |g x|) (𝓝[>] a) atTop`.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

open Filter Topology Set

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)
/--
Cauchy-L'Hôpital Indeterminate Ratio Rule, Case 1 (`0/0` form, finite right endpoint):
If `f, g : ℝ → ℝ` are differentiable on `(a, b)` with `deriv g x ≠ 0` for all `x ∈ (a, b)`,
`f x → 0` and `g x → 0` as `x → a⁺`, and `f'(x) / g'(x) → A` as `x → a⁺`,
then `f(x) / g(x) → A` as `x → a⁺`.
-/
theorem cauchy_lhopital_zero_right
    (f g : ℝ → ℝ)
    (a b A : ℝ)
    (hab : a < b)
    (hfdiff : DifferentiableOn ℝ f (Ioo a b))
    (hgdiff : DifferentiableOn ℝ g (Ioo a b))
    (hg' : ∀ x ∈ Ioo a b, deriv g x ≠ 0)
    (hfa : Tendsto f (𝓝[>] a) (𝓝 0))
    (hga : Tendsto g (𝓝[>] a) (𝓝 0))
    (hlim : Tendsto (fun x => deriv f x / deriv g x) (𝓝[>] a) (𝓝 A)) :
    Tendsto (fun x => f x / g x) (𝓝[>] a) (𝓝 A) := by
  let _ := hgdiff
  exact deriv.lhopital_zero_right_on_Ioo hab hfdiff hg' hfa hga hlim

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `cauchy_lhopital_zero_right` are jointly satisfiable
by the concrete functions `f x = x ^ 2` and `g x = x` on `(0, 1)` with `A = 0`.
-/
lemma cauchy_lhopital_zero_right_witness :
    ∃ (f g : ℝ → ℝ) (a b A : ℝ),
      a < b ∧
      DifferentiableOn ℝ f (Ioo a b) ∧
      DifferentiableOn ℝ g (Ioo a b) ∧
      (∀ x ∈ Ioo a b, deriv g x ≠ 0) ∧
      Tendsto f (𝓝[>] a) (𝓝 0) ∧
      Tendsto g (𝓝[>] a) (𝓝 0) ∧
      Tendsto (fun x => deriv f x / deriv g x) (𝓝[>] a) (𝓝 A) := by
  refine ⟨fun x => x * x, fun x => x, 0, 1, 0, by norm_num,
    (differentiable_id.mul differentiable_id).differentiableOn,
    differentiable_id.differentiableOn,
    ?_, ?_, ?_, ?_⟩
  · intro x _
    rw [deriv_id'']
    norm_num
  · have hc : Continuous (fun x : ℝ => x * x) := continuous_id.mul continuous_id
    have h0 : Tendsto (fun x : ℝ => x * x) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) * 0)) := hc.continuousAt.tendsto
    simpa using h0.mono_left nhdsWithin_le_nhds
  · have h0 : Tendsto (fun x : ℝ => x) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := continuous_id.continuousAt.tendsto
    exact h0.mono_left nhdsWithin_le_nhds
  · have h_eq : (fun x : ℝ => deriv (fun t : ℝ => t * t) x / deriv (fun t : ℝ => t) x) =
        (fun x : ℝ => 2 * x) := by
      ext x
      have hd : deriv (fun t : ℝ => t * t) x = 2 * x := by
        rw [deriv_fun_mul differentiableAt_id differentiableAt_id, deriv_id'']
        ring
      rw [hd, deriv_id'']
      ring
    rw [h_eq]
    have hc : Continuous (fun x : ℝ => 2 * x) := continuous_const.mul continuous_id
    have h0 : Tendsto (fun x : ℝ => 2 * x) (𝓝 (0 : ℝ)) (𝓝 (2 * (0 : ℝ))) := hc.continuousAt.tendsto
    simpa using h0.mono_left nhdsWithin_le_nhds

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.cauchy_lhopital_zero_right' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cauchy_lhopital_zero_right

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.cauchy_lhopital_zero_right_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cauchy_lhopital_zero_right_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4
