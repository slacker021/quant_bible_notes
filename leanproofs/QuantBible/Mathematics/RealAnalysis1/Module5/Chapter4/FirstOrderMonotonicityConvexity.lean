-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation / Chapter 4 - Curve Sketching and Differential Analysis
# Target: First-Order Monotonicity Characterization of Convexity (Propositions 1–2)
# Markdown Proof: [[Proof of First-Order Monotonicity Characterization of Convexity]]
# Signature Fidelity Note: An open interval $(a, b) \subset \mathbb{R}$ with
  $-\infty \le a < b \le +\infty$ is represented by `s : Set ℝ` with `hs_open : IsOpen s`
  and `hs_conv : Convex ℝ s`. Because `s` is open, `deriv f x` agrees with the
  within-domain derivative `derivWithin f s x` at every `x ∈ s`.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)
/--
Proposition 1 (Convexity iff Non-Decreasing First Derivative):
Let `s ⊆ ℝ` be an open convex set (an open interval `(a, b)` with `-∞ ≤ a < b ≤ +∞`)
and let `f : ℝ → ℝ` be differentiable on `s`.
Then `f` is convex on `s` if and only if `deriv f` is non-decreasing on `s`.
-/
theorem first_order_convex_iff_monotone_deriv
    (s : Set ℝ)
    (f : ℝ → ℝ)
    (hs_open : IsOpen s)
    (hs_conv : Convex ℝ s)
    (hf : DifferentiableOn ℝ f s) :
    ConvexOn ℝ s f ↔ MonotoneOn (deriv f) s := by
  constructor
  · intro hconv
    exact hconv.monotoneOn_deriv (fun x hx => (hf x hx).differentiableAt (hs_open.mem_nhds hx))
  · intro hmono
    refine convexOn_iff_slope_mono_adjacent.mpr ⟨hs_conv, ?_⟩
    intro x y z hx hz hxy hyz
    have hy : y ∈ s := hs_conv.ordConnected.out hx hz ⟨le_of_lt hxy, le_of_lt hyz⟩
    have hIcc₁ : Set.Icc x y ⊆ s := hs_conv.ordConnected.out hx hy
    have hIcc₂ : Set.Icc y z ⊆ s := hs_conv.ordConnected.out hy hz
    obtain ⟨c₁, hc₁, hslope₁⟩ := exists_deriv_eq_slope f hxy
      (hf.mono hIcc₁).continuousOn (hf.mono (Set.Ioo_subset_Icc_self.trans hIcc₁))
    obtain ⟨c₂, hc₂, hslope₂⟩ := exists_deriv_eq_slope f hyz
      (hf.mono hIcc₂).continuousOn (hf.mono (Set.Ioo_subset_Icc_self.trans hIcc₂))
    rw [← hslope₁, ← hslope₂]
    exact hmono (hIcc₁ (Set.Ioo_subset_Icc_self hc₁)) (hIcc₂ (Set.Ioo_subset_Icc_self hc₂))
      (le_of_lt (hc₁.2.trans hc₂.1))

/--
Proposition 2 (Strict Convexity iff Strictly Increasing First Derivative):
Let `s ⊆ ℝ` be an open convex set (an open interval `(a, b)` with `-∞ ≤ a < b ≤ +∞`)
and let `f : ℝ → ℝ` be differentiable on `s`.
Then `f` is strictly convex on `s` if and only if `deriv f` is strictly increasing on `s`.
-/
theorem first_order_strictConvex_iff_strictMono_deriv
    (s : Set ℝ)
    (f : ℝ → ℝ)
    (hs_open : IsOpen s)
    (hs_conv : Convex ℝ s)
    (hf : DifferentiableOn ℝ f s) :
    StrictConvexOn ℝ s f ↔ StrictMonoOn (deriv f) s := by
  constructor
  · intro hsconv x₁ hx₁ x₂ hx₂ hlt
    have hmono : MonotoneOn (deriv f) s :=
      hsconv.convexOn.monotoneOn_deriv
        (fun x hx => (hf x hx).differentiableAt (hs_open.mem_nhds hx))
    refine lt_of_le_of_ne (hmono hx₁ hx₂ (le_of_lt hlt)) ?_
    intro heq
    let C : ℝ := deriv f x₁
    have hIcc : Set.Icc x₁ x₂ ⊆ s := hs_conv.ordConnected.out hx₁ hx₂
    have hconst_deriv : ∀ x ∈ Set.Icc x₁ x₂, deriv f x = C := by
      intro x hx
      refine le_antisymm ?_ (hmono hx₁ (hIcc hx) hx.1)
      calc deriv f x ≤ deriv f x₂ := hmono (hIcc hx) hx₂ hx.2
        _ = C := heq.symm
    let m : ℝ := (x₁ + x₂) / 2
    have h₁m : x₁ < m := by dsimp [m]; linarith
    have hm₂ : m < x₂ := by dsimp [m]; linarith
    have hm_s : m ∈ s := hIcc ⟨le_of_lt h₁m, le_of_lt hm₂⟩
    have hslope₁ : (f m - f x₁) / (m - x₁) = C := by
      obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope f h₁m
        ((hf.mono (Set.Icc_subset_Icc_right (le_of_lt hm₂) |>.trans hIcc)).continuousOn)
        (hf.mono (fun y hy => hIcc ⟨le_of_lt hy.1, le_of_lt (hy.2.trans hm₂)⟩))
      rw [← hce, hconst_deriv c ⟨le_of_lt hc.1, le_of_lt (hc.2.trans hm₂)⟩]
    have hslope₂ : (f x₂ - f m) / (x₂ - m) = C := by
      obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope f hm₂
        ((hf.mono (Set.Icc_subset_Icc_left (le_of_lt h₁m) |>.trans hIcc)).continuousOn)
        (hf.mono (fun y hy => hIcc ⟨le_of_lt (h₁m.trans hy.1), le_of_lt hy.2⟩))
      rw [← hce, hconst_deriv c ⟨le_of_lt (h₁m.trans hc.1), le_of_lt hc.2⟩]
    have hmid_ineq : f ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) <
        (1 / 2 : ℝ) • f x₁ + (1 / 2 : ℝ) • f x₂ :=
      hsconv.2 hx₁ hx₂ (ne_of_lt hlt) (by norm_num) (by norm_num) (by norm_num)
    have hm_eq : (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂ = m := by
      dsimp [m]; ring
    rw [hm_eq] at hmid_ineq
    have hfm₁ : f m - f x₁ = C * (m - x₁) :=
      (div_eq_iff (ne_of_gt (sub_pos.mpr h₁m))).mp hslope₁
    have hfm₂ : f x₂ - f m = C * (x₂ - m) :=
      (div_eq_iff (ne_of_gt (sub_pos.mpr hm₂))).mp hslope₂
    dsimp [m] at hfm₁ hfm₂ hmid_ineq
    linarith
  · intro hstrict
    refine strictConvexOn_iff_slope_strict_mono_adjacent.mpr ⟨hs_conv, ?_⟩
    intro x y z hx hz hxy hyz
    have hy : y ∈ s := hs_conv.ordConnected.out hx hz ⟨le_of_lt hxy, le_of_lt hyz⟩
    have hIcc₁ : Set.Icc x y ⊆ s := hs_conv.ordConnected.out hx hy
    have hIcc₂ : Set.Icc y z ⊆ s := hs_conv.ordConnected.out hy hz
    obtain ⟨c₁, hc₁, hslope₁⟩ := exists_deriv_eq_slope f hxy
      (hf.mono hIcc₁).continuousOn (hf.mono (Set.Ioo_subset_Icc_self.trans hIcc₁))
    obtain ⟨c₂, hc₂, hslope₂⟩ := exists_deriv_eq_slope f hyz
      (hf.mono hIcc₂).continuousOn (hf.mono (Set.Ioo_subset_Icc_self.trans hIcc₂))
    rw [← hslope₁, ← hslope₂]
    exact hstrict (hIcc₁ (Set.Ioo_subset_Icc_self hc₁)) (hIcc₂ (Set.Ioo_subset_Icc_self hc₂))
      (hc₁.2.trans hc₂.1)

-- Zone 6: Non-Vacuity Witness (Constructive Proof of Active Premises)
/--
Non-vacuity witness showing that the hypotheses of Propositions 1 and 2 are simultaneously
satisfiable by `f(x) = x²` on the open convex interval `(0, 2)`.
-/
lemma first_order_convexity_witness :
    ∃ (s : Set ℝ) (f : ℝ → ℝ),
      IsOpen s ∧
      Convex ℝ s ∧
      DifferentiableOn ℝ f s ∧
      StrictMonoOn (deriv f) s ∧
      StrictConvexOn ℝ s f := by
  let s : Set ℝ := Set.Ioo (0 : ℝ) 2
  let f : ℝ → ℝ := fun x => x ^ 2
  have hs_open : IsOpen s := isOpen_Ioo
  have hs_conv : Convex ℝ s := convex_Ioo 0 2
  have hf : DifferentiableOn ℝ f s := (differentiable_pow 2).differentiableOn
  have hstrict : StrictMonoOn (deriv f) s := by
    intro x _ y _ hlt
    have hdx : deriv f x = 2 * x := by
      dsimp [f]; rw [(hasDerivAt_pow 2 x).deriv]; ring
    have hdy : deriv f y = 2 * y := by
      dsimp [f]; rw [(hasDerivAt_pow 2 y).deriv]; ring
    rw [hdx, hdy]
    linarith
  refine ⟨s, f, hs_open, hs_conv, hf, hstrict, ?_⟩
  exact (first_order_strictConvex_iff_strictMono_deriv s f hs_open hs_conv hf).mpr hstrict

-- Zone 7: Guarded Axiom Inspection (Every public theorem and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.first_order_convex_iff_monotone_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms first_order_convex_iff_monotone_deriv

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.first_order_strictConvex_iff_strictMono_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms first_order_strictConvex_iff_strictMono_deriv

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4.first_order_convexity_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms first_order_convexity_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter4
