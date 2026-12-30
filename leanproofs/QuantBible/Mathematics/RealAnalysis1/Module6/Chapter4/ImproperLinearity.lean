-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Monoid

/-!
# Volume: Real Analysis 1
# Chapter: Module 6 - Integration, Chapter 4
# Target: Theorem: Vector Space Linearity of Improper Integrals
# Markdown Proof: [[Proof of Vector Space Linearity of Improper Integrals]]
# Primary Source: Tao, T., *Analysis I*, 4th ed., 2022, Chapter 11 (ISBN: 978-981-19-7261-4);
  Bartle, R. G. and Sherbert, D. R., *Introduction to Real Analysis*, 4th ed., 2011,
  Chapter 7 (ISBN: 978-0-471-43331-6).
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1 using
  Mathlib's `intervalIntegral` with respect to Lebesgue measure `volume` on `ℝ`, and
  `Filter.Tendsto` for improper limits. Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4

open Filter MeasureTheory Topology

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
-- (No novel domain definitions required; canonical Mathlib types are used directly.)

-- Zone 4: Private Algebraic Helper Lemmas
/--
Expresses the linearity of the proper interval integral for an arbitrary linear combination
`α * f + β * g` on a compact interval `[u, v]` given interval integrability of `f` and `g`.
-/
private lemma proper_linear_combination
    (f g : ℝ → ℝ)
    (u v α β : ℝ)
    (hf : IntervalIntegrable f volume u v)
    (hg : IntervalIntegrable g volume u v) :
    (∫ x in u..v, (α * f x + β * g x)) =
      α * (∫ x in u..v, f x) + β * (∫ x in u..v, g x) := by
  have hf_smul : IntervalIntegrable (fun x => α * f x) volume u v := hf.const_mul α
  have hg_smul : IntervalIntegrable (fun x => β * g x) volume u v := hg.const_mul β
  calc
    (∫ x in u..v, (α * f x + β * g x))
        = (∫ x in u..v, α * f x) + (∫ x in u..v, β * g x) :=
          intervalIntegral.integral_add hf_smul hg_smul
    _ = α * (∫ x in u..v, f x) + β * (∫ x in u..v, g x) := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)
/--
Establishes vector space linearity for improper integrals of the first kind on `[a, ∞)`.
Given functions `f` and `g` that are interval-integrable on `[a, B]` for every `B ≥ a` and
whose improper integrals converge to `I_f` and `I_g`, the linear combination `α * f + β * g`
is interval-integrable on every `[a, B]` and its improper integral converges to
`α * I_f + β * I_g`.
-/
theorem improper_integral_linearity_atTop
    (f g : ℝ → ℝ)
    (a α β I_f I_g : ℝ)
    (hf_int : ∀ B : ℝ, a ≤ B → IntervalIntegrable f volume a B)
    (hg_int : ∀ B : ℝ, a ≤ B → IntervalIntegrable g volume a B)
    (hf_lim : Tendsto (fun B => ∫ x in a..B, f x) atTop (𝓝 I_f))
    (hg_lim : Tendsto (fun B => ∫ x in a..B, g x) atTop (𝓝 I_g)) :
    (∀ B : ℝ, a ≤ B → IntervalIntegrable (fun x => α * f x + β * g x) volume a B) ∧
      Tendsto (fun B => ∫ x in a..B, (α * f x + β * g x)) atTop (𝓝 (α * I_f + β * I_g)) := by
  -- Step 1: Interval integrability and finite-interval linearity on every `[a, B]`.
  have h_comb_int :
      ∀ B : ℝ, a ≤ B → IntervalIntegrable (fun x => α * f x + β * g x) volume a B := by
    intro B hB
    exact ((hf_int B hB).const_mul α).add ((hg_int B hB).const_mul β)
  -- Step 2: Accumulation functions agree eventually as `B → ∞`.
  have h_eq :
      (fun B => ∫ x in a..B, (α * f x + β * g x)) =ᶠ[atTop]
        (fun B => α * (∫ x in a..B, f x) + β * (∫ x in a..B, g x)) := by
    filter_upwards [eventually_ge_atTop a] with B hB
    exact proper_linear_combination f g a B α β (hf_int B hB) (hg_int B hB)
  -- Step 3: Pass to the limit as `B → ∞` via algebraic limit laws.
  have h_lin_lim :
      Tendsto (fun B => α * (∫ x in a..B, f x) + β * (∫ x in a..B, g x))
        atTop (𝓝 (α * I_f + β * I_g)) :=
    (hf_lim.const_mul α).add (hg_lim.const_mul β)
  exact ⟨h_comb_int, h_lin_lim.congr' h_eq.symm⟩

/--
Establishes vector space linearity for improper integrals of the second kind on `[a, b)`
with a right-endpoint singularity.
-/
theorem improper_integral_linearity_right_endpoint
    (f g : ℝ → ℝ)
    (a b α β I_f I_g : ℝ)
    (h_order : a < b)
    (hf_int : ∀ ε : ℝ, 0 < ε → ε < b - a → IntervalIntegrable f volume a (b - ε))
    (hg_int : ∀ ε : ℝ, 0 < ε → ε < b - a → IntervalIntegrable g volume a (b - ε))
    (hf_lim : Tendsto (fun ε => ∫ x in a..(b - ε), f x) (𝓝[>] 0) (𝓝 I_f))
    (hg_lim : Tendsto (fun ε => ∫ x in a..(b - ε), g x) (𝓝[>] 0) (𝓝 I_g)) :
    (∀ ε : ℝ, 0 < ε → ε < b - a →
        IntervalIntegrable (fun x => α * f x + β * g x) volume a (b - ε)) ∧
      Tendsto (fun ε => ∫ x in a..(b - ε), (α * f x + β * g x)) (𝓝[>] 0)
        (𝓝 (α * I_f + β * I_g)) := by
  have h_comb_int :
      ∀ ε : ℝ, 0 < ε → ε < b - a →
        IntervalIntegrable (fun x => α * f x + β * g x) volume a (b - ε) := by
    intro ε hε_pos hε_lt
    exact ((hf_int ε hε_pos hε_lt).const_mul α).add ((hg_int ε hε_pos hε_lt).const_mul β)
  have h_eq :
      (fun ε => ∫ x in a..(b - ε), (α * f x + β * g x)) =ᶠ[𝓝[>] 0]
        (fun ε => α * (∫ x in a..(b - ε), f x) + β * (∫ x in a..(b - ε), g x)) := by
    have h_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
    have h_lt : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < b - a :=
      nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr h_order))
    filter_upwards [h_pos, h_lt] with ε hε_pos hε_lt
    exact proper_linear_combination f g a (b - ε) α β
      (hf_int ε hε_pos hε_lt) (hg_int ε hε_pos hε_lt)
  have h_lin_lim :
      Tendsto (fun ε => α * (∫ x in a..(b - ε), f x) + β * (∫ x in a..(b - ε), g x))
        (𝓝[>] 0) (𝓝 (α * I_f + β * I_g)) :=
    (hf_lim.const_mul α).add (hg_lim.const_mul β)
  exact ⟨h_comb_int, h_lin_lim.congr' h_eq.symm⟩

/--
Establishes vector space linearity for bi-infinite improper integrals on `(-∞, ∞)` split
at an arbitrary node `c ∈ ℝ`.
-/
theorem improper_integral_linearity_biinfinite
    (f g : ℝ → ℝ)
    (c α β I_f_left I_f_right I_g_left I_g_right : ℝ)
    (hf_int_left : ∀ A : ℝ, A ≤ c → IntervalIntegrable f volume A c)
    (hg_int_left : ∀ A : ℝ, A ≤ c → IntervalIntegrable g volume A c)
    (hf_int_right : ∀ B : ℝ, c ≤ B → IntervalIntegrable f volume c B)
    (hg_int_right : ∀ B : ℝ, c ≤ B → IntervalIntegrable g volume c B)
    (hf_lim_left : Tendsto (fun A => ∫ x in A..c, f x) atBot (𝓝 I_f_left))
    (hg_lim_left : Tendsto (fun A => ∫ x in A..c, g x) atBot (𝓝 I_g_left))
    (hf_lim_right : Tendsto (fun B => ∫ x in c..B, f x) atTop (𝓝 I_f_right))
    (hg_lim_right : Tendsto (fun B => ∫ x in c..B, g x) atTop (𝓝 I_g_right)) :
    Tendsto (fun A => ∫ x in A..c, (α * f x + β * g x)) atBot
        (𝓝 (α * I_f_left + β * I_g_left)) ∧
      Tendsto (fun B => ∫ x in c..B, (α * f x + β * g x)) atTop
        (𝓝 (α * I_f_right + β * I_g_right)) ∧
      (α * I_f_left + β * I_g_left) + (α * I_f_right + β * I_g_right) =
        α * (I_f_left + I_f_right) + β * (I_g_left + I_g_right) := by
  have h_eq_left :
      (fun A => ∫ x in A..c, (α * f x + β * g x)) =ᶠ[atBot]
        (fun A => α * (∫ x in A..c, f x) + β * (∫ x in A..c, g x)) := by
    filter_upwards [eventually_le_atBot c] with A hA
    exact proper_linear_combination f g A c α β (hf_int_left A hA) (hg_int_left A hA)
  have h_left :
      Tendsto (fun A => ∫ x in A..c, (α * f x + β * g x)) atBot
        (𝓝 (α * I_f_left + β * I_g_left)) :=
    ((hf_lim_left.const_mul α).add (hg_lim_left.const_mul β)).congr' h_eq_left.symm
  have h_right :
      Tendsto (fun B => ∫ x in c..B, (α * f x + β * g x)) atTop
        (𝓝 (α * I_f_right + β * I_g_right)) :=
    (improper_integral_linearity_atTop f g c α β I_f_right I_g_right
      hf_int_right hg_int_right hf_lim_right hg_lim_right).2
  have h_sum :
      (α * I_f_left + β * I_g_left) + (α * I_f_right + β * I_g_right) =
        α * (I_f_left + I_f_right) + β * (I_g_left + I_g_right) := by ring
  exact ⟨h_left, h_right, h_sum⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `improper_integral_linearity_atTop` are jointly satisfiable
by the zero functions on `[0, ∞)` with non-zero scalars `α = 2` and `β = 3`.
-/
lemma improper_integral_linearity_atTop_witness :
    ∃ (f g : ℝ → ℝ) (a α β I_f I_g : ℝ),
      α ≠ 0 ∧ β ≠ 0 ∧
      (∀ B : ℝ, a ≤ B → IntervalIntegrable f volume a B) ∧
      (∀ B : ℝ, a ≤ B → IntervalIntegrable g volume a B) ∧
      Tendsto (fun B => ∫ x in a..B, f x) atTop (𝓝 I_f) ∧
      Tendsto (fun B => ∫ x in a..B, g x) atTop (𝓝 I_g) := by
  refine ⟨fun _ => 0, fun _ => 0, 0, 2, 3, 0, 0, by norm_num, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro B _; exact intervalIntegrable_const
  · intro B _; exact intervalIntegrable_const
  · simp
  · simp

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.improper_integral_linearity_atTop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms improper_integral_linearity_atTop

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.improper_integral_linearity_right_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms improper_integral_linearity_right_endpoint

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.improper_integral_linearity_biinfinite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms improper_integral_linearity_biinfinite

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.improper_integral_linearity_atTop_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms improper_integral_linearity_atTop_witness

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4
