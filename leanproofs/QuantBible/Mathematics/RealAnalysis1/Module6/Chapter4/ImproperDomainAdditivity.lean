import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Order.Basic
import QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2.IntervalAdditivity

/-!
# Volume: Real Analysis 1
# Chapter: Module 6 - Integration, Chapter 4
# Target: Theorem: Domain Additivity for Improper Integrals
# Markdown Proof: [[Proof of Domain Additivity for Improper Integrals]]
# Primary Source: Walter Rudin, *Principles of Mathematical Analysis*, 3rd ed., 1976,
  Chapter 6 (ISBN: 978-0070542358)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Local Riemann integrability on compact intervals is expressed using Mathlib's
  canonical `IntervalIntegrable f MeasureTheory.volume a b`, definite integrals
  use `∫ x in a..b, f x`, and improper integral convergence uses `Filter.Tendsto`
  along `Filter.atTop` or `Filter.atBot` to `nhds I`.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4

open Filter MeasureTheory Topology
open QuantBible.Mathematics.RealAnalysis1.Module6.Chapter2

-- Zone 4: Private Algebraic Helper Lemmas
/--
Establishes the finite-interval splitting identity for all `B ≥ c` when `a < c`
and `f` is interval-integrable on `[a, B]` for every `B ≥ a`.
-/
private lemma finite_split_additivity
    (f : ℝ → ℝ)
    (a c B : ℝ)
    (h_ac : a < c)
    (h_cB : c ≤ B)
    (h_int : ∀ B' : ℝ, a ≤ B' → IntervalIntegrable f volume a B') :
    (∫ x in a..B, f x) = (∫ x in a..c, f x) + (∫ x in c..B, f x) := by
  by_cases h_eq : c = B
  · subst h_eq
    simp
  · have h_lt : c < B := lt_of_le_of_ne h_cB h_eq
    have h_aB : a ≤ B := le_trans (le_of_lt h_ac) h_cB
    exact interval_additivity f a B c h_ac h_lt (h_int B h_aB)

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that if `f` is interval-integrable on `[a, B]` for all `B ≥ a` and
the improper integral over `[a, ∞)` converges to `I_a`, then the improper
integral over `[c, ∞)` converges to `I_a - ∫ x in a..c, f x` for any `c > a`.
-/
theorem improper_domain_additivity_tail_value
    (f : ℝ → ℝ)
    (a c I_a : ℝ)
    (h_ac : a < c)
    (h_int : ∀ B : ℝ, a ≤ B → IntervalIntegrable f volume a B)
    (h_lim : Tendsto (fun B => ∫ x in a..B, f x) atTop (𝓝 I_a)) :
    Tendsto (fun B => ∫ x in c..B, f x) atTop (𝓝 (I_a - ∫ x in a..c, f x)) := by
  -- Milestone 1: Rewrite the tail accumulation function via finite additivity for `B ≥ c`.
  have h_eq :
      (fun B => ∫ x in c..B, f x) =ᶠ[atTop]
        (fun B => (∫ x in a..B, f x) - ∫ x in a..c, f x) := by
    filter_upwards [eventually_ge_atTop c] with B h_cB
    have h_split := finite_split_additivity f a c B h_ac h_cB h_int
    linarith
  -- Milestone 2: Apply the difference rule for limits to the constant offset `∫ x in a..c, f x`.
  have h_sub :
      Tendsto (fun B => (∫ x in a..B, f x) - ∫ x in a..c, f x) atTop
        (𝓝 (I_a - ∫ x in a..c, f x)) :=
    h_lim.sub tendsto_const_nhds
  exact h_sub.congr' h_eq.symm

/--
Establishes that if `f` is interval-integrable on `[a, B]` for all `B ≥ a` and
the improper integral over `[c, ∞)` converges to `I_c`, then the improper
integral over `[a, ∞)` converges to `(∫ x in a..c, f x) + I_c` for any `c > a`.
-/
theorem improper_domain_additivity_value
    (f : ℝ → ℝ)
    (a c I_c : ℝ)
    (h_ac : a < c)
    (h_int : ∀ B : ℝ, a ≤ B → IntervalIntegrable f volume a B)
    (h_lim : Tendsto (fun B => ∫ x in c..B, f x) atTop (𝓝 I_c)) :
    Tendsto (fun B => ∫ x in a..B, f x) atTop (𝓝 ((∫ x in a..c, f x) + I_c)) := by
  -- Milestone 1: Rewrite the full accumulation function via finite additivity for `B ≥ c`.
  have h_eq :
      (fun B => ∫ x in a..B, f x) =ᶠ[atTop]
        (fun B => (∫ x in a..c, f x) + ∫ x in c..B, f x) := by
    filter_upwards [eventually_ge_atTop c] with B h_cB
    exact finite_split_additivity f a c B h_ac h_cB h_int
  -- Milestone 2: Apply the sum rule for limits to the constant offset `∫ x in a..c, f x`.
  have h_add :
      Tendsto (fun B => (∫ x in a..c, f x) + ∫ x in c..B, f x) atTop
        (𝓝 ((∫ x in a..c, f x) + I_c)) :=
    tendsto_const_nhds.add h_lim
  exact h_add.congr' h_eq.symm

/--
Establishes the bidirectional equivalence of convergence for improper integrals
over `[a, ∞)` and `[c, ∞)` when `a < c` and `f` is interval-integrable on
every compact interval `[a, B]` with `B ≥ a`.
-/
theorem improper_domain_additivity_iff
    (f : ℝ → ℝ)
    (a c : ℝ)
    (h_ac : a < c)
    (h_int : ∀ B : ℝ, a ≤ B → IntervalIntegrable f volume a B) :
    (∃ I_a : ℝ, Tendsto (fun B => ∫ x in a..B, f x) atTop (𝓝 I_a)) ↔
      (∃ I_c : ℝ, Tendsto (fun B => ∫ x in c..B, f x) atTop (𝓝 I_c)) := by
  constructor
  · rintro ⟨I_a, h_lim⟩
    exact ⟨I_a - ∫ x in a..c, f x,
      improper_domain_additivity_tail_value f a c I_a h_ac h_int h_lim⟩
  · rintro ⟨I_c, h_lim⟩
    exact ⟨(∫ x in a..c, f x) + I_c,
      improper_domain_additivity_value f a c I_c h_ac h_int h_lim⟩

/--
Establishes node invariance for doubly infinite improper integrals: for
`c₁ < c₂`, if `f` is interval-integrable on every compact interval `[A, B]`,
`∫ x in A..c₁, f x → L₁` as `A → -∞`, and `∫ x in c₂..B, f x → R₂` as
`B → ∞`, then both split branches at the opposite node converge and yield the
same total value.
-/
theorem doubly_infinite_node_invariance
    (f : ℝ → ℝ)
    (c₁ c₂ L₁ R₂ : ℝ)
    (h_order : c₁ < c₂)
    (h_int : ∀ A B : ℝ, A ≤ B → IntervalIntegrable f volume A B)
    (h_left : Tendsto (fun A => ∫ x in A..c₁, f x) atBot (𝓝 L₁))
    (h_right : Tendsto (fun B => ∫ x in c₂..B, f x) atTop (𝓝 R₂)) :
    Tendsto (fun A => ∫ x in A..c₂, f x) atBot (𝓝 (L₁ + ∫ x in c₁..c₂, f x)) ∧
      Tendsto (fun B => ∫ x in c₁..B, f x) atTop (𝓝 ((∫ x in c₁..c₂, f x) + R₂)) ∧
      (L₁ + ∫ x in c₁..c₂, f x) + R₂ = L₁ + ((∫ x in c₁..c₂, f x) + R₂) := by
  -- Milestone 1: Left branch shifts from `c₁` to `c₂` as `A → -∞`.
  have h_left_eq :
      (fun A => ∫ x in A..c₂, f x) =ᶠ[atBot]
        (fun A => (∫ x in A..c₁, f x) + ∫ x in c₁..c₂, f x) := by
    filter_upwards [eventually_lt_atBot c₁] with A h_Ac₁
    exact interval_additivity f A c₂ c₁ h_Ac₁ h_order
      (h_int A c₂ (le_trans (le_of_lt h_Ac₁) (le_of_lt h_order)))
  have h_left_c₂ :
      Tendsto (fun A => ∫ x in A..c₂, f x) atBot (𝓝 (L₁ + ∫ x in c₁..c₂, f x)) :=
    (h_left.add tendsto_const_nhds).congr' h_left_eq.symm
  -- Milestone 2: Right branch shifts from `c₂` to `c₁` as `B → ∞`.
  have h_right_c₁ :
      Tendsto (fun B => ∫ x in c₁..B, f x) atTop (𝓝 ((∫ x in c₁..c₂, f x) + R₂)) :=
    improper_domain_additivity_value f c₁ c₂ R₂ h_order
      (fun B h_c₁B => h_int c₁ B h_c₁B) h_right
  -- Milestone 3: Total sum is invariant by associativity of real addition.
  have h_sum_eq :
      (L₁ + ∫ x in c₁..c₂, f x) + R₂ = L₁ + ((∫ x in c₁..c₂, f x) + R₂) := by
    ring
  exact ⟨h_left_c₂, h_right_c₁, h_sum_eq⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `improper_domain_additivity_iff` are jointly
satisfiable by the zero function on `[0, ∞)` with intermediate node `c = 1`.
-/
lemma improper_domain_additivity_witness :
    ∃ (f : ℝ → ℝ) (a c : ℝ),
      a < c ∧
      (∀ B : ℝ, a ≤ B → IntervalIntegrable f volume a B) ∧
      (∃ I_a : ℝ, Tendsto (fun B => ∫ x in a..B, f x) atTop (𝓝 I_a)) := by
  refine ⟨fun _ => 0, 0, 1, by norm_num, ?_, ?_⟩
  · intro B _
    exact intervalIntegrable_const
  · refine ⟨0, ?_⟩
    simp

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.improper_domain_additivity_tail_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms improper_domain_additivity_tail_value

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.improper_domain_additivity_value' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms improper_domain_additivity_value

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.improper_domain_additivity_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms improper_domain_additivity_iff

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.doubly_infinite_node_invariance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms doubly_infinite_node_invariance

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4.improper_domain_additivity_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms improper_domain_additivity_witness

end QuantBible.Mathematics.RealAnalysis1.Module6.Chapter4
