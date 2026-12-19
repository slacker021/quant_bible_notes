-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.ArithmeticPropertiesOfLimits

/-!
# Volume: Real Analysis 1 — Module 3: Limits
# Chapter: Chapter 1 - Limit of a Sequence
# Target: Proposition: Arithmetic Properties of Series (Propositions 1–2)
# Markdown Proof: [[Proof of Arithmetic Properties of Series]]
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true
set_option linter.style.header false
set_option linter.style.longLine false

namespace QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1

-- Zone 3: Local Definitions

/-- The `N`-th partial sum `∑_{n=k}^N x_n` starting from index `k`. -/
def seriesPartialSum (x : ℕ → ℝ) (k N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc k N, x n

/-- A series `∑_{n=k}^∞ x_n` converges to `X` if its sequence of partial sums converges to `X`. -/
def SeriesConvergesTo (x : ℕ → ℝ) (k : ℕ) (X : ℝ) : Prop :=
  ConvergesTo (seriesPartialSum x k) X

-- Zone 5: Primary Target Theorems

section Proposition1

/--
Proposition 1 (Scalar Multiplication of Series):
If `∑_{n=k}^∞ x_n = X` and `c ∈ ℝ`, then `∑_{n=k}^∞ (c * x_n) = c * X`.
-/
theorem series_scalar_mul_converges
    (x : ℕ → ℝ)
    (k : ℕ)
    (X c : ℝ)
    (hx : SeriesConvergesTo x k X) :
    SeriesConvergesTo (fun n => c * x n) k (c * X) := by
  have h_eq : seriesPartialSum (fun n => c * x n) k = fun N => c * seriesPartialSum x k N := by
    funext N
    simp [seriesPartialSum, Finset.mul_sum]
  rw [SeriesConvergesTo, h_eq]
  exact part4_scalar_mul_converges (seriesPartialSum x k) X c hx

end Proposition1

section Proposition2

/--
Proposition 2a (Sum of Series):
If `∑_{n=k}^∞ x_n = X` and `∑_{n=k}^∞ y_n = Y`, then `∑_{n=k}^∞ (x_n + y_n) = X + Y`.
-/
theorem series_add_converges
    (x y : ℕ → ℝ)
    (k : ℕ)
    (X Y : ℝ)
    (hx : SeriesConvergesTo x k X)
    (hy : SeriesConvergesTo y k Y) :
    SeriesConvergesTo (fun n => x n + y n) k (X + Y) := by
  have h_eq : seriesPartialSum (fun n => x n + y n) k = fun N => seriesPartialSum x k N + seriesPartialSum y k N := by
    funext N
    simp [seriesPartialSum, Finset.sum_add_distrib]
  rw [SeriesConvergesTo, h_eq]
  exact part1_sum_converges (seriesPartialSum x k) (seriesPartialSum y k) X Y hx hy

/--
Proposition 2b (Difference of Series):
If `∑_{n=k}^∞ x_n = X` and `∑_{n=k}^∞ y_n = Y`, then `∑_{n=k}^∞ (x_n - y_n) = X - Y`.
-/
theorem series_sub_converges
    (x y : ℕ → ℝ)
    (k : ℕ)
    (X Y : ℝ)
    (hx : SeriesConvergesTo x k X)
    (hy : SeriesConvergesTo y k Y) :
    SeriesConvergesTo (fun n => x n - y n) k (X - Y) := by
  have hneg : SeriesConvergesTo (fun n => (-1 : ℝ) * y n) k ((-1 : ℝ) * Y) :=
    series_scalar_mul_converges y k Y (-1) hy
  have hsum := series_add_converges x (fun n => (-1 : ℝ) * y n) k X ((-1 : ℝ) * Y) hx hneg
  simpa [sub_eq_add_neg] using hsum

end Proposition2

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that the premises of Propositions 1–2 are jointly satisfiable by concrete
convergent series.
-/
lemma arithmetic_properties_of_series_witness :
    ∃ (x y : ℕ → ℝ) (k : ℕ) (X Y c : ℝ),
      SeriesConvergesTo x k X ∧
      SeriesConvergesTo y k Y ∧
      SeriesConvergesTo (fun n => c * x n) k (c * X) ∧
      SeriesConvergesTo (fun n => x n + y n) k (X + Y) ∧
      SeriesConvergesTo (fun n => x n - y n) k (X - Y) := by
  let x : ℕ → ℝ := fun _ => 0
  let y : ℕ → ℝ := fun _ => 0
  have hx : SeriesConvergesTo x 0 0 := by
    intro ε hε
    refine ⟨0, ?_⟩
    intro n _
    simpa [seriesPartialSum, x] using hε
  have hy : SeriesConvergesTo y 0 0 := hx
  refine ⟨x, y, 0, 0, 0, 2, hx, hy, ?_, ?_, ?_⟩
  · exact series_scalar_mul_converges x 0 0 2 hx
  · exact series_add_converges x y 0 0 0 hx hy
  · exact series_sub_converges x y 0 0 0 hx hy

-- Zone 7: Guarded Axiom Inspection

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.series_scalar_mul_converges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms series_scalar_mul_converges

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.series_add_converges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms series_add_converges

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.series_sub_converges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms series_sub_converges

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1.arithmetic_properties_of_series_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms arithmetic_properties_of_series_witness

end QuantBible.Mathematics.RealAnalysis1.Module3.Chapter1
