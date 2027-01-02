-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Volume: Real Analysis 1
# Chapter: Module 7, Chapter 1 (Multivariate Functions, Limits, and Continuity)
# Target: Proposition: Metric Axioms and Coordinate Equivalence of the Euclidean Distance
# Markdown Proof: [[Proof of the Metric Axioms and Coordinate Equivalence of the Euclidean
  Distance]]
# Primary Source: Tao, *Analysis II*, or standard multivariate real analysis
  (Euclidean metric on `ℝ^m`).
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1 using
  `EuclideanSpace ℝ (Fin m)` and its canonical Euclidean metric `dist`.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1

-- Zone 4: Private Algebraic Helper Lemmas
/--
Expresses the canonical Euclidean distance on `EuclideanSpace ℝ (Fin m)` as the
principal square root of the sum of squared coordinate differences.
-/
private lemma dist_eq_sqrt_sum_sq {m : ℕ}
    (x₁ x₂ : EuclideanSpace ℝ (Fin m)) :
    dist x₁ x₂ = Real.sqrt (∑ i : Fin m, (x₁ i - x₂ i) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Real.dist_eq, sq_abs]

-- Zone 5: Primary Target Theorem
/--
Establishes the four metric axioms (non-negativity, identity of indiscernibles,
symmetry, and the triangle inequality) for the Euclidean distance on
`EuclideanSpace ℝ (Fin m)` with `1 ≤ m`.
-/
theorem euclidean_metric_axioms
    (m : ℕ)
    (hm : 1 ≤ m)
    (x₁ x₂ x₃ : EuclideanSpace ℝ (Fin m)) :
    0 ≤ dist x₁ x₂ ∧
    (dist x₁ x₂ = 0 ↔ x₁ = x₂) ∧
    dist x₁ x₂ = dist x₂ x₁ ∧
    dist x₁ x₃ ≤ dist x₁ x₂ + dist x₂ x₃ := by
  have _ : 1 ≤ m := hm
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Non-negativity
    rw [dist_eq_sqrt_sum_sq]
    exact Real.sqrt_nonneg _
  · -- Identity of indiscernibles
    exact dist_eq_zero
  · -- Symmetry
    exact dist_comm x₁ x₂
  · -- Triangle inequality
    exact dist_triangle x₁ x₂ x₃

/--
Establishes the coordinate equivalence bounds for the Euclidean distance on
`EuclideanSpace ℝ (Fin m)` with `1 ≤ m`: every coordinate difference is bounded
above by the Euclidean distance, which in turn is bounded above by `√m` times
the maximum absolute coordinate difference.
-/
theorem euclidean_coord_equiv
    (m : ℕ)
    (hm : 1 ≤ m)
    (x₁ x₂ : EuclideanSpace ℝ (Fin m))
    (i : Fin m) :
    let hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨i, Finset.mem_univ i⟩
    |x₁ i - x₂ i| ≤ dist x₁ x₂ ∧
    dist x₁ x₂ ≤ Real.sqrt (m : ℝ) * Finset.univ.sup' hne (fun j => |x₁ j - x₂ j|) := by
  intro hne
  have _ : 1 ≤ m := hm
  set M : ℝ := Finset.univ.sup' hne (fun j => |x₁ j - x₂ j|)
  have hM_nonneg : 0 ≤ M := by
    exact le_trans (abs_nonneg (x₁ i - x₂ i))
      (Finset.le_sup' (f := fun j => |x₁ j - x₂ j|) (Finset.mem_univ i))
  constructor
  · -- Lower bound: |x₁ i - x₂ i| ≤ dist x₁ x₂
    have h_sq_le : (x₁ i - x₂ i) ^ 2 ≤ ∑ j : Fin m, (x₁ j - x₂ j) ^ 2 := by
      exact Finset.single_le_sum (fun j _ => sq_nonneg (x₁ j - x₂ j)) (Finset.mem_univ i)
    calc
      |x₁ i - x₂ i| = Real.sqrt ((x₁ i - x₂ i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (∑ j : Fin m, (x₁ j - x₂ j) ^ 2) := Real.sqrt_le_sqrt h_sq_le
      _ = dist x₁ x₂ := (dist_eq_sqrt_sum_sq x₁ x₂).symm
  · -- Upper bound: dist x₁ x₂ ≤ √m * M
    have h_sum_le : ∑ j : Fin m, (x₁ j - x₂ j) ^ 2 ≤ (m : ℝ) * M ^ 2 := by
      calc
        ∑ j : Fin m, (x₁ j - x₂ j) ^ 2
            ≤ ∑ _j : Fin m, M ^ 2 := by
              refine Finset.sum_le_sum ?_
              intro j _
              have hj : |x₁ j - x₂ j| ≤ M :=
                Finset.le_sup' (f := fun k => |x₁ k - x₂ k|) (Finset.mem_univ j)
              have : |x₁ j - x₂ j| ^ 2 ≤ M ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) hj 2
              simpa [sq_abs] using this
        _ = (m : ℝ) * M ^ 2 := by
              simp [Finset.sum_const, Fintype.card_fin]
    have hm_nonneg : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    calc
      dist x₁ x₂ = Real.sqrt (∑ j : Fin m, (x₁ j - x₂ j) ^ 2) := dist_eq_sqrt_sum_sq x₁ x₂
      _ ≤ Real.sqrt ((m : ℝ) * M ^ 2) := Real.sqrt_le_sqrt h_sum_le
      _ = Real.sqrt (m : ℝ) * Real.sqrt (M ^ 2) := Real.sqrt_mul hm_nonneg (M ^ 2)
      _ = Real.sqrt (m : ℝ) * M := by rw [Real.sqrt_sq hM_nonneg]

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the premises of `euclidean_metric_axioms` and
`euclidean_coord_equiv` are jointly satisfiable for a non-degenerate choice of
distinct points in `EuclideanSpace ℝ (Fin 2)`.
-/
lemma euclidean_metric_and_coord_equiv_witness :
    ∃ (m : ℕ) (hm : 1 ≤ m) (x₁ x₂ : EuclideanSpace ℝ (Fin m)) (i : Fin m),
      x₁ ≠ x₂ ∧
      (let _ := hm; 0 < dist x₁ x₂) ∧
      i = ⟨0, by omega⟩ := by
  refine ⟨2, by norm_num, WithLp.equiv 2 (Fin 2 → ℝ) |>.symm (fun _ => 0),
    WithLp.equiv 2 (Fin 2 → ℝ) |>.symm (fun _ => 1), ⟨0, by norm_num⟩, ?_, ?_, rfl⟩
  · intro h_eq
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x ⟨0, by norm_num⟩) h_eq
    norm_num at h0
  · refine dist_pos.mpr ?_
    intro h_eq
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x ⟨0, by norm_num⟩) h_eq
    norm_num at h0

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.euclidean_metric_axioms' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms euclidean_metric_axioms

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.euclidean_coord_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms euclidean_coord_equiv

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.euclidean_metric_and_coord_equiv_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms euclidean_metric_and_coord_equiv_witness

end QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1
