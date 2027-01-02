-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Order.Filter.Bases.Basic
import QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1.MetricAxiomsAndCoordEquiv

/-!
# Volume: Real Analysis 1
# Chapter: Module 7, Chapter 2 (Multivariate Functions, Limits, and Continuity)
# Target: Theorem: Coordinatewise Characterization of Convergence in `ℝ^n`
# Markdown Proof: [[Proof of the Coordinatewise Characterization of Convergence in R^n]]
# Primary Source: Zorich, *Mathematical Analysis I* / standard multivariate real analysis
  (convergence of vector-valued functions over a filter base in `ℝ^n`).
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1 using
  `EuclideanSpace ℝ (Fin n)`, its canonical Euclidean metric `dist`, and Mathlib's
  `FilterBasis X`. The proof explicitly reuses `euclidean_coord_equiv` from Module 7 Chapter 1.
  Additional Lean-only technical typeclasses: `[Nonempty X]`, `(hn : 1 ≤ n)`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2

open QuantBible.Mathematics.RealAnalysis1.Module7.Chapter1

-- Zone 4: Private Helper Lemma
/--
By finite induction on the downward-directedness axiom of a filter base, any finite
family of filter-base sets admits a common filter-base subset.
-/
private lemma filterBasis_exists_subset_iInter
    {X : Type*} (B : FilterBasis X) :
    ∀ (s : Finset ι) (U : ι → Set X),
      (∀ i ∈ s, U i ∈ B) →
      ∃ V ∈ B, ∀ i ∈ s, V ⊆ U i := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro U _
    obtain ⟨V, hV⟩ := B.nonempty
    exact ⟨V, hV, by simp⟩
  | @insert a s ha ih =>
    intro U hU
    have hUa : U a ∈ B := hU a (Finset.mem_insert_self a s)
    obtain ⟨Vs, hVs, hsub⟩ := ih U (fun i hi => hU i (Finset.mem_insert_of_mem hi))
    obtain ⟨V, hV, hVsub⟩ := B.inter_sets hUa hVs
    refine ⟨V, hV, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact Set.Subset.trans hVsub Set.inter_subset_left
    · exact Set.Subset.trans hVsub (Set.Subset.trans Set.inter_subset_right (hsub i hi'))

-- Zone 5: Primary Target Theorem
/--
Coordinatewise characterization of convergence over a filter base in `ℝ^n`:
`lim_B f(x) = A` if and only if `lim_B f^i(x) = A^i` for every coordinate `i : Fin n`.
-/
theorem coordinatewise_convergence_filter_base
    {X : Type*} [Nonempty X]
    (B : FilterBasis X)
    (n : ℕ) (hn : 1 ≤ n)
    (f : X → EuclideanSpace ℝ (Fin n))
    (A : EuclideanSpace ℝ (Fin n)) :
    (∀ ε > 0, ∃ U ∈ B, ∀ x ∈ U, dist (f x) A < ε) ↔
    (∀ i : Fin n, ∀ ε > 0, ∃ U ∈ B, ∀ x ∈ U, |f x i - A i| < ε) := by
  constructor
  · -- Forward direction
    intro h i ε hε
    obtain ⟨U, hU, hdist⟩ := h ε hε
    refine ⟨U, hU, ?_⟩
    intro x hx
    have hcoord := (euclidean_coord_equiv n hn (f x) A i).1
    exact lt_of_le_of_lt hcoord (hdist x hx)
  · -- Backward direction
    intro h ε hε
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn)
    have hsqrt_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have hε' : 0 < ε / Real.sqrt (n : ℝ) := div_pos hε hsqrt_pos
    choose U hU_mem hU_lt using fun i : Fin n => h i (ε / Real.sqrt (n : ℝ)) hε'
    obtain ⟨V, hV_mem, hV_sub⟩ :=
      filterBasis_exists_subset_iInter B Finset.univ U (fun i _ => hU_mem i)
    refine ⟨V, hV_mem, ?_⟩
    intro x hx
    have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, lt_of_lt_of_le Nat.zero_lt_one hn⟩, Finset.mem_univ _⟩
    have hbound := (euclidean_coord_equiv n hn (f x) A ⟨0, lt_of_lt_of_le Nat.zero_lt_one hn⟩).2
    have hmax_lt :
        Finset.univ.sup' hne (fun j => |f x j - A j|) < ε / Real.sqrt (n : ℝ) := by
      rw [Finset.sup'_lt_iff]
      intro j _
      exact hU_lt j x (hV_sub j (Finset.mem_univ j) hx)
    calc
      dist (f x) A
          ≤ Real.sqrt (n : ℝ) * Finset.univ.sup' hne (fun j => |f x j - A j|) := hbound
      _ < Real.sqrt (n : ℝ) * (ε / Real.sqrt (n : ℝ)) :=
          mul_lt_mul_of_pos_left hmax_lt hsqrt_pos
      _ = ε := mul_div_cancel₀ ε (ne_of_gt hsqrt_pos)

-- Zone 6: Non-Vacuity Witness
/--
Non-vacuity witness showing the hypotheses of `coordinatewise_convergence_filter_base`
are simultaneously satisfiable on `ℝ^2` with a constant function over the trivial filter base.
-/
theorem coordinatewise_convergence_nonvacuity :
    let B : FilterBasis ℕ :=
      { sets := {Set.univ}
        nonempty := ⟨Set.univ, Set.mem_singleton _⟩
        inter_sets := by
          intro x y hx hy
          rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]
          exact ⟨Set.univ, Set.mem_singleton _, by simp⟩ }
    let f : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ => 0
    let A : EuclideanSpace ℝ (Fin 2) := 0
    (∀ ε > 0, ∃ U ∈ B, ∀ x ∈ U, dist (f x) A < ε) ↔
    (∀ i : Fin 2, ∀ ε > 0, ∃ U ∈ B, ∀ x ∈ U, |f x i - A i| < ε) := by
  intro B f A
  exact coordinatewise_convergence_filter_base B 2 (by norm_num) f A

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.coordinatewise_convergence_filter_base' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coordinatewise_convergence_filter_base

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.coordinatewise_convergence_nonvacuity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coordinatewise_convergence_nonvacuity

end QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2
