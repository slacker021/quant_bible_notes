import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.DerivedSet
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
# Characterization of Closed Sets via Limit Points and Closure

Formalization of Real Analysis 1, Module 7, Chapter 1 (MR_1.0):
A set `F ⊆ ℝ^m` is closed if and only if `F = F ∪ F'` (equivalently `F = closure F`).
-/

open Set Metric Topology

namespace QuantBible.RealAnalysis1.Module7.Chapter1

/--
In `ℝ^m` (modeled as `EuclideanSpace ℝ (Fin m)`), a set `F` is closed if and only if
it contains all of its limit points (i.e., `F' ⊆ F`), equivalently `F = F ∪ F'`,
equivalently `F = closure F`.
-/
theorem isClosed_iff_eq_union_derivedSet {m : ℕ} (F : Set (EuclideanSpace ℝ (Fin m))) :
    IsClosed F ↔ F = F ∪ derivedSet F := by
  constructor
  · intro hF
    ext x
    constructor
    · intro hx
      exact Or.inl hx
    · intro hx
      rcases hx with hx | hx'
      · exact hx
      · by_contra hxF
        have hopen : IsOpen Fᶜ := hF.isOpen_compl
        have hacc : AccPt x (Filter.principal F) := by
          simpa [derivedSet, mem_derivedSet] using hx'
        rw [accPt_iff_nhds] at hacc
        have hmem : Fᶜ ∈ 𝓝 x := hopen.mem_nhds hxF
        rcases hacc Fᶜ hmem with ⟨y, ⟨hyU, hyF⟩, _hyne⟩
        exact hyU hyF
  · intro hEq
    have hsub : derivedSet F ⊆ F := by
      intro x hx
      rw [hEq]
      exact Or.inr hx
    rw [← isOpen_compl_iff]
    rw [Metric.isOpen_iff]
    intro x hx
    have hxF : x ∉ F := hx
    have hx' : x ∉ derivedSet F := fun h => hxF (hsub h)
    have hacc : ¬ AccPt x (Filter.principal F) := by
      simpa [derivedSet, mem_derivedSet] using hx'
    rw [accPt_iff_nhds] at hacc
    push Not at hacc
    rcases hacc with ⟨U, hU, hno⟩
    rcases Metric.mem_nhds_iff.mp hU with ⟨r, hr, hball⟩
    refine ⟨r, hr, ?_⟩
    intro y hy hyF
    have hyU : y ∈ U := hball hy
    have hyeq : y = x := hno y ⟨hyU, hyF⟩
    exact hxF (hyeq ▸ hyF)

/-- Alternative statement directly matching `IsClosed F ↔ F = closure F`. -/
theorem isClosed_iff_eq_closure {m : ℕ} (F : Set (EuclideanSpace ℝ (Fin m))) :
    IsClosed F ↔ F = closure F := by
  constructor
  · intro hF
    exact hF.closure_eq.symm
  · intro hEq
    rw [hEq]
    exact isClosed_closure

/-- Non-vacuity witness: the closed unit ball in `ℝ^2` satisfies `F = F ∪ derivedSet F`. -/
example :
    let F : Set (EuclideanSpace ℝ (Fin 2)) := closedBall 0 1
    IsClosed F ∧ F = F ∪ derivedSet F := by
  intro F
  refine ⟨isClosed_closedBall, (isClosed_iff_eq_union_derivedSet F).mp isClosed_closedBall⟩

/--
info: 'QuantBible.RealAnalysis1.Module7.Chapter1.isClosed_iff_eq_union_derivedSet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms QuantBible.RealAnalysis1.Module7.Chapter1.isClosed_iff_eq_union_derivedSet

/--
info: 'QuantBible.RealAnalysis1.Module7.Chapter1.isClosed_iff_eq_closure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms QuantBible.RealAnalysis1.Module7.Chapter1.isClosed_iff_eq_closure

end QuantBible.RealAnalysis1.Module7.Chapter1
