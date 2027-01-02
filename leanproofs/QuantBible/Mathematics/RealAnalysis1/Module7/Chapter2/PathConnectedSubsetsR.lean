import Mathlib

/-!
# Characterization of Path-Connected Subsets of `ℝ` as Intervals

Formalization of the characterization of non-empty path-connected subsets of `ℝ` as
order-connected subsets (intervals).
-/

namespace QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2

/-- **Characterization of Path-Connected Subsets of `ℝ` as Intervals.**
A subset `E ⊆ ℝ` is path-connected if and only if it is non-empty and order-connected
(i.e. an interval: for all `x₀, x₁ ∈ E`, `[x₀, x₁] ⊆ E`). -/
theorem isPathConnected_iff_nonempty_ordConnected (E : Set ℝ) :
    IsPathConnected E ↔ E.Nonempty ∧ E.OrdConnected := by
  constructor
  · intro hE
    exact ⟨hE.nonempty, hE.isConnected.isPreconnected.ordConnected⟩
  · rintro ⟨⟨x₀, hx₀⟩, hord⟩
    refine ⟨x₀, hx₀, fun x₁ hx₁ => ?_⟩
    refine ⟨{
      toFun := fun t => (1 - (t : ℝ)) * x₀ + (t : ℝ) * x₁
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp
    }, ?_⟩
    intro t
    have ht0 : 0 ≤ (t : ℝ) := t.property.1
    have ht1 : (t : ℝ) ≤ 1 := t.property.2
    rcases le_total x₀ x₁ with hle | hle
    · exact hord.out hx₀ hx₁ (by simp only [Path.coe_mk_mk, Set.mem_Icc]; constructor <;> nlinarith)
    · exact hord.out hx₁ hx₀ (by simp only [Path.coe_mk_mk, Set.mem_Icc]; constructor <;> nlinarith)

/-- Backward direction: every non-empty interval `Set.Icc a b` (with `a ≤ b`) is
path-connected in `ℝ`. -/
theorem isPathConnected_Icc {a b : ℝ} (hab : a ≤ b) :
    IsPathConnected (Set.Icc a b) := by
  rw [isPathConnected_iff_nonempty_ordConnected]
  exact ⟨⟨a, Set.left_mem_Icc.mpr hab⟩, Set.ordConnected_Icc⟩

/-- Non-vacuity witness: `[0, 1] ⊆ ℝ` is path-connected. -/
theorem pathConnected_Icc_zero_one :
    IsPathConnected (Set.Icc (0 : ℝ) 1) :=
  isPathConnected_Icc zero_le_one

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.isPathConnected_iff_nonempty_ordConnected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms isPathConnected_iff_nonempty_ordConnected

/-- info: 'QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2.isPathConnected_Icc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms isPathConnected_Icc

end QuantBible.Mathematics.RealAnalysis1.Module7.Chapter2
