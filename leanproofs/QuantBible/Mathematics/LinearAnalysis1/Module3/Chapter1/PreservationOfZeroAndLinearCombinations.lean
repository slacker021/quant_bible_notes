-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings, Chapter 1
# Target: Propositions 1, 2, and 3: Preservation of Zero and Linear Combinations by Linear Maps
# Markdown Proof: [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Section 3A
  (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1 over an
  arbitrary scalar field `F` (generalizing both `ℝ` and `ℂ`). Additional Lean-only technical
  typeclasses: `[Field F]`, `[AddCommGroup V]`, `[Module F V]`, `[AddCommGroup W]`, and
  `[Module F W]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter1

-- Shared ambient spaces and canonical typeclasses only (no bundled `Prop` premises).
variable {F : Type*} [Field F]
variable {V : Type*} [AddCommGroup V] [Module F V]
variable {W : Type*} [AddCommGroup W] [Module F W]

section Proposition1

-- Zone 5: Primary Target Theorem (Proposition 1)
/--
Establishes that every linear map `T : V →ₗ[F] W` sends the additive identity
of `V` to the additive identity of `W`.
-/
theorem map_zero_eq_zero
    (T : V →ₗ[F] W) :
    T 0 = 0 := by
  -- Milestone 1: Apply additivity of `T` to `0 + 0 = 0` in `V`.
  have h_dup : T 0 = T 0 + T 0 := by
    calc
      T 0 = T (0 + 0) := by rw [add_zero]
      _ = T 0 + T 0 := T.map_add 0 0
  -- Milestone 2: Add `-(T 0)` to both sides and simplify via associativity and inverses.
  calc
    T 0 = T 0 + 0 := by rw [add_zero]
    _ = T 0 + (T 0 + -(T 0)) := by rw [add_neg_cancel]
    _ = (T 0 + T 0) + -(T 0) := by rw [← add_assoc]
    _ = T 0 + -(T 0) := by rw [← h_dup]
    _ = 0 := add_neg_cancel (T 0)

end Proposition1

section Proposition2

-- Zone 5: Primary Target Theorem (Proposition 2)
/--
Establishes that every linear map `T : V →ₗ[F] W` preserves additive inverses.
-/
theorem map_neg_eq_neg
    (T : V →ₗ[F] W)
    (v : V) :
    T (-v) = -(T v) := by
  -- Milestone 1: Show that `T (-v)` satisfies the defining inverse equation for `T v`.
  have h_inv : T v + T (-v) = 0 := by
    calc
      T v + T (-v) = T (v + -v) := (T.map_add v (-v)).symm
      _ = T 0 := by rw [add_neg_cancel]
      _ = 0 := map_zero_eq_zero T
  -- Milestone 2: Conclude by uniqueness of additive inverses in `W`.
  exact eq_neg_of_add_eq_zero_right h_inv

end Proposition2

section Proposition3

-- Zone 5: Primary Target Theorem (Proposition 3)
/--
Establishes that every linear map `T : V →ₗ[F] W` preserves finite linear
combinations of arbitrary length `m : ℕ`.
-/
theorem map_sum_smul
    (T : V →ₗ[F] W) :
    ∀ (m : ℕ) (c : Fin m → F) (v : Fin m → V),
      T (∑ k : Fin m, c k • v k) = ∑ k : Fin m, c k • T (v k) := by
  intro m
  induction m with
  | zero =>
    intro c v
    -- Milestone 1: Empty linear combinations evaluate to zero in `V` and `W`.
    calc
      T (∑ k : Fin 0, c k • v k) = T 0 := by simp
      _ = 0 := map_zero_eq_zero T
      _ = ∑ k : Fin 0, c k • T (v k) := by simp
  | succ m ih =>
    intro c v
    -- Milestone 2: Split the last term; apply additivity, IH, and homogeneity.
    calc
      T (∑ k : Fin (m + 1), c k • v k)
          = T ((∑ k : Fin m, c k.castSucc • v k.castSucc) + c (Fin.last m) • v (Fin.last m)) := by
              rw [Fin.sum_univ_castSucc]
      _ = T (∑ k : Fin m, c k.castSucc • v k.castSucc) + T (c (Fin.last m) • v (Fin.last m)) :=
            T.map_add _ _
      _ = (∑ k : Fin m, c k.castSucc • T (v k.castSucc)) + c (Fin.last m) • T (v (Fin.last m)) := by
            rw [ih (fun k => c k.castSucc) (fun k => v k.castSucc),
                T.map_smul (c (Fin.last m)) (v (Fin.last m))]
      _ = ∑ k : Fin (m + 1), c k • T (v k) := by
            rw [Fin.sum_univ_castSucc]

end Proposition3

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the ambient linear map setting admits a non-degenerate witness
using the first-coordinate projection `T : (Fin 2 → ℝ) →ₗ[ℝ] ℝ`.
-/
lemma preservation_witness :
    ∃ (T : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) (v : Fin 2 → ℝ),
      T v ≠ 0 := by
  let T : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => x 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨T, fun i => if i = 0 then (1 : ℝ) else 0, ?_⟩
  change (if (0 : Fin 2) = 0 then (1 : ℝ) else 0) ≠ 0
  norm_num

-- Zone 7: Guarded Axiom Inspection (Every public theorem and witness)
/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter1.map_zero_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms map_zero_eq_zero

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter1.map_neg_eq_neg' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms map_neg_eq_neg

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter1.map_sum_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms map_sum_smul

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter1.preservation_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms preservation_witness

end QuantBible.LinearAnalysis1.Module3.Chapter1
