-- Zone 1: Targeted Imports
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Basic.Real.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 5 - Eigenvalues and Eigenvectors, Chapter 1 (Invariant Subspaces)
# Target: Proposition: Spectral Divergence of Shift Operators in Infinite Dimensions
# Markdown Proof: [[Proof of Spectral Divergence of Shift Operators in Infinite Dimensions]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 5
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is formalized as an arbitrary `{𝔽 : Type*} [Field 𝔽]`, which
  generalizes `ℝ` and `ℂ`. Sequences `𝔽^∞` are represented by `ℕ → 𝔽` (0-indexed,
  so coordinate `k` in Lean corresponds to `z_{k+1}` in the Markdown proof).
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module5.Chapter1

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
section ShiftDefinitions

variable {𝔽 : Type*} [Field 𝔽]

/--
The forward (right) shift operator `R : (ℕ → 𝔽) →ₗ[𝔽] (ℕ → 𝔽)` mapping
`(z₀, z₁, z₂, ...)` to `(0, z₀, z₁, ...)`.

**Reference:** Axler, *Linear Algebra Done Right*, 4th ed., 2024, Example 5.2,
DOI: `10.1007/978-3-031-41026-0`.
-/
def forwardShift : (ℕ → 𝔽) →ₗ[𝔽] (ℕ → 𝔽) where
  toFun z n := Nat.casesOn n 0 z
  map_add' z w := by
    funext n
    cases n with
    | zero => simp
    | succ k => rfl
  map_smul' c z := by
    funext n
    cases n with
    | zero => simp
    | succ k => rfl

/--
The backward (left) shift operator `L : (ℕ → 𝔽) →ₗ[𝔽] (ℕ → 𝔽)` mapping
`(z₀, z₁, z₂, ...)` to `(z₁, z₂, z₃, ...)`.

**Reference:** Axler, *Linear Algebra Done Right*, 4th ed., 2024, Example 5.2,
DOI: `10.1007/978-3-031-41026-0`.
-/
def backwardShift : (ℕ → 𝔽) →ₗ[𝔽] (ℕ → 𝔽) where
  toFun z n := z (n + 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/--
Verifies that `backwardShift ∘ forwardShift` is the identity operator on `ℕ → 𝔽`.
-/
lemma backward_comp_forward_bridge (z : ℕ → 𝔽) :
    backwardShift (forwardShift z) = z := by
  funext n
  rfl

end ShiftDefinitions

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)
section SpectralDivergence

variable {𝔽 : Type*} [Field 𝔽]

/--
Part 1a: The forward shift operator `R` is injective.
-/
theorem forward_shift_injective :
    Function.Injective (forwardShift (𝔽 := 𝔽)) := by
  intro z w h_eq
  funext k
  have h_coord : forwardShift z (k + 1) = forwardShift w (k + 1) := congr_fun h_eq (k + 1)
  exact h_coord

/--
Part 1b: The forward shift operator `R` is not surjective, because `e₀` is not in its range.
-/
theorem forward_shift_not_surjective :
    ¬ Function.Surjective (forwardShift (𝔽 := 𝔽)) := by
  intro h_surj
  let e0 : ℕ → 𝔽 := fun n => Nat.casesOn n 1 (fun _ => 0)
  obtain ⟨z, hz⟩ := h_surj e0
  have h_zero : (0 : 𝔽) = 1 := congr_fun hz 0
  exact zero_ne_one h_zero

/--
Part 1c: The forward shift operator `R` has no eigenvalues in `𝔽`.
-/
theorem forward_shift_no_eigenvalue
    (lam : 𝔽)
    (z : ℕ → 𝔽)
    (hz : z ≠ 0) :
    forwardShift z ≠ lam • z := by
  intro h_eig
  apply hz
  funext k
  -- Milestone 1: Examine coordinate 0 to get 0 = lam * z 0.
  have h_coord0 : (0 : 𝔽) = lam * z 0 := congr_fun h_eig 0
  -- Milestone 2: Examine coordinate k + 1 to get z k = lam * z (k + 1).
  have h_step : ∀ m : ℕ, z m = lam * z (m + 1) := fun m => congr_fun h_eig (m + 1)
  by_cases h_lam : lam = 0
  · -- Subcase: lam = 0 forces every coordinate to vanish directly.
    have h_zk : z k = lam * z (k + 1) := h_step k
    rw [h_lam, zero_mul] at h_zk
    exact h_zk
  · -- Subcase: lam ≠ 0 forces z m = 0 for all m by induction.
    have h_all : ∀ m : ℕ, z m = 0 := by
      intro m
      induction m with
      | zero =>
        have h_mul : lam * z 0 = 0 := h_coord0.symm
        exact (mul_eq_zero.mp h_mul).resolve_left h_lam
      | succ m ih =>
        have h_mul : lam * z (m + 1) = 0 := by
          calc
            lam * z (m + 1) = z m := (h_step m).symm
            _ = 0 := ih
        exact (mul_eq_zero.mp h_mul).resolve_left h_lam
    exact h_all k

/--
Part 2a: The backward shift operator `L` is surjective.
-/
theorem backward_shift_surjective :
    Function.Surjective (backwardShift (𝔽 := 𝔽)) := by
  intro w
  refine ⟨forwardShift w, ?_⟩
  exact backward_comp_forward_bridge w

/--
Part 2b: The backward shift operator `L` is not injective, because `e₀ ≠ 0` lies in its kernel.
-/
theorem backward_shift_not_injective :
    ¬ Function.Injective (backwardShift (𝔽 := 𝔽)) := by
  intro h_inj
  let e0 : ℕ → 𝔽 := fun n => Nat.casesOn n 1 (fun _ => 0)
  have h_eq : backwardShift e0 = backwardShift (0 : ℕ → 𝔽) := by
    funext n
    rfl
  have h_e0_zero : e0 = 0 := h_inj h_eq
  have h_one_zero : (1 : 𝔽) = 0 := congr_fun h_e0_zero 0
  exact one_ne_zero h_one_zero

/--
Part 2c: Complete classification of eigenvectors of `L`: `L z = lam • z` if and only if
`z k = lam ^ k * z 0` for every `k : ℕ`.
-/
theorem backward_shift_eigen_iff
    (lam : 𝔽)
    (z : ℕ → 𝔽) :
    backwardShift z = lam • z ↔ ∀ k : ℕ, z k = lam ^ k * z 0 := by
  constructor
  · intro h_eig k
    induction k with
    | zero =>
      simp
    | succ k ih =>
      have h_step : z (k + 1) = lam * z k := congr_fun h_eig k
      calc
        z (k + 1) = lam * z k := h_step
        _ = lam * (lam ^ k * z 0) := by rw [ih]
        _ = lam ^ (k + 1) * z 0 := by rw [pow_succ', mul_assoc]
  · intro h_formula
    funext k
    calc
      backwardShift z k = z (k + 1) := rfl
      _ = lam ^ (k + 1) * z 0 := h_formula (k + 1)
      _ = lam * (lam ^ k * z 0) := by rw [pow_succ', mul_assoc]
      _ = lam * z k := by rw [← h_formula k]
      _ = (lam • z) k := rfl

/--
Part 2d: Every scalar `lam ∈ 𝔽` is an eigenvalue of the backward shift operator `L`.
-/
theorem backward_shift_has_eigenvalue (lam : 𝔽) :
    ∃ z : ℕ → 𝔽, z ≠ 0 ∧ backwardShift z = lam • z := by
  let z : ℕ → 𝔽 := fun k => lam ^ k
  refine ⟨z, ?_, ?_⟩
  · intro hz
    have h_one_zero : (1 : 𝔽) = 0 := by
      have h0 : z 0 = 0 := congr_fun hz 0
      simp [z] at h0
    exact one_ne_zero h_one_zero
  · rw [backward_shift_eigen_iff]
    intro k
    simp [z]

end SpectralDivergence

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Supplies an explicit nonzero real sequence `z = (1, 1, 1, ...)` satisfying
the non-degeneracy hypothesis of `forward_shift_no_eigenvalue` and serving
as an eigenvector of `backwardShift` with eigenvalue `1`.
-/
lemma shift_operators_witness :
    ∃ z : ℕ → ℝ,
      z ≠ 0 ∧
      forwardShift z ≠ (1 : ℝ) • z ∧
      backwardShift z = (1 : ℝ) • z := by
  refine ⟨fun _ => 1, ?_, ?_, ?_⟩
  · intro h_zero
    have h0 : (1 : ℝ) = 0 := congr_fun h_zero 0
    norm_num at h0
  · intro h_eq
    have h0 : (0 : ℝ) = 1 * 1 := congr_fun h_eq 0
    norm_num at h0
  · funext k
    simp [backwardShift]

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter1.backward_comp_forward_bridge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms backward_comp_forward_bridge

/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter1.forward_shift_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms forward_shift_injective

/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter1.forward_shift_not_surjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms forward_shift_not_surjective

/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter1.forward_shift_no_eigenvalue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms forward_shift_no_eigenvalue

/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter1.backward_shift_surjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms backward_shift_surjective

/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter1.backward_shift_not_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms backward_shift_not_injective

/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter1.backward_shift_eigen_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms backward_shift_eigen_iff

/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter1.backward_shift_has_eigenvalue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms backward_shift_has_eigenvalue

/--
info: 'QuantBible.LinearAnalysis1.Module5.Chapter1.shift_operators_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms shift_operators_witness

end QuantBible.LinearAnalysis1.Module5.Chapter1
