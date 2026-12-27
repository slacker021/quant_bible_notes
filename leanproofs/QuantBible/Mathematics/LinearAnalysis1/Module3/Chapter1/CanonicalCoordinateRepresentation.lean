-- Zone 1: Targeted Imports
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3, Chapter 1 - Vector Space of Linear Maps
# Target: Canonical Coordinate Representation of Linear Maps between Coordinate Spaces
# Markdown Proof:
  [[Proof of Canonical Coordinate Representation of Linear Maps between Coordinate Spaces]]
# Primary Source:
  Sheldon Axler, *Linear Algebra Done Right*, 4th Edition, 2024, 3.12 (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: The scalar field $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ is
  generalized to an arbitrary `[Field 𝔽]`. The theorem establishes both existence and
  uniqueness (`∃!`) of the matrix entries $A_{j,k} \in \mathbb{F}$ representing a linear map
  $T : \mathbb{F}^n \to \mathbb{F}^m$.
  Additional Lean-only technical typeclasses: `[Field 𝔽]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1

-- Zone 3: Novel Domain Definitions and Bridge Lemmas (Omit; using canonical library types only)

-- Zone 4: Private Algebraic Helper Lemmas
/--
Expands an arbitrary coordinate vector as a linear combination of the standard basis vectors
in `Fin n → 𝔽`.
-/
private lemma coord_expansion
    {𝔽 : Type*} [Field 𝔽]
    {n : ℕ}
    (x : Fin n → 𝔽) :
    x = ∑ k : Fin n, x k • Pi.single k (1 : 𝔽) := by
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

-- Zone 5: Primary Target Theorem
/--
Establishes that for every linear map `T : (Fin n → 𝔽) →ₗ[𝔽] (Fin m → 𝔽)` between finite
coordinate spaces with positive dimensions `m` and `n`, there exists a unique matrix
`A : Fin m → Fin n → 𝔽` such that `(T x) j = ∑ k, A j k * x k` for all `x` and `j`.
-/
theorem canonical_coordinate_representation
    {𝔽 : Type*} [Field 𝔽]
    {m n : ℕ}
    (h_m : 0 < m)
    (h_n : 0 < n)
    (T : (Fin n → 𝔽) →ₗ[𝔽] (Fin m → 𝔽)) :
    ∃! A : Fin m → Fin n → 𝔽,
      ∀ (x : Fin n → 𝔽) (j : Fin m), T x j = ∑ k : Fin n, A j k * x k := by
  -- Reference positivity guards explicitly.
  have _ : 0 < m := h_m
  have _ : 0 < n := h_n
  -- Milestone 1: Define the matrix entries by evaluating T on the standard basis vectors.
  let A : Fin m → Fin n → 𝔽 := fun j k => T (Pi.single k (1 : 𝔽)) j
  refine ⟨A, ?_, ?_⟩
  · -- Existence: show T x j equals the matrix-vector product formula.
    intro x j
    have h_exp : x = ∑ k : Fin n, x k • Pi.single k (1 : 𝔽) := coord_expansion x
    calc
      T x j
          = T (∑ k : Fin n, x k • Pi.single k (1 : 𝔽)) j := by rw [← h_exp]
      _ = (∑ k : Fin n, T (x k • Pi.single k (1 : 𝔽))) j := by rw [map_sum]
      _ = (∑ k : Fin n, x k • T (Pi.single k (1 : 𝔽))) j := by
            have h_sum_smul :
                (∑ k : Fin n, T (x k • (Pi.single k (1 : 𝔽) : Fin n → 𝔽))) =
                  ∑ k : Fin n, x k • T (Pi.single k (1 : 𝔽)) :=
              Finset.sum_congr rfl (fun k _ => T.map_smul (x k) (Pi.single k (1 : 𝔽)))
            rw [h_sum_smul]
      _ = ∑ k : Fin n, x k * T (Pi.single k (1 : 𝔽)) j := by
            simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      _ = ∑ k : Fin n, A j k * x k := by
            refine Finset.sum_congr rfl ?_
            intro k _
            exact mul_comm (x k) (A j k)
  · -- Uniqueness: evaluate any representing matrix B on each standard basis vector.
    intro B h_B
    ext j k
    have h_eval :
        T (Pi.single k (1 : 𝔽)) j =
          ∑ i : Fin n, B j i * (Pi.single k (1 : 𝔽) : Fin n → 𝔽) i :=
      h_B (Pi.single k (1 : 𝔽)) j
    have h_sum :
        ∑ i : Fin n, B j i * (Pi.single k (1 : 𝔽) : Fin n → 𝔽) i = B j k := by
      simp [Pi.single_apply]
    calc
      B j k = ∑ i : Fin n, B j i * (Pi.single k (1 : 𝔽) : Fin n → 𝔽) i := h_sum.symm
      _ = T (Pi.single k (1 : 𝔽)) j := h_eval.symm
      _ = A j k := rfl

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `canonical_coordinate_representation` are jointly satisfiable
by the concrete non-degenerate linear map `T(x₀, x₁) = (x₀ + x₁, x₀)` from `ℝ²` to `ℝ²`.
-/
lemma canonical_coordinate_representation_witness :
    ∃ (m n : ℕ) (T : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)),
      0 < m ∧
      0 < n ∧
      (∃ x₁ x₂ : Fin n → ℝ, T x₁ ≠ T x₂) := by
  let T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x j => if j = 0 then x 0 + x 1 else x 0
      map_add' := by
        intro x y
        ext j
        by_cases hj : j = 0
        · simp [hj, add_add_add_comm]
        · simp [hj]
      map_smul' := by
        intro c x
        ext j
        by_cases hj : j = 0
        · simp [hj, mul_add]
        · simp [hj] }
  refine ⟨2, 2, T, by norm_num, by norm_num, ?_⟩
  refine ⟨fun i => if i = 0 then 1 else 0, fun _ => 0, ?_⟩
  intro h_eq
  have h_coord :
      T (fun i => if i = 0 then 1 else 0) 0 = T (fun _ => 0) 0 := congrFun h_eq 0
  simp [T] at h_coord

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1.canonical_coordinate_representation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms canonical_coordinate_representation

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1.canonical_coordinate_representation_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms canonical_coordinate_representation_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1
