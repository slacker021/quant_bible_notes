-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 9 - Multilinearity and Determinants
# Chapter: Chapter 4 - Tensor Products
# Target: Bilinearity and Zero-Vanishing Criterion for Elementary Tensors
# Markdown Proof:
  [[Proof of Bilinearity and Zero-Vanishing Criterion for Elementary Tensors]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024
# Signature Fidelity Note:
  The tensor product space `V ⊗ W := ℬ(V', W')` is modeled directly as the space of
  bilinear functionals `Module.Dual 𝔽 V →ₗ[𝔽] Module.Dual 𝔽 W →ₗ[𝔽] 𝔽`.
  For `v : V` and `w : W`, the elementary tensor `elemTensor 𝔽 v w` sends `(φ, τ)` to `φ v * τ w`.
  The results hold over any field `𝔽` (in particular `ℝ` and `ℂ`).
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4

-- Zone 3: Definition and Core Theorems

/--
For `v : V` and `w : W`, the elementary tensor `v ⊗ w ∈ ℬ(V', W')` defined by
`(v ⊗ w)(φ, τ) := φ(v) τ(w)`.
-/
def elemTensor (𝔽 : Type*) {V W : Type*}
    [Field 𝔽] [AddCommGroup V] [Module 𝔽 V] [AddCommGroup W] [Module 𝔽 W]
    (v : V) (w : W) : Module.Dual 𝔽 V →ₗ[𝔽] Module.Dual 𝔽 W →ₗ[𝔽] 𝔽 :=
  LinearMap.mk₂ 𝔽 (fun φ τ => φ v * τ w)
    (fun φ₁ φ₂ τ => by simp [add_mul])
    (fun c φ τ => by simp [mul_assoc])
    (fun φ τ₁ τ₂ => by simp [mul_add])
    (fun c φ τ => by simp [mul_left_comm])

@[simp]
theorem elemTensor_apply (𝔽 : Type*) {V W : Type*}
    [Field 𝔽] [AddCommGroup V] [Module 𝔽 V] [AddCommGroup W] [Module 𝔽 W]
    (v : V) (w : W) (φ : Module.Dual 𝔽 V) (τ : Module.Dual 𝔽 W) :
    elemTensor 𝔽 v w φ τ = φ v * τ w :=
  rfl

/-- Additivity in the first slot: `(v₁ + v₂) ⊗ w = v₁ ⊗ w + v₂ ⊗ w`. -/
theorem elemTensor_add_left (𝔽 : Type*) {V W : Type*}
    [Field 𝔽] [AddCommGroup V] [Module 𝔽 V] [AddCommGroup W] [Module 𝔽 W]
    (v₁ v₂ : V) (w : W) :
    elemTensor 𝔽 (v₁ + v₂) w = elemTensor 𝔽 v₁ w + elemTensor 𝔽 v₂ w := by
  ext φ τ
  simp [add_mul]

/-- Additivity in the second slot: `v ⊗ (w₁ + w₂) = v ⊗ w₁ + v ⊗ w₂`. -/
theorem elemTensor_add_right (𝔽 : Type*) {V W : Type*}
    [Field 𝔽] [AddCommGroup V] [Module 𝔽 V] [AddCommGroup W] [Module 𝔽 W]
    (v : V) (w₁ w₂ : W) :
    elemTensor 𝔽 v (w₁ + w₂) = elemTensor 𝔽 v w₁ + elemTensor 𝔽 v w₂ := by
  ext φ τ
  simp [mul_add]

/-- Homogeneity in the first slot: `λ • (v ⊗ w) = (λ • v) ⊗ w`. -/
theorem elemTensor_smul_left (𝔽 : Type*) {V W : Type*}
    [Field 𝔽] [AddCommGroup V] [Module 𝔽 V] [AddCommGroup W] [Module 𝔽 W]
    (c : 𝔽) (v : V) (w : W) :
    c • elemTensor 𝔽 v w = elemTensor 𝔽 (c • v) w := by
  ext φ τ
  simp [mul_assoc]

/-- Homogeneity in the second slot: `λ • (v ⊗ w) = v ⊗ (λ • w)`. -/
theorem elemTensor_smul_right (𝔽 : Type*) {V W : Type*}
    [Field 𝔽] [AddCommGroup V] [Module 𝔽 V] [AddCommGroup W] [Module 𝔽 W]
    (c : 𝔽) (v : V) (w : W) :
    c • elemTensor 𝔽 v w = elemTensor 𝔽 v (c • w) := by
  ext φ τ
  simp [mul_left_comm]

/--
Dual coordinate extraction for a linearly independent family:
for any `j`, there exists `φ ∈ V'` such that `φ (v k) = if k = j then 1 else 0`.
-/
theorem exists_dual_eq_single_of_linearIndependent (𝔽 : Type*) {ι V : Type*}
    [Field 𝔽] [AddCommGroup V] [Module 𝔽 V] [DecidableEq ι]
    {v : ι → V} (hv : LinearIndependent 𝔽 v) (j : ι) :
    ∃ φ : Module.Dual 𝔽 V, ∀ k : ι, φ (v k) = if k = j then 1 else 0 := by
  have hinj : LinearMap.ker (Finsupp.linearCombination 𝔽 v) = ⊥ :=
    LinearMap.ker_eq_bot.mpr hv
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Finsupp.linearCombination 𝔽 v) hinj
  refine ⟨(Finsupp.lapply j).comp g, fun k => ?_⟩
  have hgk : g (v k) = Finsupp.single k 1 := by
    have := LinearMap.congr_fun hg (Finsupp.single k 1)
    simpa [Finsupp.linearCombination_single] using this
  simp [hgk, Finsupp.single_apply]

/--
Existence of a separating dual functional: for any nonzero vector `v` in a vector space `V`
over a field `𝔽`, there exists `φ ∈ V'` with `φ(v) = 1`.
-/
theorem exists_dual_eq_one_of_ne_zero (𝔽 : Type*) {V : Type*}
    [Field 𝔽] [AddCommGroup V] [Module 𝔽 V]
    {v : V} (hv : v ≠ 0) :
    ∃ φ : Module.Dual 𝔽 V, φ v = 1 := by
  have hli : LinearIndependent 𝔽 (fun _ : Unit => v) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    simp at hg
    cases i
    exact hg.resolve_right hv
  obtain ⟨φ, hφ⟩ := exists_dual_eq_single_of_linearIndependent 𝔽 hli ()
  exact ⟨φ, by simpa using hφ ()⟩

/--
Zero-vanishing criterion for elementary tensors:
`v ⊗ w = 0` if and only if `v = 0` or `w = 0`.
-/
theorem elemTensor_eq_zero_iff (𝔽 : Type*) {V W : Type*}
    [Field 𝔽] [AddCommGroup V] [Module 𝔽 V] [AddCommGroup W] [Module 𝔽 W]
    (v : V) (w : W) :
    elemTensor 𝔽 v w = 0 ↔ v = 0 ∨ w = 0 := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    obtain ⟨φ, hφ⟩ := exists_dual_eq_one_of_ne_zero 𝔽 hne.1
    obtain ⟨τ, hτ⟩ := exists_dual_eq_one_of_ne_zero 𝔽 hne.2
    have h0 : elemTensor 𝔽 v w φ τ = 0 := by
      simp [h]
    rw [elemTensor_apply, hφ, hτ, mul_one] at h0
    exact one_ne_zero h0
  · rintro (rfl | rfl)
    · ext φ τ; simp
    · ext φ τ; simp

/--
Linear-independence annihilation criterion:
if `(v₁, …, vₘ)` is linearly independent in `V` and `∑ k, vₖ ⊗ wₖ = 0`,
then `wₖ = 0` for every `k`.
-/
theorem eq_zero_of_sum_elemTensor_eq_zero (𝔽 : Type*) {V W : Type*} {m : ℕ}
    [Field 𝔽] [AddCommGroup V] [Module 𝔽 V] [AddCommGroup W] [Module 𝔽 W]
    {v : Fin m → V} (hv : LinearIndependent 𝔽 v)
    (w : Fin m → W)
    (hsum : ∑ k : Fin m, elemTensor 𝔽 (v k) (w k) = 0) :
    ∀ k : Fin m, w k = 0 := by
  intro j
  obtain ⟨φ, hφ⟩ := exists_dual_eq_single_of_linearIndependent 𝔽 hv j
  by_contra hwj
  obtain ⟨τ, hτ⟩ := exists_dual_eq_one_of_ne_zero 𝔽 hwj
  have h0 : (∑ k : Fin m, elemTensor 𝔽 (v k) (w k)) φ τ = 0 := by
    simp [hsum]
  rw [LinearMap.sum_apply, LinearMap.sum_apply] at h0
  simp only [elemTensor_apply, hφ] at h0
  rw [Finset.sum_eq_single j] at h0
  · simp [hτ] at h0
  · intro k _ hkj
    simp [hkj]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/--
Explicit non-vacuity witness matching the Markdown proof:
in `V = W = ℝ²`, with `e₁ = (1, 0)`, `f₁ = (1, 0)`, and dual projections `φ₁, τ₁`,
`(e₁ ⊗ f₁)(φ₁, τ₁) = 1`, so `e₁ ⊗ f₁ ≠ 0`, whereas `e₁ ⊗ 0 = 0`.
-/
theorem elemTensor_witness :
    let e₁ : Fin 2 → ℝ := Pi.single 0 1
    let f₁ : Fin 2 → ℝ := Pi.single 0 1
    let φ₁ : Module.Dual ℝ (Fin 2 → ℝ) := LinearMap.proj 0
    let τ₁ : Module.Dual ℝ (Fin 2 → ℝ) := LinearMap.proj 0
    elemTensor ℝ e₁ f₁ φ₁ τ₁ = 1 ∧
    elemTensor ℝ e₁ f₁ ≠ 0 ∧
    elemTensor ℝ e₁ (0 : Fin 2 → ℝ) = 0 := by
  refine ⟨by simp, ?_, by ext φ τ; simp⟩
  intro h
  have h0 := congr_arg (fun T => T (LinearMap.proj 0) (LinearMap.proj 0)) h
  simp at h0

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter4
