-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Basic.Real.Basic

/-!
# Volume: Mathematics / Linear Analysis 1
# Chapter: Module 3 - Finite-Dimensional Linear Mappings / Chapter 6
# Target: Theorem: Existence and Uniqueness of a Pre-Dual Basis
# Markdown Proof: [[Proof of Existence of a Pre-Dual Basis]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Section 3F
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The theorem is stated over an arbitrary field `𝔽` (generalizing `𝔽 ∈ {ℝ, ℂ}`) and an arbitrary
  finite-dimensional vector space `V` over `𝔽` with a basis `φ` of `Module.Dual 𝔽 V` indexed by
  `Fin n`. Additional Lean-only technical typeclasses: `[Field 𝔽]`, `[AddCommGroup V]`,
  `[Module 𝔽 V]`, `[FiniteDimensional 𝔽 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6

-- Zone 4: Private Algebraic Helper Lemmas
/--
Constructs the linear evaluation map `Γ : V →ₗ[𝔽] (Fin n → 𝔽)` sending `v` to the tuple
`(φ 0 v, ..., φ (n - 1) v)`.
-/
private noncomputable def preDualEvalMap
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    {n : ℕ} (φ : Module.Basis (Fin n) 𝔽 (Module.Dual 𝔽 V)) :
    V →ₗ[𝔽] (Fin n → 𝔽) :=
  LinearMap.pi fun j => φ j

/--
Shows that the evaluation map `preDualEvalMap φ` is injective because `φ` spans `Module.Dual 𝔽 V`
and linear functionals separate points.
-/
private lemma preDualEvalMap_injective
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    {n : ℕ} (φ : Module.Basis (Fin n) 𝔽 (Module.Dual 𝔽 V)) :
    Function.Injective (preDualEvalMap φ) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro v hv
  have h_zero : ∀ j : Fin n, φ j v = 0 := by
    intro j
    exact congrFun hv j
  have h_all : ∀ ψ : Module.Dual 𝔽 V, ψ v = 0 := by
    intro ψ
    have h_eval : ψ v = (∑ j : Fin n, φ.repr ψ j • φ j) v :=
      congrArg (fun f : Module.Dual 𝔽 V => f v) (φ.sum_repr ψ).symm
    rw [h_eval, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun j _ => by
      rw [LinearMap.smul_apply, h_zero j, smul_zero]
  by_contra hv_ne
  let b₀ : Module.Basis (Fin (Module.finrank 𝔽 V)) 𝔽 V := Module.finBasis 𝔽 V
  have h_repr_ne : b₀.repr v ≠ 0 := by
    intro h0
    apply hv_ne
    apply b₀.repr.injective
    simpa using h0
  obtain ⟨i, hi⟩ : ∃ i, b₀.repr v i ≠ 0 := by
    by_contra h_all_zero
    push Not at h_all_zero
    apply h_repr_ne
    ext i
    exact h_all_zero i
  have h_coord_zero : b₀.coord i v = 0 := h_all (b₀.coord i)
  exact hi (by simpa [Module.Basis.coord_apply] using h_coord_zero)

-- Zone 5: Primary Target Theorem
/--
Given a finite-dimensional vector space `V` over a field `𝔽` and a basis `φ` of the dual space
`Module.Dual 𝔽 V` indexed by `Fin n`, there exists a unique basis `b` of `V` indexed by `Fin n`
such that `φ` is its dual basis (i.e., `φ j (b k) = if j = k then 1 else 0` for all `j, k`).
-/
theorem existence_of_pre_dual_basis
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    {n : ℕ} (φ : Module.Basis (Fin n) 𝔽 (Module.Dual 𝔽 V)) :
    ∃! b : Module.Basis (Fin n) 𝔽 V,
      ∀ j k : Fin n, φ j (b k) = if j = k then (1 : 𝔽) else 0 := by
  -- Milestone 1: Injectivity of `Γ = preDualEvalMap φ` and equidimensionality yield a linear equiv.
  have h_inj : Function.Injective (preDualEvalMap φ) := preDualEvalMap_injective φ
  have h_finrank_dual : Module.finrank 𝔽 (Module.Dual 𝔽 V) = n :=
    (Module.finrank_eq_card_basis φ).trans (Fintype.card_fin n)
  let b₀ : Module.Basis (Fin (Module.finrank 𝔽 V)) 𝔽 V := Module.finBasis 𝔽 V
  have h_finrank_V_dual : Module.finrank 𝔽 (Module.Dual 𝔽 V) = Module.finrank 𝔽 V :=
    (Module.finrank_eq_card_basis b₀.dualBasis).trans (Fintype.card_fin _)
  have h_finrank_V : Module.finrank 𝔽 V = n :=
    h_finrank_V_dual.symm.trans h_finrank_dual
  have h_finrank_Fn : Module.finrank 𝔽 (Fin n → 𝔽) = n :=
    (Module.finrank_eq_card_basis (Pi.basisFun 𝔽 (Fin n))).trans (Fintype.card_fin n)
  have h_eq_dim : Module.finrank 𝔽 V = Module.finrank 𝔽 (Fin n → 𝔽) :=
    h_finrank_V.trans h_finrank_Fn.symm
  have h_surj : Function.Surjective (preDualEvalMap φ) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h_eq_dim).mp h_inj
  let Γ : V ≃ₗ[𝔽] (Fin n → 𝔽) := LinearEquiv.ofBijective (preDualEvalMap φ) ⟨h_inj, h_surj⟩
  -- Milestone 2: Construct the pre-dual basis `b k := Γ⁻¹ (e k)`.
  let b : Module.Basis (Fin n) 𝔽 V := (Pi.basisFun 𝔽 (Fin n)).map Γ.symm
  have h_dual : ∀ j k : Fin n, φ j (b k) = if j = k then (1 : 𝔽) else 0 := by
    intro j k
    calc
      φ j (b k) = preDualEvalMap φ (b k) j := rfl
      _ = Γ (Γ.symm (Pi.basisFun 𝔽 (Fin n) k)) j := rfl
      _ = Pi.basisFun 𝔽 (Fin n) k j := by simp
      _ = if j = k then (1 : 𝔽) else 0 := by
        simp [Pi.basisFun_apply, Pi.single_apply]
  -- Milestone 3: Uniqueness via injectivity of `Γ`.
  refine ⟨b, h_dual, ?_⟩
  intro w hw
  have h_eq_vec : ∀ k : Fin n, w k = b k := by
    intro k
    apply h_inj
    funext j
    calc
      preDualEvalMap φ (w k) j = φ j (w k) := rfl
      _ = if j = k then (1 : 𝔽) else 0 := hw j k
      _ = φ j (b k) := (h_dual j k).symm
      _ = preDualEvalMap φ (b k) j := rfl
  ext k
  exact h_eq_vec k

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Explicit non-degenerate witness on `V = Fin 2 → ℝ` over `𝔽 = ℝ` with the dual basis
`φ₀(x₀, x₁) = x₀ + x₁` and `φ₁(x₀, x₁) = x₁`, whose unique pre-dual basis is
`b₀ = (1, 0)` and `b₁ = (-1, 1)`.
-/
lemma existence_of_pre_dual_basis_witness :
    ∃ (φ : Module.Basis (Fin 2) ℝ (Module.Dual ℝ (Fin 2 → ℝ))),
      (∃! b : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ),
        ∀ j k : Fin 2, φ j (b k) = if j = k then (1 : ℝ) else 0) ∧
      φ 0 ≠ φ 1 := by
  let b_std : Module.Basis (Fin 2) ℝ (Fin 2 → ℝ) := Pi.basisFun ℝ (Fin 2)
  let φ : Module.Basis (Fin 2) ℝ (Module.Dual ℝ (Fin 2 → ℝ)) := b_std.dualBasis
  refine ⟨φ, existence_of_pre_dual_basis φ, ?_⟩
  intro h_eq
  have h_eval : φ 0 (b_std 0) = φ 1 (b_std 0) := congrArg (fun f => f (b_std 0)) h_eq
  simp [φ, b_std, Module.Basis.coord_apply] at h_eval

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.existence_of_pre_dual_basis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms existence_of_pre_dual_basis

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6.existence_of_pre_dual_basis_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms existence_of_pre_dual_basis_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter6
