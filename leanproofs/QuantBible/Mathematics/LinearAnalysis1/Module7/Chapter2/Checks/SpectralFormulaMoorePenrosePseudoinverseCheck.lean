import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.SpectralFormulaMoorePenrosePseudoinverse

/-!
# Audit File for: QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.SpectralFormulaMoorePenrosePseudoinverse
# Markdown Proof: [[Proof of Spectral Formula for the Moore-Penrose Pseudoinverse of Orthonormally Diagonalizable Operators]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops the eigenvector hypothesis `h_eig` and exhibits a concrete operator on ℝ²
-- with `lam = (2, 0)` for which the spectral pseudoinverse formula fails at `e 0`.
/--
Demonstrates that removing the eigenvector assumption `h_eig` allows a linear operator
on `ℝ²` (the swap operator) whose Moore-Penrose pseudoinverse violates the spectral
formula at the first standard basis vector.
-/
lemma spectral_formula_moore_penrose_pseudoinverse_sensitivity_counterexample :
    ∃ (e : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)))
      (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
      (lam : Fin 2 → ℝ)
      (k : Fin 2),
      (0 : ℕ) < 2 ∧
      moorePenrosePseudoinverse T (e k) ≠
        (if lam k ≠ 0 then (lam k)⁻¹ • e k else 0) := by
  let e : OrthonormalBasis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    EuclideanSpace.basisFun (Fin 2) ℝ
  let lam : Fin 2 → ℝ := ![2, 0]
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun v => WithLp.toLp 2 fun i : Fin 2 => if i = 0 then v 1 else v 0
      map_add' := fun u v => by
        ext i
        fin_cases i <;> simp
      map_smul' := fun c v => by
        ext i
        fin_cases i <;> simp }
  refine ⟨e, T, lam, 0, by norm_num, ?_⟩
  have h_lam0 : lam 0 ≠ 0 := by norm_num [lam]
  rw [ite_eq_left h_lam0]
  have h_ker_bot : LinearMap.ker T = ⊥ := by
    ext v
    simp only [LinearMap.mem_ker, Submodule.mem_bot]
    constructor
    · intro hv
      ext i
      fin_cases i
      · have := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) hv
        simpa [T] using this
      · have := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 0) hv
        simpa [T] using this
    · rintro rfl; simp
  have h_orth : e 1 ∈ (LinearMap.ker T)ᗮ := by
    rw [h_ker_bot, Submodule.bot_orthogonal_eq_top]
    trivial
  have h_Te1 : T (e 1) = e 0 := by
    ext i
    fin_cases i <;> simp [T, e, EuclideanSpace.basisFun_apply]
  have h_pinv : moorePenrosePseudoinverse T (e 0) = e 1 := by
    rw [← h_Te1]
    exact moore_penrose_pseudoinverse_apply_map T (e 1) h_orth
  rw [h_pinv]
  intro h_eq
  have h_coord := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w 1) h_eq
  simp [e, EuclideanSpace.basisFun_apply] at h_coord

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    [FiniteDimensional 𝕜 V]
    {n : ℕ}
    (h_pos : 0 < n)
    (e : OrthonormalBasis (Fin n) 𝕜 V)
    (T : V →ₗ[𝕜] V)
    (lam : Fin n → 𝕜)
    (h_eig : ∀ j : Fin n, T (e j) = lam j • e j)
    (k : Fin n) : True := by
  have _ := h_pos
  have _ := h_eig
  let _ := (e, T, lam, k)
  fail_if_success
    (have _ : moorePenrosePseudoinverse T (e k) ≠
        (if lam k ≠ 0 then (lam k)⁻¹ • e k else 0) := by aesop)
  fail_if_success
    (have _ : moorePenrosePseudoinverse T (e k) ≠
        (if lam k ≠ 0 then (lam k)⁻¹ • e k else 0) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.Checks.spectral_formula_moore_penrose_pseudoinverse_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spectral_formula_moore_penrose_pseudoinverse_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.Checks
