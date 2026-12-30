-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Analysis.Complex.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7 - Operators on Inner Product Spaces, Chapter 1
# Target: Theorem: Minimal Polynomial and Eigenvalue Conjugation of the Adjoint
# Markdown Proof: [[Proof of Minimal Polynomial and Eigenvalue Conjugation of the Adjoint]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Thm. 7.11
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]` (unifying `ℝ` and `ℂ`),
  `[NormedAddCommGroup V]`, `[InnerProductSpace 𝕜 V]`, and `[FiniteDimensional 𝕜 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1

open scoped Polynomial

section AdjointEigenvalueAndMinpoly

variable {𝕜 : Type*} [RCLike 𝕜]
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows that taking the adjoint commutes with raising a linear operator to a natural power.
-/
private lemma adjoint_pow (T : V →ₗ[𝕜] V) (n : ℕ) :
    LinearMap.adjoint (T ^ n) = (LinearMap.adjoint T) ^ n := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [pow_succ, pow_succ]
    change LinearMap.adjoint ((T ^ n).comp T) = (LinearMap.adjoint T ^ n).comp (LinearMap.adjoint T)
    rw [LinearMap.adjoint_comp, ih]
    exact (Commute.pow_self (LinearMap.adjoint T) n).eq.symm

/--
Shows that taking the adjoint commutes with evaluating a polynomial after conjugating
its coefficients.
-/
private lemma aeval_adjoint_eq_adjoint_aeval
    (T : V →ₗ[𝕜] V) (p : Polynomial 𝕜) :
    Polynomial.aeval (LinearMap.adjoint T) (p.map (starRingEnd 𝕜)) =
      LinearMap.adjoint (Polynomial.aeval T p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp [Polynomial.map_add, map_add, hp, hq]
  | monomial n a =>
    rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial]
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    rw [smul_mul_assoc, one_mul, smul_mul_assoc, one_mul]
    rw [LinearMap.adjoint.map_smulₛₗ, adjoint_pow]

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)
/--
Shows that a scalar is an eigenvalue of a linear operator on a finite-dimensional inner
product space if and only if its complex conjugate is an eigenvalue of the adjoint.
-/
theorem eigenvalue_iff_conj_eigenvalue_adjoint
    (T : V →ₗ[𝕜] V) (lam : 𝕜) :
    Module.End.HasEigenvalue T lam ↔
      Module.End.HasEigenvalue (LinearMap.adjoint T) (starRingEnd 𝕜 lam) := by
  -- Milestone 1: Rewrite eigenvalue existence as non-injectivity of `T - lam • id`.
  set S : V →ₗ[𝕜] V := T - lam • LinearMap.id
  have h_adj_sub :
      LinearMap.adjoint S =
        LinearMap.adjoint T - (starRingEnd 𝕜 lam) • LinearMap.id := by
    simp [S, map_sub, LinearMap.adjoint.map_smulₛₗ]
  have h_eig_T :
      Module.End.HasEigenvalue T lam ↔ ¬ Function.Injective S := by
    rw [Module.End.hasEigenvalue_iff, Module.End.eigenspace_def]
    exact not_congr (LinearMap.ker_eq_bot (f := S))
  have h_eig_Tadj :
      Module.End.HasEigenvalue (LinearMap.adjoint T) (starRingEnd 𝕜 lam) ↔
        ¬ Function.Injective (LinearMap.adjoint S) := by
    rw [Module.End.hasEigenvalue_iff, Module.End.eigenspace_def, h_adj_sub]
    exact not_congr
      (LinearMap.ker_eq_bot
        (f := LinearMap.adjoint T - (starRingEnd 𝕜 lam) • (LinearMap.id : V →ₗ[𝕜] V)))
  -- Milestone 2: Chain finite-dimensional injectivity-surjectivity equivalence with adjoint duality.
  rw [h_eig_T, h_eig_Tadj]
  constructor
  · intro h_not_inj h_adj_inj
    have h_adj_surj : Function.Surjective (LinearMap.adjoint S) :=
      LinearMap.surjective_of_injective h_adj_inj
    have h_inj : Function.Injective S := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      obtain ⟨y, hy⟩ := h_adj_surj x
      have h_inner : @inner 𝕜 V _ x x = 0 := by
        calc
          @inner 𝕜 V _ x x = @inner 𝕜 V _ (LinearMap.adjoint S y) x := by rw [hy]
          _ = @inner 𝕜 V _ y (S x) := LinearMap.adjoint_inner_left S x y
          _ = @inner 𝕜 V _ y 0 := by rw [LinearMap.mem_ker.mp hx]
          _ = 0 := inner_zero_right y
      exact inner_self_eq_zero.mp h_inner
    exact h_not_inj h_inj
  · intro h_adj_not_inj h_inj
    have h_surj : Function.Surjective S :=
      LinearMap.surjective_of_injective h_inj
    have h_adj_inj : Function.Injective (LinearMap.adjoint S) := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro x hx
      obtain ⟨y, hy⟩ := h_surj x
      have h_inner : @inner 𝕜 V _ x x = 0 := by
        calc
          @inner 𝕜 V _ x x = @inner 𝕜 V _ x (S y) := by rw [hy]
          _ = @inner 𝕜 V _ (LinearMap.adjoint S x) y := (LinearMap.adjoint_inner_left S y x).symm
          _ = @inner 𝕜 V _ 0 y := by rw [LinearMap.mem_ker.mp hx]
          _ = 0 := inner_zero_left y
      exact inner_self_eq_zero.mp h_inner
    exact h_adj_not_inj h_adj_inj

/--
Shows that the minimal polynomial of the adjoint of a linear operator equals the
coefficient-wise conjugate of the minimal polynomial of the original operator.
-/
theorem minpoly_adjoint_eq_conj
    (T : V →ₗ[𝕜] V) :
    minpoly 𝕜 (LinearMap.adjoint T) = (minpoly 𝕜 T).map (starRingEnd 𝕜) := by
  set p := minpoly 𝕜 T
  set q := p.map (starRingEnd 𝕜)
  set r := minpoly 𝕜 (LinearMap.adjoint T)
  -- Milestone 1: `p` is monic and `q` is monic of the same degree.
  have h_int_T : IsIntegral 𝕜 T := Algebra.IsIntegral.isIntegral T
  have h_int_adj : IsIntegral 𝕜 (LinearMap.adjoint T) :=
    Algebra.IsIntegral.isIntegral (LinearMap.adjoint T)
  have h_p_monic : p.Monic := minpoly.monic h_int_T
  have h_q_monic : q.Monic := h_p_monic.map (starRingEnd 𝕜)
  have h_r_monic : r.Monic := minpoly.monic h_int_adj
  -- Milestone 2: `q` annihilates `T*`, so `r ∣ q`.
  have h_q_ann : Polynomial.aeval (LinearMap.adjoint T) q = 0 := by
    rw [aeval_adjoint_eq_adjoint_aeval T p, minpoly.aeval 𝕜 T, map_zero]
  have h_r_dvd_q : r ∣ q := minpoly.dvd 𝕜 (LinearMap.adjoint T) h_q_ann
  -- Milestone 3: `r.map conj` annihilates `(T*)* = T`, so `p ∣ r.map conj`.
  have h_rconj_ann : Polynomial.aeval T (r.map (starRingEnd 𝕜)) = 0 := by
    have h_eq := aeval_adjoint_eq_adjoint_aeval (LinearMap.adjoint T) r
    rw [LinearMap.adjoint_adjoint] at h_eq
    rw [h_eq, minpoly.aeval 𝕜 (LinearMap.adjoint T), map_zero]
  have h_p_dvd_rconj : p ∣ r.map (starRingEnd 𝕜) := minpoly.dvd 𝕜 T h_rconj_ann
  -- Milestone 4: Compare degrees and use monicity to conclude `r = q`.
  have h_deg_le : r.natDegree ≤ q.natDegree :=
    Polynomial.natDegree_le_of_dvd h_r_dvd_q h_q_monic.ne_zero
  have h_deg_ge : q.natDegree ≤ r.natDegree := by
    have h1 : p.natDegree ≤ (r.map (starRingEnd 𝕜)).natDegree :=
      Polynomial.natDegree_le_of_dvd h_p_dvd_rconj (h_r_monic.map (starRingEnd 𝕜)).ne_zero
    simpa [q, Polynomial.natDegree_map_eq_of_injective (starRingEnd 𝕜).injective] using h1
  have h_deg_eq : r.natDegree = q.natDegree := le_antisymm h_deg_le h_deg_ge
  rcases h_r_dvd_q with ⟨s, hs⟩
  have h_s_ne : s ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hs
    exact h_q_monic.ne_zero hs
  have h_s_deg : s.natDegree = 0 := by
    have hmul : q.natDegree = r.natDegree + s.natDegree := by
      rw [hs, Polynomial.natDegree_mul h_r_monic.ne_zero h_s_ne]
    omega
  have h_s_lc : s.leadingCoeff = 1 := by
    have hlc : q.leadingCoeff = r.leadingCoeff * s.leadingCoeff := by
      rw [hs, Polynomial.leadingCoeff_mul]
    rw [h_q_monic.leadingCoeff, h_r_monic.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have h_s_one : s = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero h_s_deg]
    have hc : s.coeff 0 = 1 := by
      rw [← h_s_deg, ← Polynomial.leadingCoeff, h_s_lc]
    rw [hc, map_one]
  rw [h_s_one, mul_one] at hs
  exact hs.symm

end AdjointEigenvalueAndMinpoly

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that there exists a non-trivial finite-dimensional complex inner product space
and a non-zero operator satisfying the hypotheses of both conjugation theorems.
-/
lemma minpoly_and_eigenvalue_conjugation_witness :
    ∃ (T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)),
      T ≠ 0 ∧
      minpoly ℂ (LinearMap.adjoint T) = (minpoly ℂ T).map (starRingEnd ℂ) := by
  refine ⟨LinearMap.id, ?_, minpoly_adjoint_eq_conj LinearMap.id⟩
  intro h_zero
  have h_eval := LinearMap.congr_fun h_zero (EuclideanSpace.single 0 (1 : ℂ))
  have h_coord := congr_arg (fun v : EuclideanSpace ℂ (Fin 2) => v 0) h_eval
  simp at h_coord

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.eigenvalue_iff_conj_eigenvalue_adjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eigenvalue_iff_conj_eigenvalue_adjoint

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.minpoly_adjoint_eq_conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms minpoly_adjoint_eq_conj

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1.minpoly_and_eigenvalue_conjugation_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms minpoly_and_eigenvalue_conjugation_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter1
