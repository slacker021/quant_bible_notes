import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.FieldTheory.Minpoly.Field

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7, Chapter 2 - The Spectral Theorem
# Target: Theorem: Real Linear Factorization of the Minimal Polynomial of a Self-Adjoint Operator
# Markdown Proof:
  [[Proof of Real Linear Factorization of the Minimal Polynomial of a Self-Adjoint Operator.md]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, 7.13
  (ISBN 978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1 over
  `[RCLike 𝕜]` (covering both `ℝ` and `ℂ`). Additional Lean-only technical typeclasses:
  `[NormedAddCommGroup V]`, `[InnerProductSpace 𝕜 V]`, `[FiniteDimensional 𝕜 V]`.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2

open Polynomial

/--
If a monic polynomial `p` over `𝕜` divides a product of linear factors with real roots,
then `p` itself is a product of linear factors with real roots.
-/
private lemma monic_dvd_real_linear_prod
    {𝕜 : Type*} [RCLike 𝕜]
    {p : 𝕜[X]}
    (hp_monic : p.Monic)
    {s : Multiset ℝ}
    (h_dvd : p ∣ (s.map fun r : ℝ => X - C (r : 𝕜)).prod) :
    ∃ t : Multiset ℝ, p = (t.map fun r : ℝ => X - C (r : 𝕜)).prod := by
  classical
  induction s using Multiset.induction_on generalizing p with
  | empty =>
    refine ⟨0, ?_⟩
    simp only [Multiset.map_zero, Multiset.prod_zero] at h_dvd ⊢
    exact Polynomial.eq_one_of_monic_natDegree_zero hp_monic
      (Nat.eq_zero_of_le_zero (by simpa using Polynomial.natDegree_le_of_dvd h_dvd one_ne_zero))
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons] at h_dvd
    have h_irred : Irreducible (X - C (a : 𝕜)) := Polynomial.irreducible_X_sub_C (a : 𝕜)
    by_cases h_mem : (X - C (a : 𝕜)) ∣ p
    · rcases h_mem with ⟨q, rfl⟩
      have hq_monic : q.Monic := by
        have h_lin : (X - C (a : 𝕜)).Monic := monic_X_sub_C (a : 𝕜)
        exact h_lin.of_mul_monic_left hp_monic
      have hq_dvd : q ∣ (s.map fun r : ℝ => X - C (r : 𝕜)).prod := by
        exact (mul_dvd_mul_iff_left h_irred.ne_zero).mp h_dvd
      rcases ih hq_monic hq_dvd with ⟨t, ht⟩
      refine ⟨a ::ₘ t, ?_⟩
      simp [ht]
    · have h_cop : IsCoprime p (X - C (a : 𝕜)) := by
        exact (h_irred.coprime_iff_not_dvd.mpr h_mem).symm
      have hp_dvd : p ∣ (s.map fun r : ℝ => X - C (r : 𝕜)).prod := by
        exact h_cop.dvd_of_dvd_mul_left h_dvd
      exact ih hp_monic hp_dvd

/--
Establishes that the minimal polynomial of a self-adjoint operator on a finite-dimensional
inner product space over `ℝ` or `ℂ` factors into linear factors with real roots.
-/
theorem real_linear_factorization_minpoly_self_adjoint
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    (T : V →ₗ[𝕜] V)
    (h_sa : T.IsSymmetric) :
    ∃ roots : Multiset ℝ,
      minpoly 𝕜 T = (roots.map fun r : ℝ => X - C (r : 𝕜)).prod := by
  classical
  -- Milestone 1: By the spectral theorem, `T` has an orthonormal eigenbasis with real eigenvalues.
  let b := h_sa.eigenvectorBasis rfl
  let ev : Fin (Module.finrank 𝕜 V) → ℝ := h_sa.eigenvalues rfl
  let s : Multiset ℝ := Finset.univ.val.map ev
  let q : 𝕜[X] := (s.map fun r : ℝ => X - C (r : 𝕜)).prod
  -- Milestone 2: `q` annihilates every eigenvector in `b`, hence `q(T) = 0`.
  have h_aeval : Polynomial.aeval T q = 0 := by
    apply b.toBasis.ext
    intro i
    have h_factor_dvd : (X - C (ev i : 𝕜)) ∣ q := by
      change (X - C (ev i : 𝕜)) ∣ ((Finset.univ.val.map ev).map fun r : ℝ => X - C (r : 𝕜)).prod
      apply Multiset.dvd_prod
      exact Multiset.mem_map_of_mem _ (Multiset.mem_map_of_mem _ (Finset.mem_univ i))
    rcases h_factor_dvd with ⟨r, hr⟩
    rw [hr, mul_comm, map_mul, mul_apply_eq_comp, OrthonormalBasis.coe_toBasis]
    have h_eig : Polynomial.aeval T (X - C (ev i : 𝕜)) (b i) = 0 := by
      simp only [map_sub, aeval_X, aeval_C, LinearMap.sub_apply, Module.algebraMap_end_apply]
      have h_apply : T (b i) = (ev i : 𝕜) • b i := h_sa.apply_eigenvectorBasis rfl i
      rw [h_apply, sub_self]
    rw [h_eig, map_zero, LinearMap.zero_apply]
  -- Milestone 3: The minimal polynomial is monic and divides `q`.
  have h_monic : (minpoly 𝕜 T).Monic := minpoly.monic (LinearMap.isIntegral T)
  have h_dvd : minpoly 𝕜 T ∣ q := minpoly.dvd 𝕜 T h_aeval
  -- Milestone 4: Every monic divisor of a product of real linear factors has the same form.
  exact monic_dvd_real_linear_prod h_monic h_dvd

/--
Certifies that all premises of `real_linear_factorization_minpoly_self_adjoint` are jointly
satisfiable by the non-scalar self-adjoint reflection `T(x₁, x₂) = (x₁, -x₂)` on `ℝ²`.
-/
lemma real_linear_factorization_minpoly_self_adjoint_witness :
    ∃ (T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)),
      T.IsSymmetric ∧
      (∃ v : EuclideanSpace ℝ (Fin 2), T v ≠ v) := by
  let f : Fin 2 → ℝ := ![1, -1]
  let T : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => WithLp.toLp 2 (fun i => f i * x i)
      map_add' := fun x y => by ext i; simp [mul_add]
      map_smul' := fun c x => by ext i; simp [mul_left_comm] }
  refine ⟨T, ?_, ?_⟩
  · intro x y
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial]
    congr 1; ext i; ring
  · refine ⟨EuclideanSpace.single 1 1, ?_⟩
    intro h
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    simp [T, f, EuclideanSpace.single] at h1
    norm_num at h1

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.real_linear_factorization_minpoly_self_adjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms real_linear_factorization_minpoly_self_adjoint

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.real_linear_factorization_minpoly_self_adjoint_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms real_linear_factorization_minpoly_self_adjoint_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2
