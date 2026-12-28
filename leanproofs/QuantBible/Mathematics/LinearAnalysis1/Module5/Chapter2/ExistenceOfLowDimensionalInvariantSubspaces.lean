-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Algebra.Polynomial.AlgebraMap
import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.ExistenceOfEigenvaluesComplex
import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.IdentificationOfEigenvaluesWithZerosOfTheMinimalPolynomial

/-!
# Volume: Linear Analysis 1
# Chapter: Module 5, Chapter 2 - The Minimal Polynomial
# Target: Theorem: Existence of Low-Dimensional Invariant Subspaces
# Markdown Proof:
  [[Proof of Existence of Low-Dimensional Invariant Subspaces]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Theorems 5.26 & 5.34
  (DOI: 10.1007/978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses:
  `[Field 𝔽]`, `[AddCommGroup V]`, `[Module 𝔽 V]`, `[FiniteDimensional 𝔽 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2

open Polynomial

-- Zone 4: Private Algebraic Helper Lemmas
/--
Given an eigenvector `v₁ ≠ 0` of `T` with eigenvalue `lam₁`, and a nonzero eigenvector
`v₂ + U` of the quotient operator `T / U` on `V ⧸ U` (where `U = span {v₁}`), the span
`W = span {v₁, v₂}` is a 2-dimensional `T`-invariant subspace of `V`.
-/
private lemma two_dim_invariant_of_eig_and_quot_eig
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    (T : V →ₗ[𝔽] V)
    (lam₁ : 𝔽) (v₁ : V) (hv₁_ne : v₁ ≠ 0) (hv₁_eig : T v₁ = lam₁ • v₁)
    (lam₂ : 𝔽) (v₂ : V) (hv₂_not_mem : v₂ ∉ Submodule.span 𝔽 {v₁})
    (hv₂_quot : T v₂ - lam₂ • v₂ ∈ Submodule.span 𝔽 {v₁}) :
    ∃ W : Submodule 𝔽 V, (∀ w ∈ W, T w ∈ W) ∧ Module.finrank 𝔽 W = 2 := by
  obtain ⟨α, hα⟩ := Submodule.mem_span_singleton.mp hv₂_quot
  have hTv₂ : T v₂ = α • v₁ + lam₂ • v₂ := by
    exact eq_add_of_sub_eq hα.symm
  let W : Submodule 𝔽 V := Submodule.span 𝔽 {v₁, v₂}
  have hW_inv : ∀ w ∈ W, T w ∈ W := by
    intro w hw
    have hmem₁ : v₁ ∈ W := Submodule.subset_span (by simp)
    have hmem₂ : v₂ ∈ W := Submodule.subset_span (by simp)
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hx₂
      · rw [hv₁_eig]
        exact W.smul_mem lam₁ hmem₁
      · rw [Set.mem_singleton_iff.mp hx₂, hTv₂]
        exact W.add_mem (W.smul_mem α hmem₁) (W.smul_mem lam₂ hmem₂)
    · rw [map_zero]; exact W.zero_mem
    · intro x y _ _ hx hy; rw [map_add]; exact W.add_mem hx hy
    · intro c x _ hx; rw [map_smul]; exact W.smul_mem c hx
  have h_linind : LinearIndependent 𝔽 ![v₁, v₂] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : g 0 • v₁ + g 1 • v₂ = 0 := by
      simpa [Fin.sum_univ_two] using hg
    have hg1 : g 1 = 0 := by
      by_contra h1
      have : v₂ ∈ Submodule.span 𝔽 {v₁} := by
        rw [Submodule.mem_span_singleton]
        refine ⟨-(g 1)⁻¹ * g 0, ?_⟩
        have h2 : g 1 • v₂ = -(g 0 • v₁) := eq_neg_of_add_eq_zero_right hsum
        have h3 := congrArg (fun x => (g 1)⁻¹ • x) h2
        simp only [smul_smul, inv_mul_cancel₀ h1, one_smul, smul_neg] at h3
        simpa [neg_mul] using h3.symm
      exact hv₂_not_mem this
    have hg0 : g 0 = 0 := by
      rw [hg1, zero_smul, add_zero] at hsum
      exact (smul_eq_zero.mp hsum).resolve_right hv₁_ne
    intro i
    fin_cases i
    · exact hg0
    · exact hg1
  have hW_eq : W = Submodule.span 𝔽 (Set.range ![v₁, v₂]) := by
    dsimp [W]
    congr 1
    ext x
    simp [Set.pair_comm, or_comm]
  have hW_dim : Module.finrank 𝔽 W = 2 := by
    rw [hW_eq, finrank_span_eq_card h_linind, Fintype.card_fin]
  exact ⟨W, hW_inv, hW_dim⟩

/--
If `U = span {v₁}` is a 1-dimensional `T`-invariant subspace and the quotient operator
`T / U` has a nonzero eigenvector, then `V` has a 2-dimensional `T`-invariant subspace.
-/
private lemma quotient_operator_eigenvector_gives_two_dim
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    (T : V →ₗ[𝔽] V)
    (lam₁ : 𝔽) (v₁ : V) (hv₁_ne : v₁ ≠ 0) (hv₁_eig : T v₁ = lam₁ • v₁) :
    let U := Submodule.span 𝔽 {v₁}
    let hU_inv : U ≤ U.comap T := by
      intro x hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      change T (c • v₁) ∈ U
      rw [map_smul, hv₁_eig, smul_smul]
      exact Submodule.mem_span_singleton.mpr ⟨c * lam₁, rfl⟩
    ∀ (lam₂ : 𝔽) (q : V ⧸ U), q ≠ 0 →
      U.mapQ U T hU_inv q = lam₂ • q →
      ∃ W : Submodule 𝔽 V, (∀ w ∈ W, T w ∈ W) ∧ Module.finrank 𝔽 W = 2 := by
  intro U hU_inv lam₂ q hq_ne hq_eig
  obtain ⟨v₂, rfl⟩ := Submodule.Quotient.mk_surjective U q
  have hv₂_not_mem : v₂ ∉ U := by
    intro hmem
    exact hq_ne ((Submodule.Quotient.mk_eq_zero U).mpr hmem)
  have hsub : Submodule.Quotient.mk (p := U) (T v₂ - lam₂ • v₂) = 0 := by
    change U.mapQ U T hU_inv (Submodule.Quotient.mk v₂) - lam₂ • Submodule.Quotient.mk v₂ = 0
    exact sub_eq_zero.mpr hq_eig
  have hv₂_quot : T v₂ - lam₂ • v₂ ∈ U := (Submodule.Quotient.mk_eq_zero U).mp hsub
  exact two_dim_invariant_of_eig_and_quot_eig T lam₁ v₁ hv₁_ne hv₁_eig lam₂ v₂ hv₂_not_mem hv₂_quot

/--
Given a nonreal root `z ∈ ℂ` (`z.im ≠ 0`) of `(minpoly ℝ T).map (algebraMap ℝ ℂ)`,
the real irreducible quadratic `X^2 + b X + c` with `b = -2 * z.re`, `c = z.re^2 + z.im^2`
divides `minpoly ℝ T` in `ℝ[X]`.
-/
private lemma real_irreducible_quadratic_dvd_of_nonreal_root
    (p : ℝ[X]) (z : ℂ) (hz_im : z.im ≠ 0)
    (hz_root : (p.map (algebraMap ℝ ℂ)).eval z = 0) :
    let b : ℝ := -2 * z.re
    let c : ℝ := z.re ^ 2 + z.im ^ 2
    b ^ 2 < 4 * c ∧ (X ^ 2 + C b * X + C c) ∣ p := by
  intro b c
  have hdisc : b ^ 2 < 4 * c := by
    have : 4 * c - b ^ 2 = 4 * z.im ^ 2 := by ring
    nlinarith [sq_pos_of_ne_zero hz_im]
  set q : ℝ[X] := X ^ 2 + C b * X + C c
  have hq_monic : q.Monic := by
    have h1 : (X ^ 2 : ℝ[X]).degree > (C b * X + C c : ℝ[X]).degree := by
      calc (C b * X + C c : ℝ[X]).degree
          ≤ max (C b * X : ℝ[X]).degree (C c : ℝ[X]).degree := degree_add_le _ _
        _ < (2 : WithBot ℕ) := by
          rw [max_lt_iff]
          constructor
          · calc (C b * X : ℝ[X]).degree
                ≤ (C b : ℝ[X]).degree + (X : ℝ[X]).degree := degree_mul_le _ _
              _ ≤ 0 + 1 := add_le_add degree_C_le (by rw [degree_X])
              _ < (2 : WithBot ℕ) := by norm_num
          · exact lt_of_le_of_lt degree_C_le (by norm_num)
        _ = (X ^ 2 : ℝ[X]).degree := by rw [degree_X_pow]; rfl
    simpa [q, add_assoc] using (monic_X_pow 2).add_of_left h1
  have hq_eval_z : (q.map (algebraMap ℝ ℂ)).eval z = 0 := by
    apply Complex.ext
    · simp [q, b, c, sq]
      ring
    · simp [q, b, c, sq]
      ring
  have hr_deg : (p %ₘ q).degree < (2 : WithBot ℕ) := by
    have hq_deg : q.degree = (2 : WithBot ℕ) := by
      have h1 : (C b * X + C c : ℝ[X]).degree < (X ^ 2 : ℝ[X]).degree := by
        calc (C b * X + C c : ℝ[X]).degree
            ≤ max (C b * X : ℝ[X]).degree (C c : ℝ[X]).degree := degree_add_le _ _
          _ < (2 : WithBot ℕ) := by
            rw [max_lt_iff]
            constructor
            · calc (C b * X : ℝ[X]).degree
                  ≤ (C b : ℝ[X]).degree + (X : ℝ[X]).degree := degree_mul_le _ _
                _ ≤ 0 + 1 := add_le_add degree_C_le (by rw [degree_X])
                _ < (2 : WithBot ℕ) := by norm_num
            · exact lt_of_le_of_lt degree_C_le (by norm_num)
          _ = (X ^ 2 : ℝ[X]).degree := by rw [degree_X_pow]; rfl
      rw [show q = X ^ 2 + (C b * X + C c) by ring, degree_add_eq_left_of_degree_lt h1,
        degree_X_pow]
      rfl
    calc (p %ₘ q).degree < q.degree := degree_modByMonic_lt p hq_monic
      _ = (2 : WithBot ℕ) := hq_deg
  have hr_eq : p %ₘ q = C ((p %ₘ q).coeff 0) + C ((p %ₘ q).coeff 1) * X := by
    ext n
    match n with
    | 0 => simp
    | 1 => simp
    | n + 2 =>
      have hlt : (p %ₘ q).degree < ((n + 2 : ℕ) : WithBot ℕ) :=
        lt_of_lt_of_le hr_deg (by exact_mod_cast (by omega : 2 ≤ n + 2))
      rw [coeff_eq_zero_of_degree_lt hlt]
      simp
  have hr_eval_z : ((p %ₘ q).map (algebraMap ℝ ℂ)).eval z = 0 := by
    have hdiv := modByMonic_add_div p q
    have hmap := congrArg (fun f : ℝ[X] => (f.map (algebraMap ℝ ℂ)).eval z) hdiv
    simp only [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul] at hmap
    rw [hq_eval_z, zero_mul, add_zero, hz_root] at hmap
    exact hmap
  rw [hr_eq] at hr_eval_z
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    eval_add, eval_mul, eval_C, eval_X] at hr_eval_z
  have hc1 : (p %ₘ q).coeff 1 = 0 := by
    have him := congrArg Complex.im hr_eval_z
    simp at him
    exact him.resolve_right hz_im
  have hc0 : (p %ₘ q).coeff 0 = 0 := by
    have hre := congrArg Complex.re hr_eval_z
    simp [hc1] at hre
    exact hre
  have hr_zero : p %ₘ q = 0 := by
    rw [hr_eq, hc0, hc1]
    simp
  exact ⟨hdisc, (modByMonic_eq_zero_iff_dvd hq_monic).mp hr_zero⟩

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)
/--
Part 1 (Complex case): Every linear operator on a finite-dimensional complex vector
space of dimension at least 2 has a 2-dimensional invariant subspace.
-/
theorem exists_two_dim_invariant_subspace_complex
    {V : Type*}
    [AddCommGroup V]
    [Module ℂ V]
    [FiniteDimensional ℂ V]
    (h_dim : 2 ≤ Module.finrank ℂ V)
    (T : V →ₗ[ℂ] V) :
    ∃ W : Submodule ℂ V, (∀ w ∈ W, T w ∈ W) ∧ Module.finrank ℂ W = 2 := by
  by_cases h2 : Module.finrank ℂ V = 2
  · exact ⟨⊤, fun _ _ => Submodule.mem_top, by rw [finrank_top, h2]⟩
  · have h3 : 3 ≤ Module.finrank ℂ V := by omega
    obtain ⟨lam₁, v₁, hv₁_ne, hv₁_eig⟩ :=
      QuantBible.LinearAnalysis1.Module5.Chapter2.exists_eigenvalue_complex (by omega) T
    let U : Submodule ℂ V := Submodule.span ℂ {v₁}
    have hU_dim : Module.finrank ℂ U = 1 := finrank_span_singleton hv₁_ne
    have hQ_dim : 1 ≤ Module.finrank ℂ (V ⧸ U) := by
      have hsum := Submodule.finrank_quotient_add_finrank U
      omega
    have hU_inv : U ≤ U.comap T := by
      intro x hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      change T (c • v₁) ∈ U
      rw [map_smul, hv₁_eig, smul_smul]
      exact Submodule.mem_span_singleton.mpr ⟨c * lam₁, rfl⟩
    let Q : (V ⧸ U) →ₗ[ℂ] (V ⧸ U) := U.mapQ U T hU_inv
    obtain ⟨lam₂, q, hq_ne, hq_eig⟩ :=
      QuantBible.LinearAnalysis1.Module5.Chapter2.exists_eigenvalue_complex hQ_dim Q
    exact quotient_operator_eigenvector_gives_two_dim T lam₁ v₁ hv₁_ne hv₁_eig lam₂ q hq_ne hq_eig

/--
Part 1 (Real case): Every linear operator on a finite-dimensional real vector
space of dimension at least 2 has a 2-dimensional invariant subspace.
-/
theorem exists_two_dim_invariant_subspace_real
    {V : Type*}
    [AddCommGroup V]
    [Module ℝ V]
    [FiniteDimensional ℝ V]
    (h_dim : 2 ≤ Module.finrank ℝ V)
    (T : V →ₗ[ℝ] V) :
    ∃ W : Submodule ℝ V, (∀ w ∈ W, T w ∈ W) ∧ Module.finrank ℝ W = 2 := by
  by_cases h2 : Module.finrank ℝ V = 2
  · exact ⟨⊤, fun _ _ => Submodule.mem_top, by rw [finrank_top, h2]⟩
  · have h_nontrivial : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    let p : ℝ[X] := minpoly ℝ T
    have h_int : IsIntegral ℝ T := Algebra.IsIntegral.isIntegral T
    have hp_monic : p.Monic := minpoly.monic h_int
    have hp_deg_pos : 0 < p.natDegree := minpoly.natDegree_pos h_int
    have hpC_pos_deg : 0 < (p.map (algebraMap ℝ ℂ)).degree := by
      rw [degree_map_eq_of_leadingCoeff_ne_zero (algebraMap ℝ ℂ)
        (by rw [hp_monic.leadingCoeff, map_one]; exact one_ne_zero)]
      rw [degree_eq_natDegree hp_monic.ne_zero]
      exact WithBot.coe_lt_coe.mpr hp_deg_pos
    obtain ⟨z, hz_root⟩ := Complex.exists_root hpC_pos_deg
    by_cases hz_im : z.im = 0
    · -- Real root: `T` has a real eigenvalue `lam₁ = z.re`.
      have hz_eq : z = algebraMap ℝ ℂ z.re := by
        apply Complex.ext <;> simp [hz_im]
      have h_eval_real : p.eval z.re = 0 := by
        have h : (p.map (algebraMap ℝ ℂ)).eval (algebraMap ℝ ℂ z.re) = 0 := by
          rw [← hz_eq]; exact hz_root
        rw [eval_map, eval₂_hom] at h
        exact (map_eq_zero (algebraMap ℝ ℂ)).mp h
      obtain ⟨v₁, hv₁_ne, hv₁_eig⟩ :=
        (eigenvalues_iff_minpoly_eval_eq_zero T z.re).mpr h_eval_real
      let U : Submodule ℝ V := Submodule.span ℝ {v₁}
      have hU_dim : Module.finrank ℝ U = 1 := finrank_span_singleton hv₁_ne
      have hQ_dim : 1 ≤ Module.finrank ℝ (V ⧸ U) := by
        have hsum := Submodule.finrank_quotient_add_finrank U
        omega
      have hU_inv : U ≤ U.comap T := by
        intro x hx
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
        change T (c • v₁) ∈ U
        rw [map_smul, hv₁_eig, smul_smul]
        exact Submodule.mem_span_singleton.mpr ⟨c * z.re, rfl⟩
      let Q : (V ⧸ U) →ₗ[ℝ] (V ⧸ U) := U.mapQ U T hU_inv
      have hQ_nontrivial : Nontrivial (V ⧸ U) :=
        Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
      have hQ_int : IsIntegral ℝ Q := Algebra.IsIntegral.isIntegral Q
      let pQ : ℝ[X] := minpoly ℝ Q
      have hpQ_monic : pQ.Monic := minpoly.monic hQ_int
      have hpQ_deg_pos : 0 < pQ.natDegree := minpoly.natDegree_pos hQ_int
      have hpQC_pos_deg : 0 < (pQ.map (algebraMap ℝ ℂ)).degree := by
        rw [degree_map_eq_of_leadingCoeff_ne_zero (algebraMap ℝ ℂ)
          (by rw [hpQ_monic.leadingCoeff, map_one]; exact one_ne_zero)]
        rw [degree_eq_natDegree hpQ_monic.ne_zero]
        exact WithBot.coe_lt_coe.mpr hpQ_deg_pos
      obtain ⟨w, hw_root⟩ := Complex.exists_root hpQC_pos_deg
      by_cases hw_im : w.im = 0
      · -- Quotient operator `Q` has a real eigenvalue `w.re`.
        have hw_eq : w = algebraMap ℝ ℂ w.re := by
          apply Complex.ext <;> simp [hw_im]
        have h_eval_Q : pQ.eval w.re = 0 := by
          have h : (pQ.map (algebraMap ℝ ℂ)).eval (algebraMap ℝ ℂ w.re) = 0 := by
            rw [← hw_eq]; exact hw_root
          rw [eval_map, eval₂_hom] at h
          exact (map_eq_zero (algebraMap ℝ ℂ)).mp h
        obtain ⟨q, hq_ne, hq_eig⟩ :=
          (eigenvalues_iff_minpoly_eval_eq_zero Q w.re).mpr h_eval_Q
        exact quotient_operator_eigenvector_gives_two_dim T z.re v₁ hv₁_ne hv₁_eig w.re q hq_ne hq_eig
      · -- Quotient operator `Q` has a nonreal root `w`, so `pQ` (hence `p`) has an irreducible quadratic factor.
        have hpQ_dvd_p : pQ ∣ p := by
          refine minpoly.dvd ℝ Q ?_
          apply LinearMap.ext
          intro x
          obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective U x
          have hpow : ∀ k : ℕ, (Q ^ k) (Submodule.Quotient.mk v) =
              Submodule.Quotient.mk ((T ^ k) v) := by
            intro k
            induction k with
            | zero => rfl
            | succ k ih =>
              calc (Q ^ (k + 1)) (Submodule.Quotient.mk v)
                  = Q ((Q ^ k) (Submodule.Quotient.mk v)) := by rw [pow_succ']; rfl
                _ = Q (Submodule.Quotient.mk ((T ^ k) v)) := by rw [ih]
                _ = Submodule.Quotient.mk (T ((T ^ k) v)) := rfl
                _ = Submodule.Quotient.mk ((T ^ (k + 1)) v) := by rw [pow_succ']; rfl
          have haeval_Q : ∀ f : ℝ[X],
              aeval Q f (Submodule.Quotient.mk v) = Submodule.Quotient.mk (aeval T f v) := by
            intro f
            induction f using Polynomial.induction_on' with
            | add f g hf hg => simp [map_add, hf, hg]
            | monomial n c =>
              simp [aeval_monomial, Algebra.algebraMap_eq_smul_one, hpow n]
          rw [haeval_Q p, minpoly.aeval ℝ T]
          rfl
        obtain ⟨hdisc, hq_dvd_pQ⟩ := real_irreducible_quadratic_dvd_of_nonreal_root pQ w hw_im hw_root
        set b : ℝ := -2 * w.re
        set c : ℝ := w.re ^ 2 + w.im ^ 2
        set q : ℝ[X] := X ^ 2 + C b * X + C c
        have hq_dvd_p : q ∣ p := dvd_trans hq_dvd_pQ hpQ_dvd_p
        obtain ⟨s, hs⟩ := hq_dvd_p
        have hs_ne : s ≠ 0 := by
          intro hs0; rw [hs0, mul_zero] at hs; exact hp_monic.ne_zero hs
        have hq_deg : q.natDegree = 2 := by
          have h1 : (C b * X + C c : ℝ[X]).degree < (X ^ 2 : ℝ[X]).degree := by
            calc (C b * X + C c : ℝ[X]).degree
                ≤ max (C b * X : ℝ[X]).degree (C c : ℝ[X]).degree := degree_add_le _ _
              _ < (2 : WithBot ℕ) := by
                rw [max_lt_iff]
                constructor
                · calc (C b * X : ℝ[X]).degree
                      ≤ (C b : ℝ[X]).degree + (X : ℝ[X]).degree := degree_mul_le _ _
                    _ ≤ 0 + 1 := add_le_add degree_C_le (by rw [degree_X])
                    _ < (2 : WithBot ℕ) := by norm_num
                · exact lt_of_le_of_lt degree_C_le (by norm_num)
              _ = (X ^ 2 : ℝ[X]).degree := by rw [degree_X_pow]; rfl
          have hqd : q.degree = (2 : WithBot ℕ) := by
            rw [show q = X ^ 2 + (C b * X + C c) by ring, degree_add_eq_left_of_degree_lt h1,
              degree_X_pow]
            rfl
          exact natDegree_eq_of_degree_eq_some hqd
        have hs_deg_lt : s.natDegree < p.natDegree := by
          have hq_ne : q ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hq_deg; omega
          have := natDegree_mul hq_ne hs_ne
          rw [← hs, hq_deg] at this
          omega
        have hs_aeval_ne : aeval T s ≠ 0 := by
          intro hzero
          have h_le : p.natDegree ≤ s.natDegree :=
            Polynomial.natDegree_le_of_dvd (minpoly.dvd ℝ T hzero) hs_ne
          omega
        have hex_v : ∃ v : V, aeval T s v ≠ 0 := by
          by_contra h
          push Not at h
          exact hs_aeval_ne (LinearMap.ext h)
        obtain ⟨v, hv⟩ := hex_v
        set u : V := aeval T s v
        have hquad : T (T u) + b • T u + c • u = 0 := by
          have h0 : aeval T (q * s) v = 0 := by
            rw [← hs, minpoly.aeval ℝ T]; rfl
          rw [map_mul, mul_apply_eq_comp] at h0
          simpa [q, u, pow_two, mul_apply_eq_comp, map_add, map_smul,
            Algebra.algebraMap_eq_smul_one] using h0
        have h_linind : LinearIndependent ℝ ![u, T u] := by
          rw [Fintype.linearIndependent_iff]
          intro g hg
          have hsum : g 0 • u + g 1 • T u = 0 := by simpa [Fin.sum_univ_two] using hg
          have hg1 : g 1 = 0 := by
            by_contra h1
            have hTu : T u = (-(g 1)⁻¹ * g 0) • u := by
              have h2 : g 1 • T u = -(g 0 • u) := eq_neg_of_add_eq_zero_right hsum
              have h3 := congrArg (fun x => (g 1)⁻¹ • x) h2
              simp only [smul_smul, inv_mul_cancel₀ h1, one_smul, smul_neg] at h3
              simpa [neg_mul] using h3
            set μ : ℝ := -(g 1)⁻¹ * g 0
            rw [hTu, map_smul, hTu, smul_smul] at hquad
            have hcomb : (μ ^ 2 + b * μ + c) • u = 0 := by
              have : (μ * μ) • u + b • μ • u + c • u = (μ ^ 2 + b * μ + c) • u := by
                rw [smul_smul, ← add_smul, ← add_smul]; congr 1; ring
              rw [← this]; exact hquad
            have hpos : 0 < μ ^ 2 + b * μ + c := by
              have hsq : μ ^ 2 + b * μ + c = (μ + b / 2) ^ 2 + (c - b ^ 2 / 4) := by ring
              rw [hsq]; nlinarith [sq_nonneg (μ + b / 2)]
            exact hv ((smul_eq_zero.mp hcomb).resolve_left (ne_of_gt hpos))
          have hg0 : g 0 = 0 := by
            rw [hg1, zero_smul, add_zero] at hsum
            exact (smul_eq_zero.mp hsum).resolve_right hv
          intro i
          fin_cases i
          · exact hg0
          · exact hg1
        let W : Submodule ℝ V := Submodule.span ℝ {u, T u}
        have hW_inv : ∀ x ∈ W, T x ∈ W := by
          intro x hx
          have hmem₁ : u ∈ W := Submodule.subset_span (by simp)
          have hmem₂ : T u ∈ W := Submodule.subset_span (by simp)
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
          · intro y hy
            rcases Set.mem_insert_iff.mp hy with rfl | hy₂
            · exact hmem₂
            · rw [Set.mem_singleton_iff.mp hy₂]
              have hTTu : T (T u) = (-c) • u + (-b) • T u := by
                have hadd : T (T u) + (b • T u + c • u) = 0 := by
                  simpa [add_assoc] using hquad
                rw [eq_neg_of_add_eq_zero_left hadd, neg_add, add_comm]
                simp [neg_smul]
              rw [hTTu]
              exact W.add_mem (W.smul_mem (-c) hmem₁) (W.smul_mem (-b) hmem₂)
          · rw [map_zero]; exact W.zero_mem
          · intro x₁ x₂ _ _ hx₁ hx₂; rw [map_add]; exact W.add_mem hx₁ hx₂
          · intro r x₁ _ hx₁; rw [map_smul]; exact W.smul_mem r hx₁
        have hW_eq : W = Submodule.span ℝ (Set.range ![u, T u]) := by
          dsimp [W]
          congr 1
          ext x
          simp [Set.pair_comm, or_comm]
        have hW_dim : Module.finrank ℝ W = 2 := by
          rw [hW_eq, finrank_span_eq_card h_linind, Fintype.card_fin]
        exact ⟨W, hW_inv, hW_dim⟩
    · -- Nonreal root `z` of `p`: `p` has an irreducible quadratic factor `q = X^2 + b X + c`.
      obtain ⟨hdisc, hq_dvd_p⟩ := real_irreducible_quadratic_dvd_of_nonreal_root p z hz_im hz_root
      set b : ℝ := -2 * z.re
      set c : ℝ := z.re ^ 2 + z.im ^ 2
      set q : ℝ[X] := X ^ 2 + C b * X + C c
      obtain ⟨s, hs⟩ := hq_dvd_p
      have hs_ne : s ≠ 0 := by
        intro hs0; rw [hs0, mul_zero] at hs; exact hp_monic.ne_zero hs
      have hq_deg : q.natDegree = 2 := by
        have h1 : (C b * X + C c : ℝ[X]).degree < (X ^ 2 : ℝ[X]).degree := by
          calc (C b * X + C c : ℝ[X]).degree
              ≤ max (C b * X : ℝ[X]).degree (C c : ℝ[X]).degree := degree_add_le _ _
            _ < (2 : WithBot ℕ) := by
              rw [max_lt_iff]
              constructor
              · calc (C b * X : ℝ[X]).degree
                    ≤ (C b : ℝ[X]).degree + (X : ℝ[X]).degree := degree_mul_le _ _
                  _ ≤ 0 + 1 := add_le_add degree_C_le (by rw [degree_X])
                  _ < (2 : WithBot ℕ) := by norm_num
              · exact lt_of_le_of_lt degree_C_le (by norm_num)
            _ = (X ^ 2 : ℝ[X]).degree := by rw [degree_X_pow]; rfl
        have hqd : q.degree = (2 : WithBot ℕ) := by
          rw [show q = X ^ 2 + (C b * X + C c) by ring, degree_add_eq_left_of_degree_lt h1,
            degree_X_pow]
          rfl
        exact natDegree_eq_of_degree_eq_some hqd
      have hs_deg_lt : s.natDegree < p.natDegree := by
        have hq_ne : q ≠ 0 := by intro h0; rw [h0, natDegree_zero] at hq_deg; omega
        have := natDegree_mul hq_ne hs_ne
        rw [← hs, hq_deg] at this
        omega
      have hs_aeval_ne : aeval T s ≠ 0 := by
        intro hzero
        have h_le : p.natDegree ≤ s.natDegree :=
          Polynomial.natDegree_le_of_dvd (minpoly.dvd ℝ T hzero) hs_ne
        omega
      have hex_v : ∃ v : V, aeval T s v ≠ 0 := by
        by_contra h
        push Not at h
        exact hs_aeval_ne (LinearMap.ext h)
      obtain ⟨v, hv⟩ := hex_v
      set u : V := aeval T s v
      have hquad : T (T u) + b • T u + c • u = 0 := by
        have h0 : aeval T (q * s) v = 0 := by
          rw [← hs, minpoly.aeval ℝ T]; rfl
        rw [map_mul, mul_apply_eq_comp] at h0
        simpa [q, u, pow_two, mul_apply_eq_comp, map_add, map_smul,
          Algebra.algebraMap_eq_smul_one] using h0
      have h_linind : LinearIndependent ℝ ![u, T u] := by
        rw [Fintype.linearIndependent_iff]
        intro g hg
        have hsum : g 0 • u + g 1 • T u = 0 := by simpa [Fin.sum_univ_two] using hg
        have hg1 : g 1 = 0 := by
          by_contra h1
          have hTu : T u = (-(g 1)⁻¹ * g 0) • u := by
            have h2 : g 1 • T u = -(g 0 • u) := eq_neg_of_add_eq_zero_right hsum
            have h3 := congrArg (fun x => (g 1)⁻¹ • x) h2
            simp only [smul_smul, inv_mul_cancel₀ h1, one_smul, smul_neg] at h3
            simpa [neg_mul] using h3
          set μ : ℝ := -(g 1)⁻¹ * g 0
          rw [hTu, map_smul, hTu, smul_smul] at hquad
          have hcomb : (μ ^ 2 + b * μ + c) • u = 0 := by
            have : (μ * μ) • u + b • μ • u + c • u = (μ ^ 2 + b * μ + c) • u := by
              rw [smul_smul, ← add_smul, ← add_smul]; congr 1; ring
            rw [← this]; exact hquad
          have hpos : 0 < μ ^ 2 + b * μ + c := by
            have hsq : μ ^ 2 + b * μ + c = (μ + b / 2) ^ 2 + (c - b ^ 2 / 4) := by ring
            rw [hsq]; nlinarith [sq_nonneg (μ + b / 2)]
          exact hv ((smul_eq_zero.mp hcomb).resolve_left (ne_of_gt hpos))
        have hg0 : g 0 = 0 := by
          rw [hg1, zero_smul, add_zero] at hsum
          exact (smul_eq_zero.mp hsum).resolve_right hv
        intro i
        fin_cases i
        · exact hg0
        · exact hg1
      let W : Submodule ℝ V := Submodule.span ℝ {u, T u}
      have hW_inv : ∀ x ∈ W, T x ∈ W := by
        intro x hx
        have hmem₁ : u ∈ W := Submodule.subset_span (by simp)
        have hmem₂ : T u ∈ W := Submodule.subset_span (by simp)
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · intro y hy
          rcases Set.mem_insert_iff.mp hy with rfl | hy₂
          · exact hmem₂
          · rw [Set.mem_singleton_iff.mp hy₂]
            have hTTu : T (T u) = (-c) • u + (-b) • T u := by
              have hadd : T (T u) + (b • T u + c • u) = 0 := by
                simpa [add_assoc] using hquad
              rw [eq_neg_of_add_eq_zero_left hadd, neg_add, add_comm]
              simp [neg_smul]
            rw [hTTu]
            exact W.add_mem (W.smul_mem (-c) hmem₁) (W.smul_mem (-b) hmem₂)
        · rw [map_zero]; exact W.zero_mem
        · intro x₁ x₂ _ _ hx₁ hx₂; rw [map_add]; exact W.add_mem hx₁ hx₂
        · intro r x₁ _ hx₁; rw [map_smul]; exact W.smul_mem r hx₁
      have hW_eq : W = Submodule.span ℝ (Set.range ![u, T u]) := by
        dsimp [W]
        congr 1
        ext x
        simp [Set.pair_comm, or_comm]
      have hW_dim : Module.finrank ℝ W = 2 := by
        rw [hW_eq, finrank_span_eq_card h_linind, Fintype.card_fin]
      exact ⟨W, hW_inv, hW_dim⟩

/--
Part 2 (Real case): Every linear operator on a nonzero finite-dimensional real vector
space has an invariant subspace of dimension 1 or 2.
-/
theorem exists_one_or_two_dim_invariant_subspace_real
    {V : Type*}
    [AddCommGroup V]
    [Module ℝ V]
    [FiniteDimensional ℝ V]
    (h_dim : 1 ≤ Module.finrank ℝ V)
    (T : V →ₗ[ℝ] V) :
    ∃ W : Submodule ℝ V, (∀ w ∈ W, T w ∈ W) ∧
      (Module.finrank ℝ W = 1 ∨ Module.finrank ℝ W = 2) := by
  by_cases h1 : Module.finrank ℝ V = 1
  · exact ⟨⊤, fun _ _ => Submodule.mem_top, Or.inl (by rw [finrank_top, h1])⟩
  · obtain ⟨W, hW_inv, hW_dim⟩ := exists_two_dim_invariant_subspace_real (by omega) T
    exact ⟨W, hW_inv, Or.inr hW_dim⟩

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the premises of `exists_two_dim_invariant_subspace_real` and
`exists_one_or_two_dim_invariant_subspace_real` are jointly satisfiable on `ℝ³`
with the rotation-around-the-first-axis operator `(x₁, x₂, x₃) ↦ (x₁, -x₃, x₂)`.
-/
lemma exists_low_dim_invariant_subspaces_witness :
    ∃ (T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)),
      2 ≤ Module.finrank ℝ (Fin 3 → ℝ) ∧
      (∃ W : Submodule ℝ (Fin 3 → ℝ), (∀ w ∈ W, T w ∈ W) ∧ Module.finrank ℝ W = 2) ∧
      (∃ W : Submodule ℝ (Fin 3 → ℝ), (∀ w ∈ W, T w ∈ W) ∧
        (Module.finrank ℝ W = 1 ∨ Module.finrank ℝ W = 2)) := by
  let T : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun x => ![x 0, -x 2, x 1]
      map_add' := fun x y => by ext i; fin_cases i <;> simp [add_comm]
      map_smul' := fun r x => by ext i; fin_cases i <;> simp }
  have hdim : 2 ≤ Module.finrank ℝ (Fin 3 → ℝ) := by simp
  obtain ⟨W, hW_inv, hW_dim⟩ := exists_two_dim_invariant_subspace_real hdim T
  exact ⟨T, hdim, ⟨W, hW_inv, hW_dim⟩, ⟨W, hW_inv, Or.inr hW_dim⟩⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.exists_two_dim_invariant_subspace_complex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_two_dim_invariant_subspace_complex

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.exists_two_dim_invariant_subspace_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_two_dim_invariant_subspace_real

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.exists_one_or_two_dim_invariant_subspace_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_one_or_two_dim_invariant_subspace_real

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.exists_low_dim_invariant_subspaces_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_low_dim_invariant_subspaces_witness

end QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2
