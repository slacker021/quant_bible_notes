-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.EvenDimIrreducibleQuadraticNullSpace
import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.ExistenceOfEigenvaluesComplex
import QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.IdentificationOfEigenvaluesWithZerosOfTheMinimalPolynomial

/-!
# Volume: Linear Analysis 1
# Chapter: Module 5, Chapter 2 — The Minimal Polynomial
# Target: Theorem: Existence of Eigenvalues on Odd-Dimensional Real Vector Spaces
# Markdown Proof: [[Proof of Existence of Eigenvalues on Odd-Dimensional Real Vector Spaces]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Thm. 5.33
  (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The complex case is proved directly by reusing `exists_eigenvalue_complex`, and the real case
  uses strong induction on odd `Module.finrank ℝ V` reusing `even_finrank_ker_irreducible_quadratic`
  and `eigenvalues_iff_minpoly_eval_eq_zero`.
  Additional Lean-only technical typeclasses: `[AddCommGroup V]`, `[Module ℝ V]`,
  `[FiniteDimensional ℝ V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option autoImplicit false
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2

open Polynomial

-- Zone 4: Private Helper Lemma for Real Polynomial Factor Dichotomy
/--
Every monic nonconstant real polynomial either has a real root or is divisible by a monic
quadratic `X^2 + C b * X + C c` with negative discriminant `b ^ 2 < 4 * c`.
-/
private lemma real_monic_has_root_or_irred_quad_factor
    (p : ℝ[X]) (hp_monic : p.Monic) (hp_pos : 0 < p.natDegree) :
    (∃ lam : ℝ, p.eval lam = 0) ∨
      ∃ (b c : ℝ) (q : ℝ[X]),
        b ^ 2 < 4 * c ∧ q.Monic ∧ q.natDegree < p.natDegree ∧
          p = q * (X ^ 2 + C b * X + C c) := by
  let pC : ℂ[X] := p.map (algebraMap ℝ ℂ)
  have hpC_monic : pC.Monic := hp_monic.map (algebraMap ℝ ℂ)
  have hpC_deg_pos : 0 < pC.degree := by
    rw [Polynomial.degree_eq_natDegree hpC_monic.ne_zero,
      Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective]
    exact WithBot.coe_lt_coe.mpr hp_pos
  obtain ⟨z, hz_root⟩ := Complex.exists_root hpC_deg_pos
  by_cases him : z.im = 0
  · -- Subcase 1: z is real, so z.re is a real root of p.
    left
    refine ⟨z.re, ?_⟩
    have hz_eq : (z.re : ℂ) = z := Complex.ext rfl him.symm
    have h_evalC : ((p.eval z.re : ℝ) : ℂ) = 0 := by
      have h1 : pC.eval (z.re : ℂ) = 0 := by
        rw [hz_eq]
        exact hz_root
      rw [show ((p.eval z.re : ℝ) : ℂ) = algebraMap ℝ ℂ (p.eval z.re) from rfl]
      rw [← Polynomial.eval_map_apply (algebraMap ℝ ℂ) z.re]
      exact h1
    exact Complex.ofReal_injective (by simpa using h_evalC)
  · -- Subcase 2: z is non-real, so (X - z)(X - conj z) = X^2 + bX + c divides p over ℝ.
    right
    let b : ℝ := -2 * z.re
    let c : ℝ := z.re ^ 2 + z.im ^ 2
    have hdisc : b ^ 2 < 4 * c := by
      have hpos : 0 < z.im ^ 2 := sq_pos_of_ne_zero him
      dsimp [b, c]
      linarith
    let Q : ℝ[X] := X ^ 2 + C b * X + C c
    have hQ_monic : Q.Monic := by
      dsimp [Q]
      monicity!
    have hQ_natDeg : Q.natDegree = 2 := by
      dsimp [Q]
      compute_degree!
    have hQ_map : Q.map (algebraMap ℝ ℂ) = (X - C z) * (X - C (star z)) := by
      have hbC : (b : ℂ) = -(z + star z) := by
        apply Complex.ext <;> simp [b] <;> ring
      have hcC : (c : ℂ) = z * star z := by
        apply Complex.ext <;> simp [c, pow_two] <;> ring
      simp only [Q, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
        Polynomial.map_mul, Polynomial.map_C]
      change X ^ 2 + C (b : ℂ) * X + C (c : ℂ) = (X - C z) * (X - C (star z))
      rw [hbC, hcC]
      simp only [map_neg, map_add, map_mul]
      ring
    -- Euclidean division of p by the monic polynomial Q over ℝ.
    let q : ℝ[X] := p /ₘ Q
    let r : ℝ[X] := p %ₘ Q
    have hdiv : r + Q * q = p := Polynomial.modByMonic_add_div p Q
    have hr_deg_lt : r.degree < Q.degree := Polynomial.degree_modByMonic_lt p hQ_monic
    -- Both z and star z are roots of pC, hence of r.map.
    have h_conj_eval : ∀ (f : ℝ[X]), (f.map (algebraMap ℝ ℂ)).eval (star z) =
        star ((f.map (algebraMap ℝ ℂ)).eval z) := by
      intro f
      induction f using Polynomial.induction_on' with
      | add f1 f2 h1 h2 =>
          rw [Polynomial.map_add, Polynomial.eval_add, h1, h2,
            Polynomial.eval_add, star_add]
      | monomial n a =>
          simp
    have hz_conj_root : pC.eval (star z) = 0 := by
      rw [h_conj_eval p, hz_root, star_zero]
    have hQ_eval_z : (Q.map (algebraMap ℝ ℂ)).eval z = 0 := by
      rw [hQ_map]
      simp
    have hQ_eval_conj : (Q.map (algebraMap ℝ ℂ)).eval (star z) = 0 := by
      rw [hQ_map]
      simp
    have hr_eval_z : (r.map (algebraMap ℝ ℂ)).eval z = 0 := by
      have h : (r.map (algebraMap ℝ ℂ)).eval z +
          (Q.map (algebraMap ℝ ℂ)).eval z * (q.map (algebraMap ℝ ℂ)).eval z = pC.eval z := by
        have := congrArg (fun f : ℝ[X] => (f.map (algebraMap ℝ ℂ)).eval z) hdiv
        simpa [pC, Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add,
          Polynomial.eval_mul] using this
      rw [hQ_eval_z, zero_mul, add_zero] at h
      exact h.trans hz_root
    have hr_eval_conj : (r.map (algebraMap ℝ ℂ)).eval (star z) = 0 := by
      rw [h_conj_eval r, hr_eval_z, star_zero]
    have hz_ne_conj : z ≠ star z := by
      intro h
      have h_im_eq : z.im = (star z).im := congrArg Complex.im h
      simp at h_im_eq
      exact him (by linarith)
    -- r has degree < 2 over ℂ and two distinct roots z, star z, so r = 0.
    have hr_eq_zero : r = 0 := by
      by_contra hr_ne
      have hrC_ne : r.map (algebraMap ℝ ℂ) ≠ 0 := by
        intro h0
        exact hr_ne (Polynomial.map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective
          (by simpa using h0))
      have hdvd1 : (X - C z) ∣ r.map (algebraMap ℝ ℂ) :=
        Polynomial.dvd_iff_isRoot.mpr hr_eval_z
      have hdvd2 : (X - C (star z)) ∣ r.map (algebraMap ℝ ℂ) :=
        Polynomial.dvd_iff_isRoot.mpr hr_eval_conj
      have hcop : IsCoprime (X - C z) (X - C (star z)) :=
        Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hz_ne_conj))
      have hdvd_prod : (X - C z) * (X - C (star z)) ∣ r.map (algebraMap ℝ ℂ) :=
        hcop.mul_dvd hdvd1 hdvd2
      have hle_deg : ((X - C z) * (X - C (star z))).natDegree ≤ (r.map (algebraMap ℝ ℂ)).natDegree :=
        Polynomial.natDegree_le_of_dvd hdvd_prod hrC_ne
      have hprod_deg : ((X - C z) * (X - C (star z))).natDegree = 2 := by
        rw [← hQ_map, Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective, hQ_natDeg]
      have hr_nat_lt : (r.map (algebraMap ℝ ℂ)).natDegree < 2 := by
        rw [Polynomial.natDegree_map_eq_of_injective Complex.ofReal_injective]
        have hlt : r.natDegree < Q.natDegree := by
          rw [Polynomial.degree_eq_natDegree hr_ne, Polynomial.degree_eq_natDegree hQ_monic.ne_zero] at hr_deg_lt
          exact WithBot.coe_lt_coe.mp hr_deg_lt
        omega
      omega
    have hp_eq : p = q * Q := by
      rw [← hdiv, hr_eq_zero, zero_add, mul_comm]
    have hq_ne : q ≠ 0 := by
      intro hq0
      rw [hq0, zero_mul] at hp_eq
      exact hp_monic.ne_zero hp_eq
    have hq_monic : q.Monic := by
      have hlc := congrArg Polynomial.leadingCoeff hp_eq
      rw [hp_monic.leadingCoeff, Polynomial.leadingCoeff_mul, hQ_monic.leadingCoeff, mul_one] at hlc
      exact hlc.symm
    have hq_deg_lt : q.natDegree < p.natDegree := by
      have hdeg := congrArg Polynomial.natDegree hp_eq
      rw [Polynomial.natDegree_mul hq_ne hQ_monic.ne_zero, hQ_natDeg] at hdeg
      omega
    exact ⟨b, c, q, hdisc, hq_monic, hq_deg_lt, hp_eq⟩

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)
/--
Strong-induction helper for `exists_eigenvalue_odd_real`.
-/
private lemma exists_eigenvalue_odd_real_aux.{u} :
    ∀ n : ℕ, Odd n →
      ∀ {V : Type u} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V],
        Module.finrank ℝ V = n →
        ∀ T : V →ₗ[ℝ] V, ∃ (lam : ℝ) (v : V), v ≠ 0 ∧ T v = lam • v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h_odd V _ _ _ h_dim T
    obtain ⟨k, hk⟩ := h_odd
    by_cases hk0 : k = 0
    · -- Base case: dim V = 1.
      have h1 : Module.finrank ℝ V = 1 := by omega
      have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
      obtain ⟨v, hv_ne⟩ := exists_ne (0 : V)
      have hspan_le : Submodule.span ℝ ({v} : Set V) ≤ ⊤ := le_top
      have hspan_dim : Module.finrank ℝ (Submodule.span ℝ ({v} : Set V)) = 1 :=
        finrank_span_singleton hv_ne
      have hspan_top : Submodule.span ℝ ({v} : Set V) = ⊤ :=
        Submodule.eq_of_le_of_finrank_eq hspan_le (by rw [hspan_dim, finrank_top, h1])
      have hTv : T v ∈ Submodule.span ℝ ({v} : Set V) := by
        rw [hspan_top]
        trivial
      obtain ⟨lam, hlam⟩ := Submodule.mem_span_singleton.mp hTv
      exact ⟨lam, v, hv_ne, hlam.symm⟩
    · -- Inductive step: dim V = n ≥ 3 is odd.
      have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
      have h_int : IsIntegral ℝ T := Algebra.IsIntegral.isIntegral T
      have hp_monic : (minpoly ℝ T).Monic := minpoly.monic h_int
      have hp_pos : 0 < (minpoly ℝ T).natDegree := minpoly.natDegree_pos h_int
      rcases real_monic_has_root_or_irred_quad_factor (minpoly ℝ T) hp_monic hp_pos with
        ⟨lam, h_root⟩ | ⟨b, c, q, hdisc, hq_monic, hq_deg_lt, hp_fac⟩
      · -- Subcase 1: minpoly ℝ T has a real zero lam.
        obtain ⟨v, hv_ne, hv_eig⟩ := (eigenvalues_iff_minpoly_eval_eq_zero T lam).mpr h_root
        exact ⟨lam, v, hv_ne, hv_eig⟩
      · -- Subcase 2: minpoly ℝ T = q * (X^2 + bX + c) with b^2 < 4c.
        let quad : Module.End ℝ V := T ^ 2 + b • T + c • (1 : Module.End ℝ V)
        let W : Submodule ℝ V := LinearMap.range quad
        have h_eval_fac : aeval T q * quad = 0 := by
          have h := congrArg (aeval T) hp_fac
          rw [minpoly.aeval ℝ T, map_mul] at h
          have hquad : aeval T (X ^ 2 + C b * X + C c : ℝ[X]) = quad := by
            simp [quad, Algebra.algebraMap_eq_smul_one]
          rw [hquad] at h
          exact h.symm
        -- W is invariant under T.
        have hW_inv : ∀ w ∈ W, T w ∈ W := by
          rintro w ⟨v, rfl⟩
          refine ⟨T v, ?_⟩
          simp [quad, pow_two, map_add, map_smul]
        -- W is a proper subspace of V; otherwise aeval T q = 0 contradicts minimality of minpoly.
        have hW_ne_top : W ≠ ⊤ := by
          intro htop
          have hq_zero : aeval T q = 0 := by
            ext w
            have hw : w ∈ W := by rw [htop]; trivial
            obtain ⟨v, rfl⟩ := hw
            have h := LinearMap.congr_fun h_eval_fac v
            simpa [mul_apply_eq_comp] using h
          have h_le : (minpoly ℝ T).degree ≤ q.degree := minpoly.min ℝ T hq_monic hq_zero
          have h_nat_le : (minpoly ℝ T).natDegree ≤ q.natDegree := natDegree_le_natDegree h_le
          omega
        have hW_lt : Module.finrank ℝ W < n := by
          rw [← h_dim]
          exact Submodule.finrank_lt hW_ne_top
        -- By rank-nullity and even-dimensionality of ker(quad), finrank W is odd.
        have h_ker_even : Even (Module.finrank ℝ (LinearMap.ker quad)) :=
          QuantBible.LinearAnalysis1.Module5.Chapter2.even_finrank_ker_irreducible_quadratic
            T b c hdisc
        have h_rn : Module.finrank ℝ W + Module.finrank ℝ (LinearMap.ker quad) = n := by
          have h := LinearMap.finrank_range_add_finrank_ker quad
          rw [h_dim] at h
          exact h
        have hW_odd : Odd (Module.finrank ℝ W) := by
          obtain ⟨m, hm⟩ := h_ker_even
          refine ⟨k - m, by omega⟩
        -- Apply the inductive hypothesis to T|_W.
        obtain ⟨lam, u, hu_ne, hu_eig⟩ :=
          ih (Module.finrank ℝ W) hW_lt hW_odd rfl (T.restrict hW_inv)
        refine ⟨lam, u.val, ?_, ?_⟩
        · intro h0
          exact hu_ne (Subtype.ext h0)
        · exact congrArg Subtype.val hu_eig

/--
Every linear operator on an odd-dimensional real vector space admits at least one real eigenvalue
and a corresponding nonzero eigenvector.
-/
theorem exists_eigenvalue_odd_real
    {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (h_odd : Odd (Module.finrank ℝ V))
    (T : V →ₗ[ℝ] V) :
    ∃ (lam : ℝ) (v : V), v ≠ 0 ∧ T v = lam • v :=
  exists_eigenvalue_odd_real_aux (Module.finrank ℝ V) h_odd rfl T

/--
Complex counterpart: every linear operator on an odd-dimensional complex vector space admits at
least one complex eigenvalue and a corresponding nonzero eigenvector.
-/
theorem exists_eigenvalue_odd_complex
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (h_odd : Odd (Module.finrank ℂ V))
    (T : V →ₗ[ℂ] V) :
    ∃ (lam : ℂ) (v : V), v ≠ 0 ∧ T v = lam • v := by
  have h_pos : 1 ≤ Module.finrank ℂ V := by
    obtain ⟨k, hk⟩ := h_odd
    omega
  exact QuantBible.LinearAnalysis1.Module5.Chapter2.exists_eigenvalue_complex h_pos T

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Explicit non-degenerate witness on `ℝ × ℝ × ℝ` with `T(x₁, x₂, x₃) = (x₁, -x₃, x₂)`:
`dim ℝ³ = 3` is odd and `1` is an eigenvalue with eigenvector `(1, 0, 0)`.
-/
lemma exists_eigenvalue_odd_real_witness :
    Odd (Module.finrank ℝ (ℝ × ℝ × ℝ)) ∧
    ∃ (T : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ)) (lam : ℝ) (v : ℝ × ℝ × ℝ),
      v ≠ 0 ∧ T v = lam • v := by
  have h_odd : Odd (Module.finrank ℝ (ℝ × ℝ × ℝ)) := by
    have hdim : Module.finrank ℝ (ℝ × ℝ × ℝ) = 3 := by
      simp [Module.finrank_prod]
    rw [hdim]
    exact ⟨1, rfl⟩
  let T : (ℝ × ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ × ℝ) :=
    { toFun := fun p => (p.1, -p.2.2, p.2.1)
      map_add' := by intro p q; ext <;> simp [add_comm]
      map_smul' := by intro r p; ext <;> simp }
  let v : ℝ × ℝ × ℝ := (1, 0, 0)
  have hv_ne : v ≠ 0 := by
    intro h
    have h1 := congrArg Prod.fst h
    simp [v] at h1
  have hv_eig : T v = (1 : ℝ) • v := by
    ext <;> simp [T, v]
  exact ⟨h_odd, T, 1, v, hv_ne, hv_eig⟩

end QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2

-- Zone 7: Guarded Axiom Inspection (Strict Standard Kernel Only)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.exists_eigenvalue_odd_real' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.exists_eigenvalue_odd_real

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.exists_eigenvalue_odd_complex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms QuantBible.Mathematics.LinearAnalysis1.Module5.Chapter2.exists_eigenvalue_odd_complex
