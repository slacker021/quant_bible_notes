/-
# Volume: Linear Analysis 1
# Chapter: Module 7 - Operators on Inner Product Spaces, Chapter 2
# Target: Theorem: Polynomial Adjoint Characterization and Fuglede's Theorem
# Markdown Proof: [[Proof of Polynomial Adjoint Characterization and Fuglede's Theorem]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Ch. 7, Exercise 7A.24 /
  Theorem 7.31 (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses: `[NormedAddCommGroup V]`,
  `[InnerProductSpace ℂ V]`, and `[FiniteDimensional ℂ V]`.
  The Lean statement also holds when `Module.finrank ℂ V = 0`, while the non-vacuity witness
  explicitly uses the nonzero space `EuclideanSpace ℂ (Fin 2)`.
-/

-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Lagrange
import QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.TheComplexSpectralTheorem

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2

-- Zone 3: Novel Domain Definitions and Bridge Lemmas
-- (None required; canonical Mathlib `Polynomial`, `Polynomial.aeval`, and
-- `LinearMap.adjoint` are used directly.)

-- Zone 4: Private Algebraic Helper Lemmas
/--
Shows that if `v` is an eigenvector of `T` with eigenvalue `μ`, then `v` is an
eigenvector of `p(T)` with eigenvalue `p(μ)` for every polynomial `p : Polynomial ℂ`.
-/
private lemma aeval_apply_eigenvector
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (T : V →ₗ[ℂ] V)
    (v : V)
    (μ : ℂ)
    (h_eig : T v = μ • v)
    (p : Polynomial ℂ) :
    (Polynomial.aeval T p) v = (Polynomial.eval μ p) • v := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, Polynomial.eval_add, add_smul, hp, hq]
  | monomial n a =>
    simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial,
      Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, mul_apply_eq_comp,
      one_apply_eq_self, mul_smul]
    have h_pow : (T ^ n) v = (μ ^ n) • v := by
      induction n with
      | zero =>
        simp
      | succ k hk =>
        rw [pow_succ, mul_apply_eq_comp, h_eig, map_smul, hk, smul_smul, pow_succ, mul_comm]
    rw [h_pow]

/--
Shows that if `T` has an orthonormal basis of eigenvectors, then its adjoint
shares the same eigenbasis with conjugated eigenvalues.
-/
private lemma adjoint_apply_of_eigenbasis
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    {n : ℕ}
    (T : V →ₗ[ℂ] V)
    (e : OrthonormalBasis (Fin n) ℂ V)
    (μ : Fin n → ℂ)
    (h_eig : ∀ k : Fin n, T (e k) = μ k • e k)
    (k : Fin n) :
    LinearMap.adjoint T (e k) = (starRingEnd ℂ (μ k)) • e k := by
  have h_inner : ∀ j : Fin n,
      inner ℂ (LinearMap.adjoint T (e k)) (e j) =
        inner ℂ ((starRingEnd ℂ (μ k)) • e k) (e j) := by
    intro j
    rw [LinearMap.adjoint_inner_left, h_eig j, inner_smul_right, inner_smul_left]
    simp only [starRingEnd_apply, star_star]
    by_cases hkj : k = j
    · subst hkj
      simp
    · have h0 : inner ℂ (e k) (e j) = 0 := e.orthonormal.2 hkj
      simp [h0]
  have h_eq : ∀ w : V,
      inner ℂ (LinearMap.adjoint T (e k)) w =
        inner ℂ ((starRingEnd ℂ (μ k)) • e k) w := by
    intro w
    have hw := e.sum_repr w
    rw [← hw, inner_sum, inner_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [inner_smul_right, inner_smul_right, h_inner j]
  exact ext_inner_right ℂ h_eq

/--
Shows that if two linear operators `S` and `T` commute, then `S` commutes with
`p(T)` for every polynomial `p : Polynomial ℂ`.
-/
private lemma commute_aeval_of_commute
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (T S : V →ₗ[ℂ] V)
    (h_comm : S ∘ₗ T = T ∘ₗ S)
    (p : Polynomial ℂ) :
    S ∘ₗ Polynomial.aeval T p = Polynomial.aeval T p ∘ₗ S := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    ext v
    simp only [map_add, LinearMap.comp_apply, LinearMap.add_apply, map_add]
    have hpv := congrFun (congrArg DFunLike.coe hp) v
    have hqv := congrFun (congrArg DFunLike.coe hq) v
    simp only [LinearMap.comp_apply] at hpv hqv
    rw [hpv, hqv]
  | monomial n a =>
    ext v
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      LinearMap.comp_apply, mul_apply_eq_comp, LinearMap.smul_apply,
      one_apply_eq_self, map_smul]
    congr 1
    induction n generalizing v with
    | zero =>
      simp
    | succ k hk =>
      rw [pow_succ, mul_apply_eq_comp, mul_apply_eq_comp]
      have h_st : S (T v) = T (S v) := congrFun (congrArg DFunLike.coe h_comm) v
      rw [hk (T v), h_st]

-- Zone 5: Primary Target Theorems (Atomic Premises; Late Transcendental Derivation)
/--
Establishes the polynomial adjoint characterization of normal operators on a
finite-dimensional complex inner product space: `T` is normal if and only if
there exists a complex polynomial `p` such that `T* = p(T)`.
-/
theorem normal_iff_adjoint_eq_poly
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (T : V →ₗ[ℂ] V) :
    (LinearMap.adjoint T ∘ₗ T = T ∘ₗ LinearMap.adjoint T) ↔
      ∃ p : Polynomial ℂ, LinearMap.adjoint T = Polynomial.aeval T p := by
  constructor
  · intro h_norm
    -- Milestone 1: Apply the Complex Spectral Theorem to obtain an orthonormal eigenbasis.
    have h_spec := complex_spectral_theorem T
    obtain ⟨e, h_eig_exists⟩ := h_spec.2.mp (h_spec.1.mp h_norm)
    choose μ hμ using h_eig_exists
    -- Milestone 2: Collect the distinct eigenvalues as a finite set of interpolation nodes.
    let s : Finset ℂ := Finset.univ.image μ
    -- Milestone 3: Construct the Lagrange interpolating polynomial mapping each μ_j to conj(μ_j).
    let p : Polynomial ℂ := Lagrange.interpolate s id (fun z => starRingEnd ℂ z)
    refine ⟨p, ?_⟩
    -- Milestone 4: Show T* and p(T) agree on every basis vector e_j.
    refine e.toBasis.ext fun j => ?_
    simp only [OrthonormalBasis.coe_toBasis]
    have h_mem : μ j ∈ s := Finset.mem_image_of_mem μ (Finset.mem_univ j)
    have h_eval : Polynomial.eval (μ j) p = starRingEnd ℂ (μ j) := by
      simpa [p] using
        Lagrange.eval_interpolate_at_node (r := fun z => starRingEnd ℂ z)
          (Set.injOn_id _) h_mem
    have h_adj_ej : LinearMap.adjoint T (e j) = (starRingEnd ℂ (μ j)) • e j :=
      adjoint_apply_of_eigenbasis T e μ hμ j
    have h_poly_ej : (Polynomial.aeval T p) (e j) = (Polynomial.eval (μ j) p) • e j :=
      aeval_apply_eigenvector T (e j) (μ j) (hμ j) p
    calc
      LinearMap.adjoint T (e j)
          = (starRingEnd ℂ (μ j)) • e j := h_adj_ej
      _ = (Polynomial.eval (μ j) p) • e j := by rw [h_eval]
      _ = (Polynomial.aeval T p) (e j) := h_poly_ej.symm
  · rintro ⟨p, hp⟩
    -- Reverse direction: p(T) commutes with T since every power of T commutes with T.
    rw [hp]
    exact (commute_aeval_of_commute T T rfl p).symm

/--
Establishes Fuglede's Theorem in finite dimensions: if `T` is a normal operator
on a finite-dimensional complex inner product space and `S` commutes with `T`,
then `S` also commutes with `T*`.
-/
theorem fuglede_theorem
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (T S : V →ₗ[ℂ] V)
    (h_norm : LinearMap.adjoint T ∘ₗ T = T ∘ₗ LinearMap.adjoint T)
    (h_comm : S ∘ₗ T = T ∘ₗ S) :
    S ∘ₗ LinearMap.adjoint T = LinearMap.adjoint T ∘ₗ S := by
  -- Milestone 1: Express T* = p(T) using the polynomial adjoint characterization.
  obtain ⟨p, hp⟩ := (normal_iff_adjoint_eq_poly T).mp h_norm
  -- Milestone 2: Deduce S commutes with p(T) from S commuting with T.
  rw [hp]
  exact commute_aeval_of_commute T S h_comm p

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all hypotheses of `normal_iff_adjoint_eq_poly` and `fuglede_theorem`
are jointly satisfiable on `EuclideanSpace ℂ (Fin 2)` using `T(z₁, z₂) = (i z₁, -i z₂)`
and `S(z₁, z₂) = (2 z₁, 3 z₂)`, with `T ≠ 0`, `S ≠ 0`, and `T* = -T`.
-/
lemma polynomial_adjoint_and_fuglede_witness :
    ∃ (T S : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)),
      T ≠ 0 ∧
      S ≠ 0 ∧
      LinearMap.adjoint T ∘ₗ T = T ∘ₗ LinearMap.adjoint T ∧
      S ∘ₗ T = T ∘ₗ S ∧
      S ∘ₗ LinearMap.adjoint T = LinearMap.adjoint T ∘ₗ S := by
  let T : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := fun z =>
        WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then Complex.I * z 0 else -Complex.I * z 1)
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp [mul_add]
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp [mul_left_comm] }
  let S : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := fun z =>
        WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then (2 : ℂ) * z 0 else (3 : ℂ) * z 1)
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp [mul_add]
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp [mul_left_comm] }
  have h_adj_T : LinearMap.adjoint T = -T := by
    refine LinearMap.ext fun x => ?_
    refine ext_inner_right ℂ fun y => ?_
    rw [LinearMap.adjoint_inner_left]
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.neg_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    simp [Complex.conj_I]
    ring
  have h_norm : LinearMap.adjoint T ∘ₗ T = T ∘ₗ LinearMap.adjoint T := by
    rw [h_adj_T]
    ext x i
    fin_cases i <;> simp
  have h_comm : S ∘ₗ T = T ∘ₗ S := by
    ext x i
    fin_cases i <;> simp [T, S] <;> ring
  have h_T_ne : T ≠ 0 := by
    intro h
    have h0 := congrArg (fun f : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) =>
      f (WithLp.toLp 2 (fun _ => (1 : ℂ))) 0) h
    simp [T] at h0
  have h_S_ne : S ≠ 0 := by
    intro h
    have h0 := congrArg (fun f : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) =>
      f (WithLp.toLp 2 (fun _ => (1 : ℂ))) 0) h
    simp [S] at h0
  exact ⟨T, S, h_T_ne, h_S_ne, h_norm, h_comm, fuglede_theorem T S h_norm h_comm⟩

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.normal_iff_adjoint_eq_poly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normal_iff_adjoint_eq_poly

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.fuglede_theorem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fuglede_theorem

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2.polynomial_adjoint_and_fuglede_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polynomial_adjoint_and_fuglede_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter2
