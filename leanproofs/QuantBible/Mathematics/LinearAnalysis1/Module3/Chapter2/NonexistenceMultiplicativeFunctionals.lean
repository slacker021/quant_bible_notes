-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.StdBasis

/-!
# Volume: Linear Analysis 1 - Module 3: Finite-Dimensional Linear Mappings
# Chapter: Chapter 2 - Null Spaces and Ranges
# Target: Theorem: Nonexistence of Nontrivial Multiplicative Linear Functionals on Operator Spaces
# Markdown Proof:
  [[Proof of Nonexistence of Nontrivial Multiplicative Linear Functionals on Operator Spaces]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024,
  Section 3B (ISBN: 978-3-031-41026-0)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1,
  generalized from `𝔽 ∈ {ℝ, ℂ}` to any field `𝔽` with `[Field 𝔽]`.
  Additional Lean-only technical typeclasses: `[Field 𝔽]`, `[AddCommGroup V]`,
  `[Module 𝔽 V]`, `[FiniteDimensional 𝔽 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2

-- Zone 4: Private Algebraic Helper Lemmas
/--
Establishes that for any finite-dimensional vector space `V` over a field `𝔽`,
any linear map `φ : (V →ₗ[𝔽] V) →ₗ[𝔽] 𝔽` that is multiplicative has a null space
that is either trivial (`{0}`) or the entire operator space `V →ₗ[𝔽] V`.
-/
private lemma simplicity_of_ker_multiplicative
    {𝔽 V : Type*}
    [Field 𝔽]
    [AddCommGroup V]
    [Module 𝔽 V]
    [FiniteDimensional 𝔽 V]
    (φ : (V →ₗ[𝔽] V) →ₗ[𝔽] 𝔽)
    (h_mul : ∀ S T : V →ₗ[𝔽] V, φ (S.comp T) = φ S * φ T)
    (h_exists_nz : ∃ E : V →ₗ[𝔽] V, E ≠ 0 ∧ φ E = 0) :
    ∀ T : V →ₗ[𝔽] V, φ T = 0 := by
  classical
  -- Obtain a finite basis of V indexed by Fin (Module.finrank 𝔽 V).
  let n := Module.finrank 𝔽 V
  let b : Module.Basis (Fin n) 𝔽 V := Module.finBasis 𝔽 V
  obtain ⟨E, hE_ne, hE_ker⟩ := h_exists_nz
  -- Two-sided ideal property: if φ A = 0, then φ (L ∘ A) = 0 and φ (A ∘ R) = 0.
  have h_left : ∀ (L A : V →ₗ[𝔽] V), φ A = 0 → φ (L.comp A) = 0 := by
    intro L A hA
    calc
      φ (L.comp A) = φ L * φ A := h_mul L A
      _ = φ L * 0 := by rw [hA]
      _ = 0 := mul_zero (φ L)
  have h_right : ∀ (A R : V →ₗ[𝔽] V), φ A = 0 → φ (A.comp R) = 0 := by
    intro A R hA
    calc
      φ (A.comp R) = φ A * φ R := h_mul A R
      _ = 0 * φ R := by rw [hA]
      _ = 0 := zero_mul (φ R)
  -- Since E ≠ 0, there exists a basis vector b k with E (b k) ≠ 0.
  have h_exists_k : ∃ k : Fin n, E (b k) ≠ 0 := by
    by_contra h_all
    push Not at h_all
    apply hE_ne
    apply b.ext
    intro k
    simpa using h_all k
  obtain ⟨k, hk⟩ := h_exists_k
  -- Since E (b k) ≠ 0, some coordinate i of E (b k) in basis b is nonzero.
  have h_exists_i : ∃ i : Fin n, b.repr (E (b k)) i ≠ 0 := by
    by_contra h_all
    push Not at h_all
    apply hk
    apply b.repr.injective
    ext i
    simpa using h_all i
  obtain ⟨i, hi⟩ := h_exists_i
  -- For each r : Fin n, construct the rank-one projection P_r(b r) = b r (and 0 elsewhere)
  -- as a composition Q_r ∘ E ∘ R_r, showing φ P_r = 0.
  let P : Fin n → (V →ₗ[𝔽] V) := fun r =>
    b.constr 𝔽 (fun j => if j = r then b r else 0)
  have hP_ker : ∀ r : Fin n, φ (P r) = 0 := by
    intro r
    let R_r : V →ₗ[𝔽] V := b.constr 𝔽 (fun j => if j = r then b k else 0)
    let Q_r : V →ₗ[𝔽] V :=
      b.constr 𝔽 (fun j => if j = i then (b.repr (E (b k)) i)⁻¹ • b r else 0)
    have h_eq : P r = Q_r.comp (E.comp R_r) := by
      apply b.ext
      intro j
      by_cases hj : j = r
      · subst hj
        simp only [P, R_r, Q_r, LinearMap.comp_apply, Module.Basis.constr_basis, ite_true]
        have h_eval :
            Q_r (E (b k)) = b.repr (E (b k)) i • ((b.repr (E (b k)) i)⁻¹ • b j) := by
          conv_lhs => rw [← b.sum_repr (E (b k))]
          rw [map_sum]
          rw [Finset.sum_eq_single i]
          · simp [Q_r, map_smul]
          · intro l _ hl
            simp [Q_r, map_smul, hl]
          · intro hi_abs
            exact absurd (Finset.mem_univ i) hi_abs
        rw [h_eval, smul_smul, mul_inv_cancel₀ hi, one_smul]
      · simp [P, R_r, LinearMap.comp_apply, hj]
    rw [h_eq]
    exact h_left Q_r (E.comp R_r) (h_right E R_r hE_ker)
  -- The sum of all P r is the identity map, so φ id = 0.
  have h_sum_id : (∑ r : Fin n, P r) = LinearMap.id := by
    apply b.ext
    intro j
    rw [LinearMap.sum_apply, LinearMap.id_apply]
    rw [Finset.sum_eq_single j]
    · simp [P]
    · intro r _ hr
      simp [P, Ne.symm hr]
    · intro hj_abs
      exact absurd (Finset.mem_univ j) hj_abs
  have h_id_ker : φ LinearMap.id = 0 := by
    rw [← h_sum_id, map_sum]
    exact Finset.sum_eq_zero (fun r _ => hP_ker r)
  -- Consequently, for every operator T, φ T = φ (T ∘ id) = 0.
  intro T
  have hT : T = T.comp LinearMap.id := by
    ext v
    rfl
  rw [hT]
  exact h_left T LinearMap.id h_id_ker

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes that on any finite-dimensional vector space `V` with `dim V > 1`
over a field `𝔽`, the only multiplicative linear functional on `V →ₗ[𝔽] V`
is the zero functional.
-/
theorem nonexistence_multiplicative_functionals
    {𝔽 V : Type*}
    [Field 𝔽]
    [AddCommGroup V]
    [Module 𝔽 V]
    [FiniteDimensional 𝔽 V]
    (h_dim : 1 < Module.finrank 𝔽 V)
    (φ : (V →ₗ[𝔽] V) →ₗ[𝔽] 𝔽)
    (h_mul : ∀ S T : V →ₗ[𝔽] V, φ (S.comp T) = φ S * φ T) :
    φ = 0 := by
  classical
  -- Milestone 1: Construct a finite basis of V with at least two distinct vectors.
  let n := Module.finrank 𝔽 V
  let b : Module.Basis (Fin n) 𝔽 V := Module.finBasis 𝔽 V
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have h_ne_idx : i₀ ≠ i₁ := by
    intro h
    have : (0 : ℕ) = 1 := congrArg Fin.val h
    norm_num at this
  -- Milestone 2: Define two nonzero coordinate projections S and T with S ∘ T = 0.
  let S : V →ₗ[𝔽] V := b.constr 𝔽 (fun j => if j = i₀ then b i₀ else 0)
  let T : V →ₗ[𝔽] V := b.constr 𝔽 (fun j => if j = i₁ then b i₁ else 0)
  have hS_ne : S ≠ 0 := by
    intro hS
    have h_val : b i₀ = 0 := by
      have h_eq : S (b i₀) = 0 := by rw [hS]; rfl
      simpa [S] using h_eq
    exact b.ne_zero i₀ h_val
  have hT_ne : T ≠ 0 := by
    intro hT
    have h_val : b i₁ = 0 := by
      have h_eq : T (b i₁) = 0 := by rw [hT]; rfl
      simpa [T] using h_eq
    exact b.ne_zero i₁ h_val
  have hST_zero : S.comp T = 0 := by
    apply b.ext
    intro j
    by_cases hj : j = i₁
    · subst hj
      simp [S, T, LinearMap.comp_apply, Ne.symm h_ne_idx]
    · simp [T, LinearMap.comp_apply, hj]
  -- Milestone 3: Multiplicativity and zero-divisor freeness of 𝔽 force φ S = 0 or φ T = 0.
  have h_prod_zero : φ S * φ T = 0 := by
    calc
      φ S * φ T = φ (S.comp T) := (h_mul S T).symm
      _ = φ 0 := by rw [hST_zero]
      _ = 0 := φ.map_zero
  have h_exists_nz : ∃ E : V →ₗ[𝔽] V, E ≠ 0 ∧ φ E = 0 := by
    rcases mul_eq_zero.mp h_prod_zero with hS0 | hT0
    · exact ⟨S, hS_ne, hS0⟩
    · exact ⟨T, hT_ne, hT0⟩
  -- Milestone 4: By simplicity of the operator algebra, φ vanishes identically.
  ext A
  exact simplicity_of_ker_multiplicative φ h_mul h_exists_nz A

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all hypotheses of `nonexistence_multiplicative_functionals` are
jointly satisfiable by `V = ℝ²` (`finrank = 2 > 1`) and the zero functional
`φ = 0`.
-/
lemma nonexistence_multiplicative_functionals_witness :
    ∃ (φ : ((Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) →ₗ[ℝ] ℝ),
      1 < Module.finrank ℝ (Fin 2 → ℝ) ∧
      (∀ S T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ), φ (S.comp T) = φ S * φ T) := by
  refine ⟨0, ?_, ?_⟩
  · have h_fin : Module.finrank ℝ (Fin 2 → ℝ) = 2 := by
      rw [Module.finrank_eq_card_basis (Pi.basisFun ℝ (Fin 2)), Fintype.card_fin]
    omega
  · intro S T
    simp

-- Zone 7: Guarded Axiom Inspection (Every public theorem and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.nonexistence_multiplicative_functionals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonexistence_multiplicative_functionals

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.nonexistence_multiplicative_functionals_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonexistence_multiplicative_functionals_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2
