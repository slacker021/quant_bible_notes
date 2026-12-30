module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 8 - Operators on Complex Vector Spaces, Chapter 4
# Target: Theorem: Uniqueness of the Trace Functional up to Scalar Scaling
# Markdown Proof: [[Proof of Uniqueness of the Trace Functional up to Scalar Scaling]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Section 10B
  (ISBN: 978-3-031-41025-3)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field `𝔽` is generalized from `{ℝ, ℂ}` to any field with `[CharZero 𝔽]`,
  which is the exact property used in the proof (`2 ≠ 0` and `n ≠ 0` for `n ≥ 1`).
  Additional Lean-only technical typeclasses: `[Field 𝔽]`, `[CharZero 𝔽]`,
  `[AddCommGroup V]`, `[Module 𝔽 V]`, `[FiniteDimensional 𝔽 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module8.Chapter4

public section

-- Zone 4: Private Algebraic Helper Lemmas

/--
Constructs a `LinearEquiv` on `V` from a linear endomorphism that is its own inverse
under composition.
-/
private def involutive_linear_equiv
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (D : V →ₗ[𝔽] V)
    (h_inv : D.comp D = LinearMap.id) : V ≃ₗ[𝔽] V :=
  LinearEquiv.ofLinearMap D D h_inv h_inv

/--
Standard elementary matrix `E_{j,k}` with `1` at `(j, k)` and `0` elsewhere.
-/
private def elemMatrix {𝔽 : Type*} [Field 𝔽] {n : ℕ} (j k : Fin n) :
    Matrix (Fin n) (Fin n) 𝔽 :=
  Matrix.of fun r s => if r = j ∧ s = k then 1 else 0

/--
Constructs the diagonal sign-flip matrix `D_j` with `-1` at `(j, j)` and `1` elsewhere
on the diagonal.
-/
private def diagSignMatrix {𝔽 : Type*} [Field 𝔽] {n : ℕ} (j : Fin n) :
    Matrix (Fin n) (Fin n) 𝔽 :=
  Matrix.diagonal fun r => if r = j then -1 else 1

/--
The diagonal sign-flip matrix `diagSignMatrix j` is its own inverse.
-/
private lemma diagSignMatrix_mul_self {𝔽 : Type*} [Field 𝔽] {n : ℕ} (j : Fin n) :
    diagSignMatrix (𝔽 := 𝔽) j * diagSignMatrix (𝔽 := 𝔽) j = 1 := by
  unfold diagSignMatrix
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with r
  by_cases h : r = j
  · simp [h]
  · simp [h]

/--
Conjugating an off-diagonal elementary matrix `E_{j,k}` (`j ≠ k`) by `diagSignMatrix j`
negates it.
-/
private lemma diagSignMatrix_conj_elemMatrix
    {𝔽 : Type*} [Field 𝔽] {n : ℕ} {j k : Fin n} (hjk : j ≠ k) :
    diagSignMatrix (𝔽 := 𝔽) j * elemMatrix (𝔽 := 𝔽) j k *
      diagSignMatrix (𝔽 := 𝔽) j = -elemMatrix (𝔽 := 𝔽) j k := by
  ext r s
  simp only [diagSignMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply,
    elemMatrix, Matrix.of_apply]
  by_cases h : r = j ∧ s = k
  · rcases h with ⟨hr, hs⟩
    have hkj : k ≠ j := hjk.symm
    simp [hr, hs, hkj]
  · simp [h]

/--
Constructs the transposition permutation matrix swapping indices `j` and `k`.
-/
private def swapMatrix {𝔽 : Type*} [Field 𝔽] {n : ℕ} (j k : Fin n) :
    Matrix (Fin n) (Fin n) 𝔽 :=
  Matrix.of fun r s => if r = Equiv.swap j k s then 1 else 0

/--
The transposition matrix `swapMatrix j k` is its own inverse.
-/
private lemma swapMatrix_mul_self {𝔽 : Type*} [Field 𝔽] {n : ℕ} (j k : Fin n) :
    swapMatrix (𝔽 := 𝔽) j k * swapMatrix (𝔽 := 𝔽) j k = 1 := by
  ext r s
  simp only [Matrix.mul_apply, swapMatrix, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (Equiv.swap j k s)]
  · simp [Equiv.swap_apply_self]
  · intro t _ ht
    simp [ht]
  · intro h
    exact absurd (Finset.mem_univ _) h

/--
Conjugating the diagonal elementary matrix `E_{j,j}` by `swapMatrix j k` produces `E_{k,k}`.
-/
private lemma swapMatrix_conj_diag_elemMatrix
    {𝔽 : Type*} [Field 𝔽] {n : ℕ} (j k : Fin n) :
    swapMatrix (𝔽 := 𝔽) j k * elemMatrix (𝔽 := 𝔽) j j *
      swapMatrix (𝔽 := 𝔽) j k = elemMatrix (𝔽 := 𝔽) k k := by
  ext r s
  simp only [Matrix.mul_apply, swapMatrix, Matrix.of_apply, elemMatrix]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single j]
    · by_cases h : r = k ∧ s = k
      · rcases h with ⟨hr, hs⟩
        simp [hr, hs, Equiv.swap_apply_left, Equiv.swap_apply_right]
      · simp only [h, ite_false, and_self, ite_true, mul_ite, mul_one, mul_zero]
        by_cases hr : r = k
        · have hs : s ≠ k := fun hs => h ⟨hr, hs⟩
          simp only [hr, Equiv.swap_apply_left, ite_true]
          have hswap : Equiv.swap j k s ≠ j := by
            intro heq
            apply hs
            calc
              s = Equiv.swap j k (Equiv.swap j k s) := (Equiv.swap_apply_self j k s).symm
              _ = Equiv.swap j k j := by rw [heq]
              _ = k := Equiv.swap_apply_left j k
          simp [Ne.symm hswap]
        · simp [Equiv.swap_apply_left, hr]
    · intro t _ ht
      simp [ht]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro t _ ht
    simp [ht]
  · intro h
    exact absurd (Finset.mem_univ _) h

/--
Decomposes any square matrix over `Fin n` as a double sum of scalar multiples of
elementary matrices.
-/
private lemma matrix_eq_double_sum_elemMatrix
    {𝔽 : Type*} [Field 𝔽] {n : ℕ} (M : Matrix (Fin n) (Fin n) 𝔽) :
    M = ∑ j : Fin n, ∑ k : Fin n, M j k • elemMatrix (𝔽 := 𝔽) j k := by
  ext r s
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, elemMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single s]
    · simp
    · intro k _ hk
      simp [hk.symm]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · intro j _ hj
    rw [Finset.sum_eq_zero]
    intro k _
    simp [hj.symm]
  · intro h
    exact absurd (Finset.mem_univ _) h

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)

/--
Part 1: For any linear functional `φ` on `End_𝔽(V)`, cyclic invariance
`φ(S ∘ T) = φ(T ∘ S)` is equivalent to vanishing on commutators `φ(S ∘ T - T ∘ S) = 0`.
-/
theorem trace_functional_cyclic_iff_commutator
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V]
    (φ : (V →ₗ[𝔽] V) →ₗ[𝔽] 𝔽) :
    (∀ S T : V →ₗ[𝔽] V, φ (S.comp T) = φ (T.comp S)) ↔
      (∀ S T : V →ₗ[𝔽] V, φ (S.comp T - T.comp S) = 0) := by
  constructor
  · intro h_cyc S T
    calc
      φ (S.comp T - T.comp S) = φ (S.comp T) - φ (T.comp S) := map_sub φ (S.comp T) (T.comp S)
      _ = φ (T.comp S) - φ (T.comp S) := by rw [h_cyc S T]
      _ = 0 := sub_self _
  · intro h_comm S T
    have h_sub : φ (S.comp T) - φ (T.comp S) = 0 := by
      calc
        φ (S.comp T) - φ (T.comp S) = φ (S.comp T - T.comp S) := (map_sub φ _ _).symm
        _ = 0 := h_comm S T
    exact sub_eq_zero.mp h_sub

/--
Uniqueness of the trace functional up to scalar scaling: for any finite-dimensional vector
space `V` over a characteristic-zero field `𝔽` and any linear functional `φ : End_𝔽(V) →ₗ[𝔽] 𝔽`,
cyclic invariance, similarity invariance, and being a scalar multiple of the operator trace
are mutually equivalent.
-/
theorem uniqueness_of_trace_functional_equiv
    {𝔽 : Type*} [Field 𝔽] [CharZero 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    (φ : (V →ₗ[𝔽] V) →ₗ[𝔽] 𝔽) :
    ((∀ S T : V →ₗ[𝔽] V, φ (S.comp T) = φ (T.comp S)) ↔
      (∀ (T : V →ₗ[𝔽] V) (P : V ≃ₗ[𝔽] V),
        φ ((P.toLinearMap.comp T).comp P.symm.toLinearMap) = φ T)) ∧
    ((∀ (T : V →ₗ[𝔽] V) (P : V ≃ₗ[𝔽] V),
        φ ((P.toLinearMap.comp T).comp P.symm.toLinearMap) = φ T) ↔
      (∃ c : 𝔽, ∀ T : V →ₗ[𝔽] V, φ T = c * LinearMap.trace 𝔽 V T)) := by
  -- Helper: (1) ⇒ (2)
  have h12 : (∀ S T : V →ₗ[𝔽] V, φ (S.comp T) = φ (T.comp S)) →
      (∀ (T : V →ₗ[𝔽] V) (P : V ≃ₗ[𝔽] V),
        φ ((P.toLinearMap.comp T).comp P.symm.toLinearMap) = φ T) := by
    intro h_cyc T P
    calc
      φ ((P.toLinearMap.comp T).comp P.symm.toLinearMap)
          = φ (P.symm.toLinearMap.comp (P.toLinearMap.comp T)) :=
            h_cyc (P.toLinearMap.comp T) P.symm.toLinearMap
      _ = φ ((P.symm.toLinearMap.comp P.toLinearMap).comp T) := by
            rw [LinearMap.comp_assoc]
      _ = φ (LinearMap.id.comp T) := by
            congr 2
            ext v
            exact P.symm_apply_apply v
      _ = φ T := by
            rw [LinearMap.id_comp]
  -- Helper: (3) ⇒ (1)
  have h31 : (∃ c : 𝔽, ∀ T : V →ₗ[𝔽] V, φ T = c * LinearMap.trace 𝔽 V T) →
      (∀ S T : V →ₗ[𝔽] V, φ (S.comp T) = φ (T.comp S)) := by
    rintro ⟨c, hc⟩ S T
    calc
      φ (S.comp T) = c * LinearMap.trace 𝔽 V (S.comp T) := hc (S.comp T)
      _ = c * LinearMap.trace 𝔽 V (T.comp S) := by rw [LinearMap.trace_comp_comm']
      _ = φ (T.comp S) := (hc (T.comp S)).symm
  -- Helper: (2) ⇒ (3)
  have h23 : (∀ (T : V →ₗ[𝔽] V) (P : V ≃ₗ[𝔽] V),
        φ ((P.toLinearMap.comp T).comp P.symm.toLinearMap) = φ T) →
      (∃ c : 𝔽, ∀ T : V →ₗ[𝔽] V, φ T = c * LinearMap.trace 𝔽 V T) := by
    intro h_sim
    let n := Module.finrank 𝔽 V
    by_cases hn : n = 0
    · -- Boundary case: n = 0, so V is a subsingleton and every operator is 0.
      have h_sub : Subsingleton V := Module.finrank_zero_iff.mp hn
      refine ⟨0, fun T => ?_⟩
      have hT : T = 0 := by
        ext v
        exact Subsingleton.elim _ _
      rw [hT, map_zero, map_zero, mul_zero]
    · -- Main case: n ≥ 1.
      have h_pos : 0 < n := Nat.pos_of_ne_zero hn
      let b : Module.Basis (Fin n) 𝔽 V := Module.finBasis 𝔽 V
      let e : (V →ₗ[𝔽] V) ≃ₐ[𝔽] Matrix (Fin n) (Fin n) 𝔽 := LinearMap.toMatrixAlgEquiv b
      let E : Fin n → Fin n → (V →ₗ[𝔽] V) := fun j k => e.symm (elemMatrix (𝔽 := 𝔽) j k)
      -- Off-diagonal vanishing: φ(E_{j,k}) = 0 for j ≠ k.
      have h_off : ∀ j k : Fin n, j ≠ k → φ (E j k) = 0 := by
        intro j k hjk
        let D : V →ₗ[𝔽] V := e.symm (diagSignMatrix (𝔽 := 𝔽) j)
        have hD_inv : D.comp D = LinearMap.id := by
          change D * D = 1
          dsimp only [D]
          rw [← map_mul, diagSignMatrix_mul_self, map_one]
        let P : V ≃ₗ[𝔽] V := involutive_linear_equiv D hD_inv
        have h_conj : (P.toLinearMap.comp (E j k)).comp P.symm.toLinearMap = -E j k := by
          change D * E j k * D = -E j k
          dsimp only [D, E]
          rw [← map_mul, ← map_mul, diagSignMatrix_conj_elemMatrix hjk, map_neg]
        have h_eq : φ (E j k) = -φ (E j k) := by
          calc
            φ (E j k) = φ ((P.toLinearMap.comp (E j k)).comp P.symm.toLinearMap) :=
              (h_sim (E j k) P).symm
            _ = φ (-E j k) := by rw [h_conj]
            _ = -φ (E j k) := map_neg φ (E j k)
        have h_two : (2 : 𝔽) * φ (E j k) = 0 := by
          linear_combination h_eq
        exact (mul_eq_zero.mp h_two).resolve_left two_ne_zero
      -- Equality of diagonal images: φ(E_{j,j}) = φ(E_{k,k}).
      have h_diag : ∀ j k : Fin n, φ (E k k) = φ (E j j) := by
        intro j k
        let Q : V →ₗ[𝔽] V := e.symm (swapMatrix (𝔽 := 𝔽) j k)
        have hQ_inv : Q.comp Q = LinearMap.id := by
          change Q * Q = 1
          dsimp only [Q]
          rw [← map_mul, swapMatrix_mul_self, map_one]
        let P : V ≃ₗ[𝔽] V := involutive_linear_equiv Q hQ_inv
        have h_conj : (P.toLinearMap.comp (E j j)).comp P.symm.toLinearMap = E k k := by
          change Q * E j j * Q = E k k
          dsimp only [Q, E]
          rw [← map_mul, ← map_mul, swapMatrix_conj_diag_elemMatrix j k]
        calc
          φ (E k k) = φ ((P.toLinearMap.comp (E j j)).comp P.symm.toLinearMap) := by
            rw [h_conj]
          _ = φ (E j j) := h_sim (E j j) P
      -- Define c := φ(E_{0,0}) and expand any T in the matrix-unit basis.
      let c : 𝔽 := φ (E ⟨0, h_pos⟩ ⟨0, h_pos⟩)
      refine ⟨c, fun T => ?_⟩
      let M : Matrix (Fin n) (Fin n) 𝔽 := e T
      have hT_expand : T = ∑ j : Fin n, ∑ k : Fin n, M j k • E j k := by
        have hM := matrix_eq_double_sum_elemMatrix M
        calc
          T = e.symm M := (e.symm_apply_apply T).symm
          _ = e.symm (∑ j : Fin n, ∑ k : Fin n, M j k • elemMatrix (𝔽 := 𝔽) j k) :=
                congrArg e.symm hM
          _ = ∑ j : Fin n, ∑ k : Fin n, M j k • E j k := by
                simp only [map_sum, map_smul, E]
      calc
        φ T = φ (∑ j : Fin n, ∑ k : Fin n, M j k • E j k) := by rw [hT_expand]
        _ = ∑ j : Fin n, ∑ k : Fin n, M j k * φ (E j k) := by
              simp only [map_sum, map_smul, smul_eq_mul]
        _ = ∑ j : Fin n, M j j * φ (E j j) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_eq_single j]
              · intro k _ hk
                rw [h_off j k (Ne.symm hk), mul_zero]
              · intro h
                exact absurd (Finset.mem_univ _) h
        _ = ∑ j : Fin n, M j j * c := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [h_diag ⟨0, h_pos⟩ j]
        _ = c * ∑ j : Fin n, M j j := by
              rw [← Finset.sum_mul, mul_comm]
        _ = c * Matrix.trace M := rfl
        _ = c * LinearMap.trace 𝔽 V T := by
              congr 1
              exact (LinearMap.trace_eq_matrix_trace 𝔽 b T).symm
  exact ⟨⟨h12, fun h2 => h31 (h23 h2)⟩, ⟨h23, fun h3 => h12 (h31 h3)⟩⟩

/--
Uniqueness of the scaling constant when `dim V ≥ 1`: if `φ(T) = c * tr(T)` for all `T`,
then `c = φ(id) / dim V`.
-/
theorem trace_functional_scalar_unique
    {𝔽 : Type*} [Field 𝔽] [CharZero 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    (h_pos : 0 < Module.finrank 𝔽 V)
    (φ : (V →ₗ[𝔽] V) →ₗ[𝔽] 𝔽)
    (c : 𝔽)
    (hc : ∀ T : V →ₗ[𝔽] V, φ T = c * LinearMap.trace 𝔽 V T) :
    c = φ LinearMap.id / (Module.finrank 𝔽 V : 𝔽) := by
  have h_n_ne : (Module.finrank 𝔽 V : 𝔽) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt h_pos)
  have h_id : φ LinearMap.id = c * (Module.finrank 𝔽 V : 𝔽) := by
    calc
      φ LinearMap.id = c * LinearMap.trace 𝔽 V LinearMap.id := hc LinearMap.id
      _ = c * (Module.finrank 𝔽 V : 𝔽) := by rw [LinearMap.trace_id]
  field_simp [h_n_ne]
  exact h_id.symm

/--
Normalization characterization: when `dim V ≥ 1`, any cyclic-invariant linear functional `φ`
satisfying `φ(id) = dim V` equals the operator trace `LinearMap.trace 𝔽 V`.
-/
theorem trace_functional_eq_trace_of_id
    {𝔽 : Type*} [Field 𝔽] [CharZero 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    (h_pos : 0 < Module.finrank 𝔽 V)
    (φ : (V →ₗ[𝔽] V) →ₗ[𝔽] 𝔽)
    (h_cyc : ∀ S T : V →ₗ[𝔽] V, φ (S.comp T) = φ (T.comp S))
    (h_id : φ LinearMap.id = (Module.finrank 𝔽 V : 𝔽)) :
    φ = LinearMap.trace 𝔽 V := by
  have h_equiv := uniqueness_of_trace_functional_equiv φ
  obtain ⟨c, hc⟩ := h_equiv.2.mp (h_equiv.1.mp h_cyc)
  have h_n_ne : (Module.finrank 𝔽 V : 𝔽) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt h_pos)
  have hc_one : c = 1 := by
    calc
      c = φ LinearMap.id / (Module.finrank 𝔽 V : 𝔽) :=
        trace_functional_scalar_unique h_pos φ c hc
      _ = (Module.finrank 𝔽 V : 𝔽) / (Module.finrank 𝔽 V : 𝔽) := by rw [h_id]
      _ = 1 := div_self h_n_ne
  ext T
  calc
    φ T = c * LinearMap.trace 𝔽 V T := hc T
    _ = 1 * LinearMap.trace 𝔽 V T := by rw [hc_one]
    _ = LinearMap.trace 𝔽 V T := one_mul _

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma

/--
Certifies that the hypotheses of `uniqueness_of_trace_functional_equiv` and
`trace_functional_scalar_unique` are jointly satisfiable on `ℂ²` with `φ(T) = 3 * tr(T)`,
giving a non-zero, non-identity trace functional with unique scalar `c = 3`.
-/
lemma uniqueness_of_trace_functional_witness :
    ∃ (φ : ((Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) →ₗ[ℂ] ℂ) (c : ℂ),
      0 < Module.finrank ℂ (Fin 2 → ℂ) ∧
      (∀ S T : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ), φ (S.comp T) = φ (T.comp S)) ∧
      (∀ T : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ), φ T = c * LinearMap.trace ℂ (Fin 2 → ℂ) T) ∧
      c = 3 ∧
      φ LinearMap.id ≠ 0 := by
  let φ : ((Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) →ₗ[ℂ] ℂ :=
    (3 : ℂ) • LinearMap.trace ℂ (Fin 2 → ℂ)
  refine ⟨φ, 3, ?_, ?_, ?_, rfl, ?_⟩
  · simp
  · intro S T
    simp only [φ, LinearMap.smul_apply, smul_eq_mul]
    rw [LinearMap.trace_comp_comm']
  · intro T
    simp only [φ, LinearMap.smul_apply, smul_eq_mul]
  · simp [φ, LinearMap.trace_id]

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter4.trace_functional_cyclic_iff_commutator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trace_functional_cyclic_iff_commutator

/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter4.uniqueness_of_trace_functional_equiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms uniqueness_of_trace_functional_equiv

/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter4.trace_functional_scalar_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trace_functional_scalar_unique

/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter4.trace_functional_eq_trace_of_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trace_functional_eq_trace_of_id

/--
info: 'QuantBible.LinearAnalysis1.Module8.Chapter4.uniqueness_of_trace_functional_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms uniqueness_of_trace_functional_witness

end

end QuantBible.LinearAnalysis1.Module8.Chapter4
