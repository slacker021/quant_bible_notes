-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.StdBasis

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 3 - Finite-Dimensional Linear Mappings
# Chapter: Chapter 1 - Vector Space of Linear Maps
# Target: Theorem: Center of the Operator Algebra
# Markdown Proof: [[Proof of Center of the Operator Algebra]]
# Primary Source: Axler, *Linear Algebra Done Right*, 4th ed., 2024, Exercise 3A.15
  (ISBN 978-3-031-41026-0)
# Signature Fidelity Note: The theorem states the equivalence over an arbitrary field `K`
  (generalizing `ℝ` and `ℂ` from the Markdown statement block) and a finite-dimensional
  `K`-vector space `V`. Additional Lean-only technical typeclasses: `[Field K]`,
  `[AddCommGroup V]`, `[Module K V]`, `[FiniteDimensional K V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1

-- Zone 4: Private Algebraic Helper Lemmas
/--
Establishes that a linear operator commuting with the coordinate projection
`P_k` maps the basis vector `v_k` to a scalar multiple of itself.
-/
private lemma center_operator_diagonal_action
    {K : Type*} [Field K]
    {V : Type*} [AddCommGroup V] [Module K V]
    {n : ℕ}
    (b : Module.Basis (Fin n) K V)
    (T : V →ₗ[K] V)
    (h_comm : ∀ S : V →ₗ[K] V, S.comp T = T.comp S)
    (k : Fin n) :
    T (b k) = (b.repr (T (b k)) k) • b k := by
  classical
  -- Construct the projection operator P_k satisfying P_k(b k) = b k and P_k(b j) = 0 for j ≠ k.
  let P_k : V →ₗ[K] V := b.constr K (fun j => if j = k then b k else 0)
  have h_Pk_k : P_k (b k) = b k := by
    simp [P_k]
  have h_Pk_ne : ∀ j : Fin n, j ≠ k → P_k (b j) = 0 := by
    intro j hj
    simp [P_k, hj]
  -- Evaluate P_k T = T P_k at b k.
  have h_eval : T (b k) = P_k (T (b k)) := by
    calc
      T (b k) = T (P_k (b k)) := by rw [h_Pk_k]
      _ = (T.comp P_k) (b k) := rfl
      _ = (P_k.comp T) (b k) := by rw [h_comm P_k]
      _ = P_k (T (b k)) := rfl
  -- Expand T(b k) in the basis b and apply P_k term by term.
  have h_repr : T (b k) = ∑ j : Fin n, b.repr (T (b k)) j • b j :=
    (b.sum_repr (T (b k))).symm
  have h_expand : P_k (T (b k)) = (b.repr (T (b k)) k) • b k := by
    calc
      P_k (T (b k))
          = P_k (∑ j : Fin n, b.repr (T (b k)) j • b j) := congrArg P_k h_repr
      _ = ∑ j : Fin n, b.repr (T (b k)) j • P_k (b j) := by
            rw [map_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [map_smul]
      _ = b.repr (T (b k)) k • P_k (b k) := by
            rw [Finset.sum_eq_single k]
            · intro j _ hj
              rw [h_Pk_ne j hj, smul_zero]
            · intro hk
              exact absurd (Finset.mem_univ k) hk
      _ = b.repr (T (b k)) k • b k := by rw [h_Pk_k]
  exact h_eval.trans h_expand

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Characterizes the center of the operator algebra `End_K(V)` on a finite-dimensional
vector space `V` over a field `K`: a linear operator `T` commutes with every linear
operator `S` on `V` if and only if `T` is a scalar multiple of the identity operator.
-/
theorem center_of_the_operator_algebra
    {K : Type*} [Field K]
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (T : V →ₗ[K] V) :
    (∀ S : V →ₗ[K] V, S.comp T = T.comp S) ↔ ∃ c : K, T = c • LinearMap.id := by
  constructor
  · -- Converse direction: assume S T = T S for every linear operator S on V.
    intro h_comm
    set n := Module.finrank K V
    let b : Module.Basis (Fin n) K V := Module.finBasis K V
    -- Boundary case n = 0: every operator equals 0 • id.
    by_cases hn0 : n = 0
    · refine ⟨0, ?_⟩
      apply b.ext
      intro i
      exact Fin.elim0 (hn0 ▸ i)
    -- Non-zero dimension: extract diagonal scalars λ_k for every basis vector.
    · have h_diag : ∀ k : Fin n, T (b k) = (b.repr (T (b k)) k) • b k :=
        center_operator_diagonal_action b T h_comm
      let i0 : Fin n := ⟨0, Nat.pos_of_ne_zero hn0⟩
      let c : K := b.repr (T (b i0)) i0
      -- Show every diagonal scalar equals c using shift operators S_k.
      have h_scalar_eq : ∀ k : Fin n, b.repr (T (b k)) k = c := by
        intro k
        by_cases hk : k = i0
        · simp [hk, c]
        · classical
          let S_k : V →ₗ[K] V := b.constr K (fun j => if j = i0 then b k else 0)
          have h_Sk_i0 : S_k (b i0) = b k := by
            simp [S_k]
          have h_eq_vec : c • b k = (b.repr (T (b k)) k) • b k := by
            calc
              c • b k = c • S_k (b i0) := by rw [h_Sk_i0]
              _ = S_k (c • b i0) := by rw [map_smul]
              _ = S_k (T (b i0)) := by rw [h_diag i0]
              _ = (S_k.comp T) (b i0) := rfl
              _ = (T.comp S_k) (b i0) := by rw [h_comm S_k]
              _ = T (S_k (b i0)) := rfl
              _ = T (b k) := by rw [h_Sk_i0]
              _ = (b.repr (T (b k)) k) • b k := h_diag k
          have h_sub : (c - b.repr (T (b k)) k) • b k = 0 := by
            rw [sub_smul, h_eq_vec, sub_self]
          have h_bk_ne : b k ≠ 0 := b.ne_zero k
          have h_diff_zero : c - b.repr (T (b k)) k = 0 :=
            (smul_eq_zero.mp h_sub).resolve_right h_bk_ne
          exact (sub_eq_zero.mp h_diff_zero).symm
      -- Conclude T = c • id by uniqueness on the basis b.
      refine ⟨c, ?_⟩
      apply b.ext
      intro k
      calc
        T (b k) = (b.repr (T (b k)) k) • b k := h_diag k
        _ = c • b k := by rw [h_scalar_eq k]
        _ = (c • LinearMap.id) (b k) := rfl
  · -- Forward direction: every scalar multiple of the identity commutes with all operators.
    rintro ⟨c, rfl⟩ S
    ext v
    calc
      (S.comp (c • LinearMap.id)) v = S (c • v) := rfl
      _ = c • S v := map_smul S c v
      _ = ((c • LinearMap.id).comp S) v := rfl

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that the theorem holds non-trivially on `ℝ²` with the non-identity
scalar operator `2 • id`, which commutes with every linear operator on `ℝ²`.
-/
lemma center_of_the_operator_algebra_witness :
    ∃ T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ),
      T ≠ 0 ∧
      T ≠ LinearMap.id ∧
      (∀ S : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ), S.comp T = T.comp S) ∧
      (∃ c : ℝ, T = c • LinearMap.id) := by
  let T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := (2 : ℝ) • LinearMap.id
  refine ⟨T, ?_, ?_, ?_, ⟨2, rfl⟩⟩
  · intro h_zero
    have h_eval := LinearMap.congr_fun h_zero (fun _ => (1 : ℝ))
    have h0 : (2 : ℝ) * 1 = 0 := congrFun h_eval 0
    norm_num at h0
  · intro h_id
    have h_eval := LinearMap.congr_fun h_id (fun _ => (1 : ℝ))
    have h0 : (2 : ℝ) * 1 = 1 := congrFun h_eval 0
    norm_num at h0
  · intro S
    exact (center_of_the_operator_algebra T).mpr ⟨2, rfl⟩ S

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1.center_of_the_operator_algebra' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms center_of_the_operator_algebra

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1.center_of_the_operator_algebra_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms center_of_the_operator_algebra_witness

end QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter1
