-- Zone 1: Targeted Imports
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.CStarAlgebra.Classes

/-!
# Volume: Linear Analysis 1
# Chapter: Module 7, Chapter 6 - Consequences of Singular Value Decomposition
# Target: Adjoint Isometry, Submultiplicativity, the C*-Identity, and Normal Power Identity
# Markdown Proof: [[Proof of Adjoint Isometry, Submultiplicativity, and the C-Star Identity]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 7
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1
  using `RCLike 𝕜` to cover both `ℝ` and `ℂ`. Additional Lean-only technical
  typeclasses: `[NormedAddCommGroup]`, `[InnerProductSpace 𝕜]`, `[CompleteSpace]`,
  and `[FiniteDimensional 𝕜]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6

open ContinuousLinearMap

-- Zone 3: Private Algebraic Helper Lemmas
/--
Establishes the one-sided adjoint operator norm bound `‖T.adjoint‖ ≤ ‖T‖`
via the Cauchy–Schwarz inequality and the optimal Lipschitz bound.
-/
private lemma adjoint_opNorm_le
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [CompleteSpace W]
    (T : V →L[𝕜] W) :
    ‖T.adjoint‖ ≤ ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound T.adjoint (norm_nonneg T) ?_
  intro w
  by_cases h_zero : ‖T.adjoint w‖ = 0
  · rw [h_zero]
    exact mul_nonneg (norm_nonneg T) (norm_nonneg w)
  · have h_pos : 0 < ‖T.adjoint w‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h_zero)
    have h_sq : ‖T.adjoint w‖ ^ 2 ≤ ‖T‖ * ‖T.adjoint w‖ * ‖w‖ := by
      calc
        ‖T.adjoint w‖ ^ 2
            = ‖@inner 𝕜 V _ (T.adjoint w) (T.adjoint w)‖ := by
              rw [inner_self_eq_norm_sq_to_K]
              simp
        _ = ‖@inner 𝕜 W _ (T (T.adjoint w)) w‖ := by
              rw [ContinuousLinearMap.adjoint_inner_right]
        _ ≤ ‖T (T.adjoint w)‖ * ‖w‖ := norm_inner_le_norm _ _
        _ ≤ (‖T‖ * ‖T.adjoint w‖) * ‖w‖ := by
              gcongr
              exact T.le_opNorm (T.adjoint w)
    have h_mul : ‖T.adjoint w‖ * ‖T.adjoint w‖ ≤ ‖T.adjoint w‖ * (‖T‖ * ‖w‖) := by
      nlinarith
    exact le_of_mul_le_mul_left h_mul h_pos

/--
Shows that `T.adjoint.comp T` is self-adjoint for any continuous linear map `T`.
-/
private lemma adjoint_comp_self_adjoint
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [CompleteSpace W]
    (T : V →L[𝕜] W) :
    (T.adjoint.comp T).adjoint = T.adjoint.comp T := by
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]

-- Zone 4: Primary Target Theorems

section Part1
/--
Part 1 (Adjoint Isometry): For any continuous linear operator `T` between
complete inner product spaces, `‖T.adjoint‖ = ‖T‖`.
-/
theorem adjoint_isometry
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [CompleteSpace W]
    (T : V →L[𝕜] W) :
    ‖T.adjoint‖ = ‖T‖ := by
  have h1 : ‖T.adjoint‖ ≤ ‖T‖ := adjoint_opNorm_le T
  have h2 : ‖T‖ ≤ ‖T.adjoint‖ := by
    calc
      ‖T‖ = ‖T.adjoint.adjoint‖ := by rw [ContinuousLinearMap.adjoint_adjoint]
      _ ≤ ‖T.adjoint‖ := adjoint_opNorm_le T.adjoint
  exact le_antisymm h1 h2
end Part1

section Part2
/--
Part 2 (Submultiplicativity): For composable continuous linear operators `T` and `S`,
`‖S.comp T‖ ≤ ‖S‖ * ‖T‖`.
-/
theorem opNorm_comp_submultiplicative
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    {U : Type*} [NormedAddCommGroup U] [InnerProductSpace 𝕜 U]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
    (S : U →L[𝕜] W)
    (T : V →L[𝕜] U) :
    ‖S.comp T‖ ≤ ‖S‖ * ‖T‖ := by
  refine ContinuousLinearMap.opNorm_le_bound (S.comp T)
    (mul_nonneg (norm_nonneg S) (norm_nonneg T)) ?_
  intro v
  calc
    ‖(S.comp T) v‖ = ‖S (T v)‖ := rfl
    _ ≤ ‖S‖ * ‖T v‖ := S.le_opNorm (T v)
    _ ≤ ‖S‖ * (‖T‖ * ‖v‖) := by
          gcongr
          exact T.le_opNorm v
    _ = (‖S‖ * ‖T‖) * ‖v‖ := by ring
end Part2

section Part3
/--
Part 3 (C*-Identity): For any continuous linear operator `T` between
complete inner product spaces, `‖T.adjoint.comp T‖ = ‖T‖ ^ 2`.
-/
theorem cstar_identity
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [CompleteSpace W]
    (T : V →L[𝕜] W) :
    ‖T.adjoint.comp T‖ = ‖T‖ ^ 2 := by
  have h_le : ‖T.adjoint.comp T‖ ≤ ‖T‖ ^ 2 := by
    calc
      ‖T.adjoint.comp T‖ ≤ ‖T.adjoint‖ * ‖T‖ := opNorm_comp_submultiplicative T.adjoint T
      _ = ‖T‖ * ‖T‖ := by rw [adjoint_isometry T]
      _ = ‖T‖ ^ 2 := by ring
  have h_ge : ‖T‖ ^ 2 ≤ ‖T.adjoint.comp T‖ := by
    have h_bound : ‖T‖ ≤ Real.sqrt ‖T.adjoint.comp T‖ := by
      refine ContinuousLinearMap.opNorm_le_bound T (Real.sqrt_nonneg _) ?_
      intro v
      have h_sq : ‖T v‖ ^ 2 ≤ ‖T.adjoint.comp T‖ * ‖v‖ ^ 2 := by
        calc
          ‖T v‖ ^ 2
              = ‖@inner 𝕜 W _ (T v) (T v)‖ := by
                rw [inner_self_eq_norm_sq_to_K]
                simp
          _ = ‖@inner 𝕜 V _ ((T.adjoint.comp T) v) v‖ := by
                simp [ContinuousLinearMap.adjoint_inner_left]
          _ ≤ ‖(T.adjoint.comp T) v‖ * ‖v‖ := norm_inner_le_norm _ _
          _ ≤ (‖T.adjoint.comp T‖ * ‖v‖) * ‖v‖ := by
                gcongr
                exact (T.adjoint.comp T).le_opNorm v
          _ = ‖T.adjoint.comp T‖ * ‖v‖ ^ 2 := by ring
      have h_sqrt : Real.sqrt (‖T v‖ ^ 2) ≤ Real.sqrt (‖T.adjoint.comp T‖ * ‖v‖ ^ 2) :=
        Real.sqrt_le_sqrt h_sq
      simpa [Real.sqrt_mul (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] using h_sqrt
    have h_sq_le : ‖T‖ ^ 2 ≤ (Real.sqrt ‖T.adjoint.comp T‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg T) h_bound 2
    rwa [Real.sq_sqrt (norm_nonneg _)] at h_sq_le
  exact le_antisymm h_le h_ge
end Part3

section Part4
/--
Part 4 (Normal Power Identity): For a normal continuous linear operator `T`
on a complete inner product space, `‖T ^ k‖ = ‖T‖ ^ k` for all `k > 0`.
-/
theorem normal_pow_opNorm
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
    (T : V →L[𝕜] V)
    (h_normal : T.adjoint.comp T = T.comp T.adjoint)
    (k : ℕ)
    (h_pos : 0 < k) :
    ‖T ^ k‖ = ‖T‖ ^ k := by
  have h_comm_adj : ∀ n : ℕ, T.adjoint.comp (T ^ n) = (T ^ n).comp T.adjoint := by
    intro n
    induction n with
    | zero => ext v; simp
    | succ m ihm =>
      calc
        T.adjoint.comp (T ^ (m + 1))
            = T.adjoint.comp ((T ^ m).comp T) := by rw [pow_succ]; rfl
        _ = (T.adjoint.comp (T ^ m)).comp T := by rfl
        _ = ((T ^ m).comp T.adjoint).comp T := by rw [ihm]
        _ = (T ^ m).comp (T.adjoint.comp T) := by rfl
        _ = (T ^ m).comp (T.comp T.adjoint) := by rw [h_normal]
        _ = (T ^ (m + 1)).comp T.adjoint := by rw [pow_succ]; rfl
  have h_comm_self : ∀ n : ℕ, (T ^ n).adjoint.comp T = T.comp (T ^ n).adjoint := by
    intro n
    induction n with
    | zero => ext v; simp
    | succ m ihm =>
      have h_pow : T ^ (m + 1) = (T ^ m).comp T := by rw [pow_succ]; rfl
      calc
        (T ^ (m + 1)).adjoint.comp T
            = ((T ^ m).comp T).adjoint.comp T := by rw [h_pow]
        _ = (T.adjoint.comp (T ^ m).adjoint).comp T := by
              rw [ContinuousLinearMap.adjoint_comp]
        _ = T.adjoint.comp ((T ^ m).adjoint.comp T) := by rfl
        _ = T.adjoint.comp (T.comp (T ^ m).adjoint) := by rw [ihm]
        _ = (T.adjoint.comp T).comp (T ^ m).adjoint := by rfl
        _ = (T.comp T.adjoint).comp (T ^ m).adjoint := by rw [h_normal]
        _ = T.comp (T.adjoint.comp (T ^ m).adjoint) := by rfl
        _ = T.comp (T ^ (m + 1)).adjoint := by
              rw [h_pow, ContinuousLinearMap.adjoint_comp]
  have h_pow_normal : ∀ n : ℕ, (T ^ n).adjoint.comp (T ^ n) = (T ^ n).comp (T ^ n).adjoint := by
    intro n
    induction n with
    | zero =>
      simp
    | succ n ih =>
      have h_pow : T ^ (n + 1) = (T ^ n).comp T := by rw [pow_succ]; rfl
      calc
        (T ^ (n + 1)).adjoint.comp (T ^ (n + 1))
            = (T.adjoint.comp (T ^ n).adjoint).comp ((T ^ n).comp T) := by
                rw [h_pow, ContinuousLinearMap.adjoint_comp]
        _ = T.adjoint.comp (((T ^ n).adjoint.comp (T ^ n)).comp T) := by rfl
        _ = T.adjoint.comp (((T ^ n).comp (T ^ n).adjoint).comp T) := by rw [ih]
        _ = (T.adjoint.comp (T ^ n)).comp ((T ^ n).adjoint.comp T) := by rfl
        _ = ((T ^ n).comp T.adjoint).comp (T.comp (T ^ n).adjoint) := by
              rw [h_comm_adj n, h_comm_self n]
        _ = (T ^ n).comp ((T.adjoint.comp T).comp (T ^ n).adjoint) := by rfl
        _ = (T ^ n).comp ((T.comp T.adjoint).comp (T ^ n).adjoint) := by rw [h_normal]
        _ = ((T ^ n).comp T).comp (T.adjoint.comp (T ^ n).adjoint) := by rfl
        _ = (T ^ (n + 1)).comp (T ^ (n + 1)).adjoint := by
              rw [h_pow, ContinuousLinearMap.adjoint_comp]
  have h_sq_normal : ∀ A : V →L[𝕜] V, A.adjoint.comp A = A.comp A.adjoint →
      ‖A ^ 2‖ = ‖A‖ ^ 2 := by
    intro A hA
    have h_eq : (A ^ 2).adjoint.comp (A ^ 2) = (A.adjoint.comp A) ^ 2 := by
      calc
        (A ^ 2).adjoint.comp (A ^ 2)
            = (A.comp A).adjoint.comp (A.comp A) := by simp [sq, mul_def]
        _ = (A.adjoint.comp A.adjoint).comp (A.comp A) := by
              rw [ContinuousLinearMap.adjoint_comp]
        _ = A.adjoint.comp ((A.adjoint.comp A).comp A) := by rfl
        _ = A.adjoint.comp ((A.comp A.adjoint).comp A) := by rw [hA]
        _ = (A.adjoint.comp A).comp (A.adjoint.comp A) := by rfl
        _ = (A.adjoint.comp A) ^ 2 := by simp [sq, mul_def]
    have h_cstar_sq : ‖(A.adjoint.comp A) ^ 2‖ = ‖A.adjoint.comp A‖ ^ 2 := by
      calc
        ‖(A.adjoint.comp A) ^ 2‖
            = ‖(A.adjoint.comp A).adjoint.comp (A.adjoint.comp A)‖ := by
                rw [adjoint_comp_self_adjoint A]
                simp [sq, mul_def]
        _ = ‖A.adjoint.comp A‖ ^ 2 := cstar_identity (A.adjoint.comp A)
    have h_norm_sq : ‖A ^ 2‖ ^ 2 = (‖A‖ ^ 2) ^ 2 := by
      calc
        ‖A ^ 2‖ ^ 2 = ‖(A ^ 2).adjoint.comp (A ^ 2)‖ := (cstar_identity (A ^ 2)).symm
        _ = ‖(A.adjoint.comp A) ^ 2‖ := by rw [h_eq]
        _ = ‖A.adjoint.comp A‖ ^ 2 := h_cstar_sq
        _ = (‖A‖ ^ 2) ^ 2 := by rw [cstar_identity A]
    have h_sqrt : Real.sqrt (‖A ^ 2‖ ^ 2) = Real.sqrt ((‖A‖ ^ 2) ^ 2) := by
      rw [h_norm_sq]
    simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (sq_nonneg _)] using h_sqrt
  have h_pow_two : ∀ m : ℕ, ‖T ^ (2 ^ m)‖ = ‖T‖ ^ (2 ^ m) := by
    intro m
    induction m with
    | zero =>
      simp
    | succ m ih =>
      have h_pow_eq : T ^ (2 ^ (m + 1)) = (T ^ (2 ^ m)) ^ 2 := by
        rw [← pow_mul]
        congr 1
      calc
        ‖T ^ (2 ^ (m + 1))‖ = ‖(T ^ (2 ^ m)) ^ 2‖ := by rw [h_pow_eq]
        _ = ‖T ^ (2 ^ m)‖ ^ 2 := h_sq_normal (T ^ (2 ^ m)) (h_pow_normal (2 ^ m))
        _ = (‖T‖ ^ (2 ^ m)) ^ 2 := by rw [ih]
        _ = ‖T‖ ^ (2 ^ (m + 1)) := by
              rw [← pow_mul]
              congr 1
  have h_sub : ∀ j : ℕ, 0 < j → ‖T ^ j‖ ≤ ‖T‖ ^ j := by
    intro j hj
    induction j with
    | zero => omega
    | succ j ih =>
      cases j with
      | zero => simp
      | succ m =>
        have h_pos_m : 0 < m + 1 := Nat.succ_pos m
        calc
          ‖T ^ (m + 2)‖ = ‖(T ^ (m + 1)).comp T‖ := by
                rw [pow_succ]; rfl
          _ ≤ ‖T ^ (m + 1)‖ * ‖T‖ := opNorm_comp_submultiplicative (T ^ (m + 1)) T
          _ ≤ ‖T‖ ^ (m + 1) * ‖T‖ := by
                gcongr
                exact ih h_pos_m
          _ = ‖T‖ ^ (m + 2) := by rw [pow_succ]; ring
  by_cases h_zero : ‖T‖ = 0
  · have hT0 : T = 0 := norm_eq_zero.mp h_zero
    rw [hT0, zero_pow (Nat.ne_of_gt h_pos), norm_zero, zero_pow (Nat.ne_of_gt h_pos)]
  · have h_norm_pos : 0 < ‖T‖ := lt_of_le_of_ne (norm_nonneg T) (Ne.symm h_zero)
    have h_le : ‖T ^ k‖ ≤ ‖T‖ ^ k := h_sub k h_pos
    have h_lt : k < 2 ^ k := Nat.lt_two_pow_self
    have h_rem_pos : 0 < 2 ^ k - k := Nat.sub_pos_of_lt h_lt
    have h_ge : ‖T‖ ^ k ≤ ‖T ^ k‖ := by
      have h_split : T ^ (2 ^ k) = (T ^ k).comp (T ^ (2 ^ k - k)) := by
        have h_add : k + (2 ^ k - k) = 2 ^ k := Nat.add_sub_cancel' (le_of_lt h_lt)
        conv_lhs => rw [← h_add, pow_add]
        rfl
      have h_chain : ‖T‖ ^ (2 ^ k) ≤ ‖T ^ k‖ * ‖T‖ ^ (2 ^ k - k) := by
        calc
          ‖T‖ ^ (2 ^ k) = ‖T ^ (2 ^ k)‖ := (h_pow_two k).symm
          _ = ‖(T ^ k).comp (T ^ (2 ^ k - k))‖ := by rw [h_split]
          _ ≤ ‖T ^ k‖ * ‖T ^ (2 ^ k - k)‖ :=
                opNorm_comp_submultiplicative (T ^ k) (T ^ (2 ^ k - k))
          _ ≤ ‖T ^ k‖ * ‖T‖ ^ (2 ^ k - k) := by
                gcongr
                exact h_sub (2 ^ k - k) h_rem_pos
      have h_factor : ‖T‖ ^ (2 ^ k) = ‖T‖ ^ k * ‖T‖ ^ (2 ^ k - k) := by
        rw [← pow_add, Nat.add_sub_cancel' (le_of_lt h_lt)]
      rw [h_factor] at h_chain
      exact le_of_mul_le_mul_right h_chain (pow_pos h_norm_pos (2 ^ k - k))
    exact le_antisymm h_le h_ge
end Part4

-- Zone 5: Non-Vacuity Witness Lemma
/--
Certifies that the premises of `normal_pow_opNorm` are jointly satisfiable
by a nonzero normal operator on `ℂ²`.
-/
lemma normal_pow_opNorm_witness :
    ∃ (T : (EuclideanSpace ℂ (Fin 2)) →L[ℂ] (EuclideanSpace ℂ (Fin 2))) (k : ℕ),
      T.adjoint.comp T = T.comp T.adjoint ∧
      0 < k ∧
      T ≠ 0 := by
  refine ⟨ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)), 1, ?_, by omega, ?_⟩
  · simp
  · intro h
    have h1 := congr_arg (fun f => f (EuclideanSpace.single 0 1)) h
    have h2 : EuclideanSpace.single (0 : Fin 2) (1 : ℂ) ≠ 0 := by
      intro hz
      have h0 := congr_arg (fun v => v 0) hz
      simp at h0
    simp at h1

-- Zone 6: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.adjoint_isometry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms adjoint_isometry

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.opNorm_comp_submultiplicative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms opNorm_comp_submultiplicative

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.cstar_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cstar_identity

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.normal_pow_opNorm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normal_pow_opNorm

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6.normal_pow_opNorm_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms normal_pow_opNorm_witness

end QuantBible.Mathematics.LinearAnalysis1.Module7.Chapter6
