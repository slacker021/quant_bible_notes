-- Zone 1: Targeted Imports
import Mathlib.LinearAlgebra.Trace
import Mathlib.Basic.Complex.Basic

/-!
# Volume: Linear Analysis 1
# Chapter: Module 8 - Operators on Complex Vector Spaces, Chapter 4
# Target: Theorem: Linearity, Cyclic Invariance, and Non-Commutator Identity Obstruction
  of Operator Trace
# Markdown Proof: [[Proof of Linearity, Cyclic Invariance, and Non-Commutator Identity
  Obstruction of Operator Trace]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024, Chapter 10 (Trace),
  doi:10.1007/978-3-031-41026-0
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field is abstracted to any `[Field 𝔽] [CharZero 𝔽]`, which covers both `ℝ` and `ℂ`
  with characteristic zero. `LinearMap.trace 𝔽 V` is Mathlib's canonical basis-independent
  operator trace on finite-dimensional vector spaces, which agrees with the matrix trace in any
  ordered basis. Additional Lean-only technical typeclasses: `[DecidableEq]` only where needed
  locally inside proofs (none exposed in public signatures).
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4

-- Zone 3: No novel domain definitions required; Mathlib's `LinearMap.trace` is canonical.

-- Zone 4: Private Algebraic Helper Lemmas
/--
Computes the trace of a `2 × 2` complex linear map given in matrix form via
`Matrix.toLin'`.
-/
private lemma trace_toLin'_fin2 (M : Matrix (Fin 2) (Fin 2) ℂ) :
    LinearMap.trace ℂ (Fin 2 → ℂ) (Matrix.toLin' M) = M 0 0 + M 1 1 := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 2))]
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]

-- Zone 5: Primary Target Theorems
section Part1

variable {𝔽 : Type*} [Field 𝔽]
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V] [Module.Finite 𝔽 V]

omit [Module.Finite 𝔽 V] in
/--
Establishes additivity of the operator trace on a finite-dimensional vector space.
-/
theorem operator_trace_add
    (S T : V →ₗ[𝔽] V) :
    LinearMap.trace 𝔽 V (S + T) = LinearMap.trace 𝔽 V S + LinearMap.trace 𝔽 V T := by
  exact map_add (LinearMap.trace 𝔽 V) S T

omit [Module.Finite 𝔽 V] in
/--
Establishes homogeneity of the operator trace with respect to scalar multiplication.
-/
theorem operator_trace_smul
    (lam : 𝔽)
    (T : V →ₗ[𝔽] V) :
    LinearMap.trace 𝔽 V (lam • T) = lam * LinearMap.trace 𝔽 V T := by
  simp [smul_eq_mul]

/--
Establishes that the trace of the identity operator equals the dimension of the
space cast into the scalar field.
-/
theorem operator_trace_id :
    LinearMap.trace 𝔽 V (LinearMap.id : V →ₗ[𝔽] V) = (Module.finrank 𝔽 V : 𝔽) := by
  exact LinearMap.trace_id 𝔽 V

end Part1

section Part2

variable {𝔽 : Type*} [Field 𝔽]
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V] [Module.Finite 𝔽 V]
variable {W : Type*} [AddCommGroup W] [Module 𝔽 W] [Module.Finite 𝔽 W]

/--
Establishes rectangular cyclic invariance of the operator trace for linear maps
between possibly distinct finite-dimensional vector spaces.
-/
theorem operator_trace_comp_comm
    (A : V →ₗ[𝔽] W)
    (B : W →ₗ[𝔽] V) :
    LinearMap.trace 𝔽 W (A.comp B) = LinearMap.trace 𝔽 V (B.comp A) := by
  exact LinearMap.trace_comp_comm' B A

/--
Establishes cyclic invariance of the operator trace for a product of `k ≥ 2`
endomorphisms represented as a head operator `T₁` and a product `R` of the
remaining factors.
-/
theorem operator_trace_prod_cyclic
    (T₁ : V →ₗ[𝔽] V)
    (rest : List (V →ₗ[𝔽] V)) :
    let R := rest.foldr LinearMap.comp LinearMap.id
    LinearMap.trace 𝔽 V (T₁.comp R) = LinearMap.trace 𝔽 V (R.comp T₁) := by
  intro R
  exact operator_trace_comp_comm T₁ R

/--
Establishes similarity invariance of the operator trace under conjugation by any
linear isomorphism between finite-dimensional vector spaces.
-/
theorem operator_trace_conj
    (P : V ≃ₗ[𝔽] W)
    (T : V →ₗ[𝔽] V) :
    LinearMap.trace 𝔽 W (P.toLinearMap.comp (T.comp P.symm.toLinearMap)) =
      LinearMap.trace 𝔽 V T := by
  calc
    LinearMap.trace 𝔽 W (P.toLinearMap.comp (T.comp P.symm.toLinearMap))
        = LinearMap.trace 𝔽 W ((P.toLinearMap.comp T).comp P.symm.toLinearMap) := by
          rw [LinearMap.comp_assoc]
    _ = LinearMap.trace 𝔽 V (P.symm.toLinearMap.comp (P.toLinearMap.comp T)) := by
          exact operator_trace_comp_comm (P.toLinearMap.comp T) P.symm.toLinearMap
    _ = LinearMap.trace 𝔽 V ((P.symm.toLinearMap.comp P.toLinearMap).comp T) := by
          rw [LinearMap.comp_assoc]
    _ = LinearMap.trace 𝔽 V (LinearMap.id.comp T) := by
          have h_inv : P.symm.toLinearMap.comp P.toLinearMap = LinearMap.id := by
            ext v
            exact P.symm_apply_apply v
          rw [h_inv]
    _ = LinearMap.trace 𝔽 V T := by
          rw [LinearMap.id_comp]

end Part2

section Part3

variable {𝔽 : Type*} [Field 𝔽]
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V] [Module.Finite 𝔽 V]

/--
Establishes that the operator trace of every commutator `[S, T] = ST - TS` vanishes.
-/
theorem operator_trace_commutator_eq_zero
    (S T : V →ₗ[𝔽] V) :
    LinearMap.trace 𝔽 V (S.comp T - T.comp S) = 0 := by
  have h_sub :
      LinearMap.trace 𝔽 V (S.comp T - T.comp S) =
        LinearMap.trace 𝔽 V (S.comp T) - LinearMap.trace 𝔽 V (T.comp S) := by
    rw [sub_eq_add_neg, operator_trace_add]
    have h_neg : LinearMap.trace 𝔽 V (-(T.comp S)) = -LinearMap.trace 𝔽 V (T.comp S) := by
      simp
    rw [h_neg, sub_eq_add_neg]
  have h_cyc : LinearMap.trace 𝔽 V (S.comp T) = LinearMap.trace 𝔽 V (T.comp S) :=
    operator_trace_comp_comm S T
  rw [h_sub, h_cyc, sub_self]

end Part3

section Part4

variable {𝔽 : Type*} [Field 𝔽] [CharZero 𝔽]
variable {V : Type*} [AddCommGroup V] [Module 𝔽 V] [Module.Finite 𝔽 V]

/--
Establishes that on a positive-dimensional vector space over a field of characteristic
zero, no commutator equals a nonzero scalar multiple of the identity operator.
-/
theorem commutator_ne_smul_id
    (h_dim : 1 ≤ Module.finrank 𝔽 V)
    (α : 𝔽)
    (h_alpha : α ≠ 0)
    (S T : V →ₗ[𝔽] V) :
    S.comp T - T.comp S ≠ α • (LinearMap.id : V →ₗ[𝔽] V) := by
  intro h_eq
  have h_zero : (0 : 𝔽) = α * (Module.finrank 𝔽 V : 𝔽) := by
    calc
      (0 : 𝔽) = LinearMap.trace 𝔽 V (S.comp T - T.comp S) :=
        (operator_trace_commutator_eq_zero S T).symm
      _ = LinearMap.trace 𝔽 V (α • (LinearMap.id : V →ₗ[𝔽] V)) := by
        rw [h_eq]
      _ = α * LinearMap.trace 𝔽 V (LinearMap.id : V →ₗ[𝔽] V) :=
        operator_trace_smul α (LinearMap.id : V →ₗ[𝔽] V)
      _ = α * (Module.finrank 𝔽 V : 𝔽) := by
        rw [operator_trace_id]
  have h_dim_pos : (0 : ℕ) < Module.finrank 𝔽 V := Nat.lt_of_lt_of_le Nat.zero_lt_one h_dim
  have h_dim_ne : (Module.finrank 𝔽 V : 𝔽) ≠ 0 := by
    exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt h_dim_pos)
  exact mul_ne_zero h_alpha h_dim_ne h_zero.symm

/--
Specializes `commutator_ne_smul_id` to `α = 1`: no operators on a positive-dimensional
vector space over a field of characteristic zero satisfy `ST - TS = I`.
-/
theorem commutator_ne_id
    (h_dim : 1 ≤ Module.finrank 𝔽 V)
    (S T : V →ₗ[𝔽] V) :
    S.comp T - T.comp S ≠ (LinearMap.id : V →ₗ[𝔽] V) := by
  simpa using commutator_ne_smul_id (𝔽 := 𝔽) (V := V) h_dim 1 one_ne_zero S T

end Part4

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all hypotheses of `operator_trace_add`, `operator_trace_smul`,
`operator_trace_id`, `operator_trace_comp_comm`, `operator_trace_commutator_eq_zero`,
and `commutator_ne_smul_id` are jointly satisfiable on `V = ℂ²` and `W = ℂ³` with
explicit non-degenerate operators and `λ = 3`.
-/
lemma operator_trace_properties_witness :
    ∃ (S T : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ))
      (A : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ))
      (B : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ))
      (lam : ℂ),
      1 ≤ Module.finrank ℂ (Fin 2 → ℂ) ∧
      lam ≠ 0 ∧
      LinearMap.trace ℂ (Fin 2 → ℂ) S = 3 ∧
      LinearMap.trace ℂ (Fin 2 → ℂ) T = 5 ∧
      LinearMap.trace ℂ (Fin 2 → ℂ) (S + T) = 8 ∧
      LinearMap.trace ℂ (Fin 2 → ℂ) (lam • T) = 15 ∧
      LinearMap.trace ℂ (Fin 2 → ℂ) (LinearMap.id : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) = 2 ∧
      LinearMap.trace ℂ (Fin 2 → ℂ) (S.comp T) = LinearMap.trace ℂ (Fin 2 → ℂ) (T.comp S) ∧
      LinearMap.trace ℂ (Fin 3 → ℂ) (A.comp B) = LinearMap.trace ℂ (Fin 2 → ℂ) (B.comp A) ∧
      LinearMap.trace ℂ (Fin 2 → ℂ) (S.comp T - T.comp S) = 0 ∧
      (∀ α : ℂ, α ≠ 0 →
        S.comp T - T.comp S ≠ α • (LinearMap.id : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ))) := by
  let MS : Matrix (Fin 2) (Fin 2) ℂ := ![![1, 1], ![0, 2]]
  let MT : Matrix (Fin 2) (Fin 2) ℂ := ![![2, 0], ![1, 3]]
  let MA : Matrix (Fin 3) (Fin 2) ℂ := ![![1, 0], ![0, 1], ![0, 0]]
  let MB : Matrix (Fin 2) (Fin 3) ℂ := ![![1, 0, 0], ![0, 2, 0]]
  let S : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) := Matrix.toLin' MS
  let T : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) := Matrix.toLin' MT
  let A : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ) := Matrix.toLin' MA
  let B : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) := Matrix.toLin' MB
  have h_dim : 1 ≤ Module.finrank ℂ (Fin 2 → ℂ) := by simp
  have h_lam : (3 : ℂ) ≠ 0 := by norm_num
  have h_trS : LinearMap.trace ℂ (Fin 2 → ℂ) S = 3 := by
    rw [trace_toLin'_fin2]
    norm_num [MS]
  have h_trT : LinearMap.trace ℂ (Fin 2 → ℂ) T = 5 := by
    rw [trace_toLin'_fin2]
    norm_num [MT]
  refine ⟨S, T, A, B, 3, h_dim, h_lam, h_trS, h_trT, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [operator_trace_add, h_trS, h_trT]; norm_num
  · rw [operator_trace_smul, h_trT]; norm_num
  · rw [operator_trace_id]; simp
  · exact operator_trace_comp_comm S T
  · exact operator_trace_comp_comm A B
  · exact operator_trace_commutator_eq_zero S T
  · intro α hα
    exact commutator_ne_smul_id h_dim α hα S T

-- Zone 7: Guarded Axiom Inspection
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.operator_trace_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms operator_trace_add

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.operator_trace_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms operator_trace_smul

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.operator_trace_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms operator_trace_id

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.operator_trace_comp_comm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms operator_trace_comp_comm

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.operator_trace_prod_cyclic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms operator_trace_prod_cyclic

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.operator_trace_conj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms operator_trace_conj

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.operator_trace_commutator_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms operator_trace_commutator_eq_zero

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.commutator_ne_smul_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms commutator_ne_smul_id

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.commutator_ne_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms commutator_ne_id

/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4.operator_trace_properties_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms operator_trace_properties_witness

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter4
