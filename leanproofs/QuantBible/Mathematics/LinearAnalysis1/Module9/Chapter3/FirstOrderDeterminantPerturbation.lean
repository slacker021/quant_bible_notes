-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.RCLike.Basic
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Volume: Mathematics / Linear Analysis 1 / Module 9 - Multilinearity and Determinants
# Chapter: Chapter 3 - Determinants
# Target: Proposition: First-Order Determinant Perturbation Formula
# Markdown Proof:
  [[Proof of First-Order Determinant Perturbation Formula]]
# Primary Source: Sheldon Axler, *Linear Algebra Done Right*, 4th ed., 2024
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  The scalar field `𝕜 ∈ {ℝ, ℂ}` is represented by `[RCLike 𝕜]`.
  The finite-dimensional nonzero vector space `V` has `n = Module.finrank 𝕜 V ≥ 1`.
  The linear operator `T ∈ L(V)` is represented by `T : Module.End 𝕜 V`, and
  `g(x) = LinearMap.det (1 + x • T)`.
  Additional Lean-only technical typeclasses: `[RCLike 𝕜]`, `[AddCommGroup V]`,
  `[Module 𝕜 V]`, `[FiniteDimensional 𝕜 V]`.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
**First-Order Determinant Perturbation Formula.**
Let `𝕜` be `ℝ` or `ℂ` (`[RCLike 𝕜]`), `V` a finite-dimensional nonzero vector space over `𝕜`
with `n = Module.finrank 𝕜 V ≥ 1`, and `T : Module.End 𝕜 V` a linear operator.
Define `g : 𝕜 → 𝕜` by `g x = LinearMap.det (1 + x • T)`.
Then:
1. `g` is differentiable at `0` with derivative `LinearMap.trace 𝕜 V T`, and
2. `g x - 1 - x * LinearMap.trace 𝕜 V T = O(x^2)` as `x → 0`.
-/
theorem first_order_determinant_perturbation
    {𝕜 : Type*} [RCLike 𝕜]
    {V : Type*} [AddCommGroup V] [Module 𝕜 V] [FiniteDimensional 𝕜 V]
    (hn : 1 ≤ Module.finrank 𝕜 V)
    (T : Module.End 𝕜 V) :
    let g : 𝕜 → 𝕜 := fun x => LinearMap.det (1 + x • T)
    HasDerivAt g (LinearMap.trace 𝕜 V T) 0 ∧
      Asymptotics.IsBigO (nhds (0 : 𝕜))
        (fun x => g x - 1 - x * LinearMap.trace 𝕜 V T)
        (fun x => x ^ 2) := by
  intro g
  set n : ℕ := Module.finrank 𝕜 V with hn_def
  let c : ℕ → 𝕜 := fun k => T.charpoly.coeff k
  -- Step 1: Characteristic polynomial expansion.
  have hdeg : T.charpoly.natDegree = n := LinearMap.charpoly_natDegree T
  have hmonic : T.charpoly.Monic := LinearMap.charpoly_monic T
  have hcn : c n = 1 := by
    change T.charpoly.coeff n = 1
    rw [← hdeg]
    exact hmonic.leadingCoeff
  have hcn1 : c (n - 1) = -LinearMap.trace 𝕜 V T := by
    change T.charpoly.coeff (n - 1) = -LinearMap.trace 𝕜 V T
    let b := Module.Free.chooseBasis 𝕜 V
    have hcard : Fintype.card (Module.Free.ChooseBasisIndex 𝕜 V) = n := by
      simpa [hn_def] using (Module.finrank_eq_card_chooseBasisIndex 𝕜 V).symm
    have : Nonempty (Module.Free.ChooseBasisIndex 𝕜 V) :=
      Fintype.card_pos_iff.mp (by rw [hcard]; exact hn)
    have htr_mat : LinearMap.trace 𝕜 V T = (LinearMap.toMatrix b b T).trace :=
      LinearMap.trace_eq_matrix_trace 𝕜 b T
    have hcp_mat : T.charpoly = (LinearMap.toMatrix b b T).charpoly :=
      LinearMap.charpoly_def T
    rw [htr_mat, hcp_mat]
    have h := Matrix.trace_eq_neg_charpoly_coeff (LinearMap.toMatrix b b T)
    rw [hcard] at h
    rw [h, neg_neg]
  have hχ_eval : ∀ z : 𝕜,
      T.charpoly.eval z =
        z ^ n - LinearMap.trace 𝕜 V T * z ^ (n - 1) +
        ∑ k ∈ Finset.range (n - 1), c k * z ^ k := by
    intro z
    rw [Polynomial.eval_eq_sum_range, hdeg]
    rw [Finset.sum_range_succ]
    have hpred : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    conv_lhs => rw [hpred, Finset.sum_range_succ, ← hpred]
    change (∑ k ∈ Finset.range (n - 1), c k * z ^ k) + c (n - 1) * z ^ (n - 1) + c n * z ^ n =
      z ^ n - LinearMap.trace 𝕜 V T * z ^ (n - 1) + ∑ k ∈ Finset.range (n - 1), c k * z ^ k
    rw [hcn, hcn1]
    ring
  -- Step 2: Polynomial representation of `g x` for all `x : 𝕜`.
  let rem : 𝕜 → 𝕜 := fun x =>
    ∑ k ∈ Finset.range (n - 1), (-1 : 𝕜) ^ (n + k) * c k * x ^ (n - k)
  let p : 𝕜 → 𝕜 := fun x => 1 + LinearMap.trace 𝕜 V T * x + rem x
  have hgp : ∀ x : 𝕜, g x = p x := by
    intro x
    by_cases hx : x = 0
    · subst hx
      dsimp [g, p, rem]
      rw [zero_smul, add_zero, mul_zero, add_zero, map_one]
      symm
      rw [add_eq_left]
      refine Finset.sum_eq_zero ?_
      intro k hk
      have hklt : k < n - 1 := Finset.mem_range.mp hk
      have hpos : n - k ≠ 0 := by omega
      simp [zero_pow hpos]
    · -- Factor `1 + x • T = (-x) • ((-x⁻¹) • 1 - T)`.
      have hfac : (1 : Module.End 𝕜 V) + x • T =
          (-x) • ((-x⁻¹) • (1 : Module.End 𝕜 V) - T) := by
        ext v
        simp [smul_sub, smul_smul, hx]
      have hdet_fac : g x = (-x) ^ n * T.charpoly.eval (-x⁻¹) := by
        change LinearMap.det ((1 : Module.End 𝕜 V) + x • T) = _
        rw [hfac, LinearMap.det_smul]
        congr 1
        rw [LinearMap.eval_charpoly]
        simp [Algebra.algebraMap_eq_smul_one]
      rw [hdet_fac, hχ_eval (-x⁻¹)]
      have hterm1 : (-x) ^ n * (-x⁻¹) ^ n = 1 := by
        rw [← mul_pow]
        have hmul : (-x) * (-x⁻¹) = 1 := by field_simp [hx]
        rw [hmul, one_pow]
      have hterm2 : (-x) ^ n * (-(LinearMap.trace 𝕜 V T * (-x⁻¹) ^ (n - 1))) =
          LinearMap.trace 𝕜 V T * x := by
        have hsplit : (-x) ^ n = (-x) ^ (n - 1) * (-x) := by
          conv_lhs => rw [(Nat.sub_add_cancel hn).symm, pow_succ]
        rw [hsplit]
        have hinv : (-x) ^ (n - 1) * (-x⁻¹) ^ (n - 1) = 1 := by
          rw [← mul_pow]
          have hmul : (-x) * (-x⁻¹) = 1 := by field_simp [hx]
          rw [hmul, one_pow]
        calc
          (-x) ^ (n - 1) * (-x) * -(LinearMap.trace 𝕜 V T * (-x⁻¹) ^ (n - 1))
              = LinearMap.trace 𝕜 V T * x * ((-x) ^ (n - 1) * (-x⁻¹) ^ (n - 1)) := by ring
          _ = LinearMap.trace 𝕜 V T * x := by rw [hinv, mul_one]
      have hterm3 : (-x) ^ n * (∑ k ∈ Finset.range (n - 1), c k * (-x⁻¹) ^ k) = rem x := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro k hk
        have hklt : k < n - 1 := Finset.mem_range.mp hk
        have hkn : k ≤ n := by omega
        have hsplit : (-x) ^ n = (-x) ^ k * (-x) ^ (n - k) := by
          rw [← pow_add, Nat.add_sub_of_le hkn]
        have hinv : (-x) ^ k * (-x⁻¹) ^ k = 1 := by
          rw [← mul_pow]
          have hmul : (-x) * (-x⁻¹) = 1 := by field_simp [hx]
          rw [hmul, one_pow]
        rw [hsplit]
        have hsign : (-1 : 𝕜) ^ (n - k) = (-1 : 𝕜) ^ (n + k) := by
          have : (-1 : 𝕜) ^ (n + k) = (-1 : 𝕜) ^ (n - k) * ((-1 : 𝕜) ^ 2) ^ k := by
            rw [← pow_mul, ← pow_add]
            congr 1
            omega
          rw [this]
          simp
        calc
          (-x) ^ k * (-x) ^ (n - k) * (c k * (-x⁻¹) ^ k)
              = c k * (-x) ^ (n - k) * ((-x) ^ k * (-x⁻¹) ^ k) := by ring
          _ = c k * (-x) ^ (n - k) := by rw [hinv, mul_one]
          _ = c k * ((-1 : 𝕜) ^ (n - k) * x ^ (n - k)) := by
                rw [show (-x) = (-1 : 𝕜) * x by ring, mul_pow]
          _ = (-1 : 𝕜) ^ (n + k) * c k * x ^ (n - k) := by
                rw [hsign]; ring
      change (-x) ^ n * ((-x⁻¹) ^ n - LinearMap.trace 𝕜 V T * (-x⁻¹) ^ (n - 1) +
        ∑ k ∈ Finset.range (n - 1), c k * (-x⁻¹) ^ k) =
        1 + LinearMap.trace 𝕜 V T * x + rem x
      rw [sub_eq_add_neg, mul_add, mul_add, hterm1, hterm2, hterm3]
  have hgp_fun : g = p := funext hgp
  constructor
  · -- Part 1: `HasDerivAt g (trace T) 0`.
    rw [hgp_fun]
    have h1 : HasDerivAt (fun x : 𝕜 => (1 : 𝕜) + LinearMap.trace 𝕜 V T * x)
        (LinearMap.trace 𝕜 V T) 0 := by
      have := (hasDerivAt_const (0 : 𝕜) (1 : 𝕜)).fun_add
        ((hasDerivAt_id (0 : 𝕜)).const_mul (LinearMap.trace 𝕜 V T))
      simpa using this
    have hrem : HasDerivAt rem 0 0 := by
      have hsum := HasDerivAt.fun_sum (u := Finset.range (n - 1))
        (A := fun k (x : 𝕜) => (-1 : 𝕜) ^ (n + k) * c k * x ^ (n - k))
        (A' := fun _ => (0 : 𝕜)) (x := (0 : 𝕜)) ?_
      · simpa [rem] using hsum
      · intro k hk
        have hklt : k < n - 1 := Finset.mem_range.mp hk
        have hpos : n - k - 1 ≠ 0 := by omega
        have hp := (hasDerivAt_pow (n - k) (0 : 𝕜)).const_mul ((-1 : 𝕜) ^ (n + k) * c k)
        simpa [zero_pow hpos] using hp
    simpa [p] using h1.fun_add hrem
  · -- Part 2: Big-O estimate `g x - 1 - x * trace T = O(x^2)` as `x → 0`.
    rw [Asymptotics.isBigO_iff]
    refine ⟨∑ k ∈ Finset.range (n - 1), ‖c k‖, ?_⟩
    filter_upwards [Metric.closedBall_mem_nhds (0 : 𝕜) zero_lt_one] with x hx
    have hxn : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
    have hdiff : g x - 1 - x * LinearMap.trace 𝕜 V T =
        x ^ 2 * ∑ k ∈ Finset.range (n - 1), (-1 : 𝕜) ^ (n + k) * c k * x ^ (n - k - 2) := by
      rw [hgp x]
      have : p x - 1 - x * LinearMap.trace 𝕜 V T = rem x := by
        dsimp [p]; ring
      rw [this, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro k hk
      have hklt : k < n - 1 := Finset.mem_range.mp hk
      have hexp : n - k = 2 + (n - k - 2) := by omega
      conv_lhs => rw [hexp, pow_add]
      ring
    rw [hdiff, norm_mul]
    calc
      ‖x ^ 2‖ * ‖∑ k ∈ Finset.range (n - 1), (-1 : 𝕜) ^ (n + k) * c k * x ^ (n - k - 2)‖
          ≤ ‖x ^ 2‖ * ∑ k ∈ Finset.range (n - 1),
              ‖(-1 : 𝕜) ^ (n + k) * c k * x ^ (n - k - 2)‖ := by
            gcongr
            exact norm_sum_le _ _
      _ ≤ ‖x ^ 2‖ * ∑ k ∈ Finset.range (n - 1), ‖c k‖ := by
            gcongr with k _
            rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
            have hpow_le : ‖x‖ ^ (n - k - 2) ≤ 1 := pow_le_one₀ (norm_nonneg x) hxn
            exact mul_le_of_le_one_right (norm_nonneg (c k)) hpow_le
      _ = (∑ k ∈ Finset.range (n - 1), ‖c k‖) * ‖x ^ 2‖ := mul_comm _ _

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `first_order_determinant_perturbation` are jointly
satisfiable by `𝕜 = ℝ`, `V = ℝ × ℝ` (`n = 2`), and `T(z₁, z₂) = (2 z₁, 3 z₂)`.
-/
lemma first_order_determinant_perturbation_witness :
    let T : Module.End ℝ (ℝ × ℝ) :=
      { toFun := fun p => (2 * p.1, 3 * p.2)
        map_add' := fun p q => by ext <;> simp <;> ring
        map_smul' := fun r p => by ext <;> simp <;> ring }
    let g : ℝ → ℝ := fun x => LinearMap.det (1 + x • T)
    HasDerivAt g (LinearMap.trace ℝ (ℝ × ℝ) T) 0 ∧
      Asymptotics.IsBigO (nhds (0 : ℝ))
        (fun x => g x - 1 - x * LinearMap.trace ℝ (ℝ × ℝ) T)
        (fun x => x ^ 2) :=
  first_order_determinant_perturbation
    (by norm_num [Module.finrank_prod, Module.finrank_self]) _

-- Zone 7: Automated Axiom Audit Guardrail
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3.first_order_determinant_perturbation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms first_order_determinant_perturbation

end QuantBible.Mathematics.LinearAnalysis1.Module9.Chapter3
