-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Volume: Real Analysis 1
# Chapter: Module 5 - Differentiation / Chapter 2 - Differentiation Rules and Algebra
# Target: Theorem: The Inversion Duality Formula
# Markdown Proof: [[Proof of The Inversion Duality Formula]]
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1:
  `f : ℝ → ℝ` with `hf : ContDiff ℝ ⊤ f` represents $f \in C^\infty(\mathbb{R})$,
  `x : ℝ` with `hx : x ≠ 0` represents $x \in \mathbb{R} \setminus \{0\}$,
  and `n : ℕ` with `hn : 1 ≤ n` represents $n \ge 1$.
  The Lean statement uses `iteratedDeriv n` for the $n$-th derivative $f^{(n)}$.
  Additional Lean-only technical typeclasses: None.
-/

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2

open Filter Topology

-- Zone 4: Local Helper Lemmas
/-- If `h` is `C^(k+m)` at `x`, then `iteratedDeriv k h` is `C^m` at `x`. -/
private lemma contDiffAt_iteratedDeriv_aux (h : ℝ → ℝ) (k m : ℕ) (x : ℝ)
    (hh : ContDiffAt ℝ (k + m : ℕ) h x) :
    ContDiffAt ℝ (m : ℕ) (iteratedDeriv k h) x := by
  induction k generalizing h x with
  | zero => simpa using hh
  | succ k ih =>
    rw [iteratedDeriv_succ']
    have h_eq : ((k + 1 + m : ℕ) : WithTop ℕ∞) = ((k + m : ℕ) : WithTop ℕ∞) + 1 := by
      push_cast; ring
    have hd : ContDiffAt ℝ (k + m : ℕ) (deriv h) x := by
      have hf : ContDiffAt ℝ (k + m : ℕ) (fderiv ℝ h) x :=
        hh.fderiv_right (by rw [← h_eq])
      exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp x hf
    exact ih (deriv h) x hd

/-- Leibniz rule specialized to multiplication by the identity function `s ↦ s`. -/
private lemma iteratedDeriv_id_mul (h : ℝ → ℝ) (n : ℕ) (x : ℝ)
    (hh : ContDiffAt ℝ (n + 1 : ℕ) h x) :
    iteratedDeriv (n + 1) (fun s => s * h s) x =
      x * iteratedDeriv (n + 1) h x + (n + 1 : ℝ) * iteratedDeriv n h x := by
  induction n generalizing x with
  | zero =>
    simp only [iteratedDeriv_one, iteratedDeriv_zero, Nat.cast_zero, zero_add, one_mul]
    have hdiff : DifferentiableAt ℝ h x :=
      hh.differentiableAt (by simp)
    have hderiv : HasDerivAt (fun s => s * h s) (1 * h x + x * deriv h x) x :=
      (hasDerivAt_id x).mul hdiff.hasDerivAt
    rw [hderiv.deriv]
    ring
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hev : ∀ᶠ y in 𝓝 x,
        iteratedDeriv (k + 1) (fun s => s * h s) y =
          y * iteratedDeriv (k + 1) h y + (k + 1 : ℝ) * iteratedDeriv k h y := by
      have h_ev_cd : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (k + 1 : ℕ) h y := by
        have h_lt : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ ((k + 1 + 1 : ℕ) : WithTop ℕ∞) := by
          norm_cast; omega
        exact (hh.of_le h_lt).eventually (by norm_cast; simp)
      filter_upwards [h_ev_cd] with y hy
      exact ih y hy
    rw [Filter.EventuallyEq.deriv_eq hev]
    have hd_k : DifferentiableAt ℝ (iteratedDeriv k h) x :=
      (contDiffAt_iteratedDeriv_aux h k 1 x (hh.of_le (by norm_cast; omega))).differentiableAt
        (by simp)
    have hd_k1 : DifferentiableAt ℝ (iteratedDeriv (k + 1) h) x :=
      (contDiffAt_iteratedDeriv_aux h (k + 1) 1 x (hh.of_le (by norm_cast))).differentiableAt
        (by simp)
    have hderiv1 : HasDerivAt (fun y => y * iteratedDeriv (k + 1) h y)
        (1 * iteratedDeriv (k + 1) h x + x * deriv (iteratedDeriv (k + 1) h) x) x :=
      (hasDerivAt_id x).mul hd_k1.hasDerivAt
    have hderiv2 : HasDerivAt (fun y => (k + 1 : ℝ) * iteratedDeriv k h y)
        ((k + 1 : ℝ) * deriv (iteratedDeriv k h) x) x :=
      hd_k.hasDerivAt.const_mul (k + 1 : ℝ)
    have hsum : HasDerivAt
        (fun y => y * iteratedDeriv (k + 1) h y + (k + 1 : ℝ) * iteratedDeriv k h y)
        ((1 * iteratedDeriv (k + 1) h x + x * deriv (iteratedDeriv (k + 1) h) x) +
          (k + 1 : ℝ) * deriv (iteratedDeriv k h) x) x :=
      hderiv1.add hderiv2
    rw [hsum.deriv]
    rw [← iteratedDeriv_succ, ← iteratedDeriv_succ]
    push_cast
    ring

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
The Inversion Duality Formula (Halphen–Schlömilch identity):
for every smooth function `f ∈ C^∞(ℝ)`, every `x ≠ 0`, and every integer `n ≥ 1`,
`(x ^ (n + 1))⁻¹ * f^(n)(x⁻¹) = (-1)^n * (d^n / dt^n)(t^(n-1) * f(t⁻¹))|_{t=x}`.
-/
theorem inversion_duality_formula
    (f : ℝ → ℝ)
    (hf : ContDiff ℝ ⊤ f)
    (x : ℝ)
    (hx : x ≠ 0)
    (n : ℕ)
    (hn : 1 ≤ n) :
    (x ^ (n + 1))⁻¹ * iteratedDeriv n f x⁻¹ =
      (-1 : ℝ) ^ n * iteratedDeriv n (fun t => t ^ (n - 1) * f t⁻¹) x := by
  induction n generalizing x with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      -- Base case: n = 1
      simp only [Nat.reduceAdd, Nat.sub_self, pow_zero, one_mul, pow_one,
        iteratedDeriv_one, neg_one_mul]
      have hf_diff : DifferentiableAt ℝ f x⁻¹ :=
        hf.differentiable (by simp) |>.differentiableAt
      have h_inv : HasDerivAt (fun t : ℝ => t⁻¹) (-(x ^ 2)⁻¹) x :=
        hasDerivAt_inv hx
      have h_comp : HasDerivAt (fun t : ℝ => f t⁻¹) (deriv f x⁻¹ * -(x ^ 2)⁻¹) x :=
        hf_diff.hasDerivAt.comp x h_inv
      rw [h_comp.deriv]
      ring
    | succ m =>
      -- Inductive step: from n = m + 1 to n + 1 = m + 2
      set n := m + 1 with hn_def
      have hn_pos : 1 ≤ n := by omega
      let h : ℝ → ℝ := fun t => t ^ (n - 1) * f t⁻¹
      have hh_cd : ContDiffAt ℝ (n + 1 : ℕ) h x := by
        have h_pow : ContDiffAt ℝ (n + 1 : ℕ) (fun t : ℝ => t ^ (n - 1)) x :=
          (contDiff_id.pow (n - 1)).contDiffAt.of_le le_top
        have h_inv : ContDiffAt ℝ (n + 1 : ℕ) (fun t : ℝ => t⁻¹) x :=
          (contDiffAt_inv ℝ hx).of_le le_top
        have h_fcomp : ContDiffAt ℝ (n + 1 : ℕ) (fun t : ℝ => f t⁻¹) x :=
          ((hf.contDiffAt.of_le le_top).comp x h_inv)
        exact h_pow.mul h_fcomp
      -- Rewrite t^(n) * f(t⁻¹) as t * h(t)
      have hfun_eq : (fun t : ℝ => t ^ (n + 1 - 1) * f t⁻¹) = (fun t => t * h t) := by
        ext t
        dsimp only [h]
        have : n + 1 - 1 = (n - 1) + 1 := by omega
        rw [this, pow_succ]
        ring
      rw [hfun_eq, iteratedDeriv_id_mul h n x hh_cd]
      -- IH at x
      have h_ih_x : (x ^ (n + 1))⁻¹ * iteratedDeriv n f x⁻¹ =
          (-1 : ℝ) ^ n * iteratedDeriv n h x :=
        ih x hx hn_pos
      -- Differentiate the IH on a neighborhood of x (where t ≠ 0)
      have hev : ∀ᶠ t in 𝓝 x,
          (-1 : ℝ) ^ n * iteratedDeriv n h t =
            (t ^ (n + 1))⁻¹ * iteratedDeriv n f t⁻¹ := by
        filter_upwards [isOpen_ne.mem_nhds hx] with t ht
        exact (ih t ht hn_pos).symm
      have h_deriv_eq : deriv (fun t => (-1 : ℝ) ^ n * iteratedDeriv n h t) x =
          deriv (fun t => (t ^ (n + 1))⁻¹ * iteratedDeriv n f t⁻¹) x :=
        Filter.EventuallyEq.deriv_eq hev
      -- Compute LHS derivative
      have h_hd_n : DifferentiableAt ℝ (iteratedDeriv n h) x :=
        (contDiffAt_iteratedDeriv_aux h n 1 x (hh_cd.of_le (by norm_cast))).differentiableAt
          (by simp)
      have h_lhs : deriv (fun t => (-1 : ℝ) ^ n * iteratedDeriv n h t) x =
          (-1 : ℝ) ^ n * iteratedDeriv (n + 1) h x := by
        rw [(h_hd_n.hasDerivAt.const_mul ((-1 : ℝ) ^ n)).deriv, ← iteratedDeriv_succ]
      -- Compute RHS derivative
      have h_pow_inv : HasDerivAt (fun t : ℝ => (t ^ (n + 1))⁻¹)
          (-((n + 1 : ℝ) * x ^ n) / (x ^ (n + 1)) ^ 2) x := by
        have hp : HasDerivAt (fun t : ℝ => t ^ (n + 1)) ((n + 1 : ℝ) * x ^ n) x := by
          simpa [Nat.cast_add, Nat.cast_one] using hasDerivAt_pow (n + 1) x
        exact hp.inv (pow_ne_zero (n + 1) hx)
      have h_fn_diff : DifferentiableAt ℝ (iteratedDeriv n f) x⁻¹ :=
        (contDiffAt_iteratedDeriv_aux f n 1 x⁻¹
          ((hf.contDiffAt (x := x⁻¹)).of_le le_top)).differentiableAt (by simp)
      have h_fn_comp : HasDerivAt (fun t : ℝ => iteratedDeriv n f t⁻¹)
          (iteratedDeriv (n + 1) f x⁻¹ * -(x ^ 2)⁻¹) x := by
        have hc := h_fn_diff.hasDerivAt.comp x (hasDerivAt_inv hx)
        rwa [← iteratedDeriv_succ] at hc
      have h_rhs : deriv (fun t => (t ^ (n + 1))⁻¹ * iteratedDeriv n f t⁻¹) x =
          (-((n + 1 : ℝ) * x ^ n) / (x ^ (n + 1)) ^ 2) * iteratedDeriv n f x⁻¹ +
            (x ^ (n + 1))⁻¹ * (iteratedDeriv (n + 1) f x⁻¹ * -(x ^ 2)⁻¹) :=
        (h_pow_inv.mul h_fn_comp).deriv
      have h_ih_deriv : (-1 : ℝ) ^ n * iteratedDeriv (n + 1) h x =
          (-((n + 1 : ℝ) * x ^ n) / (x ^ (n + 1)) ^ 2) * iteratedDeriv n f x⁻¹ +
            (x ^ (n + 1))⁻¹ * (iteratedDeriv (n + 1) f x⁻¹ * -(x ^ 2)⁻¹) := by
        rw [← h_lhs, h_deriv_eq, h_rhs]
      -- Combine and cancel
      rw [pow_succ]
      calc
        (x ^ (n + 1 + 1))⁻¹ * iteratedDeriv (n + 1) f x⁻¹
            = -x * ((-((n + 1 : ℝ) * x ^ n) / (x ^ (n + 1)) ^ 2) * iteratedDeriv n f x⁻¹ +
                (x ^ (n + 1))⁻¹ * (iteratedDeriv (n + 1) f x⁻¹ * -(x ^ 2)⁻¹)) -
              (n + 1 : ℝ) * ((x ^ (n + 1))⁻¹ * iteratedDeriv n f x⁻¹) := by
              field_simp [hx]
              ring
        _ = -x * ((-1 : ℝ) ^ n * iteratedDeriv (n + 1) h x) -
              (n + 1 : ℝ) * ((-1 : ℝ) ^ n * iteratedDeriv n h x) := by
              rw [h_ih_deriv, h_ih_x]
        _ = (-1 : ℝ) ^ n * (-1 : ℝ) *
              (x * iteratedDeriv (n + 1) h x + (n + 1 : ℝ) * iteratedDeriv n h x) := by
              ring

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `inversion_duality_formula` are jointly satisfiable
by a non-constant smooth function `f`, a non-zero point `x`, and `n ≥ 1`.
-/
lemma inversion_duality_formula_witness :
    ∃ (f : ℝ → ℝ) (x : ℝ) (n : ℕ),
      ContDiff ℝ ⊤ f ∧
      x ≠ 0 ∧
      1 ≤ n ∧
      (∃ x₁ x₂ : ℝ, f x₁ ≠ f x₂) := by
  refine ⟨fun t => t, 1, 1, contDiff_id, one_ne_zero, le_rfl, ?_⟩
  exact ⟨0, 1, by norm_num⟩

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.inversion_duality_formula' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inversion_duality_formula

/--
info: 'QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2.inversion_duality_formula_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inversion_duality_formula_witness

end QuantBible.Mathematics.RealAnalysis1.Module5.Chapter2
