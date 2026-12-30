import QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3.SquareRootsOfInvertibleOperators

/-!
# Audit File for:
  QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3.SquareRootsOfInvertibleOperators
# Markdown Proof: [[Proof of Existence of Square Roots of Invertible Complex Operators]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Demonstrates that dropping the invertibility hypothesis (`IsUnit T`) fails on `ℂ²`:
-- the nilpotent Jordan block `T(z₀, z₁) = (z₁, 0)` has no square root `R` with `R ^ 2 = T`.
/--
Demonstrates that without the invertibility hypothesis, the nilpotent operator
`T(z₀, z₁) = (z₁, 0)` on `Fin 2 → ℂ` admits no square root `R` with `R ^ 2 = T`.
-/
lemma exists_square_root_of_invertible_operator_noninvertible_counterexample :
    ∃ T : Module.End ℂ (Fin 2 → ℂ),
      ¬ IsUnit T ∧ ¬ ∃ R : Module.End ℂ (Fin 2 → ℂ), R ^ 2 = T := by
  let T : Module.End ℂ (Fin 2 → ℂ) :=
    { toFun := fun z => ![z 1, 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun c x => by ext i; fin_cases i <;> simp }
  have hT_not_unit : ¬ IsUnit T := by
    intro hU
    obtain ⟨u, hu⟩ := hU
    have h0 : T ![1, 0] = 0 := by ext i; fin_cases i <;> simp [T]
    have h1 : (↑u⁻¹ : Module.End ℂ (Fin 2 → ℂ)) (T ![1, 0]) = ![1, 0] := by
      rw [← hu]
      change ((↑u⁻¹ * ↑u : Module.End ℂ (Fin 2 → ℂ)) ![1, 0]) = ![1, 0]
      simp
    rw [h0, map_zero] at h1
    have hbad := congrArg (fun z : Fin 2 → ℂ => z 0) h1
    norm_num at hbad
  have h_no_sqrt : ¬ ∃ R : Module.End ℂ (Fin 2 → ℂ), R ^ 2 = T := by
    rintro ⟨R, hR⟩
    -- Express `R` via its matrix entries `a, b, c, d`.
    let e0 : Fin 2 → ℂ := ![1, 0]
    let e1 : Fin 2 → ℂ := ![0, 1]
    set a : ℂ := R e0 0
    set c : ℂ := R e0 1
    set b : ℂ := R e1 0
    set d : ℂ := R e1 1
    have hR_apply : ∀ z : Fin 2 → ℂ,
        R z = ![a * z 0 + b * z 1, c * z 0 + d * z 1] := by
      intro z
      have hz : z = z 0 • e0 + z 1 • e1 := by
        ext i; fin_cases i <;> simp [e0, e1]
      rw [hz, map_add, map_smul, map_smul]
      ext i; fin_cases i <;> simp [a, b, c, d, e0, e1] <;> ring
    have hR2_e0_0 : a * a + b * c = 0 := by
      have h := congrArg (fun z : Fin 2 → ℂ => z 0) (congrArg (fun f : Module.End ℂ _ => f e0) hR)
      simpa [sq, hR_apply, T, e0] using h
    have hR2_e0_1 : c * a + d * c = 0 := by
      have h := congrArg (fun z : Fin 2 → ℂ => z 1) (congrArg (fun f : Module.End ℂ _ => f e0) hR)
      simpa [sq, hR_apply, T, e0] using h
    have hR2_e1_0 : a * b + b * d = 1 := by
      have h := congrArg (fun z : Fin 2 → ℂ => z 0) (congrArg (fun f : Module.End ℂ _ => f e1) hR)
      simpa [sq, hR_apply, T, e1] using h
    have hR2_e1_1 : c * b + d * d = 0 := by
      have h := congrArg (fun z : Fin 2 → ℂ => z 1) (congrArg (fun f : Module.End ℂ _ => f e1) hR)
      simpa [sq, hR_apply, T, e1] using h
    -- If `a + d = 0`, then `a * b + b * d = b * (a + d) = 0 ≠ 1`.
    -- Otherwise `c = 0` from `c * (a + d) = 0`, then `a^2 = 0` and `d^2 = 0`, so `a = d = 0`.
    have h_trace : c * (a + d) = 0 := by
      calc c * (a + d) = c * a + d * c := by ring
        _ = 0 := hR2_e0_1
    have h_ad_ne : a + d ≠ 0 := by
      intro had
      have : a * b + b * d = 0 := by
        calc a * b + b * d = b * (a + d) := by ring
          _ = 0 := by rw [had, mul_zero]
      rw [this] at hR2_e1_0
      norm_num at hR2_e1_0
    have hc0 : c = 0 := (mul_eq_zero.mp h_trace).resolve_right h_ad_ne
    have ha0 : a = 0 := by
      have : a * a = 0 := by simpa [hc0] using hR2_e0_0
      exact (mul_eq_zero.mp this).elim id id
    have hd0 : d = 0 := by
      have : d * d = 0 := by simpa [hc0] using hR2_e1_1
      exact (mul_eq_zero.mp this).elim id id
    rw [ha0, hd0] at hR2_e1_0
    norm_num at hR2_e1_0
  exact ⟨T, hT_not_unit, h_no_sqrt⟩

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (T : Module.End ℂ V) (hT : IsUnit T) : True := by
  have _ := T
  have _ := hT
  fail_if_success
    (have _ : ¬ (∃ R : Module.End ℂ V, IsUnit R ∧ R ^ 2 = T) := by aesop)
  fail_if_success
    (have _ : ¬ (∃ R : Module.End ℂ V, IsUnit R ∧ R ^ 2 = T) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3.Checks.exists_square_root_of_invertible_operator_noninvertible_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_square_root_of_invertible_operator_noninvertible_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter3.Checks
