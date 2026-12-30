import QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.RestrictionOfShiftedOperators

/-!
# Audit File for: Module8.Chapter1.RestrictionOfShiftedOperators
# Markdown Proof: [[Proof of Restriction of Shifted Operators to Generalized Eigenspaces]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
/--
Demonstrates that removing the distinctness hypothesis `μ ≠ λ` from
`restriction_shifted_bijective` admits a concrete operator on `ℚ²` where
`(T - μ • 1)|_{G(λ, T)}` fails to be bijective.
-/
lemma restriction_shifted_bijective_sensitivity_counterexample :
    ∃ (T : Module.End ℚ (Fin 2 → ℚ)) (lam mu : ℚ),
      mu = lam ∧
      ¬ Function.Bijective
        ((T - mu • 1).restrict (shifted_mapsTo_maxGenEigenspace T lam mu)) := by
  let T : Module.End ℚ (Fin 2 → ℚ) :=
    { toFun := fun x => ![x 0 + x 1, x 1]
      map_add' := fun x y => by
        ext i
        fin_cases i
        · simp; ring
        · simp
      map_smul' := fun c x => by
        ext i
        fin_cases i
        · simp; ring
        · simp }
  refine ⟨T, 1, 1, rfl, ?_⟩
  intro h_bij
  have h_inj := h_bij.1
  have h_mem : ![1, 0] ∈ T.maxGenEigenspace 1 := by
    rw [Module.End.mem_maxGenEigenspace]
    refine ⟨1, ?_⟩
    ext i
    fin_cases i <;> simp [T]
  let v : T.maxGenEigenspace 1 := ⟨![1, 0], h_mem⟩
  have h_map : ((T - (1 : ℚ) • 1).restrict (shifted_mapsTo_maxGenEigenspace T 1 1)) v = 0 := by
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [T, v]
  have hv0 : v = 0 := h_inj (h_map.trans (map_zero _).symm)
  have h0 := congrFun (congrArg Subtype.val hv0) 0
  norm_num [v] at h0

-- Audit 2: Lightweight Poison-Pill Smoke Test
example
    {𝔽 : Type*} [Field 𝔽]
    {V : Type*} [AddCommGroup V] [Module 𝔽 V] [FiniteDimensional 𝔽 V]
    (T : Module.End 𝔽 V) (lam mu : 𝔽) (h_ne : mu ≠ lam) : True := by
  have _ := (T, lam, mu)
  have _ := h_ne
  fail_if_success
    (have _ : ¬ IsNilpotent
      ((T - lam • 1).restrict (shifted_mapsTo_maxGenEigenspace T lam lam)) := by aesop)
  fail_if_success
    (have _ : ¬ Function.Bijective
      ((T - mu • 1).restrict (shifted_mapsTo_maxGenEigenspace T lam mu)) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.Checks.restriction_shifted_bijective_sensitivity_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms restriction_shifted_bijective_sensitivity_counterexample

end QuantBible.Mathematics.LinearAnalysis1.Module8.Chapter1.Checks
