import Mathlib.Basic.Real.Basic
import QuantBible.Mathematics.LinearAnalysis1.Module3.Chapter2.OneSidedInverseCharacterizations

/-!
# Volume: Linear Analysis 1
# Chapter: Module 3, Chapter 2 — Null Spaces and Ranges
# Target: Checks for One-Sided Inverse Characterizations of Injectivity and Surjectivity
# Markdown Proof: [[Proof of One-Sided Inverse Characterizations of Injectivity and Surjectivity]]
-/

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.LinearAnalysis1.Module3.Chapter2.Checks

/--
Hypothesis-sensitivity counterexample: the linear map `T : ℝ →ₗ[ℝ] ℝ × ℝ` given by
`x ↦ (x, 0)` is injective and admits a left inverse `Prod.fst`, yet is not surjective and
therefore admits no right inverse.
-/
lemma injective_with_left_inverse_need_not_have_right_inverse :
    ∃ (T : ℝ →ₗ[ℝ] ℝ × ℝ),
      (∃ S : (ℝ × ℝ) →ₗ[ℝ] ℝ, S.comp T = LinearMap.id) ∧
      ¬ ∃ S : (ℝ × ℝ) →ₗ[ℝ] ℝ, T.comp S = LinearMap.id := by
  let T : ℝ →ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun x => (x, 0)
      map_add' := fun x y => by ext <;> simp
      map_smul' := fun c x => by ext <;> simp }
  let S_left : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ
  have h_left : S_left.comp T = LinearMap.id := by
    ext
    rfl
  have h_not_surj : ¬ Function.Surjective T := by
    intro h_surj
    obtain ⟨x, hx⟩ := h_surj (0, 1)
    have h_snd : (0 : ℝ) = 1 := congrArg Prod.snd hx
    norm_num at h_snd
  have h_no_right : ¬ ∃ S : (ℝ × ℝ) →ₗ[ℝ] ℝ, T.comp S = LinearMap.id := by
    intro h_right
    exact h_not_surj ((surjective_iff_exists_right_inverse T).mpr h_right)
  exact ⟨T, ⟨S_left, h_left⟩, h_no_right⟩

/--
Poison-pill smoke test: confirms that standard automated tactics cannot derive the negation
of either characterization from its ambient hypotheses.
-/
example
    {𝔽 : Type*} [Field 𝔽]
    {V W : Type*} [AddCommGroup V] [Module 𝔽 V] [AddCommGroup W] [Module 𝔽 W]
    [FiniteDimensional 𝔽 W]
    (T : V →ₗ[𝔽] W) :
    (Function.Injective T ↔ ∃ S : W →ₗ[𝔽] V, S.comp T = LinearMap.id) ∧
    (Function.Surjective T ↔ ∃ S : W →ₗ[𝔽] V, T.comp S = LinearMap.id) := by
  fail_if_success exact absurd (injective_iff_exists_left_inverse T)
  fail_if_success exact absurd (surjective_iff_exists_right_inverse T)
  exact ⟨injective_iff_exists_left_inverse T, surjective_iff_exists_right_inverse T⟩

/--
info: 'QuantBible.LinearAnalysis1.Module3.Chapter2.Checks.injective_with_left_inverse_need_not_have_right_inverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms injective_with_left_inverse_need_not_have_right_inverse

end QuantBible.LinearAnalysis1.Module3.Chapter2.Checks
