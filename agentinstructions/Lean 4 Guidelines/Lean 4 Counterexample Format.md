# Audit and Counterexample File Architecture
This document specifies the exact file layout and verification protocol for companion audit files within the [[The Quant's Bible (Abstract)|Quant's Bible]]. Every audit file is isolated in a dedicated `Checks/` subfolder inside the chapter directory so that primary proof files remain clean while the audit suite still compiles cleanly under `lake build`.

- **File Path:** `QuantBible/<VolumeName>/<ChapterName>/Checks/<FactName>Check.lean`
- **Module Name:** `QuantBible.<VolumeName>.<ChapterName>.Checks.<FactName>Check`
- **Namespace:** `QuantBible.<VolumeName>.<ChapterName>.Checks`

---
# Anatomy of the Audit File
Each companion audit file contains a concise header followed by three sequential audit zones:

1. **Audit 1 (Kernel-Checked Hypothesis-Sensitivity Counterexample):** Required for major theorems and propositions. Demonstrates that removing a critical hypothesis $h_k$ from the target theorem's signature admits a concrete mathematical model satisfying the remaining premises while violating the intended conclusion (or the removed structural property). This positively certifies that the omitted hypothesis is genuinely necessary and that the conclusion is not a vacuous tautology.
2. **Audit 2 (Lightweight Poison-Pill Smoke Test):** A compiling `example` block that uses Lean 4's `fail_if_success` combinator to confirm that standard automated solvers (`aesop`, `linarith`) cannot derive `¬ Conclusion` from the theorem's premises. Because the primary consistency guarantee is already established by the compiled witness lemma in [[Lean 4 Standard Proof]], this block serves strictly as a lightweight, compiling sanity check.
3. **Audit 3 (Guarded Axiom Inspection):** Wraps `#print axioms` in `#guard_msgs` for every counterexample lemma in the file, guaranteeing that the counterexample itself introduces zero custom axioms or `sorry` placeholders.

---
# Canonical Counterexample and Smoke-Test Template

```lean
/-!
# Audit File for: QuantBible.<VolumeName>.<ChapterName>.<FactName>
# Markdown Proof: [[<Exact Markdown Proof Filename>]]
# Purpose: Kernel-checked hypothesis-sensitivity counterexample and automated-solver smoke test.
-/

import QuantBible.<VolumeName>.<ChapterName>.<FactName>

set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.<VolumeName>.<ChapterName>.Checks

-- Audit 1: Kernel-Checked Hypothesis-Sensitivity Counterexample
-- Drops a critical premise (e.g., `h_pos`) and exhibits a concrete model
-- satisfying the remaining premises for which the target property fails.
/--
Demonstrates that removing the strict positivity premise admits a concrete
continuous trajectory on a non-empty closed interval where the domain-guarded
positivity requirement fails.
-/
lemma target_fact_sensitivity_counterexample :
    ∃ (f : ℝ → ℝ) (a b : ℝ),
      a < b ∧
      ContinuousOn f (Set.Icc a b) ∧
      ¬ (∀ t ∈ Set.Icc a b, 0 < f t) := by
  refine ⟨fun _ => 0, 0, 1, by norm_num, continuousOn_const, ?_⟩
  push_neg
  exact ⟨0, ⟨by norm_num, by norm_num⟩, le_rfl⟩

-- Audit 2: Lightweight Poison-Pill Smoke Test
-- Compiles cleanly while asserting that standard solvers cannot derive `¬ Conclusion`.
example
    (f : ℝ → ℝ)
    (a b : ℝ)
    (h_order : a < b)
    (h_cont : ContinuousOn f (Set.Icc a b))
    (h_pos : ∀ t ∈ Set.Icc a b, 0 < f t) : True := by
  -- Reference hypotheses to satisfy `linter.unusedVariables` during smoke testing.
  have _ := (h_order, h_cont, h_pos)
  fail_if_success
    (have _ : ¬ (∀ t ∈ Set.Icc a b, DomainFunctional f t = Real.log (f t)) := by aesop)
  fail_if_success
    (have _ : ¬ (∀ t ∈ Set.Icc a b, DomainFunctional f t = Real.log (f t)) := by linarith)
  trivial

-- Audit 3: Guarded Axiom Inspection for the Counterexample
/--
info: 'QuantBible.<VolumeName>.<ChapterName>.Checks.target_fact_sensitivity_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms target_fact_sensitivity_counterexample

end QuantBible.<VolumeName>.<ChapterName>.Checks
```

---
# Scoping and Build Integration
- **When Counterexamples Are Required:** Every major theorem, proposition, or corollary with non-trivial `Prop` hypotheses requires at least one hypothesis-sensitivity counterexample targeting its most load-bearing premise. Elementary algebraic identities or lemmas quantified exclusively over canonical typeclasses are exempt from Audit 1 and need only the lightweight smoke test in Audit 2.
- **Build Verification:** Every check file must compile with zero errors and zero warnings via:
  ```bash
  lake build QuantBible.<VolumeName>.<ChapterName>.Checks.<FactName>Check
  ```
- **Prohibition of Uncompilable Files:** Never commit a broken or intentionally failing `.lean` file inside `Checks/`. All negative assertions must be wrapped in `fail_if_success` so the repository build remains strictly green.