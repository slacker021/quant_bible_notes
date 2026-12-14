# Standard Proof File Architecture
This document specifies the exact file layout, code formatting, and structural conventions for primary Lean 4 proof files within the [[The Quant's Bible (Abstract)|Quant's Bible]]. All general verification rules, prohibited primitives, and prose standards from [[Lean 4]] apply in full.

Every primary proof file mirrors its corresponding Markdown proof note 1-to-1 using the following directory and module path convention:
- **File Path:** `QuantBible/<VolumeName>/<ChapterName>/<FactName>.lean`
- **Module Name:** `QuantBible.<VolumeName>.<ChapterName>.<FactName>`
- **Naming Convention:** `UpperCamelCase` for directories, files, namespaces, types, and structures; `snake_case` for theorems, lemmas, and hypothesis identifiers (`h_cont`, `h_pos`).

---
# Zone-by-Zone Structural Breakdown
Every primary proof file must be organized into a module header followed by seven sequential zones. Section banners shall use Title Case (never all-caps).

1. **Module Header (`/-! ... -/`):** Records the Volume, Chapter, Target fact title, exact Markdown proof backlink (`[[...]]`), Primary Source citation (Author, Title, Year, Theorem/Definition number, DOI or ISBN), and a **Signature Fidelity Note** explicitly listing any Lean-only technical typeclasses (such as `[MeasurableSpace Ω]`).
2. **Zone 1 (Targeted Imports):** Granular imports from approved libraries anchored in `lakefile.toml`, plus DAG-ordered imports of earlier Quant's Bible modules.
3. **Zone 2 (Compiler Linting and Scoping):** Enables `linter.unusedVariables` and `linter.unusedSectionVars`, opens the module `namespace`, and opens only the minimal required library namespaces (never `open Classical`).
4. **Zone 3 (Novel Domain Definitions and Bridge Lemmas):** Included only when formalizing a domain-specific object or operator absent from approved libraries. Requires a full literature citation docstring and a verified bridge lemma. Never used to bundle theorem hypotheses.
5. **Zone 4 (Private Algebraic Helper Lemmas):** Auxiliary `private lemma` declarations supporting the main derivation, each preceded by a concise mathematical-intent docstring.
6. **Zone 5 (Primary Target Theorem):** Exposes every premise atomically, guards all total-function domains, and presents the proof in Late Transcendental style using named `have` milestones and `calc` chains.
7. **Zone 6 (Non-Vacuity and Non-Degeneracy Witness Lemma):** Proves that all parameters and premises are jointly satisfiable, certifies non-emptiness for any domain quantified in the conclusion, and encodes explicit non-degeneracy conjuncts in its type signature (unless an authorized exemption from [[Lean 4]] applies).
8. **Zone 7 (Guarded Axiom Inspection):** Wraps `#print axioms` in `#guard_msgs` for every public theorem, bridge lemma, and witness lemma in the file.

---
# Canonical Standard Proof Template

```lean
/-!
# Volume: <Volume Name>
# Chapter: <Chapter Name>
# Target: <Lemma/Proposition/Theorem/Corollary>: <Fact Title>
# Markdown Proof: [[<Exact Markdown Proof Filename>]]
# Primary Source: <Author>, *<Title>*, <Year>, <Theorem/Definition Number> (<DOI or ISBN>)
# Signature Fidelity Note: Every premise mirrors the Markdown statement block 1-to-1.
  Additional Lean-only technical typeclasses (if any): None.
-/

-- Zone 1: Targeted Imports (Anchored to lakefile.toml; DAG-ordered)
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.ContinuousOn
-- Import earlier Quant's Bible modules rather than re-proving prerequisites:
-- import QuantBible.<PriorVolume>.<PriorChapter>.<PriorFact>

-- Zone 2: Compiler Linting and Scoping
set_option linter.unusedVariables true
set_option linter.unusedSectionVars true

namespace QuantBible.<VolumeName>.<ChapterName>

open Filter Topology

-- Zone 3: Novel Domain Definitions and Bridge Lemmas (Omit if using library types only)
/--
Defines the logarithmic valuation functional along a real-valued trajectory.

**Reference:** <Author>, *<Title>*, <Year>, Definition <N>, DOI: `<DOI>`.
-/
def DomainFunctional (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.log (f t)

/--
Verifies that `DomainFunctional` collapses to the canonical logarithm under
the identity trajectory.
-/
lemma domain_functional_bridge (t : ℝ) (ht : 0 < t) :
    DomainFunctional id t = Real.log t := by
  have _ : t ≠ 0 := ne_of_gt ht
  rfl

-- Zone 4: Private Algebraic Helper Lemmas
/--
Establishes strict positivity for a positively shifted real quantity.
-/
private lemma helper_positivity (x : ℝ) (hx : 0 < x) : 0 < x + 1 := by
  linarith

-- Zone 5: Primary Target Theorem (Atomic Premises; Late Transcendental Derivation)
/--
Establishes the logarithmic functional identity for every strictly positive,
continuous trajectory over a closed non-degenerate interval.
-/
theorem target_fact
    (f : ℝ → ℝ)
    (a b : ℝ)
    (h_order : a < b)
    (h_cont : ContinuousOn f (Set.Icc a b))
    (h_pos : ∀ t ∈ Set.Icc a b, 0 < f t) :
    ∀ t ∈ Set.Icc a b, DomainFunctional f t = Real.log (f t) := by
  intro t ht
  -- Milestone 1: Verify the total-function domain guard before algebraic manipulation.
  have h_ft_pos : 0 < f t := h_pos t ht
  have h_nonzero : f t ≠ 0 := ne_of_gt h_ft_pos
  -- Milestone 2: Expose the derivation chain explicitly via `calc`.
  calc
    DomainFunctional f t = Real.log (f t) := rfl

-- Zone 6: Non-Vacuity and Non-Degeneracy Witness Lemma
/--
Certifies that all premises of `target_fact` are jointly satisfiable by a
non-constant continuous trajectory over a non-empty closed interval.
-/
lemma target_fact_witness :
    ∃ (f : ℝ → ℝ) (a b : ℝ),
      a < b ∧
      ContinuousOn f (Set.Icc a b) ∧
      (∀ t ∈ Set.Icc a b, 0 < f t) ∧
      (Set.Icc a b).Nonempty ∧
      (∃ t₁ ∈ Set.Icc a b, ∃ t₂ ∈ Set.Icc a b, f t₁ ≠ f t₂) := by
  refine ⟨fun t => t + 1, 0, 1, by norm_num, ?_, ?_, ?_, ?_⟩
  · exact (continuous_id.add continuous_const).continuousOn
  · intro t ht
    linarith [ht.1]
  · exact ⟨0, by norm_num, by norm_num⟩
  · refine ⟨0, ⟨by norm_num, by norm_num⟩, 1, ⟨by norm_num, by norm_num⟩, ?_⟩
    norm_num

-- Zone 7: Guarded Axiom Inspection (Every public theorem, bridge lemma, and witness)
/--
info: 'QuantBible.<VolumeName>.<ChapterName>.domain_functional_bridge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms domain_functional_bridge

/--
info: 'QuantBible.<VolumeName>.<ChapterName>.target_fact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms target_fact

/--
info: 'QuantBible.<VolumeName>.<ChapterName>.target_fact_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms target_fact_witness

end QuantBible.<VolumeName>.<ChapterName>
```

---
# Multi-Proposition File Layout
When a single Markdown proof file contains multiple numbered facts (`Proposition 1`, `Proposition 2`, etc.), all corresponding Lean declarations reside in the single matching `.lean` file, organized as sequential `section` blocks inside the shared `namespace`:

```lean
namespace QuantBible.<VolumeName>.<ChapterName>

-- Shared ambient spaces and canonical typeclasses only (never bundle `Prop` premises here)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

section Proposition1
  -- Private helpers, `proposition_1`, and `proposition_1_witness`
end Proposition1

section Proposition2
  -- May invoke `proposition_1` directly; includes `proposition_2` and `proposition_2_witness`
end Proposition2

-- Consolidated `#guard_msgs in #print axioms` block for all public declarations

end QuantBible.<VolumeName>.<ChapterName>
```

---
# Micro-Formatting and Style Conventions

| Element | Standard |
| --- | --- |
| **Indentation and Width** | 2 spaces per indentation level; soft line limit of 100 characters. |
| **Signature Layout** | One parameter or atomic hypothesis per line, indented 4 spaces from `theorem`/`lemma`; return type indented 4 spaces after `:`. |
| **Subgoal Focusing** | Use `·` (focusing dot) for every subgoal branch. |
| **Derivation Structure** | Expose major logical transitions with named `have h_step : ... := by` milestones and equality/inequality chains with `calc`. |
| **Permitted Solvers** | Use `ring`, `linarith`, `nlinarith`, `positivity`, `norm_num`, and `field_simp` for routine algebra. Avoid opaque `simp_all <;> aesop` chains. |
| **Classical Logic** | Invoke `classical` locally inside tactic blocks rather than globally at file scope. |