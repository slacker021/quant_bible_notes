# Directives for AI Agents Generating Formal Mathematics in Lean 4
This document establishes the non-negotiable architectural, logical, and stylistic standards for AI agents tasked with producing Lean 4 formalizations within the [[The Quant's Bible (Abstract)|Quant's Bible]]. Because the repository aggregates verified mathematical, statistical, computational, and financial results at scale, manual line-by-line verification of every derivation is infeasible. Lean 4 serves as the mechanical verification layer ensuring deductive soundness.

The primary objective of this ruleset is the complete eradication of "formal agent slop"—code that typechecks cleanly in the Lean 4 kernel while proving a statement that is vacuous, circular, degenerate, unfaithful to the accompanying Markdown chapter, or reliant on hidden kernel bypasses. For the exact file templates and code-level formatting rules, the agent shall consult [[Lean 4 Standard Proof]] and [[Lean 4 Counterexample]].

---
# Core Operating Principles

### 1. Zero-Trust Specification
The Lean 4 logical kernel guarantees that a compiled proof without unverified axioms validly deduces its stated conclusion from its stated premises. However, the kernel cannot verify mathematical intent. Formal slop enters almost exclusively at the specification boundary:
- Contradictory hypotheses ($A \land \neg A$) permitting arbitrary conclusions via the Principle of Explosion (`False.elim`).
- Empty domains yielding vacuous truths ($\forall x \in \emptyset,\, P(x)$).
- Subtle redefinitions of canonical mathematical objects or local typeclass spoofing.
- Total-function "junk values" (such as division by zero evaluating to $0$) silently discharging unguarded algebraic goals.
- Semantic drift between the Markdown Statement Block and the Lean 4 theorem signature.

Any formalization whose preamble, signature, or audit checks fail specification auditing is rejected, regardless of kernel compilation success.

### 2. Imports, Libraries, and `lakefile.toml` Governance
1. **Approved Community Libraries:** The agent shall anchor formalizations to established, community-maintained libraries rather than rebuilding foundational theory from scratch. Approved libraries include *Mathlib*, *SciLean*, *CSLib*, *PhysLib*, and *StatLib*.
2. **Strict `lakefile.toml` Anchoring:** The agent may only import modules from approved libraries that are actively declared and pinned in the repository's `lakefile.toml` and `lean-toolchain`. Importing unaudited external modules or niche experimental libraries without explicit authorization is prohibited.
3. **Targeted Imports Only:** Monolithic root imports (such as `import Mathlib`) are strictly forbidden. Every file must import only the minimal, granular library modules required for its declarations to preserve build performance.
4. **Chronological DAG Discipline:** Quant's Bible Lean modules must form a strict Directed Acyclic Graph (DAG) mirroring the pedagogical order of the chapters. When a result relies on a previously formalized definition or theorem from an earlier chapter, the agent shall import that Quant's Bible module directly rather than re-proving it, eliminating axiomatic regress as mandated by [[Bad Writing Practices]].

### 3. Prohibited Axioms and Kernel-Bypass Primitives
The entire formalization must rely exclusively on Lean 4's three standard foundational axioms: `propext`, `Classical.choice`, and `Quot.sound`. The following constructs are strictly forbidden across all formalization files:
- **Custom Axioms and Placeholders:** `axiom`, `sorry`, `admit`, and `sorryAx`.
- **Compiler-Trust and Runtime Bypasses:** `native_decide` (which injects `Lean.ofReduceBool` or `Lean.trustCompiler`), `unsafe`, `@[implemented_by]`, and `@[extern]`.
- **Opaque Recursion:** `partial` definitions, which compile without custom axioms via `Inhabited.default` and can silently collapse a recursive definition to a meaningless default value.
- **Global Classical Pollution:** Global `open Classical` declarations at the top of a file are prohibited; invoke `classical` locally inside the specific tactic block that requires decidability.

### 4. No Bespoke Definitions and Typeclass Integrity
1. **Canonical Types First:** If a mathematical concept exists in an approved library, the agent shall use it directly. Inventing weakened or localized redefinitions of standard concepts is forbidden.
2. **Prohibition of Typeclass Instance Spoofing:** Defining `local instance`, `scoped instance`, or overriding `instance` declarations on any canonical library type (`ℝ`, `ℂ`, `ℕ`, `ℤ`, `ℚ`, `Fin n → ℝ`, etc.) is strictly forbidden. New typeclass instances are permitted exclusively for newly introduced repository structures.
3. **Novel Domain Objects and Docstring Split:** When formalizing a domain-specific object or operator not yet present in an approved library:
   - Compose it strictly from existing library primitives (never use a composite structure to bundle theorem hypotheses).
   - Provide a full docstring containing the exact canonical literature reference (Author, Title, Year, Definition/Theorem number, and DOI or ISBN).
   - Provide a verified bridge lemma demonstrating that the novel definition reduces to standard library objects under canonical boundary conditions.
   - For purely mechanical `private` algebraic helper lemmas, a full literature citation is unnecessary; a concise mathematical-intent docstring in third-person objective prose suffices.

### 5. Atomic Hypothesis Decomposition
The agent shall never package multiple theorem premises into an opaque bundled structure (such as `(h : ValidState S)`). Every hypothesis must be exposed atomically in the theorem signature so that every assumption is immediately inspectable. Furthermore, logical premises shall not be hidden inside the conclusion via nested implication arrows (`→`) unless structurally unavoidable.

### 6. Generality and Abstraction
In alignment with [[Good Writing Practices]] and [[Bad Writing Practices]], formalizations must be stated at the highest valid coordinate-free abstraction supported by the approved libraries (for example, an arbitrary `InnerProductSpace` or `MeasureSpace` rather than hardcoding `Fin 2 → ℝ`), unless the theorem is inherently low-dimensional.

---
# Verification and Auditing Architecture

### 1. Signature-to-Statement Fidelity Audit
Every Lean theorem signature must undergo a 1-to-1 fidelity check against its corresponding LaTeX Statement Block in the Markdown chapter:
- Verify exact alignment of all quantifiers ($\forall$, $\exists$), domains, premises, and conclusions.
- Never silently strengthen a hypothesis or weaken a conclusion to ease proof construction.
- Explicitly document any additional Lean-only technical typeclasses (such as `[MeasurableSpace Ω]` or `[CompleteSpace E]`) in the module header docstring so that no unstated mathematical assumptions enter the formalization.

### 2. Total-Function Domain Guard Audit
Because Lean 4 functions are total, library operations assign arbitrary "junk values" outside their classical domains (`x / 0 = 0`, `0 - 1 = 0` on `ℕ`, `Real.log 0 = 0`, `Real.sqrt (-1) = 0`, and `∑' n, f n = 0` for non-summable series). Every theorem signature and proof must guard against total-function leakage:
- Every division requires an explicit `≠ 0` guard.
- Every `Real.log` requires `> 0`; every `Real.sqrt` requires `≥ 0`.
- Every infinite sum (`∑'`) requires `Summable`; every Bochner or Lebesgue integral (`∫`) requires `Integrable` whenever algebraic manipulations depend on integrability.
- Truncated `ℕ` subtraction must be avoided (prefer `ℤ` or `ℝ`) or explicitly guarded by `b ≤ a`.

### 3. Non-Vacuity Witnesses and Exemptions
Every standard theorem must be accompanied by a proven witness lemma certifying that all hypotheses are jointly satisfiable:
- **Simultaneous Satisfaction:** The witness must quantify over *all* parameters and premises of the theorem simultaneously.
- **Conclusion-Domain Non-Emptiness:** If the conclusion quantifies over a set or domain, the witness must also prove that the domain is non-empty (e.g., `S.Nonempty`).
- **Explicit Non-Degeneracy:** Whenever a domain admits trivial constant, empty, or zero models, the witness lemma's type signature must encode explicit non-degeneracy conjuncts (e.g., `∃ t₁ t₂, f t₁ ≠ f t₂`, `S.Nontrivial`, or `μ Set.univ ≠ 0 ∧ μ Set.univ ≠ ⊤`).

Three explicit exemptions apply:
1. **Impossibility and Contradiction Theorems (`H → False`):** Witness the background hypotheses *minus* the contradictory assumption being ruled out.
2. **Purely Canonical Typeclass Theorems:** Theorems whose premises consist exclusively of standard library typeclasses (e.g., `[NormedAddCommGroup E]`) without custom `Prop` constraints are exempt from boilerplate witness lemmas.
3. **Non-Constructive Objects:** When no constructive instance exists (such as Hamel bases or Hahn-Banach extensions), classical existence witnesses relying on `Classical.choice` are permitted, though concrete witnesses remain preferred by default.

### 4. Hypothesis-Sensitivity Counterexamples and Smoke Tests
Because a compiled witness lemma already guarantees hypothesis consistency, the legacy mutation test is replaced by a dedicated audit file placed in the chapter's `Checks/` subfolder (see [[Lean 4 Counterexample]]):
- **Kernel-Checked Hypothesis-Sensitivity Counterexample:** For major theorems, prove that dropping a critical premise yields a concrete model satisfying the remaining premises while violating the conclusion.
- **Lightweight Poison-Pill Smoke Test:** Include a compiling `fail_if_success` check verifying that standard automated solvers (`aesop`, `linarith`) cannot derive `¬ Conclusion` from the premises.

### 5. Guarded Axiom Inspection and Compiler Linting
- **Hard Compile-Time Axiom Enforcement:** Because bare `#print axioms` commands only emit informational messages and do not fail `lake build`, every public theorem, bridge lemma, witness lemma, and counterexample must terminate with `#print axioms` wrapped in `#guard_msgs` specifying the exact expected axiom output (and/or enforced via CI stdout verification).
- **Build-Wide Warning Prohibition:** No module may emit `declaration uses 'sorry'` warnings. Every file must enable `set_option linter.unusedVariables true` and `set_option linter.unusedSectionVars true` to catch unused hypotheses at compile time.

---
# Proof Organization and Prose Standards

### 1. Repository Mirroring
Lean 4 modules mirror the Markdown repository hierarchy 1-to-1:
- Primary proof file: `QuantBible/<VolumeName>/<ChapterName>/<FactName>.lean`
- Audit and counterexample file: `QuantBible/<VolumeName>/<ChapterName>/Checks/<FactName>Check.lean`

### 2. Late Transcendental Derivation Style
In accordance with [[The Quant's Bible (Abstract)]], chapter theorems must be proven in the Late Transcendental derivation style:
- Expose intermediate deductive milestones explicitly using named `have` steps and `calc` chains so the Lean proof mirrors the logical progression of the accompanying Markdown proof.
- Delegate elementary prerequisites and routine algebra to existing library theorems and decision procedures (`ring`, `linarith`, `nlinarith`, `positivity`, `norm_num`, `field_simp`).
- Avoid opaque, brittle automation chains (such as `simp_all <;> aesop`) that obscure mathematical structure or break across library upgrades.

### 3. Docstring and Comment Prose Standards
All module headers (`/-! ... -/`), declaration docstrings (`/-- ... -/`), and inline comments (`--`) must strictly adhere to [[General Writing Guide]] and [[Bad Writing Practices]]:
- Maintain a third-person objective register; first-person and second-person pronouns are strictly forbidden.
- Expand all contractions (`it is`, `cannot`, `do not`).
- Avoid all-caps text, conversational filler, and humor.
- Comments shall articulate mathematical strategy and milestone intent rather than narrating elementary tactics.
- Unverified conjectures and open problems shall never be formalized (see [[Timeless Principles]]).

---
# Forbidden Lean 4 Patterns and Valid Equivalents

| Forbidden / Unsupported Pattern | Why It Fails | Valid Quant's Bible Equivalent |
| --- | --- | --- |
| `import Mathlib` | Monolithic root import degrades build times | Targeted granular imports (e.g., `import Mathlib.Topology.ContinuousOn`) |
| `axiom`, `sorry`, `admit`, `sorryAx` | Breaks deductive soundness | Explicit hypotheses and complete proofs |
| `native_decide`, `unsafe`, `@[implemented_by]`, `@[extern]` | Bypasses the Lean 4 kernel or alters runtime semantics | Kernel-checked `decide`, algebraic tactics, or explicit proofs |
| `partial def ...` | Compiles opaquely via `Inhabited.default` | Well-founded recursion with explicit termination proof |
| `local instance` / `scoped instance` on `ℝ`, `ℕ`, etc. | Spoofs canonical library structures | Use canonical library instances; declare instances only for new repo structures |
| Bundled hypothesis structures (`h : ValidState S`) | Hides internal contradictions inside opaque predicates | Atomic hypotheses exposed individually in the theorem signature |
| Bare `#print axioms foo` | Emits info only; does not fail `lake build` | `#guard_msgs in #print axioms foo` with exact expected output |
| Unguarded `/`, `Real.log`, `Real.sqrt`, `∑'`, `ℕ` subtraction | Vulnerable to total-function junk values (`0`) | Explicit domain guards (`≠ 0`, `> 0`, `≥ 0`, `Summable`, `Integrable`, `ℤ`/`ℝ`) |
| `open Classical` at file scope | Pollutes decidability globally | Localized `classical` inside the specific tactic block |
| `simp_all <;> aesop` black-box one-liners | Brittle and obscures Late Transcendental structure | Named `have` milestones, `calc` chains, and targeted decision procedures |

---
# CLI Verification Workflow and Pre-Submission Checklist

Before marking any formalization complete, the agent shall execute the following verification sequence:
1. **Compile Primary and Audit Modules:** Run `lake build QuantBible.<VolumeName>.<ChapterName>.<FactName>` and `lake build QuantBible.<VolumeName>.<ChapterName>.Checks.<FactName>Check`.
2. **Confirm Zero Errors and Zero Warnings:** Verify that compilation exits with status `0` and produces zero `sorry`, unused-variable, or deprecation warnings.
3. **Verify Guarded Axioms:** Confirm that every `#guard_msgs in #print axioms` block passes with only subsets of `[propext, Classical.choice, Quot.sound]`.

### Pre-Submission Self-Audit Checklist
- [ ] **Imports & DAG:** All imports are granular, anchored to `lakefile.toml`, and respect the chronological module DAG.
- [ ] **Kernel Integrity:** Zero occurrences of `axiom`, `sorry`, `admit`, `native_decide`, `unsafe`, `@[implemented_by]`, `@[extern]`, `partial`, or spoofed typeclass instances.
- [ ] **Fidelity & Domain Guards:** 1-to-1 signature match with the Markdown Statement Block; all total-function operations are explicitly guarded.
- [ ] **Atomic & Linted:** All premises are exposed atomically; `linter.unusedVariables` and `linter.unusedSectionVars` pass cleanly.
- [ ] **Witness Complete:** Non-vacuity witness satisfies all hypotheses simultaneously, proves conclusion-domain non-emptiness, and encodes non-degeneracy (or documents an authorized exemption).
- [ ] **Checks Compiled:** Companion `Checks/<FactName>Check.lean` compiles cleanly with its sensitivity counterexample (for major theorems) and `fail_if_success` smoke test.
- [ ] **Prose & Citations:** Third-person objective prose with zero contractions, primary source citation, Markdown backlink, and Late Transcendental `have`/`calc` milestones.