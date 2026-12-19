# Abstract
This file is a per-module **Verification & Inspection Order Form** meant to be executed by a generative AI LLM orchestrator in **Google Antigravity** during a **Major Release** (`MR_x.x`). Its purpose is to run a tiered, cost-efficient inspection funnel across a completed module—verifying syntax/compilation, `Easy-TikZ` figures, mathematical theorems and proofs (including `Lean 4` formalization), Julia software verification (if applicable), and final editorial polish—without triggering an infinite rewrite loop.

* **Module:** Folder housing the target chapter/s and its associated artifacts.
* **Chapter/s:** The `.md` file/s representing the major lesson of the module.
* **Externalized Artifacts (if applicable):**
  * `Proofs & Derivations Folder` (for `Track = Mathematical` or `Both`)
  * `Lean 4 Verification Repository` (parallel formalization target for all canonical theorems/propositions)
  * `Julia Code & Tests Folder` (for `Track = Software` or `Both`)
  * `Flagged TikZ Screenshots Folder` (containing rendered images of visually defective figures)

Sections 1 to 2 define the **Frozen-Branch Manifest, Cross-Family Model Routing, and Quarantine Rules**.
Sections 3 to 5 define the **Four-Tier Inspection Pipeline, Swarm Handoff Schemas, and Major Release Sign-Off Gate**.

# 1. Verification Manifest (Parameters & Routing)

* **Release Tag Target:** `[MR_x.x — e.g., MR_1.0]`
* **Frozen Release Branch:** `[Exact Git Branch Name — e.g., release/v1.0-freeze]`
* **Target Volume:** `[Volume Name / Number]`
* **Target Module:** `[Module Name / Number]`
* **Target Chapter Path/s:** `[Exact Workspace Path to Chapter .md File/s]`
* **Domain:** `[Mathematics | Computer Science | Statistics | Finance & Econometrics]`
* **Track:** `[Mathematical | Software | Both]`
* **Proof Author Model Family (Provenance):** `[Gemini 4 Neon | Claude Sonnet 5.5]` *(Used to enforce cross-family auditor routing)*
* **Artifact Paths Under Inspection:**
  * **Proofs & Derivations Folder:** `[Exact Workspace Path | N/A]`
  * **Lean 4 Repository Target Path:** `[Exact Path to Corresponding Lean 4 Module/File | N/A]`
  * **Julia Code & Tests Folder:** `[Exact Workspace Path | N/A]`
  * **Flagged TikZ Screenshots Folder:** `[Exact Path to Folder of Screenshotted Defective Figures | None]`
* **Phase 0 Global Notation & Macro Contract Path:** `[Exact Path to Global Notation Contract]`
* **Agent Instructions Directory:** `[Path to agent_instructions directory]`
* **Issue Tracker / Deferral Target:** `[changelog.md | GitHub Issues]`
* **Verification Overrides:** `[None | e.g., "Skip Lean 4 check for expository corollaries", "Audit software benchmarks only"]`

# 2. Frozen-Branch Governance & Cross-Family Model Routing

### Frozen-Branch Restrictions (Hard Prohibitions)

Because this module resides on a frozen major release branch, all agents are strictly bound by the following anti-scope-creep rules:

1. **Zero New Sections or Chapters:** Agents must **not** add new chapters, new sections, or new canonical theorems.
2. **Defect-Only Mutation:** Edits to workspace files are permitted **only** to repair confirmed syntax errors, broken backlinks, defective `Easy-TikZ` figures, flawed proofs, failing tests, or excessively bloated paragraphs.
3. **Deferral Routing:** Any missing topics, pedagogical expansions, or structural overhauls discovered during inspection must be logged in `[Issue Tracker / Deferral Target]` for a future major release or minor patch rather than implemented inline.

### Cross-Family Model Routing & Swarm Rules

To prevent shared blind spots and context overload, the orchestrator must enforce strict model separation and `@swarm` parallelization:

* **Tier 1 (Deterministic Tooling + Syntax Repair):**
  * *Deterministic Checks:* `chktex`, `latexmk`, Markdown backlink resolver, and Julia test runner (zero LLM tokens).
  * *Syntax / LaTeX Repair:* `Gemini 4 Hydrogen (low)`
  * *Easy-TikZ Code Repair:* `Gemini 4 Neon (medium)`
* **Tier 2 (Two-Tier Visual TikZ Inspection):**
  * *Visual Scanner (Triage):* `Gemini 4 Neon (Orchestrator)` or `Claude Sonnet 5.5 (low-medium)` scans the `Flagged TikZ Screenshots Folder`, diagnoses each visual defect, and dispatches a dedicated fixer per flagged figure.
  * *Isolated Figure Fixers:* Separate instances of `Gemini 4 Neon` or `Claude Sonnet 5.5 (low-medium)`—one agent per flagged figure—to prevent multi-image context overload.
* **Tier 3 (Adversarial Proof, Code & `Lean 4` Verification — `@swarm` Enabled):**
  * **Strict Cross-Family Rule:** Never use the same model family that authored the proofs to audit them:
    * If `Proof Author Model Family = Gemini 4 Neon (medium)` $\implies$ **Planner:** `Gemini 4 Neon (Orchestrator)` | **Swarm Auditors:** `Claude Sonnet 5.5 (medium)`
    * If `Proof Author Model Family = Claude Sonnet 5.5 (medium)` $\implies$ **Planner:** `Claude Sonnet 5.5 (Orchestrator)` | **Swarm Auditors:** `Gemini 4 Neon (medium)`
  * **One Agent Per Theorem–Proof Pair (Markdown Audit):** Execute with `@swarm` enabled so each theorem–proof block is audited in isolation by a fresh auditor instance with zero prior conversational context.
  * **One Agent Per `Lean 4` Proof (Formalization & Verification):** Execute `Lean 4` formalization with `@swarm` enabled, assigning **one dedicated, fresh agent per individual Lean proof** (covering its primary `<FactName>.lean` file and companion `Checks/<FactName>Check.lean` audit file). This prevents context exhaustion during iterative tactic/compiler debugging and maximizes proof throughput.
  * **DAG-Aware Wave Dispatch:** Because Quant's Bible `Lean 4` modules must form a strict chronological Directed Acyclic Graph (DAG), the Planner groups independent theorems into parallel `@swarm` waves. Dependent theorems are dispatched in subsequent waves only after their upstream `.lean` prerequisite modules compile cleanly.
* **Tier 4 (Final Editorial Pass):**
  * *Editorial & Paragraph Trimming Agent:* `Gemini 4 Hydrogen (medium)`

### Instruction Precedence

1. `Frozen-Branch Restrictions` (Section 2 of this Form)
2. `Verification Overrides` (Section 1 of this Form)
3. Phase 0 `Global Notation & Macro Contract`
4. `Lean 4 General Conventions.md`, `Lean 4 Standard Proof Format.md`, & `Lean 4 Counterexample Format.md`
5. `Bad Writing Practices.md` & `Proofs and Derivations.md`

# 3. Four-Tier Inspection Pipeline

Execute strictly from Tier 1 to Tier 4. Low-cost deterministic checks run first so expensive adversarial agents never waste tokens auditing broken syntax.

### Tier 1: Deterministic Compilation, Syntax & Backlink Check

1. **Automated CLI Diagnostics:** Execute deterministic checks in the project root before invoking any LLM:
   ```powershell
   # 1. Catch unclosed math delimiters, unmatched braces, and LaTeX syntax glitches
   chktex -q -n1 -n3 -n8 -n24 -n36 main.tex

   # 2. Full build printing exact file:line errors without hanging
   latexmk -pdf -interaction=nonstopmode -file-line-error main.tex
   ```
   *(If `Track = Software` or `Both`, also execute the Julia `@testset` suite and `@code_warntype` checks in `Julia Code & Tests Folder`.)*
2. **Markdown & Obsidian Backlink Audit:** Verify that every `(see [[...]])` backlink in the chapter resolves to an existing file in `Proofs & Derivations Folder`, `Julia Code & Tests Folder`, `Prerequisite Scope`, or `Appendix/Citations.md`.
3. **Targeted Syntax Repair:** Route any `file:line` LaTeX/Markdown rendering errors to `Gemini 4 Hydrogen (low)` and any broken `Easy-TikZ` compilation errors to `Gemini 4 Neon (medium)`. Re-run `latexmk` until exit code `0`.

### Tier 2: Two-Tier `Easy-TikZ` Visual Inspection

*(Skip if `Flagged TikZ Screenshots Folder = None` and zero figures are visually defective.)*

1. **Tier 2A — Visual Triage (`Gemini 4 Neon (Orchestrator)` or `Claude Sonnet 5.5 (low-medium)`):**
   * Ingest all images in `Flagged TikZ Screenshots Folder`.
   * For each screenshot, identify the exact chapter file, figure `\label{}`, and a concise diagnosis of what rendered incorrectly (e.g., overlapping labels, clipped axes, misaligned arrows, wrong domain bounds).
   * Spawn an isolated fixer task for each flagged figure rather than passing all figures to one editor.
2. **Tier 2B — Isolated Code Repair (`Gemini 4 Neon` or `Claude Sonnet 5.5 (low-medium)`, 1 Agent per Figure):**
   * Inject **only** the Global Notation Contract, the single figure's defect diagnosis, its surrounding chapter paragraph, and its `Easy-TikZ` source block.
   * Patch the `Easy-TikZ` code in the target chapter file, recompile in isolation, and verify visual resolution.

### Tier 3: Adversarial Theorem, Proof & Software Audit (`@swarm`)

1. **Partitioning (`Planner Agent`):**
   * Parse the module into isolated audit units:
     * *Mathematical Units:* Individual `(Statement k, Proof k)` pairs plus the read-only list of preceding verified statements $1 \dots k-1$ and the Global Notation Contract.
     * *Software Units (if applicable):* Individual Julia source modules paired with their unit tests and mathematical specification backlinks.
2. **Parallel Adversarial Swarm (`Cross-Family Executor Agents`):**
   * Each fresh agent receives **one** unit with zero access to the drafting conversation and is instructed to break the proof or implementation by searching for:
     * **Counterexamples** (boundary cases, degenerate spaces, zero-measure pathologies, unstated compactness/measurability/integrability hypotheses).
     * **Circular Reasoning / Anachronisms** (implicit reliance on theorems from later chapters or later statements $m > k$).
     * **Logical Gaps & Invalid Transformations** (unjustified interchange of limits/integrals/expectations, division by zero, dimension mismatches).
     * **Notation Drift** (deviations from the Phase 0 Global Notation Contract).
3. **Triage & `Lean 4` Formalization Gate (`@swarm` — One Agent Per Lean Proof):**
   * **Confirmed Defect:** Patch the proof/statement (without adding new sections), log major deferred gaps to `[Issue Tracker / Deferral Target]`, and re-audit.
   * **DAG Partitioning (`Planner Agent`):** Collect all foundational theorems, all `CONTESTED_ESCALATE_LEAN4` items, and all canonical theorems scheduled for repository parity. Order them by their module dependency DAG into parallel waves (Wave 1: theorems depending only on approved libraries or prior chapters; Wave $n+1$: theorems importing Wave $n$ modules).
   * **Isolated Lean Formalization (`@swarm` — 1 Dedicated Agent per Proof):** For each theorem in the active wave, spawn a fresh, isolated Lean agent injected with **only** the target Markdown `(Statement k, Proof k)`, the Global Notation Contract, the pinned `lakefile.toml` dependencies, and the read-only signatures of its direct upstream `.lean` imports.
   * **Per-Agent Deliverable:** Each dedicated Lean agent must produce and compile both:
     1. `QuantBible/<VolumeName>/<ChapterName>/<FactName>.lean` (primary proof, non-vacuity witness, and `#guard_msgs in #print axioms`), and
     2. `QuantBible/<VolumeName>/<ChapterName>/Checks/<FactName>Check.lean` (hypothesis-sensitivity counterexample and `fail_if_success` smoke test),
     verifying zero `sorry` placeholders, zero warnings, and exit status `0` via `lake build` before terminating.

### Tier 4: Final Editorial Pass & Release Tagging (`Gemini 4 Hydrogen (medium)`)

1. **Paragraph Bloat & Readability Trim:** Scan the chapter/s for overly dense, multi-concept walls of text and split or tighten verbose paragraphs while strictly preserving third-person impersonal register, zero contractions, and exact mathematical/code semantics.
2. **Non-Critical Deferral:** Log any minor stylistic suggestions or non-blocking polish items to `[Issue Tracker / Deferral Target]`.
3. **Clean Rebuild & Tagging:** Run a final `latexmk` (and Julia/Lean build if applicable) to confirm zero errors/warnings, then prepare the module for release tagging under `[Release Tag Target]` (`MR_x.x`).

# 4. Swarm Handoff & Audit Report Schemas

The Planner and Swarm Agents must exchange structured reports using these exact templates:

### Swarm Proof Audit Packet (Planner $\to$ Cross-Family Auditor)

```text
# Adversarial Audit Packet — Module [X] / Statement [k]
- **Target Chapter File/s:** [path/to/chapter.md]
- **Target Proof File:** [path/to/proof_k.md]
- **Author Model Family:** [Gemini 4 Neon | Claude Sonnet 5.5]
- **Auditor Model Family:** [Opposite Family]

### Allowed Preceding Context (Read-Only)
- Global Notation Contract: [Relevant macros/types]
- Preceding Verified Statements (1 .. k-1): [Exact statements only]

### Unit Under Test
- **Statement [k] (`\label{...}`):** [Exact formal statement]
- **Proof [k]:** [Exact proof text]
```

### Swarm Verdict Schema (Auditor $\to$ Orchestrator)

```text
# Audit Verdict — Statement [k]
- **Status:** `[PASS | DEFECT_CONFIRMED | CONTESTED_ESCALATE_LEAN4]`
- **Counterexample / Failure Mode:** [None | Concrete counterexample or missing hypothesis]
- **Circularity / Anachronism Check:** `[CLEAN | Violates dependency order at ...]`
- **Required Action:** [None | Minimal surgical patch | Escalate to Lean 4 formalization]
- **Deferred Issue Log (if any):** [Note for changelog.md / GitHub Issues]
```

### Swarm Lean 4 Formalization Packet (Planner $\to$ Dedicated Lean Agent)

```text
# Lean 4 Formalization Packet — Module [X] / Fact [<FactName>] (DAG Wave [W])
- **Target Primary File:** `QuantBible/<VolumeName>/<ChapterName>/<FactName>.lean`
- **Target Audit File:** `QuantBible/<VolumeName>/<ChapterName>/Checks/<FactName>Check.lean`
- **Markdown Proof Backlink:** `[[<Exact Markdown Proof Filename>]]`
- **Trigger:** `[CANONICAL_PARITY | FOUNDATIONAL | CONTESTED_ESCALATE_LEAN4]`

### Allowed Context (Read-Only)
- Global Notation Contract: [Relevant macros/types]
- Direct Upstream Lean Imports: [Module paths + exact theorem signatures only]
- Pinned `lakefile.toml` Libraries: [Approved library list]

### Target Mathematical Unit
- **Statement (`\label{...}`):** [Exact LaTeX statement block]
- **Proof:** [Exact Markdown proof text]
```

### Lean 4 Verification Verdict Schema (Dedicated Lean Agent $\to$ Orchestrator)

```text
# Lean 4 Verification Verdict — Fact [<FactName>]
- **Build Status:** `[PASS | BLOCKED_MATH_DEFECT | BLOCKED_LIBRARY_GAP]`
- **Primary File Build:** `lake build QuantBible.<VolumeName>.<ChapterName>.<FactName>` -> `[EXIT 0 | ERROR]`
- **Audit File Build:** `lake build QuantBible.<VolumeName>.<ChapterName>.Checks.<FactName>Check` -> `[EXIT 0 | ERROR]`
- **Guarded Axioms:** `[propext, Classical.choice, Quot.sound] (0 sorry / 0 warnings)`
- **Signature Fidelity & Domain Guards:** `[VERIFIED | DEVIATION_LOGGED]`
- **Defect / Escalation Notes (if blocked):** [None | Exact mathematical gap or missing Mathlib/library prerequisite]
```

# 5. Major Release Module Verification Gate

No module is cleared for merge into the `MR_x.x` release tag until all applicable items below are verified:

* \[ \] **Frozen-Branch Compliance:** Zero new chapters or sections added; all non-critical discoveries logged in `[Issue Tracker / Deferral Target]`.
* \[ \] **Tier 1 Deterministic & Link Gate:** `chktex` and `latexmk` pass with zero structural errors; all Obsidian `(see [[...]])` backlinks resolve; all Julia `@testset` suites pass (if applicable).
* \[ \] **Tier 2 `Easy-TikZ` Visual Gate:** Every screenshot in `Flagged TikZ Screenshots Folder` has been diagnosed, patched by an isolated fixer agent, and verified upon re-render.
* \[ \] **Tier 3 Cross-Family Swarm Proof Gate:** Every theorem–proof pair has been audited in `@swarm` mode by the opposite model family with zero unresolved `DEFECT_CONFIRMED` verdicts.
* \[ \] **Tier 3 `Lean 4` Parity Gate:** All contested/foundational theorems—and all canonical theorems required for repository parity—have been formalized in `@swarm` mode (one dedicated agent per Lean proof, dispatched in DAG waves), with both `<FactName>.lean` and `Checks/<FactName>Check.lean` compiling cleanly via `lake build` with zero `sorry` statements, zero warnings, and passing `#guard_msgs in #print axioms` checks.
* \[ \] **Tier 4 Editorial & Rebuild Gate:** Overlong paragraphs trimmed without altering mathematical/code meaning; final full build succeeds cleanly for `[Release Tag Target]`.

---
- If the module has more than one chapter, then each chapter must be tackled in sequential order. 
- Furthermore, each chapter must be done by its own set of agents (the specific agent roles are specified above). The next chapter is to be done by a new set of agents, with the previous set of agents being retired. This is to prevent context bloat for any single agent, with the next set of agents relying solely on the previously-added chapter information as their context. 
- The only agent who remains the same for the entire duration of the module's construction is the orchestrator.