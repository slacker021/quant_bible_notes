# Abstract
This file is an order form meant to be read by a generative AI LLM orchestrator in **Google Antigravity** that commands specialized AI agents to construct a single **Module**, which contains the following:
* **Module:** Folder that holds everything in the module.
* **Chapter/s:** Single or multiple `.md` files housing the information for the module (per the Volume Roadmap, each module contains one or more chapters representing a major topic.).

### Additional Content (if applicable)
In addition to the module folder and primary chapter file/s, extra features can be specified below:
* **Appendix:** A folder containing miscellaneous content kept separate from the chapters (such as `Citations.md` and, for Volume 1, the `Prologue`) to prevent clutter.
* **Proofs and Derivations (if `Track = Mathematical` or `Both`):** Externalized proof verification artifacts stored in the dedicated proofs folder (never placed inline on the chapter page), arranged by chapter/statement.
* **Software & Verification Suite (if `Track = Software` or `Both`):** Runnable Julia source modules (`.jl`) and unit test suites kept separate from the prose chapter.

Sections 1 to 3 define the **Pre-Execution Manifest, Governance & Track Rules** parsed during Phase 0/1 planning.
Sections 4 to 6 define the **Five-Stage Execution Pipeline, State Schemas, and Audit Gates** executed by the orchestrator and worker agents.

---
# 1. Order Manifest (Parameters & Routing)

* **Target Volume:** `[Volume Name / Number]`
* **Target Module:** `[Module Name / Number]`
* **Target Chapter/s:** `[Selected Chapters | All Chapters]`
* **Domain:** `[Mathematics | Computer Science | Statistics | Financial Economics]`
* **Track:** `[Mathematical | Software | Both]`
* **Phase 0 Blueprint & Notation Contract Path:** `[Exact Path to Model Family A (Thinking Level) Volume Blueprint & Global Notation Contract]`
* **Primary Source:** `[Author, Title, Edition — Exact Chapter/Section & Local File Path]`
* **Secondary Sources:** `[Master Reference List from Phase 0 | Restricted to Listed Paths: ... | Prohibited]`
* **Target Output Path:** `[Exact Workspace Path for the Chapter Markdown File/s]`
* **Externalized Artifacts Paths:**
  * **Proofs & Derivations Folder (Required if `Track = Mathematical` or `Both`):** `[Exact Workspace Path | N/A]`
  * **Julia Code & Tests Folder (Required if `Track = Software` or `Both`):** `[Exact Workspace Path | N/A]`
* **Prerequisite Scope (Read & Backlink Boundary):** `[List exact prior volumes/modules/chapters in the repository that this module builds upon]`
* **Agent Instructions Directory:** `[Path to Agent Instructions Directory]`
* **Appendix / Citations Path:** `[Exact Workspace Path to Appendix/Citations.md | N/A]`
* **Module-Specific Overrides:** `[None | e.g., "Reduce original examples quota from 5 to 3", "Omit section X of primary source"]`

---
# 2. Governing Instructions, Model Routing & Precedence
Before executing any stage, the orchestrator and worker agents must load the applicable documents from `[Agent Instructions Directory]` and adhere to the Phase 0 Global Notation Contract.

### Instruction Filter by Track
* **Always Load:** `The Quant's Bible (Abstract).md`, `General Writing Guide.md`, `Good Writing Practices.md`, `Bad Writing Practices.md`, `Intuition and Examples.md`, `Timeless Principles.md`, `Using Reference Material.md`.
* **If `Track = Mathematical`:** Also load `Proofs and Derivations.md` and `Easy-TikZ` documentation/syntax reference.
* **If `Track = Software`:** **Exclude** `Proofs and Derivations.md` and the *Proofs* section of `General Writing Guide.md`. Load Julia style, type-stability, and benchmarking guides present in the directory.
* **If `Track = Both`:** Load both Mathematical and Software instruction sets.

### Model Assignment & Token Governance (Per Volume Roadmap)
* **Phase 0 (Volume Architect — Upstream Dependency):** `Model Family A (Thinking Level)` — *Read-only consumer of Phase 0 output; never invoked inside per-module execution loops.*
* **Stage 1 (Chapter/s Spine & Chunked Prose):** `Model Family A (Thinking Level)` (Only one agent per chapter file)
* **Stage 2 (Sequential Proofs / Julia Verification):** `Model Family A (Thinking Level)` (Spawned fresh per proof $k$ or per software module/test suite)
* **Stage 3 (Append-Only Callouts & Commentary):** `Model Family A (Thinking Level)`
* **Stage 4 (Easy-TikZ Figure Generation):** `Model Family A (Thinking Level)`
* **Stage 5 (Citations, Bibliography & Backlink Alignment):** `Model Family A (Thinking Level)`

### Conflict Resolution & Precedence
If two instruction documents conflict, resolve the conflict strictly in this order:
1. `Module-Specific Overrides` in Section 1 of this Order Form
2. Phase 0 `Global Notation & Macro Contract`
3. `Bad Writing Practices.md` (Hard Prohibitions)
4. `Good Writing Practices.md`
5. `General Writing Guide.md`
6. `Using Reference Material.md`

### Explicit Style Toggles (Select One Each)
* **Formalization Order:** `Definition-First, then Intuition Callout` *(Formal definitions and statements always precede intuitive explanations.)*
* **Analogy Register:** `[Strictly Scientific, Engineering, or Economic Analogs | Layman-Accessible Analogs | A Mix of Both]`

### Epistemic Integrity
* Compile **verified, established knowledge only**. Unverified conjectures and open problems are strictly excluded from canonical chapter content.
* Maintain a timeless, jurisdiction-invariant framing. Do not anchor core theory to transient regional statutes, specific calendar years, or ephemeral market commentary.

---
# 3. Track Mandates & Separation of Concerns

### Quarantine Rule (Preventing Uncontrolled Drift)
* **If `Track = Mathematical`:** Concrete Julia code snippets, benchmarks, or language-specific implementation details found in the primary source must be **deferred** (logged in the Stage 1 Spine as candidates for a future Software module) rather than written inline.
* **If `Track = Software`:** Any underlying mathematical theorem, convergence guarantee, or formal complexity bound that the Julia code relies upon must be **cited via Obsidian backlink** to its Mathematical chapter rather than proved inline.
* **If `Track = Both`:** Mathematical theory (axioms, definitions, lemmas, theorems, proofs) and Julia software implementation (type hierarchies, multiple-dispatch architectures, benchmarks) must be partitioned into **distinct, cleanly separated sections** within the chapter so formal proofs and runtime benchmarks never interleave chaotically.

### Track-Specific Extraction Rules
* **If `Track = Mathematical` (or Mathematical sections of `Both`):**
  1. Scan the entire target chapter/s of the primary source, including exercises and appendices.
  2. Extract every canonical fact (definitions, axioms, lemmas, propositions, theorems, corollaries) not already defined in the `Prerequisite Scope`.
  3. Promote exercises or appendix results into reusable canonical facts **only** if they establish general, reusable results; discard computational drills.
  4. **Stage 1 Stubbing:** Emit exact formal statements followed by an external proof backlink stub `(see [[Exact Proof Filename]])` pointing to the dedicated `Proofs & Derivations Folder` (never placed inline on the chapter page), to be populated strictly in Stage 2.
* **If `Track = Software` (or Software sections of `Both`):**
  1. Scan the entire target chapter of the primary source, including exercises and appendices.
  2. Extract **reusable Julia engineering primitives**: idiomatic multiple-dispatch designs, abstract/concrete type hierarchies, memory-layout and zero-allocation invariants, concrete algorithms, and structural failure modes.
  3. Discard trivial syntax drills and toy problems lacking quantitative research or production relevance.
  4. **Externalize Full Implementations:** Place complete, runnable `.jl` modules and `Test` suites in the `Julia Code & Tests Folder`. Keep the chapter focused on architectural excerpts, type-stability/allocation trade-offs, and backlinks to the full source files.

---
# 4. Five-Stage Execution Architecture
Each module is executed strictly in the following five-stage order. No downstream stage begins until the preceding stage passes its verification gate.

### Stage 1: Chapter Writing (`Model Family A (Thinking Level)`)
Operates alone with multi-turn checkpointing:
1. **Turn 1 (Chapter Spine & Pre-Write Plan):** Ingest the Phase 0 Volume Blueprint, Global Notation Contract, and primary/secondary sources. Emit:
   * Section-by-section chapter outline and local notation additions (checked against Phase 0 macros).
   * Ordered **Canonical Primitive Inventory** (all Definitions, Axioms, Lemmas, Propositions, Theorems, Corollaries, and/or Julia Engineering Primitives).
   * **Exercise & Appendix Triage Log** (promoted results vs. discarded drills).
   * **Dependency & Anti-Anachronism Map** (backlinks to `Prerequisite Scope`; zero forward references).
   * **Planned Examples & Visuals** (minimum 5 original, non-finance worked examples across diverse sciences/engineering, plus structured Figure Spec placeholders).
   * **Quarantine & Ambiguity Flags** (deferred cross-track items or notation clashes).
   * *(Optional User Checkpoint: Orchestrator pauses here if `Pause After Spine = True`, otherwise proceeds to Turn 2.)*
2. **Turns $2 \dots M$ (Chunked Prose Generation):** Write $1\text{--}2$ sections per turn ($\approx 2{,}500\text{--}3{,}500$ words per pass) to prevent late-chapter compression on $10{,}000+$-word chapters.
3. **Mandatory Placeholders:**
   * Emit every provable mathematical statement with its exact formal statement followed by an external proof backlink stub `(see [[Exact Proof Filename]])` pointing to the `Proofs & Derivations Folder` (no inline proofs on the chapter page).
   * Emit every required diagram as a structured `% === FIGURE SPEC ===` placeholder rather than raw TikZ code.
4. **Inter-Turn Deterministic Gate:** Verify macro compliance, balanced environments, and unique `\label{}` tags after every turn before continuing.

### Stage 2: Proofs, Derivations & Software Verification (`Model Family A (Thinking Level)`)
Parallel generation of proofs is **strictly prohibited** to prevent cross-proof hallucinations, incompatible helper lemmas, and notational drift.
* **If `Track = Mathematical` (or Mathematical portion of `Both`):**
  1. Spawn a fresh `Model Family A (Thinking Level)` instance sequentially for each statement $k = 1, 2, \dots, N$ in order of appearance.
  2. **Minimal Sufficient Context Injection:** Provide **only** the Global Notation Contract, the **Rolling Theorem Ledger** (all definitions, axioms, and verified Statements $1 \dots k-1$ without proof bodies), Target Statement $k$, and its surrounding paragraph. *(Exception: If Proof $k$ explicitly adapts a constructive technique from an earlier proof $j < k$, inject only Proof $j$'s body alongside the ledger.)*
  3. Generate a complete, rigorous proof ending in $\textbf{Q.E.D.}$ by populating its designated file in the `Proofs & Derivations Folder` referenced by the chapter's `(see [[Exact Proof Filename]])` backlink (never placed inline on the chapter page).
  4. **Inter-Step Verification Gate:** Audit logical completeness against `Proofs and Derivations.md` (including Non-Vacuity Witness and Negative Mutation checks, or `Lean 4` checks if enabled), commit Proof $k$, and append Statement $k$ (`\label{}`) to the Rolling Theorem Ledger.
* **If `Track = Software` (or Software portion of `Both`):**
  1. Spawn `Model Family A (Thinking Level)` sequentially per Julia component/algorithm $k = 1, 2, \dots, M$.
  2. **Minimal Sufficient Context Injection:** Provide the Global Notation Contract, the **Rolling API & Type Ledger** (verified structs, abstract types, and function signatures $1 \dots k-1$), and Target Component $k$.
  3. Write complete, runnable `.jl` source files and `@testset` unit tests in the `Julia Code & Tests Folder`, execute them in the Julia runtime, verify type stability (`@code_warntype`) and allocation bounds, and update the Rolling API & Type Ledger.

### Stage 3: Callouts & Commentary (`Model Family A (Thinking Level)`)
* Perform a **single append-only annotation pass** over the proof/code-complete chapter.
* Insert standardized Obsidian callouts (`[!example]-`, `[!info]+`, `[!warning]+`, `[!question]+`, `[!danger]+`) to illuminate deductive subtleties, tight hypotheses, edge cases, Julia dispatch/memory traps, and worked high-level examples.
* **Strict Zero-Mutation Constraint:** The agent shall **not** alter any existing prose, formal statements, proofs, or code excerpts written in Stages 1 and 2.

### Stage 4: Easy-TikZ Figures (`Model Family A (Thinking Level)`)
* Active when Figure Spec placeholders exist in the chapter.
1. **Scoped Input:** For each `% === FIGURE SPEC ===` placeholder, inject **only** the Global Notation Contract, the Figure Spec block, and the immediately surrounding prose/callouts.
2. **Generation:** Replace each placeholder with clean, maintainable `Easy-TikZ` code (adhering strictly to `Easy-TikZ` syntax rather than raw standard `TikZ`).
3. **Visual Review (User-Snapshot Gate):** The agent does **not** render or compile `Easy-TikZ` figures. Instead, the user inspects the rendered Obsidian previews and passes snapshots of any defective figures to a vision-capable agent for diagnosis and repair.

### Stage 5: Citations, Bibliography & Backlink Alignment (`Model Family A (Thinking Level)`)
* Perform a final attribution pass over the fully assembled chapter:
1. **Reference Alignment:** Cross-reference the chapter against the Phase 0 Master Reference List and verified secondary sources.
2. **In-Text & Appendix Attribution:**
   * Insert properly formatted in-text citations (no `.bib` file required).
   * Update the designated `Appendix/Citations.md` file under `### Module <N>` and `##### [[<Exact Chapter Filename>|<Display Chapter Title>]]` using the canonical single-line bullet format:
     `- **<Topic / Concept>** · [<Source Title>](<URL>) (*<Author(s), Publication or Platform>*) — \`[<Tag>]\` <One-sentence annotation explaining how the source supports the chapter.>`
     where `<Tag>` is strictly one of `[Deeper Rigor]`, `[Context]`, `[Further Reading]`, `[Intuition]`, or `[Alternative Proof]`.
3. **Zero-Mutation Gate:** Verify via diff that zero mathematical statements, proofs, callout arguments, Julia code blocks, or `Easy-TikZ` coordinates were modified during Stage 5.

---
# 5. Standard Handoff State Schemas

The orchestrator must maintain and pass these crisp, read-only state schemas between stages:

### Rolling Theorem / API Ledger (Stages 1 $\to$ 2)
```text
# Rolling Ledger — Module [X] / Chapter [Y]
### Active Notation, Macros & Julia Types
- `(\Omega, \mathcal{F}, \mathbb{P})`: Complete probability space
- `\E[\cdot]`: Expectation under `\mathbb{P}`
- `AbstractStochasticProcess{T<:AbstractFloat}`: Base type for simulated processes

### Verified Primitives (Read-Only Interface)
- **Definition 1.1** (`\label{def:example}`): [Exact formal statement]
- **Lemma 1.2** (`\label{lem:example}`): [Exact formal statement] — *Status: Proved & Verified*
- **Theorem 1.3** (`\label{thm:example}`): [Exact formal statement] — *Status: TARGET*
```

### Figure Spec Placeholder (Stages 1 $\to$ 4)
```text
% === FIGURE SPEC ===
% Label: fig:uniform_vs_pointwise
% Objects: Sequence f_n(x) = x^n on [0, 1] for n = 1, 2, 5, 20; limit function f(x)
% Exact Symbols: x, f_n(x), \varepsilon-band around f(x)
% Core Insight: Show why no single N satisfies |f_n(x) - f(x)| < \varepsilon near x = 1
% ===================
```

---
# 6. End-to-End Stage Verification Checklist

No module is complete until the orchestrator confirms every applicable gate below:

* [ ] **Phase 0 Dependency Verified:** Chapter aligns with `Model Family A (Thinking Level)` Volume Blueprint, Global Notation Contract, and Master Reference List.
* [ ] **Stage 1 Gate (`Model Family A (Thinking Level)`):** Full chapter spine, chunked prose, formal statements (with proof stubs), and `% === FIGURE SPEC ===` placeholders written with zero macro, delimiter, or forward-reference errors.
* [ ] **Stage 2 Gate (`Model Family A (Thinking Level)`):**
  * *Mathematical:* All $N$ proofs generated strictly sequentially ($1 \to N$) via Minimal Sufficient Context Injection, verified against `Proofs and Derivations.md` (ending in $\textbf{Q.E.D.}$), and committed to the Rolling Ledger.
  * *Software:* All Julia `.jl` modules and `@testset` suites generated sequentially, compiled, tested with zero errors, and verified for type stability and allocations.
* [ ] **Stage 3 Gate (`Model Family A (Thinking Level)`):** Append-only callout pass completed with proper Obsidian syntax (`[!example]-`, `[!info]+`, `[!warning]+`, `[!question]+`, `[!danger]+`), full step-by-step worked solutions for original examples, and zero mutations to Stage 1–2 text.
* [ ] **Stage 4 Gate (`Model Family A (Thinking Level)`):** All `% === FIGURE SPEC ===` blocks replaced with valid `Easy-TikZ` DSL code (any figures flagged by user snapshot are repaired).
* [ ] **Stage 5 Gate (`Model Family A (Thinking Level)`):** All citations and `Appendix/Citations.md` backlinks synchronized with verified URLs and zero diff mutations to core math, code, callouts, or figures.
* [ ] **Prose & Formatting Audit:** Strictly impersonal third-person, zero contractions, zero all-caps emphasis, unparenthesized step references (`step 1`), and valid `(see [[...]])` Obsidian backlinks.

---
# Warning
- If the module has more than one chapter, then each chapter must be done in sequential order. 
- Furthermore, each chapter must be done by its own set of agents (the specific agent roles are specified above). The next chapter is to be done by a new set of agents, with the previous set of agents being retired. This is to prevent context bloat for any single agent, with the next set of agents relying solely on the previously-added chapter information as their context. 
- The only agent who remains the same for the entire duration of the module's construction is the orchestrator.
