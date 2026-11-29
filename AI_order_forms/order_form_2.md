# The Quant's Bible — Julia & Software Engineering Order Form

> **Usage Note:** This form is dedicated to **non-mathematical implementation chapters and modules** centered on Julia, software engineering, data structures, and concrete algorithms. Fill in **Section 1** and check the toggles in **Section 2**. Paste **Sections 1–6** to initiate **Phase 1 (Pre-Write Inspection)**. Paste **Section 7** only after reviewing and approving the agent's plan.

---

## 1. Order Manifest (Parameters & Routing)

Fill in all fields below. Delete unused options inside brackets `[Option A | Option B]`.

* **Target Volume:** `[Volume Name / Number]`
* **Target Module:** `[Module Name / Number]`
* **Target Chapter(s):** `[Chapter Number & Title, or "All Chapters in Module"]`
* **Sub-Domain:** `[Core Julia & Multiple Dispatch | Data Structures & Algorithms | Software Architecture & Package Engineering | Numerical & Scientific Computing | Performance & Metaprogramming | Machine Intelligence]`
* **Execution Scope:** `[Single Chapter | Full Module]`
* **Primary Source:** `[Author, Title, Edition — Exact Module/Chapter & Local File Path]`
* **Secondary Sources:** `[Permitted (Agent May Search Official Docs & Literature) | Restricted to Listed Paths: ... | Prohibited]`
* **Target Output Path(s):** `[Exact Workspace Path for Chapter Markdown File(s)]`
* **Externalized Code & Tests Path:** `[Exact Workspace Path for Runnable .jl Modules & Test Suites]`
* **Julia Runtime & Environment:**
  * *Target Julia Version:* `[e.g., Julia 1.11+]`
  * *Dependency Policy:* `[Base & Standard Library Only | Approved Packages Only: (...) | Agent May Propose Packages in Phase 1]`
  * *Environment Path:* `[Path to Project.toml | N/A]`
* **Prerequisite Scope (Read & Backlink Boundary):**
  * *Prior Julia / CS Chapters:* `[List exact prior implementation chapters this work builds upon]`
  * *Related Theoretical Chapters (For Backlinking Math/Bounds):* `[List exact math/statistics/CS theory chapters | None]`
* **Agent Instructions Directory:** `[Path to agent_instructions directory]`
* **Code Verification Mode:** `[Run Unit Tests + Type-Stability & Allocation Audit | Run Unit Tests Only | Static Review Only (No Runtime Available)]`
* **TikZ Diagrams:** `[Generate Easy-TikZ Code Inline | Insert Diagram Spec Placeholders Only | None]`
* **Phase 2 Delivery Mode:** `[Write Directly to Workspace Files | Output as Markdown Code Blocks]`
* **Chapter-Specific Overrides:** `[None | e.g., "Reduce original examples quota from 5 to 3", "Include C++ interoperability comparison", etc.]`

---

## 2. Governing Instructions, Filtering & Precedence

Before analyzing the source material, read the applicable documents in `[Agent Instructions Directory]`.

### Instruction Filter (Implementation Track)
* **Load:** `The Quant's Bible (Abstract).md`, `General Writing Guide.md`, `Good Writing Practices.md`, `Bad Writing Practices.md`, `Intuition and Examples.md`, `Timeless Principles.md`, `Using Reference Material.md`, plus any dedicated Julia or software-engineering style guides present in the directory.
* **Explicitly Exclude:** Do **not** load or apply `Proofs and Derivations.md` or the *Proofs* section of `General Writing Guide.md`. This order does not produce formal mathematical proof files.

### Conflict Resolution & Precedence
If two instruction documents conflict, resolve the conflict strictly in this order:
1. `Chapter-Specific Overrides` in Section 1 of this Order Form
2. `Bad Writing Practices.md` (Hard Prohibitions)
3. `Good Writing Practices.md`
4. `General Writing Guide.md`
5. `Using Reference Material.md`

### Explicit Style Toggles (Select One Each)
* **Exposition Order:** `[Formal Specification / Type Signature First, then Intuition Callout | Intuition Callout First, then Formal Specification]`
* **Analogy Register:** `[Strictly Scientific, Engineering, or Economic Analogs | Permit Restrained Pop-Culture References in Examples]`

### Timelessness & Ecosystem Hygiene
* Anchor explanations to **durable language semantics** (multiple dispatch, the type lattice, memory layout, compilation model, and algorithmic complexity) rather than transient package hype or ephemeral ecosystem trends.
* Do not rely on deprecated APIs, undocumented internals, or unverified third-party packages.

---

## 3. Julia Engineering Mandates & Separation of Concerns

### Theoretical Quarantine Rule
This order is strictly **implementation-focused**. Formal mathematical proofs, axiom-lemma-theorem chains, and external proof files are **prohibited** here.
* **Backlink, Do Not Prove:** Whenever an algorithm or data structure relies on a mathematical theorem, convergence guarantee, or formal asymptotic proof, cite the corresponding Theoretical chapter via Obsidian backlink `(see [[Exact Chapter or Fact Title]])` rather than proving it inline.
* **Hybrid Exception Gate:** If the primary source genuinely requires inline formal lemmas to remain coherent, flag this in the Phase 1 Plan and await explicit user authorization before drafting any formal proof structures.

### Extraction & Triage Rules (Reusable Engineering Primitives)
1. Scan the entire target chapter/module of the primary source, including all exercises and appendices.
2. Extract **reusable engineering primitives**:
   * Idiomatic multiple dispatch designs, abstract/concrete type hierarchies, parametric types, and trait patterns (e.g., Holy traits).
   * Concrete data structures, algorithmic implementations, numerical stability safeguards, and memory-layout / zero-allocation invariants.
   * Structural failure modes and performance traps (documented via `[!warning]+` callouts).
3. Promote exercises or appendix problems **only** if they yield reusable design patterns, non-trivial algorithms, or instructive performance invariants. Discard trivial syntax drills, boilerplate CRUD exercises, and toy problems.

### Idiomatic Julia & Anti-Hallucination Standards
* **Multiple Dispatch Over OOP:** Express polymorphism through abstract types, parametric structs, and method dispatch rather than forcing class-based object-oriented hierarchies onto Julia.
* **Type Stability & Memory Discipline:** Avoid abstractly typed struct fields, untyped global variables, and unnecessary heap allocations in hot loops—unless explicitly constructing a counterexample inside a `[!warning]+` callout to illustrate a performance pathology.
* **Zero Fabricated APIs:** Never invent functions, methods, keyword arguments, or package exports. Every standard library or package symbol used must exist in the specified `Target Julia Version` and `Dependency Policy`.
* **Externalized Runnable Artifacts:** Do not dump massive boilerplate files into the main chapter page. Place complete, runnable `.jl` modules and `Test` suites in `Externalized Code & Tests Path`, and link to them from the chapter using `(see [[Exact Script Filename]])`. Keep inline chapter code blocks focused, idiomatic, and strictly synchronized with the tested `.jl` files.
* **Explicit Contracts:** For every non-trivial function or data structure, clearly state its type signature, mutating (`!`) vs. non-mutating semantics, time/space complexity, and allocation behavior.

---

## 4. Phase 1 — Pre-Write Inspection (STRICTLY READ-ONLY)

**CRITICAL CONSTRAINT:** During Phase 1, **NO workspace files, markdown notes, or `.jl` scripts may be created, edited, or deleted.** Your sole deliverable is a structured Pre-Write Plan adhering to the seven-part contract below.

### Required Plan Output Contract
Present your plan using the exact seven sections below:

1. **Canonical Engineering Primitive Inventory:**
   * Numbered list of every Julia concept, type hierarchy, dispatch pattern, algorithm, and engineering invariant to be covered, paired with its proposed external `.jl` module and test filenames.
2. **Exercise & Appendix Triage Log:**
   * List which exercise/appendix items are promoted to reusable engineering primitives (with justification) and briefly summarize which items are discarded as trivial syntax drills.
3. **Pedagogical Gaps & Secondary Additions:**
   * Identify skipped edge cases, unstated performance pitfalls (e.g., type instabilities, closure captures, broadcasting allocations), or missing architectural context in the primary source, alongside any proposed additions from secondary sources.
4. **Dependency, Backlink & Anti-Anachronism Map:**
   * List prior Julia/CS chapters and Theoretical math chapters from `Prerequisite Scope` that will be backlinked instead of redefined. Explicitly confirm that no planned code snippet or example uses advanced Julia features (e.g., macros, generated functions, multithreading) that have not yet been introduced chronologically.
5. **Planned Interdisciplinary Examples & Visuals:**
   * Provide one-line pitches for the required original, high-level, non-finance worked examples (default minimum: 5 per chapter, excluding primary-source examples) drawn from physics, chemistry, biology, or engineering—each backed by runnable Julia code—plus a list of planned Easy-TikZ diagrams (e.g., type lattices, memory layouts, dispatch resolution trees).
6. **Quarantine Flags, Package Proposals & Ambiguities:**
   * Flag any mathematical theory deferred under the Quarantine Rule, any third-party packages requested under `Dependency Policy`, or any notation/naming clashes with prior chapters.
7. **Shared API & Type Registry (Required if `Execution Scope = Full Module`):**
   * Provide the proposed chapter breakdown and a locked **API & Type Registry** specifying canonical module names, abstract/concrete type names, exported function signatures, and `.jl` filenames shared across the module.

Stop immediately after presenting the Phase 1 Plan and await **Phase 2 Approval**.

---

## 5. Execution Architecture (Active Only After Phase 2 Approval)

### If `Execution Scope = Single Chapter`
The Lead Agent drafts the chapter markdown, writes the externalized `.jl` modules and unit tests, executes the verification checks, and completes the Audit Gate directly.

### If `Execution Scope = Full Module`
Because a full module exceeds safe single-agent context limits, execution must be coordinated sequentially across specialized agentic trios:

* **Lead Agent:** Owns the approved Phase 1 Plan and the read-only **Shared API & Type Registry**. Dispatches trios sequentially and verifies each chapter's Audit Gate before advancing.
* **Per-Chapter Agentic Trio:**
  1. **Reader Agent:** Parses the assigned source chapter (plus exercises and appendices) against the Shared API & Type Registry, and hands a clean specification to the Writer Agent and the Code & Verification Agent.
  2. **Writer Agent:** Drafts the main chapter markdown file—impersonal academic prose, focused `julia` code excerpts, standardized Obsidian callouts, Easy-TikZ diagrams, and exact backlinks—strictly adhering to the Shared API & Type Registry.
  3. **Code & Verification Agent:** Implements the full runnable `.jl` modules and `Test` suites in `Externalized Code & Tests Path`, executes all tests in the target Julia runtime, runs type-stability (`@code_warntype`) and allocation diagnostics on performance-critical routines, and confirms that inline chapter snippets match the verified code.

### Sequential Context-Isolation Loop
Chapters must be constructed strictly in order ($1, 2, \dots, N$):
1. Trio $1$ receives its scope and the Shared API & Type Registry from the Lead Agent and completes Chapter $1$.
2. Chapter $1$ must pass the **Pre-Completion Audit Gate** (Section 6) before Trio $2$ begins.
3. **Zero Instruction Relay:** Trio $k$ shall **not** pass conversational notes, summaries, or ad-hoc instructions to Trio $k+1$. Trio $k+1$ reads only the finalized Chapter $k$ markdown and `.jl` artifacts, the Shared API & Type Registry, and its own source chapter.
4. Repeat until Chapter $N$ passes the Audit Gate.

---

## 6. Pre-Completion Audit Gate

No chapter is considered complete until the agent(s) verify and confirm all items below:

* [ ] **Prose & Register:** Strictly impersonal third-person (zero first/second-person pronouns), zero contractions, zero all-caps emphasis, zero conversational filler, zero jokes, and zero dogmatic dismissals (*"trivially"*, *"obviously"*).
* [ ] **Structure & Formatting:** Proper heading hierarchy (`#`, `###`, `#####`, bold micro-headings), correct Obsidian callout syntax (`[!example]-`, `[!info]+`, `[!warning]+`, `[!question]+`, `[!danger]+`), properly fenced `julia` blocks, and zero inline formal mathematical proofs.
* [ ] **Runtime & Code Integrity:** All external `.jl` scripts execute cleanly in the specified Julia version; all `@test` suites pass; zero fabricated functions or unapproved dependencies; inline chapter snippets match the verified external code.
* [ ] **Performance & Idiom Hygiene:** Type stability verified (via `@code_warntype` where runtime is available) on performance-critical code; mutating functions follow the `!` convention; multiple dispatch is used idiomatically.
* [ ] **Pedagogical Completeness:** Zero omitted primary-source primitives, zero anachronistic forward references, and full step-by-step worked solutions for all original high-level interdisciplinary examples.
* [ ] **Backlink Integrity:** Every `(see [[...]])` backlink matches an exact filename in `Externalized Code & Tests Path` or `Prerequisite Scope`.

---

## 7. Phase 2 — Execution Approval Trigger

*(Paste this section in a follow-up message ONLY after reviewing the Phase 1 Plan.)*

**STATUS: APPROVED FOR EXECUTION**

The Phase 1 Plan is approved. Workspace write permissions are now **ENABLED** in accordance with the `Phase 2 Delivery Mode` specified in Section 1.

* **Approved Plan Revisions:** `[None | List any additions, removals, or API/naming changes]`
* **Package Approval (if proposed):** `[N/A | Approved Packages: (...) | Denied — Restrict to Base/Stdlib]`
* **Hybrid Exception Decision (if flagged):** `[N/A | Approved — Proceed as Hybrid | Denied — Enforce Theoretical Quarantine]`
* **Execution Mandate:** Proceed with Section 5 (Execution Architecture) and verify every deliverable against Section 6 (Pre-Completion Audit Gate) before reporting completion.