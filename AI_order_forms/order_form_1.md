# The Quant's Bible — Chapter & Module Order Form
**Usage Note:** This form is dedicated to **mathematical theory chapters and modules** centered on Mathematics, Computer Science, Statistics, or Financial Economics. Thus, the chapter/module is expected to contain axioms, definitions, lemmas, propositions, theorems, and corollaries. This is not a software guide, but a treatise worded in the language of pure mathematics. 

Sections 1 to 4 are the first to be read by a high-level planning agentic orchastrator, which is the planning phase. 
Sections 5 to 7 are the execution instructions read by both the planner and worker agents. 

---
# 1. Order Manifest (Parameters & Routing)

Fill in all fields below. Delete unused options inside brackets `[Option A | Option B]`.

* **Target Volume:** `[Volume Name / Number]`

* **Target Module:** `[Module Name / Number]`

* **Target Chapter(s):** `[Chapter Number & Title, or "All Chapters in Module"]`

* **Domain:** `[Mathematics | Computer Science | Statistics | Finance & Econometrics]`

* **Execution Scope:** `[Single Chapter | Full Module]`

* **Track:** `[Theoretical | Implementation | Hybrid (Explicitly Authorized)]`

* **Primary Source:** `[Author, Title, Edition — Exact Module/Chapter & Local File Path]`

* **Secondary Sources:** `[Permitted (Agent May Search) | Restricted to Listed Paths: ... | Prohibited]`

* **Target Output Path(s):** `[Exact Workspace Path for Chapter Markdown File(s)]`

* **Externalized Artifacts Path:**

  * *If Theoretical (Proofs Folder):* `[Exact Workspace Path for External Proof Files | N/A]`

  * *If Implementation (Code & Tests Folder):* `[Exact Workspace Path for Runnable Code & Unit Tests | N/A]`

* **Prerequisite Scope (Read & Backlink Boundary):** `[List exact prior chapters/modules in the repository that this work builds upon]`

* **Agent Instructions Directory:** `[Path to agent_instructions directory]`

* **Verification Tooling:**

  * *Lean 4 Proof Verification (Theoretical):* `[Required | Optional | N/A]`

  * *Target Language & Runtime (Implementation):* `[Julia (v1.x) | C++ (C++20) | N/A]`

* **TikZ Diagrams:** `[Generate Easy-TikZ Code Inline | Insert Diagram Spec Placeholders Only | None]`

* **Phase 2 Delivery Mode:** `[Write Directly to Workspace Files | Output as Markdown Code Blocks]`

* **Chapter-Specific Overrides:** `[None | e.g., "Reduce original examples quota from 5 to 3", "Omit section X of primary source", etc.]`

* **Additional Readings / Citations Path:** `[None | Exact Workspace Path to Appendix Citations File (e.g., .../Appendix/Citations.md)]`

---
# 2. Governing Instructions, Filtering & Precedence

Before analyzing the source material, read the applicable documents in `[Agent Instructions Directory]`.

### Instruction Filter by Track

* **Always Load:** `The Quant's Bible (Abstract).md`, `General Writing Guide.md`, `Good Writing Practices.md`, `Bad Writing Practices.md`, `Intuition and Examples.md`, `Timeless Principles.md`, `Using Reference Material.md`.

* **If `Track = Theoretical`:** Also load `Proofs and Derivations.md`.

* **If `Track = Implementation`:** **Exclude** `Proofs and Derivations.md` and the *Proofs* section of `General Writing Guide.md`. Load any software-engineering or Julia/C++ style guides present in the directory.

### Conflict Resolution & Precedence

If two instruction documents conflict, resolve the conflict strictly in this order:

1. `Chapter-Specific Overrides` in Section 1 of this Order Form

2. `Bad Writing Practices.md` (Hard Prohibitions)

3. `Good Writing Practices.md`

4. `General Writing Guide.md`

5. `Using Reference Material.md`

### Explicit Style Toggles (Select One Each)

* **Formalization Order:** `[Definition-First, then Intuition Callout | Intuition Callout first, then Formal Definition]`

* **Analogy Register:** `[Strictly Scientific, Engineering, or Economic Analogs | Permit Restrained Pop-Culture References in Examples]`

### Epistemic Integrity

* Compile **verified, established knowledge only**. Unverified conjectures and open problems are strictly excluded from canonical chapter content.

* Maintain a timeless, jurisdiction-invariant framing. Do not anchor core theory to transient regional statutes, specific calendar years, or ephemeral market commentary.

---
# 3. Track Mandates & Separation of Concerns

### Quarantine Rule (Preventing Hybrid Drift)

Mixing formal mathematical proofs and concrete software implementation in the same chapter is **prohibited by default** unless `Track = Hybrid (Explicitly Authorized)` is selected in Section 1\.

* **In a `Theoretical` Order:** Any concrete code snippets, benchmarks, or language-specific implementation details found in the primary source must be **deferred** (logged in the Phase 1 Plan as candidates for a future Implementation chapter) rather than written inline.

* **In an `Implementation` Order:** Any underlying mathematical theorem, convergence guarantee, or formal complexity bound that the code relies upon must be **cited via Obsidian backlink** to its Theoretical chapter rather than formally proved inline.

* **Hybrid Exception Gate:** If the primary source genuinely cannot be separated without breaking pedagogical coherence, flag this explicitly in the Phase 1 Plan and await user authorization.

### Track-Specific Extraction Rules

* **If `Track = Theoretical`:**

  1. Scan the entire target chapter/module of the primary source, including all exercises and appendices.

  2. Extract every canonical fact (definitions, axioms, lemmas, propositions, theorems, corollaries) so nothing from the primary source is omitted unless already defined in the `Prerequisite Scope`.

  3. Promote exercises or appendix results into reusable canonical facts **only** if they establish general, reusable results. Discard exercises that are merely computational drills or isolated examples.

  4. **Zero Proofs Inline:** Do not place proofs on the main chapter page. Every provable fact must link via `(see [[Exact Proof Filename]])` to a dedicated proof file in the `Proofs Folder`.

* **If `Track = Implementation`:**

  1. Scan the entire target chapter/module of the primary source, including all exercises and appendices.

  2. Extract **reusable engineering primitives**: idiomatic design patterns (e.g., multiple dispatch architectures, type hierarchies, memory-layout and zero-allocation invariants), concrete algorithms, and structural failure modes.

  3. Discard trivial syntax drills, boilerplate CRUD exercises, and toy problems that lack production or research relevance.

  4. **Externalize Full Implementations:** Place complete, runnable modules and unit test suites in the `Code & Tests Folder`. Keep the main chapter page focused on well-explained architectural excerpts, complexity/memory trade-offs, and backlinks to the full source files.

---
# 4. Phase 1 — Pre-Write Inspection (STRICTLY READ-ONLY)

**CRITICAL CONSTRAINT:** During Phase 1, **NO workspace files may be created, edited, or deleted.** Your sole deliverable is a structured Pre-Write Plan adhering to the contract below.

### Required Plan Output Contract

Present your plan using the exact eight sections below:

2. **Canonical Primitive Inventory:**

   * *Theoretical:* Numbered list of every definition, axiom, lemma, proposition, theorem, and corollary to be included, paired with its exact proposed title and external proof filename.

   * *Implementation:* Numbered list of every engineering primitive, architectural pattern, algorithm, and invariant to be covered, paired with its corresponding external script/test filename.

2. **Exercise & Appendix Triage Log:**

   * List which exercise/appendix items are promoted to reusable primitives (with justification) and briefly summarize which items are discarded as non-reusable drills.  
3. **Pedagogical Gaps & Secondary Additions:**

   * Identify skipped derivations, unstated hypotheses, or missing conceptual bridges in the primary source, and specify any supplementary material proposed from secondary sources.  
4. **Dependency, Backlink & Anti-Anachronism Map:**

   * List existing facts/primitives from the `Prerequisite Scope` that will be backlinked instead of redefined. Explicitly confirm that no planned topic, proof step, or example relies on material from future chapters.  
5. **Planned Examples & Visuals:**

   * Provide one-line pitches for the required original, high-level, non-finance examples (default minimum: 5 per chapter, excluding primary-source examples) drawn from diverse sciences/engineering, plus a list of planned Easy-TikZ diagrams.  
6. **Quarantine Flags, Ambiguities & Questions:**

   * Flag any cross-track (hybrid) content deferred under the Quarantine Rule, any notation clashes with prior chapters, or any missing source files/paths.  
7. **Shared Registry (Required if `Execution Scope = Full Module`):**

   * Provide the proposed chapter breakdown and a locked **Fact & Symbol Registry** (Theoretical) or **API & Type Registry** (Implementation) establishing canonical titles, filenames, and notation across all chapters in the module.

8. **Secondary Source Citations Plan (Required if `Additional Readings / Citations Path` is not `None`):**

   * List the proposed secondary sources per chapter (if any), the exact target `Citations.md` file path within the designated `Appendix` directory, and for each source specify its topic label, author/venue, verified URL (or local path), classification tag (`[Deeper Rigor]`, `[Context]`, `[Further Reading]`, `[Intuition]`, or `[Alternative Proof]`), and a one-sentence annotation. Do **not** modify `Citations.md` during Phase 1.

Stop immediately after presenting the Phase 1 Plan and await **Phase 2 Approval**.

---
# 5. Execution Architecture (Active Only After Phase 2 Approval)

### If `Execution Scope = Single Chapter`

The Lead Agent executes drafting, artifact generation, citation updates (if `Additional Readings / Citations Path` is enabled), and self-auditing directly according to the approved Phase 1 Plan.

### If `Execution Scope = Full Module`

Because a full module exceeds safe single-agent context limits, execution must be coordinated sequentially across specialized agentic teams:

* **Lead Agent:** Owns the approved Phase 1 Plan and the read-only **Shared Registry** (exact titles, filenames, symbols/APIs). Dispatches teams sequentially and verifies each chapter's Audit Gate before advancing.

* **Per-Chapter Agentic Team:**

  1. **Reader Agent:** Parses the assigned chapter (plus its exercises and appendices) against the Lead Agent's Shared Registry, and passes a clean, self-contained specification to the Writer Agent, Specialist Agent, and Citations Agent.

  2. **Writer Agent:** Drafts the main chapter markdown file—prose, LaTeX statement blocks or code excerpts, standardized Obsidian callouts, Easy-TikZ figures, and exact backlinks—strictly adhering to the Shared Registry.

  3. **Specialist Agent:**

     * *If `Track = Theoretical` (**Proof Agent**):* Drafts all external proofs in the `Proofs Folder` using the exact premises and symbols from the Shared Registry, runs Lean 4 verification (if enabled), and executes the 8-point Proof Auditing Checklist.

     * *If `Track = Implementation` (**Code & Verification Agent**):* Writes runnable modules and unit tests in the `Code & Tests Folder`, executes all tests in the target runtime, and verifies type-stability, memory allocations, and edge-case handling.

  4. **Citations Agent:**

     * *Scope & Activation:* Active when `Secondary Sources` is not `Prohibited` and `Additional Readings / Citations Path` is specified. Operates strictly on the designated `Citations.md` file in the `Appendix` directory (creating it with `dg-publish: true` YAML frontmatter, `# Non-Module-Specific`, and `# Module-Specific Secondary Sources` sections if absent, or preserving all existing entries if present).

     * *Placement & Backlink Alignment:* Inserts chapter-specific citations under the corresponding `### Module <N>` and `##### [[<Exact Chapter Filename>|<Display Chapter Title>]]` heading, matching the exact chapter filename from the Shared Registry. Any overarching module-wide or volume-wide secondary sources are placed under `# Non-Module-Specific` → `### Secondary Sources` only if not already listed.

     * *Canonical Entry Format:* Formats each chapter-specific entry on a single bullet line as:
       `- **<Topic / Concept>** · [<Source Title>](<URL>) (*<Author(s), Publication or Platform>*) — \`[<Tag>]\` <One-sentence annotation explaining how the source supports the chapter.>`
       where `<Tag>` is strictly one of `[Deeper Rigor]`, `[Context]`, `[Further Reading]`, `[Intuition]`, or `[Alternative Proof]`.

     * *Verification & Non-Destructive Editing:* Cites only verified, accessible sources actually consulted or approved in the Phase 1 Plan (never fabricating URLs, authors, or titles), avoids duplicate entries, and leaves all existing citations for other chapters and modules untouched.

### Sequential Context-Isolation Loop

Chapters must be constructed strictly in order ($1, 2, \dots, N$):

1. Team $1$ receives its scope and the Shared Registry from the Lead Agent and completes Chapter $1$.

2. Chapter $1$ must pass the **Pre-Completion Audit Gate** (Section 6\) before Team $2$ begins.

3. **Zero Instruction Relay:** Team $k$ shall **not** pass conversational notes, summaries, or ad-hoc instructions to Team $k+1$ (to prevent working-memory degradation). Team $k+1$ reads only the finalized Chapter $k$ file(s), the Shared Registry, and its own source chapter.

4. Repeat until Chapter $N$ passes the Audit Gate.

---
# 6. Pre-Completion Audit Gate

No chapter is considered complete until the agent(s) verify and confirm all applicable items below:

* \[ \] **Prose & Register:** Strictly impersonal third-person (zero first/second-person pronouns), zero contractions, zero all-caps emphasis, zero conversational filler, zero jokes, and zero dogmatic dismissals (*"clearly"*, *"it is obvious"*).

* \[ \] **Structure & Formatting:** Proper heading hierarchy (`#`, `###`, `#####`, bold micro-headings), correct Obsidian callout syntax (`[!example]-`, `[!info]+`, `[!warning]+`, `[!question]+`, `[!danger]+`), and unparenthesized step references (`step 1`, not `step (1)`).

* \[ \] **Pedagogical Completeness:** Zero omitted primary-source facts, zero anachronistic forward references, and full step-by-step worked solutions for all original high-level examples.

* \[ \] **Backlink & Artifact Integrity:** Every `(see [[...]])` backlink matches an exact filename in the `Externalized Artifacts Path` or `Prerequisite Scope`.

* \[ \] **Track-Specific Verification:**

  * *Theoretical:* Zero inline proofs on the chapter page; every proof ends with $\textbf{Q.E.D.}$; all proofs pass the 8-point checklist in `Proofs and Derivations.md` (including Non-Vacuity Witness and Negative Mutation checks) and Lean 4 check (if required).

  * *Implementation:* All externalized scripts compile and pass unit tests cleanly in the specified runtime; performance/allocation claims match observed behavior.

* \[ \] **Secondary Sources & Citations (If Enabled):** All approved secondary sources for the chapter are recorded in the designated `Citations.md` file under the exact `### Module <N>` and `##### [[Exact Chapter Filename|Display Title]]` heading, using the canonical `- **Topic** · [Title](URL) (*Author, Venue*) — \`[Tag]\` Annotation` format, with verified URLs and zero unintended edits to other chapters' entries.

---
# 7. Phase 2 — Execution Approval Trigger

*(Paste this section in a follow-up message ONLY after reviewing the Phase 1 Plan.)*

**STATUS: APPROVED FOR EXECUTION**

The Phase 1 Plan is approved. Workspace write permissions are now **ENABLED** in accordance with the `Phase 2 Delivery Mode` specified in Section 1\.

* **Approved Plan Revisions:** `[None | List any additions, removals, or title/notation changes]`

* **Hybrid Exception Decision (if flagged):** `[N/A | Approved — Proceed as Hybrid | Denied — Enforce Quarantine]`

* **Execution Mandate:** Proceed with Section 5 (Execution Architecture) and verify every deliverable against Section 6 (Pre-Completion Audit Gate) before reporting completion.
