# Abstract
This file provides the guidelines for creating a new volume, which contains the following: 
- **Modules:** Each module contains one or more *chapters*, where each chapter covers a major lesson. 
- **Appendix:** Extras that contain *citations*, a *prologue* (meant for the very first volume of a *series*)
This is a multi-agent pipeline meant to be executed in *Google Antigravity*. 

### Volume Methodology
Each volume is to be based on the following: 
1. **Primary Source:** The *primary source* usually comes in the form of a textbook or monograph. This serves as the bedrock of the entire volume, with it following the ordering of the topics (mostly) presented in the original reference. 
2. **Secondary Source:**  The *secondary source*, in addition to being in the form of another textbook or monograph, may also be a published paper, YouTube video, random lecture notes uploaded by a university professor, or any other source that is deemed to be generally correct and reliable. Although the primary source provides the structural outline of the volume, the information presented in it is usually lacking or not detailed enough. Thus, information from secondary sources are used to address any shortcomings the primary source has. 

In addition to providing credit where it is due, these sources also act as convenient references for the reader to check should they demand further reading. 

---
# Prologue: Planning Phase
Before any module or chapter is drafted, a `Model Family A (Thinking Level)` agent acts as volume architect. This agent provides the following: 
- Summaries, tables of contents, and notation registries of all previously published volumes.
- User-supplied primary references, textbooks, papers, and source materials.
- The target scope and disciplinary focus of the new volume.
This agent is only used for volume planning, but not anything else, due to it consuming a lot of tokens. 

### Agent Objective
1. Identify prerequisite results already established in earlier volumes to avoid redundant derivations, while also briefly explaining how the new modules add to already-established information. 
2. Evaluate the provided sources, map specific sources to planned chapters, and recommend new references (e.g. textbooks, papers, monographs). 
3. Define order of modules/chapters, learning objectives, interchapater dependency, and target depth for each chapter. 
4. Lock volume-wide `LaTeX` macros, symbol conventions, and other notation such that all downstream agents share unambiguous vocabulary.

---
# Execution Phase
Each module is executed strictly in the following five-stage order. No downstream stage begins until the preceding stage passes its verification gate. Modules may be tagged by `Track` (`Mathematical | Software | Both`), matching `module_order_form.md`: `Mathematical` modules follow the full proof pipeline below, `Software` modules swap Stage 2 proofs for Julia modules and `@testset` verification (with math theorems cited via Obsidian backlink), and `Both` runs each in clearly separated sections.

### Stage 1: Chapter Writing
This is to be done by a `Model Family A (Thinking Level)` agent, which operates alone but with multi-turn checkpointing. 

##### Workflow
1. **Turn 1 (Chapter Spine):** Ingest the Phase 0 Volume Blueprint, Global Notation Contract, and relevant references. Emit the chapter's section-by-section outline, local notation additions, and an ordered inventory of Definitions, Theorems, Lemmas, and planned Figure Specs.
2. **Turns $2 \dots M$ (Chunked Prose Generation):** Write $1\text{--}2$ sections per turn (roughly $2{,}500\text{--}3{,}500$ words per pass) to prevent late-chapter compression on $10{,}000+$-word chapters.
3. **Mandatory Placeholders:**
  - Every theorem, lemma, proposition, and corollary must be written with its exact formal statement followed by an external proof backlink stub `(see [[Exact Proof Filename]])` pointing to the external proofs folder. No proofs are to be placed inline on the chapter page itself.
  - Every required diagram must be emitted as a structured Figure Spec placeholder rather than raw TikZ code.
4. **Inter-Turn Gate:** Run a fast deterministic check on each completed section (macro compliance, balanced environments, unique \label{} tags) before prompting the agent to continue.

### Stage 2: Proofs and Derivations
This is to be done by multiple `Model Family A (Thinking Level)` agents in orchestrator mode, with one agent per proof. Each proof is to be derived by its designated agent strictly sequentially in order of appearance ($k = 1,2, \dots, N$) in the original chapter. Parallel proof generation is strictly prohibited to prevent cross-proof hallucinnations, incompatible helper lemmas, and notational drift. 

##### Workflow (For Proof $k$)
1. **Minimal Sufficient Context Injection:**
  - Spawn a fresh instance of `Model Family A (Thinking Level)` containing only:
    - Notation and macro contract.
    - Rolling theorem ledger (all definitions, axioms, and verified Statements $1 \dots k-1$, excluding their internal proof bodies).
    - The Target Statement $k$ and its immediately surrounding paragraph for local framing.
    - **Exception:** If Proof $k$ explicitly adapts a constructive technique from an earlier proof $j < k$, inject only Proof $j$'s body alongside the ledger.
2. The agent generates a complete, rigorous, self-contained proof or derivation without hand-waving. 
3. **Inter-Step Verification Gate:**
  - Verify Obsidian Markdown rendering/MathJax validity and cross-reference backlink integrity (`(see [[...]])`). 
  - Audit logical completeness (or run `Lean 4` checks when applicable). 
  - Commit proof $k$ to its own file in the external proofs folder (matching the chapter's `(see [[Exact Proof Filename]])` backlink) and append statement $k$ (with its `\label{}`) to the rolling theorem ledger. 

### Stage 3: Callouts and Commentary
This is to be done by a single `Model Family A (Thinking Level)` agent via single append-only annotation pass over the proof-complete chapter. 
Adding callouts, which contain commentary, after the second stage allows them to illuminate deductive subtleties, tight hypotheses, and edge cases over the proofs. The agent shall not modify any existing prose, definitions, theoerems, statements, or proofs. 

### Stage 4: Easy-Tikz Figures
This is to be done by a single `Model Family A (Thinking Level)` agent, which is tasked with inspecting the `Easy-TikZ` figure placeholders that were introduced in the first stage. 

##### Workflow
1. **Scoped Input:** For each *figure spec*, provide the *notation & macro contract*, the structured figure spec, and the immediately surrounding prose/callouts to guarantee exact symbol and domain alignment.
2. **Generation:** Replace each figure spec placeholder with clean, maintainable `Easy-TikZ` code.
3. **Visual Review (User-Snapshot Gate):** The agent does **not** render or compile *Easy-TikZ* figures. Instead, the user inspects the rendered Obsidian previews and passes snapshots of any defective figures to a vision-capable agent for diagnosis and targeted repair.
4. **Syntax Reference:** Reference `agentinstructions/Easy-Tikz Figures.md` (and the upstream Easy-TikZ GitHub repository) for supported DSL syntax, since `Easy-TikZ` differs substantially from standard `LaTeX`-based `TikZ`.

### Stage 5: Citations and Bibliography 
This is to be done by a single `Model Family A (Thinking Level)` agent that performs a final attribution pass over the fully-assembled chapter. 

##### Workflow
1. **Reference Alignment:** Cross-reference the completed chapter against the Master Reference List established by `Model Family A (Thinking Level)` in Phase 0 (including both user-provided sources and newly recommended references).
2. **Attribution:** Insert properly formatted in-text citations for definitions, classical theorems, historical callouts, and applied financial models, and synchronize the entries in `Appendix/Citations.md`.
3. **Zero-Mutation Gate:** Verify via diff that zero mathematical statements, proofs, callout arguments, or `TikZ` coordinates were altered during citation insertion.

---
# State Schemas
To keep agent boundaries crisp and reproducible, these three core handoff artifacts are standard

### Rolling Theorem Ledger (Stage 1 to 2)
```text
# Rolling Theorem Ledger — Chapter [X]
### Active Notation & Macros
- `(\Omega, \mathcal{F}, \mathbb{P})`: Complete probability space
- `\E[\cdot]`: Expectation under `\mathbb{P}`

### Verified Statements (Read-Only Interface)
- **Definition 1.1** (`\label{def:example}`): [Exact formal statement]
- **Lemma 1.2** (`\label{lem:example}`): [Exact formal statement] — *Status: Proved & Verified*
- **Theorem 1.3** (`\label{thm:example}`): [Exact formal statement] — *Status: TARGET*
```

### Figure Spec Placeholder (Stage 1 to 4)
```text
% === FIGURE SPEC ===
% Label: fig:uniform_vs_pointwise
% Objects: Sequence f_n(x) = x^n on [0, 1] for n = 1, 2, 5, 20; limit function f(x)
% Exact Symbols: x, f_n(x), \varepsilon-band around f(x)
% Core Insight: Show why no single N satisfies |f_n(x) - f(x)| < \varepsilon near x = 1
% ===================
```

---
# End-to-End Verification Checklist
[ ] **Phase 0 Gate:** Volume blueprint, cross-volume audit, global notation contract, and curated reference plan approved (`Model Family A (Thinking Level)`).
[ ] **Stage 1 Gate:** Full chapter prose, formal statements, and figure specs written across multi-turn checkpoints with zero macro or delimiter errors (`Model Family A (Thinking Level)`).
[ ] **Stage 2 Gate:** All $N$ proofs generated strictly sequentially ($1 \to N$), each verified and committed to the rolling theorem ledger (`Model Family A (Thinking Level)`).
[ ] **Stage 3 Gate:** Callouts adhere to taxonomy, density budget, and zero-edit rule on core text (`Model Family A (Thinking Level)`).
[ ] **Stage 4 Gate:** All `Easy-TikZ` placeholders replaced with valid `Easy-TikZ` DSL blocks; any figures flagged via user snapshot have been corrected (`Model Family A (Thinking Level)`).
[ ] **Stage 5 Gate:** Citations resolve cleanly in `Appendix/Citations.md` with zero unintended edits to mathematical content (`Model Family A (Thinking Level)`).
[ ] **Final Build:** Every chapter renders cleanly in Obsidian with zero broken LaTeX blocks and zero unresolved `(see [[...]])` backlinks.
