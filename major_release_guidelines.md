# Abstract
This file provides the guidelines and rules for a *major release*, which refers to a major milestone of this repository. Generally speaking, a major release refers to an update that introduces at least one *volume*, which is a collection of *modules* that contain facts related to either mathematics, computer science, statistics, or financial economics. It is important to note that a major release may contain more than just volume/s (e.g. changes to pedagogy, font style, or some other more superficial alteration). 

Additionally, this file also assumes the use of *Google Antigravity*, an agentic IDE that enables the use of multi-agent workflows in a single project. 

### What is not a Major Release?
If the update does not contain a newly-added volume, then it does not count as a major release. Instead, such changes may be described as *patches* that simply alter the contents on a superficial level. Such an update could be added into the `public_live` branch, but this is not recommended as doing so makes it messier. As much as possible, this branch is supposed to be kept clean and minimal. Ideally, the only commits inserted into this branch are from a major release branch. 

### On the Use of Generative Artificial Intelligence
Although the final inspection of a major release can be done purely by hand, doing so is not recommended. Instead, proper use of agentic AI is the expected workflow for a major release. Furthermore, AI can be paired with other forms of software to make the workflow more robust against issues that require more deterministic and simpler checks. 

---
# Major Release Pipeline (General)
Below are the four main procedures to be carried out when performing a final inspection of the chapter. The goal of this pipeline is to provide a tiered inspection funnel that is cheap and efficient. This is meant to weed out major faults by spotting as many issues during the final inspection. Ideally, only minor issues or one-offs are to be spotted in the major release. 

### Release Branch Should be Frozen
Once a volume/s has been completed (as a rough draft), a dedicated major release branch can be created to contain it. Note the following important restrictions: 
- No new sections in the form of chapters shall be added here. 
- Any missing topics or major structural overhauls discovered from this point onwards goes into an issue tracker for the next major release or minor bug fix. The issue tracker can be in the form of a `changelog.md` or in GitHub issues. 
- Without a hard freeze, this branch—which serves as a final inspection—may turn into an infinite rewrite loop. 

### `LaTeX` and `Easy-TikZ` check
This specific step recommends the use of either AI or more preferably, automated scripts. 

##### Rendering, Syntax, and Track Checks
- Inspect every `LaTeX` block and `Markdown` backlink (`(see [[...]])`). Malformed `LaTeX` blocks are surfaced directly by Obsidian's renderer, so external tools such as `chktex` and `latexmk` are not required.
- For modules with `Track = Software` or `Both`, execute the Julia `@testset` suites and `@code_warntype` checks in the `Julia Code & Tests Folder` (while keeping `Track = Mathematical` free of inline Julia code).
- For `Easy-TikZ` figures, agents do **not** render or compile them. Only figures that look visually incorrect need inspection:
  - If this is to be done by a LLM:
    - Take a snapshot of every figure that is incorrect and add it into a properly-labeled folder.
    - Pass said folder/s into a vision-capable agent to catch both obvious and subtle mistakes.
    - Instruct said agent to correct the code by specifying which chapter file it belongs to.

### Inspect Theorems and Proofs
Feed individual theorem–proof blocks to a fresh auditor agent with no access to the original conversation. Ask said agent to try to break the proof-theorem statement:
- Prompt the agent to search for counterexamples, missing hypotheses, and circular invocations of later theorems. 
- For foundational theorems that the agent flags as suspicious, or where two agents disagree, inspect via `Lean 4`. 
In addition to contested theorems, all canonical theorems are expected to have a `Lean 4` counterpart that is to be added into the other repository. To prevent context exhaustion and maximize throughput, `Lean 4` formalization is split so that **one dedicated agent handles one Lean proof** (producing both its primary `.lean` file and companion `Checks/` audit file).

### Final Editorial Pass
- With math and figures inspected, perform a final check on the long paragraphs and trim if deemed to be too long. 
- Apply fixes only for confirmed defects, rebuild cleanly, and tag as `MR_x.x`, where the first `x` is the number of the major release and the second `x` is the specific version of the major release.  
- Any non-critical imperfections can be raised via GitHub's issues. 

---
# Google Antigravity Quick Guide
Below are some tips for users of Google Antigravity (or other agentic IDEs): 

### Tikz
Use a two-tier split across every diagram
- Use `Model Family A (Thinking Level)` agents to scan the flagged images, with each image being designated its own agent, which should prevent context exhaustion. 
- Use `Model Family A (Thinking Level)` agents to correct flagged Easy-TikZ code, where each code block has its own agent. This should also reduce context exhaustion, with the previous agent relaying the fixes needed to the Easy-TikZ coder agent. 

### Theorem and Proofs
Since all proofs and derivations would be available, this is to be executed with `@swarm` enabled. Every proof is to be checked by its own dedicated agent. This prevents context overload for any single corrector agent. To ensure proper execution, select `Model Family A (Thinking Level)` as `planner` and another `Model Family A (Thinking Level)` as executor.

### Lean 4 Formalization and Verification
Execute `Lean 4` formalization with `@swarm` enabled using a strict **one-agent-per-Lean-proof** split:
- Each dedicated Lean agent receives only its assigned theorem's Markdown statement/proof, the Global Notation Contract, and the read-only signatures of its direct upstream `.lean` imports.
- Each agent is responsible for compiling both `<FactName>.lean` and `Checks/<FactName>Check.lean` cleanly via `lake build` with zero `sorry` placeholders and passing guarded axiom checks.
- To preserve the chronological module DAG while maximizing throughput, the Orchestrator dispatches independent proofs in parallel `@swarm` waves and launches dependent proofs in the next wave once upstream `.lean` modules compile cleanly.

---
# Which Agent to Use
The agent to be used is to be specified via a module order or verification form. With Antigravity adding new agents every update, the specific roster of agents available changes.
