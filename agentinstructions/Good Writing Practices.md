This document establishes the positive architectural and stylistic standards for drafting chapters, explanatory narratives, and mathematical proofs within the repository. The objective is to produce pedagogical material that reconciles absolute deductive rigor with literary elegance, treating quantitative finance as an interdisciplinary social science underpinned by pure and applied mathematics, theoretical computer science, contemporary economics, and financial art.

# Architectural Philosophy of Chapter Expositions

### 1. Narrative Continuity and Epistemic Stance
A well-crafted chapter does not present isolated theorems or computational recipes; it unfolds a structured intellectual narrative.
- **The Dynamic Inquirer:** The prose must treat mathematical structures and financial mechanisms as active components of an evolving conceptual framework. Axioms, lemmas, and propositions serve as the principal instruments through which systemic order is established.
- **Third-Person Objective Register:** The narrative must maintain an academic, authoritative, and impersonal tone. It strictly avoids first-person (`I`, `we`, `our`) and second-person (`you`, `your`) pronouns. Instead, the exposition employs precise declarative and imperative constructions (e.g., _"it can be demonstrated that"_, _"the reader shall observe"_, _"there emerges a functional dependency"_).
- **Prohibition of Contractions:** Formal prose demands complete lexical expressions. Contractions such as _it's_, _can't_, or _there's_ must always be expanded to _it is_, _cannot_, and _there is_.

### 2. Pedagogical Progression: From Concrete Scaffolding to Abstract Synthesis
Following a modernized adaptation of rigorous foundational pedagogy, concepts must be systematically assembled rather than dogmatically asserted:
- **Heuristic Initiation:** Introduce complex ideas by first providing the rigorous and precise definition of said idea. Once the complex idea has been introduced formally, more analogical/intuitive explanations accompanied by visualizations in the form of Easy-Tikz figures may be introduced. In most cases, the complex idea alone may be difficult to parse at first glance, so an intuitive explanation is helpful. 
- **Conceptual Grounding:** Connect abstract mathematical spaces (such as Hilbert spaces or $\sigma$-algebras) to their operational roles in managing risk, establishing equilibrium, or pricing contingent claims.
- **High-Level Applied Examples:** Examples must never be trivialized or presented as condescending toy models. They should reflect authentic problems drawn from classical mechanics, statistical thermodynamics, molecular biology, distributed computing, or macroeconomic market microstructures. Every example must provide an explicit, step-by-step resolution.

### 3. Structural Integration of Callouts and Visual Media
To maintain visual clarity and thematic emphasis, expositions should make deliberate use of standardized callouts:
- **Intuition Callouts (`[!danger]+`):** Formulate high-level analogies and structural perspectives that illuminate why a theorem holds true before technical formalization.
- **Example Callouts (`[!example]-`):** Contain detailed, non-trivial applications of established propositions, kept collapsed by default to preserve text flow.
- **Warning Callouts (`[!warning]+`):** Highlight structural failure modes, catastrophic limit breakdowns, or domain singularities (e.g., the collapse of volatility models under zero variance).
- **Remark Callouts (`[!info]+`):** Provide historical context, alternative formulations, or lateral connections across the four core disciplines.
- **Application Callouts ([!question+]):** A more general and less detailed version of example callouts, which focus on the conceptual application rather than something very specific about it. 

### 4. Mathematical Typography and Equation Formatting
- **Standard Statement Blocks:** All foundational definitions, axioms, lemmas, propositions, and theorems must reside in dedicated, centered LaTeX blocks utilizing `\begin{gather}` or `\begin{align}` environments.
- **Clean Equation Spacing:** Equations must be legibly spaced using explicit vertical adjustments (e.g., `\\[3.5mm]`), preventing visual crowding.
- **Step Tagging:** Intermediate algebraic displays requiring subsequent reference must be tagged sequentially with unparenthesized numerals (e.g., `\tag{1}`), and cited in prose as _"the relation of step 1"_.

# Standards of Rigorous Proof Construction
A mathematical proof achieves the standard of excellence when it accomplishes complete **deductive closure** without devolving into syntactic clutter.
### 1. Explicit Premise Isolation
Every proof must commence by stating its starting premises without transcribing the entire theorem verbatim. The entry point must unambiguously declare all instantiated variables, metric or topological spaces, and governing assumptions. Below is an example of one way that involves showing the premises and assumptions to be used:  
$$\text{"Let } (\Omega, \mathcal{F}, \mathbb{P}) \text{ be a complete probability space equipped with a filtration } \\[2mm] (\mathcal{F}_t)_{t \ge 0} \text{ satisfying the usual conditions."}$$

### 2. Semantic Atomicity
Every inferential transition from statement $P$ to statement $Q$ must be backed by its authorizing warrant, invoked unobtrusively rather than by pasting full block headers or numbered chapter titles verbatim into prose. Specifically, weave the reference into the sentence by enveloping a relevant word, phrase, or sentence in a backlink (to its proof if it is a provable fact, or to its chapter if it is a definition or axiom), or by using a concise, title-cased shortened title without block prefixes (`Theorem:`, `Proposition:`, etc.) or chapter numbers. This keeps the proof concise, natural to read, and well-connected, as opposed to leaving the connection implicit and assuming the reader knows what is going on. 

### 3. Rigorous Hypothesis Hygiene
Before invoking a major mathematical theorem (such as the Hahn-Banach Theorem, the Riesz Representation Theorem, or the Martingale Convergence Theorem), the proof must systematically dedicate explicit verification to each structural prerequisite. Below are examples of assumptions that are established:
- Establish that candidate sets are non-empty, convex, or compact.
- Confirm that linear functionals are bounded with finite operator norms.
- Verify that stochastic integrands satisfy required square-integrability or uniform integrability conditions.

### 4. Structural Exploitation of Symmetry and Duality
Where mathematical structures exhibit duality or coordinate invariance:
- Formulate arguments at the highest valid level of coordinate-free abstraction before projecting into scalar components.
- Employ the principle of "without loss of generality" (`W.L.O.G.`) whenever two analytical cases are formally identical under index permutation, thereby preserving deductive velocity.

### 5. Definitive Proof Termination
All formal proofs must conclude with an explicit end-of-proof declaration using the bold marker:  
$$\textbf{Q.E.D.}$$
Geometric bounding rectangles or informal concluding remarks are strictly avoided.