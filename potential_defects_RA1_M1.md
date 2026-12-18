# Chapter 1
- **Intuition: Axioms (Line 19):** Contains slightly informal phrasing (`"a lot of debate"`, `"how 'low one may go'"`, `"nonstop"`) that could be tightened for formal register in a future revision.
- **Remark: Implication of a Definition (Line 35):** Uses `"constructed with said thing"`, which is slightly awkward; `"constructed from it"` would read more cleanly.
- **Useful Relations (Line 178):** Inconsistent naming/formatting between `(*Augustus De Morgan*'s First Law)` and `(De Morgan's Second Law)` on the following line.
- **Application: Digital Computers (Line 199):** Contains informal/temporal phrasing (`"literally every single operation"`, `"today"`, `"glorified switches"`) and lowercase `"boolean algebra"` (versus `"Boolean algebra"`).

Note: These defects have been addressed. 

---
# Chapter 2 (Tier 3 Proof Audit Deferred Notes)
- **Statement 1 (`Proof that the Empty Set is the Subset of Any Set.md`):**
  - Step (1) $\forall x (x \notin \emptyset)$ is taken directly from "contains no elements" rather than explicitly citing reflexivity of equality ($x=x$) and Separation on $\emptyset := \{x \in M \mid x \neq x\}$.
  - Chapter text states the result is a "direct consequence of the Axiom of Separation," whereas the proof itself uses vacuous truth (minor wording alignment).
  - Definition of $\emptyset$ (tag 7) relies on an ambient set $M$ without explicitly noting $M$ exists.
  - Proof uses variable $E$ while the chapter statement uses $X$ (cosmetic).
- **Statement 2 (`Proof of de Morgan's Laws of Set Complements.md`):**
  - Steps (3), (16), and (21) apply distributivity of $\wedge$ over $\lor$ without naming the rule explicitly (cosmetic).
- **Statement 3 (`Proof of the Distributive Laws of Intersection and Union.md`):**
  - Redundant "vacuous if empty" case splits in Proposition 1 (omitted in Proposition 2).
  - Proof preamble restricts $A, B, C$ to subsets of an ambient set $M$, whereas the chapter statement says "arbitrary sets."
  - Proposition 2 reverse inclusion uses the law of excluded middle without flagging classical logic.
- **Statement 4 (`Proof of Elementary Lemma of Set Complementation.md`):**
  - Lemma 3 reverse inclusion phrasing ("by the law of non-contradiction, $x \in A$ implies $x \notin A$ is false") is slightly loose compared to direct membership negation.
  - Lemma 1 has an unnecessary $A \cup B = \emptyset$ case split and cites subset transitivity without proof.

Note: These defects have been adressed. 

---
# Chapter 2 (Tier 4 Editorial)
- **Remark: Starting Somewhere (Line 17):** Contains slight pleonasm (`"level of rigor and ambiguity ... may appear to be somewhat vague"`) and meta-reference (`"this repository's treatment of real analysis"`); left intact to preserve frozen-branch scope.
- **The Inclusion Relation (Line 45):** Uses bold formatting (`**equal**`) whereas all other defined terms in the same list (`*subset*`, `*proper subset*`, `*superset*`, `*empty set*`) use italics.
- **Application: Boolean Logic Mapped to Sample Spaces and Market States (Line 113):** Refers to $A^c$ (non-default states) as `"all benign macroeconomic states"`, though state $B$ (banking liquidity crisis) can still occur within $A^c$.

Note: These defects have been adressed. 

---
# Chapter 3 (Tier 3 Proof Audit Deferred Notes)
- **Statement 1 (`Proof of the Fundamental Contract of Ordered Coordinates.md`):**
  - Step 10 uses an informal cardinality claim ("exactly one element" / "exactly two distinct elements"); could be stated directly via $y \in \{x, y\}$ and $y \notin \{x\}$ for $y \neq x$.
  - Pairing axiom is not explicitly cited in the proof for existence of $\{x\}$, $\{x, y\}$ (cosmetic).
- **Statement 2 (`Proof of the Fundamental Theorem of Equivalence Relations.md`):**
  - Theorem statement says "unique equivalence relation" without explicitly adding "whose quotient set is $\mathcal{P}$" (the proof proves uniqueness with respect to $X / \mathcal{R}' = \mathcal{P}$).
- **Statement 3 (`Proof of the Empty Product Identity.md`):**
  - Sufficiency direction uses contradiction where a direct argument would suffice (cosmetic).
- **Statement 4 (`Proof of the Inclusion of Cartesian Products.md`):**
  - Chapter statement assumes $A, B, X, Y$ non-empty, whereas the proof preamble assumes $X \times Y \neq \emptyset$ and $A, B$ non-empty (equivalent, and $X \times Y \neq \emptyset$ is unused).
- **Statement 5 (`Proof of the Left-Distributivity of Cartesian Products Over Unions.md`):**
  - Naming nit: $(X \times Y) \cup (Z \times Y) = (X \cup Z) \times Y$ has the union in the first (left) factor, which some texts call right-distributivity; label choice is consistent if a companion theorem is added.
  - Redundant vacuous-empty-set preambles in Method 1.
- **Statement 6 (`Proof of the Distributivity of Cartesian Products Over Intersections.md`):**
  - Minor notation inconsistency between `\wedge` (steps 1–13) and `\land` (step 14).
  - Redundant vacuous-empty-set preambles in Method 1.

# Chapter 3 (Tier 4 Editorial)
- **Fundamental Theorem of Equivalence Relations (Line 136):** Uses `\textbf{Fundamental Theorem of Equivalence Relations: }` (no `Theorem:` prefix, trailing colon inside `\textbf{...}`), whereas all other theorem blocks in the chapter use `\textbf{Theorem: <Name>}` without a trailing colon.
- **Unlinked Axiom/Principle References (Lines 48, 186):** `"Principle of Separation"` (Line 48) and `"Principle of Extensionality"` (Line 186) are referenced in plain text without backlinks to `Chapter 2 - Naive Set Theory`, unlike `"Axiom of Pairing"` (Line 15) and `"Axiom of the Power Set"` (Line 46).

## Chapter 4 (Tier 3 Proof Audit Deferred Notes)
- **Statement 1 (`Proof of the Existence of Inverse Mappings.md`):**
  - Chapter 4 line 181 (Symmetry of equipotence) asserts $f^{-1}$ is a bijection without explicitly noting that this follows from the necessity direction applied to $g = f^{-1}$ with inverse $f$.
  - Eq. (2) uses preimage-operator notation $f^{-1}(\{y\})$ before $f^{-1}$ is established as a function (disambiguated by the Warning callout, though $\{x \in X \mid f(x) = y\}$ would avoid notation overload).
  - Uniqueness step identifies functions with their graphs without stating function extensionality explicitly.
- **Statement 2 (`Proof of the Associative Property of Composite Functions.md`):**
  - Cites "principle of extensionality for functions" and "transitivity of equality" without backlinks; Chapter 4 has no explicit function-extensionality statement (implicit from Chapter 3 relation-as-set-of-pairs).
- **Statement 3 (`Proof of Cantor's Theorem.md`):**
  - Proof refers to equation tags as "step N" (`step 1`, `step 5`, `step 6`, `step 7`).
  - $X = \emptyset$ remarks are repeated in three places and could be merged.
  - Chapter text ("ensuring that no largest cardinal number can exist") is informal since cardinal numbers are not formally defined.
- **Statement 4 (`Proof of Properties of the Direct Image.md`):**
  - Proposition 4 reverse inclusion links `[[Proof of Elementary Lemma of Set Complementation]]` for "union inclusion property" (cosmetic/mislabeled link target).
  - Chapter Remark after Proposition 4 ("while $A \cap B = \emptyset$") states the counterexample informally without specifying $A = \{a\}, B = \{b\}$ and "for all $A, B$".
  - Redundant empty-set case splits in Propositions 1, 3, and 4.
- **Statement 5 (`Proof of Fundamental Boolean Properties of Preimages.md`):**
  - Proof headings "Lemma 1/2/3" do not match the chapter statement's "1. Monotonicity / 2. Intersection Preservation / 3. Union Preservation".
  - Step (1) is written as $\implies$ where the definition is $\iff$ (harmless).
- **Statement 6 (`Proof of Preimages of Differences and Complements.md`):**
  - Proof refers to equation tags as "step 2/3/4/5", and includes redundant boundary-case paragraphs.
- **Statement 7 (`Proof of Composition of Image and Preimage Operators.md`):**
  - Empty-set special cases are redundant; Proposition 2's parenthetical boundary-case list is slightly loose ($f(f^{-1}(B')) = \emptyset$ does not by itself imply $X = \emptyset$ or $B' = \emptyset$).
- **Statement 8 (`Proof of Image-Preimage Criteria for Surjectivity and Bijectivity.md`):**
  - Minor parenthetical "vacuously" remarks.
- **Statement 9 (`Proof of Equivalent Characterizations of Injectivity.md`):**
  - Proof section headers "Theorem 1..5" label implications ($1 \implies 2$, etc.), which may be slightly confusing.
