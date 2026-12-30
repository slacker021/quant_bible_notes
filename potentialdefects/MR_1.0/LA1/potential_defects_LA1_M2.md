# Potential Defects & Deferred Polish — Linear Analysis 1, Module 2 (`MR_1.0`)

All confirmed mathematical/citation defects found during the final inspection were minimally patched inline on the frozen `MR_1.0` branch. This log records non-blocking editorial, style, and precision items deferred for a future release or patch.

## Chapter 1 — Span and Linear Independence
- **Inline LaTeX inside `[[...]]` backlinks:** `Proof of the Linear Dependence Lemma.md` (line 11) and `Proof that Length of Linearly Independent List is at Most Length of Spanning List.md` (lines 20, 35) embed inline math inside link aliases (violating `Bad Writing Practices.md` backlink hygiene).
- **Empty-list ($m = 0$) boundary hygiene:** `Proof of Common-Vector Perturbation Criterion for Linear Dependence.md` and `Proof of Invariance of Span and Linear Independence under Partial-Sum Transformations.md` silently restrict to $m \ge 1$ without a one-line remark noting $m = 0$ is vacuous/trivial.
- **Minor axiom/warrant precision:** Several Chapter 1 proofs abbreviate implicit field/vector-space axioms (scalar associativity, commutativity of addition, additive identity when dropping zero terms) or attribute $\operatorname{span}(()) = \{0_V\}$ to `Proof that Span is the Smallest Containing Subspace` rather than the definition.
- **List notation drift:** Minor outer-parenthesis inconsistency (`(v_1, ..., v_m)` vs. `v_1, ..., v_m`) in a few proof files.
- **Chapter prose:** `Remark: Backward-Difference and Elementary Row-Replacement Invariance` item 1 combines span and independence derivations in one dense paragraph; several theorem titles are repeated verbatim unlinked in examples.

## Chapter 2 — Bases
- **Chapter prose inaccuracy (`Chapter 2 - Bases.md`, line 151):** States "nonzero spaces over $\mathbb{R}$ or $\mathbb{C}$ admit infinitely many bases" — omits *finite-dimensional* (under the finite-list basis definition, infinite-dimensional nonzero spaces admit zero finite bases).
- **Empty-list ($m = 0$) scope alignment:** `Proof of Basis Preservation under Partial-Sum Transformations.md` restricts to $m \ge 1$, while the chapter corollary omits that explicit qualifier.
- **Minor typo/wording polish:** Unclosed parenthesis in `Proof of Existence of Complementary Subspaces.md` (line 29), minor terminology slip ("real parts" for "real and imaginary parts") in `Proof of Basis Preservation under Complexification.md` (line 11), and minor link-anchor wording (`|over|`, `|and|`) across a few proofs.
- **Chapter intuition callout:** `Chapter 2 - Bases.md` Intuition callout mentions the Linear Dependence Lemma, whereas `Proof that Every Spanning List Contains a Basis.md` uses Proposition 5 of `Proof of Elementary Characterizations of Linear Independence.md`.

## Chapter 3 — Dimension
- **Minor prose/proof alignment (`Chapter 3 - Dimension.md`):**
  - Line 173 (Bernstein Basis intro) cites `Spanning List of Full Dimension Is a Basis` and "algebraic substitution", whereas the proof uses `Proof that a Linearly Independent List of Full Dimension is a Basis` via lowest-degree elimination.
  - Line 177 states $m$ positive ($m \ge 1$), whereas the proof proves the stronger $m \ge 0$.
  - Line 184 invokes `Proof of the Binomial Theorem` over $\mathbb{F}$, while that proof is stated over $\mathbb{R}$ (the Bernstein proof itself explicitly handles $\mathbb{C}$).
- **Minor proof polish:** `Proof of Symmetric Three-Subspace Dimension Identity.md` witness (line 4) omits "for distinct $i, j, k$" on $\dim((V_i + V_j) \cap V_k) = 2$; `Proof of Hyperplane-Intersection Representation of Proper Subspaces.md` (line 4) could add one clause explaining why $n = 0$ is excluded; `Proof of Geometric Classification of Subspaces of R2 and R3.md` converse directions could explicitly state $\dim\{0\} = 0$ and $\dim\operatorname{span}(v) = 1$; `Proof of the Dimension Formula for the Sum of Two Subspaces.md` closing line omits mentioning Boundary Case 2 ($V_2 = \{0_V\}$).
