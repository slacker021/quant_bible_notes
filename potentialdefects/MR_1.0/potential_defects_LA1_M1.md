# Potential Defects — `LA1_M1` (`MR_1.0`)

Deferred non-critical editorial, wording, formatting, and Lean 4 parity notes logged during the final inspection of `Module 1 - Formal Vector Spaces` under frozen-branch governance (`MR_1.0`).

> **Note:** The single confirmed broken backlink in `Proof of Zero-Representation Criterion for Direct Sums.md` (line 8: `[[Proof of Subspace Criterion for Unions of Subspaces|is a subspace]]` → `[[Proof of the Subspace Criterion|is a subspace]]`) was repaired inline.

## Proof Files (Minor / Non-Blocking)

### Chapter 1
- **`Proof of Positive Integer Exponent Laws in F.md`**
  - Line 40: States "the multiplicative identity property in $\mathbb{F}$ give $(\alpha^m)^1 = \alpha^m = \alpha^{m \cdot 1}$" — the identity $m \cdot 1 = m$ is in $\mathbb{N}$, not $\mathbb{F}$.
  - Line 85: Uses forbidden phrasing `[[Proof that Induction Works|principle of induction]]` (mandated term in `Bad Writing Practices.md` is `induction`).
  - Line 36: Unaliased `[[Proof that Induction Works]]` (vs. aliased `induction` on line 57).
- **`Proof of Algebraic Properties of Fn.md`**
  - Optional: Add backlinks for the field axioms of $\mathbb{R}$ and $\mathbb{C}$.

### Chapter 2
- **`Proof of Elementary Arithmetic Properties of Vector Spaces.md`**
  - Line 4: Awkward link anchor `[[...|of the uniqueness of the additive identity]]` while also asserting uniqueness of additive inverses.
  - Line 50: Double space before `$(-1_{\mathbb{F}})v = -v$`.
  - Line 59: Missing space in `By[[Proof of Uniqueness of Additive Identity and Inverses|...]]`.
- **`Proof of Complex Vector Space Structure of Complexification.md`**
  - Line 6: Wraps `Moreover` in `[[Proof of Algebraic Properties of Fn|Moreover]]` and has an extraneous comma (`taking $V = \mathbb{R}$ over $\mathbb{R}$, provides`).
  - Line 8: Double space before `Let $z = u + iv$`.
- **`Proof of Vector Space Structure of Function Spaces.md`**
  - Line 4: Garbled backlink phrasing (`[[Chapter 1 - Basic Properties of Real Numbers|field axioms established]] and [[Proof of Algebraic and Metric Completeness of C|for]] $\mathbb{C}$ in,`).
  - Line 44: Attributes *existence* of $-f(x)$ to `Proof of Uniqueness of Additive Identity and Inverses` (existence comes from the additive inverse axiom; uniqueness justifies the notation $-f(x)$).
  - Line 85: Double space before `taking $V = \mathbb{F}$`.

### Chapter 3
- **`Proof of Zero-Representation Criterion for Direct Sums.md`**
  - Line 4: Specifies `m \in \mathbb{N}` without explicitly requiring positive integer $m \ge 1$ (flag for Lean 4 signature fidelity); double space before `let $m \in \mathbb{N}$`.
  - Line 43: Malformed `because ... and ... give` clause.
- **`Proof of Arbitrary Intersections of Subspaces.md`**
  - Lines 11–13: Missing subject after comma in `Because ... [[Proof of the Subspace Criterion|subspace]] of $V$, gives/implies ...`.
- **`Proof of Algebraic Properties of Subspace Addition.md`**
  - Line 4: Weak backlink anchor `[[Proof of Algebraic Properties of Fn|over]]`.
  - Line 57: Malformed `Because $U$ and $W$ ... [[...]] $V$, gives $0_V \in U$`.
- **`Proof that Sum of Subspaces is the Smallest Containing Subspace.md`**
  - Line 30: Double space in `it follows that  $au_k \in V_k$`.
  - Line 37: Inductive statement $P(r)$ writes `r \in \mathbb{N}` while base case is $r = 1$ (specify positive integer $r \ge 1$).
- **`Proof of Intersection Criterion for Direct Sums of Two Subspaces.md`**
  - Lines 12 & 30: Malformed `Because $W$ ... $V$, together with Proposition 3 ... yields/implies` clauses; double space on line 30.
- **`Proof of Subspace Criterion for Unions of Subspaces.md`**
  - Line 46: Run-on `Because $u_1, u_2 \in U$ and $U$ ... and Proposition 3 ... ensure`.
- **`Proof of the Subspace Criterion.md`**
  - Line 37: `all six vector space axioms` → `all six remaining vector space axioms` (to avoid confusion with the 8-axiom total).
- **`Proof of Parity Direct-Sum Decomposition of Real-Valued Functions.md`**
  - Line 4: Typo `that set $\mathbb{R}^{\mathbb{R}}$` → `that the set $\mathbb{R}^{\mathbb{R}}$`.

## Chapter Files (Minor / Non-Blocking)

- **Chapter 1 — `Chapter 1 - Scalar Fields and Coordinate Spaces.md`**
  - Cosmetic trailing blank line inside the second `easy-tikz` block before closing fence.
- **Chapter 2 — `Chapter 2 - Axiomatic Vector Spaces and Elementary Properties.md`**
  - Line 171: Proposition typo `\text{If } V \text{ be a vector space over } \mathbb{F}, \text{then: }` → use `Let` (or `is`) with a space before `then:`.
  - Line 244: Leading space in Easy-Tikz title (`\text{ Embedding }`).
  - Line 363: Unaliased `[[Chapter 5 - Complex Numbers and Elementary Functions]]` (shows `Chapter 5 -` prefix).
- **Chapter 3 — `Chapter 3 - Subspaces, Sums, and Direct Sums.md`**
  - Line 356: Double space in heading `#  Applications of Subspaces, Sums, and Direct Sums`.
  - Lines 392 & 424: Missing noun after `By the [[Proof of Arbitrary Intersections of Subspaces|Arbitrary Intersections of Subspaces]],`.

## Lean 4 Parity Gate Status
- **PASS:** All 15 primary Lean 4 proofs and 15 companion `Checks/` files across Chapters 1–3 compiled cleanly under `leanprover/lean4:v4.37.0-rc2` + `mathlib` with zero `sorry`, zero proof/linter warnings, and passing `#guard_msgs in #print axioms` checks (`propext`, `Classical.choice`, `Quot.sound` only).
- Container files `Chapter1.lean`, `Chapter2.lean`, `Chapter3.lean`, `Module1.lean`, and `LinearAnalysis1.lean` are wired and verified (`lake build QuantBible.Mathematics.LinearAnalysis1` → `Build completed successfully (2362 jobs).`, exit code 0).
- Informational note: Lean v4.37.0-rc2 emits benign `consider adding module` import-system notices on non-`module` files importing `mathlib`.
