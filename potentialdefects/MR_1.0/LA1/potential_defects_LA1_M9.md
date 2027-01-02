# Potential Defects — Linear Analysis 1, Module 9 (`MR_1.0` Frozen Branch)

**Scope:** Non-blocking, deferred editorial, linking, and notation findings recorded during the `MR_1.0` editorial pass on `Module 9 - Multilinearity and Determinants` / `Chapter 1 - Bilinear Forms and Quadratic Forms.md`. No structural or mathematical edits were made to the frozen chapter.

## 1. Order Form vs. On-Disk Chapter Titles
- The order form references:
  - `Chapter 2 - Generalized Eigenspace Decomposition`
  - `Chapter 3 - Bilinear Forms and Quadratic Forms`
- The actual files on disk in `Module 9 - Multilinearity and Determinants` are:
  - `Chapter 2 - Alternating Multilinear Forms.md`
  - `Chapter 3 - Determinants.md`
- **Action (Deferred):** Reconcile the order form metadata with the on-disk chapter filenames in a future release cycle.

## 2. Systemic Broken Wikilink (`scalar field`)
- In `Chapter 1 - Bilinear Forms and Quadratic Forms.md` (intro paragraph 2):
  - `[[Chapter 1 - Formal Vector Fields|scalar fields]]` points to a non-existent or mismatched note title.
  - Expected target: `[[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar fields]]`.
- **Action (Deferred):** Audit and update all occurrences across Module 9 and Chapter 1.

## 3. Minor Notation Drift in Chapter 1 Proofs
- Several proofs associated with Chapter 1 exhibit minor notation inconsistencies:
  - Matrix space notation: `\mathbb{F}^{n \times n}` vs. `\mathbb{F}^{n,n}` (Chapter 1 body uses `\mathbb{F}^{n, n}`).
  - Transpose superscript: `A^{\mathsf{T}}` vs. `A^{\mathrm{t}}` (Chapter 1 body uses `C^{\mathrm{t}}` / `A^{\mathrm{t}}`).
- **Action (Deferred):** Standardize proof notation to match the Chapter 1 convention (`\mathbb{F}^{n, n}` and `^{\mathrm{t}}`).

## 4. Minor Wikilink / Formatting Items Noted by Auditors
- Minor LaTeX-in-wikilink and wikilink-granularity items noted in auditor reports.
- Inline `**Non-Vacuity Witness**` bolding formatting inconsistencies noted in associated proof/chapter files.
- **Action (Deferred):** Normalize wikilink display text and bolding conventions during the next non-frozen formatting sweep.

## 5. Non-Critical Stylistic Observations (`Chapter 1 - Bilinear Forms and Quadratic Forms.md`)
- The chapter prose is already well-paced, third-person impersonal, free of contractions, and mathematically precise; no paragraph trimming or splitting was applied.
- Minor optional polish for a future revision:
  - The second introductory paragraph (listing prerequisites and chapter roadmap) packs 10 wikilinks into two sentences; splitting into a short notation sentence and a separate roadmap sentence would improve scannability.
  - The `Warning: Why \mathbb{F} = \mathbb{R} Cannot Be Dropped in Orthonormal Diagonalization` callout combines a matrix example and a conceptual note; spacing around the display equation is readable as-is.
  - In the worked examples, proof references are written out in full (e.g., `[[Proof of Change-of-Basis Congruence Formula for Bilinear Forms|change-of-basis congruence formula for bilinear forms]]`) repeatedly within the same step; a slightly shorter alias on subsequent mentions in the same example could reduce visual clutter.

## Chapter 2 — Alternating Multilinear Forms
- **Editorial Review:** `Chapter 2 - Alternating Multilinear Forms.md` is concise, third-person impersonal, free of contractions, and well-paced; no paragraph trimming or splitting was applied to the frozen chapter.
- **Systemic Broken Wikilink (`scalar field`):** Intro paragraph 2 (L6) uses `[[Chapter 1 - Formal Vector Fields|scalar field]]`; deferred update to `[[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]]` alongside Ch. 1.
- **Inline LaTeX in Wikilinks (Ch. 2 Proofs):** Deferred normalization of inline LaTeX inside wikilinks across Ch. 2 proof files.
- **Chapter-vs-Proof Wikilink Granularity:** Several references link broadly to chapter notes where proof-level or section-level links could be evaluated in a future pass.
- **Inline `**Non-Vacuity Witness**` Bolding:** Minor bolding formatting inconsistencies noted in associated Ch. 2 proof files; deferred to the next formatting sweep.
- **Minor Notation / Wording Notes:** In the worked examples, equation tags `(2)`–`(5)` are referenced in prose as `step 2`–`step 5` (e.g., "From step 2, $\mathbf{F}^{\mathrm{t}} = -\mathbf{F}$"); a future non-frozen revision can clarify these as `(2)`–`(5)` or `Equation (2)`–`Equation (5)`. In L100, the Warning callout prose is clear and readable as-is.

## Chapter 3 — Determinants
- **Editorial Review:** `Chapter 3 - Determinants.md` is well-paced, third-person impersonal, free of contractions, and mathematically precise; no paragraph trimming or splitting was applied to the frozen chapter.
- **Systemic Broken Wikilink (`scalar field`):** Intro paragraph 2 uses `[[Chapter 1 - Formal Vector Fields|scalar field]]`; deferred update to `[[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]]` alongside Ch. 1 and Ch. 2.
- **Inline LaTeX in Wikilinks:** Deferred normalization of inline LaTeX inside wikilinks across Ch. 3 / proof files.
- **Chapter-vs-Proof Wikilink Granularity:** Several references link broadly to chapter notes where proof-level or section-level links could be evaluated in a future pass.
- **Notation Drift (`^t` vs `^{\mathrm{t}}`):** Minor transpose superscript drift between `^t` and `^{\mathrm{t}}` noted for standardization in the next non-frozen sweep.
- **Wording (`First-Order Perturbation`):** In `Proposition: First-Order Determinant Perturbation Formula (Jacobi's Trace Identity)`, replace `"or equivalently,"` with `"and in fact,"` in a future non-frozen revision.
- **Lean Build Note (`PARTIAL`):** `MultiplicativeUniquenessOfDet.lean` has a `PARTIAL` build status — 4 minor lines left in `delta_of_not_isUnit`.

## Chapter 4 — Tensor Products
- **Editorial Review:** `Chapter 4 - Tensor Products.md` is well-paced, third-person impersonal, free of contractions, and mathematically precise; no paragraph trimming or splitting was applied to the frozen chapter.
- **Systemic Broken Wikilink (`scalar field`):** Intro paragraph 2 uses `[[Chapter 1 - Formal Vector Fields|scalar field]]`; deferred update to `[[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]]` alongside Ch. 1–3.
- **Broken Wikilink in `Multi-Fold` Proof:** `[[Chapter 3 - Linear Maps|linear map lemma]]` in the associated `Multi-Fold` proof file is broken and should be reconciled in the next non-frozen sweep.
- **Chapter-vs-Proof Wikilink Granularity:** Several references link broadly to chapter notes where proof-level or section-level links could be evaluated in a future pass.
- **Inline `**Non-Vacuity Witness**` Bolding:** Minor bolding formatting inconsistencies noted in associated Ch. 4 proof files; deferred to the next formatting sweep.
- **Minor Notation / Primary-Source Erratum Remarks:** Minor notation and primary-source erratum remarks noted during the audit (including equation tags `(1)`–`(5)` referenced in worked-example prose as `step 1`–`step 5`); deferred to the next non-frozen revision.
