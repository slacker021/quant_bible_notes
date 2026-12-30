
## Chapter 1 - Generalized Eigenvectors and Nilpotent Operators (MR_1.0 Audit)

### Cross-Cutting Deferred / Style Items
- **Broken wikilink (fixed in Ch1 & Ch1 proofs):** `[[Chapter 1 - Formal Vector Fields]]` replaced with `[[Chapter 1 - Scalar Fields and Coordinate Spaces]]`.
- **Forward-definition anachronism:** Statements 5, 6, and 8 use the term *nilpotent* prior to `Definition: Nilpotent Operator and Index of Nilpotency` in Section 3. Deferred for structural reordering in a future release.
- **Upstream Module 5 typo:** `Definition: Integer Powers of a Linear Operator` in Module 5 `Chapter 1 - Invariant Subspaces.md` states $m \ge 1$ instead of $m \ge 2$ for the recursive rule $T^m := T T^{m-1}$.
- **Minor notation/style drift (non-blocking):**
  - Some proofs use bare `[[Proof of ...]]` filenames instead of natural woven prose links (`Good Writing Practices.md`).
  - Minor `T^{j+1} \circ T` vs juxtaposition `T^{j+1} T` and `\dots` vs `\cdots` drift.
  - Statement 10 proof uses `k` instead of `m` in older draft (being patched).
  - Statement 11 proof uses hyphenated `upper-triangular` vs chapter's `upper triangular`.
  - Statement 12 proof uses `(-1_{\mathbb{F}})^k` vs chapter's `(-1)^k`.
  - Statement 2 proof line 29 used `"By mathematical induction"` instead of `"By induction"`.
  - Statement 1 proof had an unused `\tag{4}` on the final display equation.
- **Tier 4 Editorial Pass (Ch1):**
  - Split the two dense opening paragraphs and two dense worked-example paragraphs (`Triple-Integrator Attitude-Control Cascade` Step 3, `Coupled Critically Damped Mechanical Oscillator` Step 2) for readability.
  - Non-blocking note: In `Triple-Integrator Attitude-Control Cascade` Step 3, the phrase `while $T^2(T + 2I_{\mathbb{C}^{4, 1}})e_3 = 2T^2 e_3 = 2e_1 \neq 0$, $T^3 e_3 = 0 \neq -2e_3$ fails to annihilate $u$` is slightly compressed (meaning $T^3 u = -8u \neq 0$, or `while $T^2(T + 2I)e_3 = 2e_1 \neq 0$ and $T^3$ fails to annihilate $u$`); left unedited to avoid altering mathematical wording during a paragraph-splitting pass.

## Chapter 2 - Generalized Eigenspace Decomposition (MR_1.0 Audit)

### Cross-Cutting Deferred / Style Items
- **Broken wikilink (fixed in Ch2 & Ch2 proofs):** `[[Chapter 1 - Formal Vector Fields]]` replaced with `[[Chapter 1 - Scalar Fields and Coordinate Spaces]]`.
- **Missing upstream general-field Bézout lemma:** Chapter 2 prose references a "real counterpart" to `Bézout's Identity for Coprime Complex Polynomials`, which does not currently exist in Module 4. Proof 10 proves Bézout directly via the division algorithm; consider adding a general-field Bézout lemma to Module 4 in a future release.
- **Minor notation/style drift (non-blocking):**
  - Bare `0` / `1` vs `0_{\mathbb{C}}` / `1_{\mathbb{C}}` in several proofs.
  - `v_{j,k}` vs `v_{j, k}` spacing in Statement 2 proof.
  - Hyphenation normalization (`strictly upper-triangular` / `block-diagonal` vs unhyphenated).
  - Unlinked definitions of $G(\lambda, T)$ and $m_a(\lambda, T)$ in Statement 4 proof.
- **Tier 4 Editorial Pass (Ch2):**
  - Split 5 dense, multi-concept paragraphs for readability without altering mathematical wording, theorems, sections, wikilinks, or LaTeX equations: the two opening paragraphs, the `Spectral Gap Between deg p_T and dim V and Extension to Real Operators` remark, `Hatano–Nelson Tight-Binding Hamiltonian` Step 2, and `Clohessy–Wiltshire Orbital Relative-Motion` Step 2.
  - Non-blocking style note: A few prose sentences use unlinked full theorem titles inline (e.g., `Diagonal Entry Count in Upper-Triangular Matrices Equals Algebraic Multiplicity`); left unchanged to preserve exact frozen-branch semantics and link structure.

## Chapter 3 - Consequences of Generalized Eigenspace Decomposition (MR_1.0 Audit)

### Cross-Cutting Deferred / Style Items
- **Broken wikilink (fixed in Ch3 & Ch3 proofs):** `[[Chapter 1 - Formal Vector Fields]]` replaced with `[[Chapter 1 - Scalar Fields and Coordinate Spaces]]`.
- **Minor notation/style drift (non-blocking):**
  - Bare `[[Proof of ...]]` filenames and occasional generic chapter links instead of woven proof links.
  - Statement 1–3 symbol drift (`k/m`, `S/R`, `d_j/r_j`, `μ_j/ω_j`).
  - Statement 6/8/9 minor `×` vs `,` matrix dimension formatting normalized where patched.
  - Statement 1 chapter display line 38 truncation clarity for $r = 1, 2$ noted.
- **Tier 4 Editorial Pass (Ch3):**
  - Split 4 dense, multi-concept paragraphs for readability without altering mathematical wording, theorems, sections, wikilinks, or LaTeX equations: the two opening paragraphs, the `What Minimal and Characteristic Polynomials Do—and Do Not—Determine` remark, and `Lindbladian Superoperator Similarity Classification and Matrix-Transpose Conjugation` Step 3.
  - Non-blocking style note: Several prose references use unlinked full theorem titles inline (e.g., `Uniqueness of the Jordan Canonical Form up to Block Permutation`, `Complete Similarity Classification of Complex Operators via Jordan Form`); left unchanged to preserve exact frozen-branch semantics and link structure.

## Chapter 4 - Trace and Its Connection Between Matrices and Operators (MR_1.0 Audit)

### Cross-Cutting Deferred / Style Items
- **Broken wikilink (fixed in Ch4 & Ch4 proofs):** `[[Chapter 1 - Formal Vector Fields]]` replaced with `[[Chapter 1 - Scalar Fields and Coordinate Spaces]]`.
- **Statement 8 uniqueness at $n = 0$:** Chapter 4 item 3 says "unique scalar $c$" with $c = 0_{\mathbb{F}}$ at $n = 0$, though at $n = 0$ every $c \in \mathbb{F}$ satisfies $\varphi(T) = c \operatorname{tr}(T)$. Proof qualifies uniqueness to $n \ge 1$; chapter wording deferred for minor release clarification.
- **Minor notation/style drift (non-blocking):**
  - `0_{0,0}` vs `0_{\mathbb{F}^{m,n}}` and `non-negative` vs `nonnegative`.
  - Occasional `\mathbb{F}^{n \times n}` vs `\mathbb{F}^{n, n}` and `(\cdot)^T` vs `(\cdot)^{\mathrm{t}}` normalized where patched.
  - Chapter 4 Remark 2 ($m_a(\overline{\lambda}, T_{\mathbb{C}}) = m_a(\lambda, T_{\mathbb{C}})$) lacks a standalone linked proof.
