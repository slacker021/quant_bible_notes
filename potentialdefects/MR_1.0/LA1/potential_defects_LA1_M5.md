# Potential Defects Log — Linear Analysis 1, Module 5 (`MR_1.0`)

## Chapter 1 — Invariant Subspaces

### Recurring Cross-File Pattern
- **Inline LaTeX inside `[[...]]` backlinks (`Bad Writing Practices.md`):** Found across multiple Chapter 1 proof files (Algebraic Properties of Operator Polynomial Evaluation, Canonical Invariant Subspaces, Eigenvalue Correspondence under Complexification, Equivalent Conditions for Eigenvalues, Finite-Dimensional Upper Bound, Invariance under Operator Polynomials, Lattice Closure, Linear Independence of Eigenvectors, One-Dimensional Invariant Subspace Correspondence, Spectral Invariance of Operator Products and Dual Operators, Unit Eigenvalue for Row/Column-Unit-Sum Operators, Well-Definedness/Linearity/Spectral Inclusion of Quotient Operators). Consider adding a repository-wide lint check.
- **Unclosed `$$` display-math delimiters (`General Writing Guide.md`):** Confirmed missing closing `$$` after `\end{align}` / `\end{gather}` in:
  - `Proof of Canonical Invariant Subspaces of a Linear Operator.md` (line 13)
  - `Proof of Eigenvalue Correspondence under Complexification and Conjugate Symmetry.md` (lines 14, 20, 37, 42, 54)
  - `Proof of Spectral Divergence of Shift Operators in Infinite Dimensions.md` (lines 14, 28, 33)
- **Heading format (`General Writing Guide.md`):** Several Chapter 1 proofs use `### Part k (...)` with parenthetical subtitles rather than bare `#` numbered headings.

### Non-Blocking Mathematical / Citation Polish Notes
- `Proof of Exponent Laws for Linear Operators.md`: Line 34 cites finite-dimensional `Proof of Invertibility of Products of Operators` for arbitrary `V`; should cite Proposition 3 (*Order Reversal on Products*) of `Proof of Uniqueness and Algebraic Laws of Operator Inverses`. Also tighten `step 1/2/3` tag cross-references on lines 19, 41, 57, 58.
- `Proof of Eigenvalue and Eigenvector Invariance under Similarity.md`: Line 16 cites `S^{-1} S = I_V` where step 2 actually uses `S S^{-1} = I_V`.
- `Proof of Finite-Dimensional Upper Bound on Distinct Eigenvalues.md` & `Proof of Rank-Tight Upper Bound on Distinct Eigenvalues.md`: Handle `m = 0` explicitly before invoking `Proof of Linear Independence of Eigenvectors for Distinct Eigenvalues` (which assumes `m >= 1`).
- `Proof of Rank-Tight Upper Bound on Distinct Eigenvalues.md`: In Boundary Case, bind `\lambda` to a corresponding eigenvector `v` rather than reusing the universally quantified `v`.
- `Proof of Equivalent Conditions for Eigenvalues on Finite-Dimensional Spaces.md`, `Proof of Finite-Dimensional Upper Bound on Distinct Eigenvalues.md`, `Proof of Spectral Invariance of Operator Products and Dual Operators.md`, `Proof of Well-Definedness, Linearity, and Spectral Inclusion of Quotient Operators.md`: Bridge `\dim V = 0 => V = {0_V}` via the empty length-0 basis `()` rather than citing `Proof of Uniqueness of Basis Classification` directly.
- `Proof of Equivalent Conditions for Eigenvalues on Finite-Dimensional Spaces.md`: Line 12 misattributes `(-\lambda)v = -(\lambda v)` to `Proof of Preservation of Zero and Linear Combinations by Linear Maps`; cite `Proof of Vector Space Structure of the Space of Linear Maps` (`(-S)(v) = -(Sv)`) or Prop. 3 of `Proof of Elementary Arithmetic Properties of Vector Spaces`.
- `Proof of Lattice Closure of Invariant Subspaces under Sums and Arbitrary Intersections.md`: Line 8 misattributes subspace closure of finite sums to `Proof of Algebraic Properties of Subspace Addition`; cite `Proof that Sum of Subspaces is the Smallest Containing Subspace`. Chapter prose claims "complete sublattice" from finite sums + arbitrary intersections (true because arbitrary sums are also invariant, but not proved by finite sums alone).
- `Proof of Linear Independence of Eigenvectors for Distinct Eigenvalues.md`: Line 30 points "has no zero divisors" to a coordinatewise remark in `Chapter 1 - Scalar Fields and Coordinate Spaces`; cite multiplicative invertibility / `Proof of Consequences of Multiplication Axioms`.
- `Proof of Algebraic Properties of Operator Polynomial Evaluation.md`: Line 25 points "definition of polynomial multiplication" to `Chapter 1 - Polynomials and Factorization`; repoint to `Proof of Degree Arithmetic and Integral-Domain Property of Polynomials`.
- `Proof of Invariance of Null Spaces, Ranges, and Subspaces under Operator Polynomials.md`: Line 51 should cite both the base case and step 5, and note scalar associativity alongside distributivity at lines 47 and 53.
- `Proof of Unit Eigenvalue for Row-Unit-Sum and Column-Unit-Sum Operators.md`: Repoint line 4 (`matrix multiplication` and `linear operator`), line 11 (`row-times-column entry formula`), and line 36 (`dimension of matrix spaces`).
- `Proof of Well-Definedness, Linearity, and Spectral Inclusion of Quotient Operators.md`: Line 4 misattributes `\pi \in \mathcal{L}(V, V/U)` to `Proof of Vector Space Structure of the Quotient Space` (proved in `Proof of Dimension of a Quotient Space`).
- `Proof of One-Dimensional Invariant Subspace Correspondence.md`: Minor variable shadowing of `v` in Part 2.
- `Chapter 1 - Invariant Subspaces.md` (Tier 4 editorial note): Second intro paragraph (line 6) chains seven prerequisite backlinks and eight chapter topics in a single sentence; consider splitting for readability in a future revision. Also note that `[[Chapter 1 - Span and Linear Independence|polynomial]]` (previously mislinked to Span and Linear Independence) and inline/raw LaTeX inside `[[...]]` backlinks were fixed in place.

## Chapter 2 — The Minimal Polynomial

### Recurring Cross-File Pattern
- **Unclosed `$$` display-math delimiters (`General Writing Guide.md`):** Confirmed missing closing `$$` after `\end{gather}` / `\end{align}` in:
  - `Proof of Absence of Eigenvalues for Multiplication on Complex Polynomials.md` (lines 8, 28, 33)
  - `Proof of Divisibility Characterization of Annihilating Polynomials.md` (lines 12, 17, 24, 33)
  - `Proof of Existence of Low-Dimensional Invariant Subspaces.md` (lines 15, 20, 25, 35)
  - `Proof of Invertibility and Polynomial Inverse Formula via the Minimal Polynomial.md` (lines 17, 26, 31, 37, 44, 50, 60, 66)
- **Inline LaTeX inside `[[...]]` backlinks (`Bad Writing Practices.md`):** Found across nearly all Chapter 2 proofs (only `Polynomial Spectral Mapping` passed cleanly).

### Specific Mathematical / Citation Defects
- `Proof of Existence, Uniqueness, and Degree Bound of the Minimal Polynomial.md` (line 49): False intermediate set-inclusion claim (`\mathcal{M}` is a subset of `{0, ..., n}`); should state `\mathcal{M} \cap \{0, ..., n\} \neq \emptyset`. Also fix misattributed citations on lines 14, 19, 29.
- `Proof of Divisibility Characterization of Annihilating Polynomials.md` (lines 18, 29): Invalid warrant attributing `0_{L(V)} s(T) = 0_{L(V)}` to preservation of zero by linear maps (should cite definition of zero map or commutativity first).
- `Proof of Companion Matrix Realization of Monic Polynomials.md`: Line 4 mislinks `monic polynomial` to Module 4 Ch 1 instead of Module 5 Ch 2; line 13 conflates `c_0 = a_0 \in \mathbb{F}` with `\mathbb{F}^1`; lines 13 and 39 call the Krylov Proposition a "theorem".
- `Proof of Absence of Eigenvalues for Multiplication on Complex Polynomials.md`: Line 9 scoping ambiguity (function vs pointwise inequality); line 13 omits multiplication associativity.
- `Proof of Even-Dimensionality of Irreducible Quadratic Null Spaces over R.md`: Line 40 links wrong proof file (`Monotonicity of Subspace Dimension` instead of `Proof that a Subspace of Full Dimension Equals the Ambient Space`).
- `Proof of Existence of Eigenvalues on Odd-Dimensional Real Vector Spaces.md`: Line 39 cites weak monotonicity for strict `\dim W < \dim V`; line 15 misnames theorem title.
- `Proof of Identification of Eigenvalues with Zeros of the Minimal Polynomial.md`: Lines 8 and 10 misattribute `\dim V = 0 => V = {0_V}` and `\dim V >= 1 => V != {0_V}`.
- `Proof of Minimal Polynomial Divisibility for Restrictions and Quotients.md`: Line 4 cites `Monotonicity of Subspace Dimension` for finite-dimensionality of `U`.
- `Proof of Krylov Subspace Stabilization and Minimal Polynomial Computation.md`: Line 44 misnames theorem title and omits `Proof that Every Linearly Independent List Extends to a Basis`.
- `Proof of Polynomial Spectral Mapping on Complex Vector Spaces.md`: **PASS** (minor note: "forward"/"reverse" labels swapped relative to chapter prose).
