---
dg-publish: true
---
# Upper-Triangular Matrices
[[Chapter 1 - Invariant Subspaces]] and [[Chapter 2 - The Minimal Polynomial]] developed the coordinate-free theory of invariant subspaces, eigenvalues, and the minimal polynomial $p_T \in \mathcal{P}(\mathbb{F})$ for a linear operator $T \in \mathcal{L}(V)$. Yet a fundamental representational problem from [[Chapter 3 - Matrices]] and [[Chapter 4 - Invertibility and Isomorphisms]] remains: given an operator $T \in \mathcal{L}(V)$ on a finite-dimensional space $V$, how sparse and structurally transparent can its matrix $\mathcal{M}(T)$ be made by choosing a single well-adapted basis of $V$? Although a basis of eigenvectors does not always exist, relaxing strict diagonality to *upper-triangular* or *lower-triangular* form yields a remarkably broad class of operators whose invariant flags, annihilating polynomials, and full spectra can be read directly off the main diagonal.

Throughout this chapter, $\mathbb{F}$ denotes either $\mathbb{R}$ or $\mathbb{C}$ in the sense of [[Chapter 1 - Scalar Fields and Coordinate Spaces]], $V$ denotes a finite-dimensional vector space over $\mathbb{F}$ unless explicitly stated otherwise, and $\mathcal{L}(V)$, $I_V$, $\sigma(T)$, $p(T)$, and $p_T$ retain their meanings from [[Chapter 1 - Vector Space of Linear Maps]], [[Chapter 1 - Invariant Subspaces]], and [[Chapter 2 - The Minimal Polynomial]]. Building upon [[Chapter 1 - Span and Linear Independence]], [[Chapter 2 - Bases]], [[Chapter 3 - Dimension]], [[Chapter 2 - Null Spaces and Ranges]], [[Chapter 3 - Matrices]], [[Chapter 4 - Invertibility and Isomorphisms]], [[Chapter 5 - Products and Quotients of Vector Spaces]], [[Chapter 6 - Duality]], [[Chapter 1 - Polynomials and Factorization]], [[Chapter 1 - Invariant Subspaces]], and [[Chapter 2 - The Minimal Polynomial]], this chapter introduces single-basis operator matrices, characterizes upper- and lower-triangularity via nested invariant flags, derives the diagonal annihilating polynomial and spectrum readout, proves the minimal-polynomial splitting criterion for triangularizability, establishes complex upper- and lower-triangularizability together with complete invariant flags and matrix similarity, verifies subalgebra and inverse closure, extends triangularizability across invariant restrictions, quotients, and duals, and defines local minimal polynomials.

---
# Single-Basis Operator Matrices and Triangular Structure

### Single-Basis Operator Matrices
In [[Chapter 3 - Matrices]], *Definition: Matrix of a Linear Map* associated an $m$-by-$n$ matrix $\mathcal{M}\big(T, (v_1, \dots, v_n), (w_1, \dots, w_m)\big)$ to any linear map $T \in \mathcal{L}(V, W)$ between finite-dimensional spaces $V$ and $W$ equipped with potentially distinct bases. When $T \in \mathcal{L}(V)$ is a linear operator mapping $V$ back into itself, fixing a *single* ordered basis $(v_1, \dots, v_n)$ for both domain and codomain produces a square matrix whose conjugation behavior under basis changes was established in *Theorem: Change-of-Basis Formula* in [[Chapter 4 - Invertibility and Isomorphisms]]:
$$
\begin{align}
& \textbf{Definition: Matrix of a Linear Operator} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional vector space over } \mathbb{F} \text{ with } n := \dim V \ge 0\text{, let } T \in \mathcal{L}(V)\text{,} \\[2mm]
& \quad \text{and let } v_1, \dots, v_n \text{ be a basis of } V. \text{ Specializing *Definition: Matrix of a Linear Map* in [[Chapter 3 - Matrices]]} \\[2mm]
& \quad \text{to identical domain and codomain bases yields the } n\text{-by-}n \text{ square matrix} \\[3.5mm]
& \qquad \qquad \mathcal{M}(T) := \mathcal{M}\big(T, (v_1, \dots, v_n)\big) := \mathcal{M}\big(T, (v_1, \dots, v_n), (v_1, \dots, v_n)\big) \in \mathbb{F}^{n, n}, \\[3.5mm]
& \quad \text{whose entries } A_{j, k} \in \mathbb{F} \text{ (for } n \ge 1\text{) are uniquely determined by:} \\[3.5mm]
& \qquad \qquad T v_k = A_{1, k} v_1 + A_{2, k} v_2 + \cdots + A_{n, k} v_n = \sum_{j=1}^n A_{j, k} v_j \qquad \text{for each } k \in \{1, \dots, n\}. \\[3.5mm]
& \quad \text{Standard Conventions:} \\[2mm]
& \qquad \text{1. On } \mathbb{F}^n \text{ (or } \mathbb{F}^{n, 1}\text{), the standard basis is assumed whenever no basis is specified.} \\[2mm]
& \qquad \text{2. On } \mathcal{P}_m(\mathbb{F})\text{, the standard monomial basis } 1, x, x^2, \dots, x^m \text{ is assumed unless stated otherwise.} \\[2mm]
& \qquad \text{3. When } \dim V = 0\text{, } \mathcal{M}(T) \text{ is the unique empty } 0\text{-by-}0 \text{ matrix representing } 0_{\mathcal{L}(\{0_V\})}.
\end{align}
$$

>[!danger]+ Intuition: Single-Basis Columns as Self-Contained Coordinate Evolutions
>Restricting domain and codomain to the same basis $(v_1, \dots, v_n)$ ensures that column $k$ of $\mathcal{M}(T)$ records the expansion of $Tv_k$ in the exact coordinate system from which $v_k$ came. Because coordinates at input and output share one reference frame, powers $T^2, T^3, \dots$ correspond directly to matrix powers $\mathcal{M}(T)^2, \mathcal{M}(T)^3, \dots$ by *Theorem: Matrix of a Product of Linear Maps* in [[Chapter 3 - Matrices]], and changing the basis conjugates $\mathcal{M}(T)$ to $C^{-1}\mathcal{M}(T)C$ by *Theorem: Change-of-Basis Formula* in [[Chapter 4 - Invertibility and Isomorphisms]].

### Main Diagonal, Upper-Triangular, and Lower-Triangular Matrices
Among square matrices in $\mathbb{F}^{n, n}$, the simplest non-diagonal sparsity patterns force all entries strictly below or strictly above the central diagonal line to vanish:
$$
\begin{align}
& \textbf{Definition: Main Diagonal, Upper-Triangular, and Lower-Triangular Matrices} \\[5mm]
& \quad \text{Let } n \ge 0 \text{ be a nonnegative integer and let } A \in \mathbb{F}^{n, n} \text{ be an } n\text{-by-}n \text{ square matrix.} \\[3.5mm]
& \qquad \text{1. When } n \ge 1\text{, the \textit{main diagonal} (or \textit{diagonal}) of } A \text{ consists of the entries } A_{1, 1}, A_{2, 2}, \dots, A_{n, n} \\[2mm]
& \qquad \quad \text{running from the upper-left corner to the bottom-right corner.} \\[2mm]
& \qquad \text{2. } A \text{ is called \textit{upper triangular} if all entries strictly below the main diagonal equal } 0_{\mathbb{F}}\text{;} \\[2mm]
& \qquad \quad \text{that is, } A_{j, k} = 0_{\mathbb{F}} \text{ whenever } 1 \le k < j \le n. \\[2mm]
& \qquad \text{3. } A \text{ is called \textit{lower triangular} if all entries strictly above the main diagonal equal } 0_{\mathbb{F}}\text{;} \\[2mm]
& \qquad \quad \text{that is, } A_{j, k} = 0_{\mathbb{F}} \text{ whenever } 1 \le j < k \le n. \\[2mm]
& \quad \text{In the boundary case } n = 0\text{, the unique empty } 0\text{-by-}0 \text{ matrix is vacuously both upper and lower triangular.}
\end{align}
$$

When displaying an upper-triangular matrix $A \in \mathbb{F}^{n, n}$ with main diagonal entries $\lambda_1, \dots, \lambda_n \in \mathbb{F}$, or a lower-triangular matrix $B \in \mathbb{F}^{n, n}$ with main diagonal entries $\mu_1, \dots, \mu_n \in \mathbb{F}$, the symbol $*$ denotes arbitrary entries whose values are unspecified or irrelevant to the structure under examination:
$$
\begin{gather}
A = \begin{pmatrix} \lambda_1 & & * \\ & \ddots & \\ 0 & & \lambda_n \end{pmatrix}, \qquad B = \begin{pmatrix} \mu_1 & & 0 \\ & \ddots & \\ * & & \mu_n \end{pmatrix}. \tag{1}
\end{gather}
$$
In step 1, the large $0$ below the diagonal of $A$ signifies that $A_{j, k} = 0_{\mathbb{F}}$ for all $j > k$, while the large $0$ above the diagonal of $B$ signifies that $B_{j, k} = 0_{\mathbb{F}}$ for all $j < k$. An $n$-by-$n$ matrix is *diagonal* precisely when it is simultaneously upper triangular and lower triangular.

### Flag Equivalence for Upper- and Lower-Triangular Matrices
Upper-triangularity of $\mathcal{M}\big(T, (v_1, \dots, v_n)\big)$ translates coordinate sparsity directly into a geometric statement about nested $T$-invariant subspaces—a *complete invariant flag* $\{0_V\} \subsetneq \operatorname{span}(v_1) \subsetneq \operatorname{span}(v_1, v_2) \subsetneq \cdots \subsetneq \operatorname{span}(v_1, \dots, v_n) = V$:
$$
\begin{align}
& \textbf{Theorem: Equivalent Flag Conditions for Upper-Triangular Matrices} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional vector space over } \mathbb{F} \text{ with } n := \dim V \ge 1\text{, let } T \in \mathcal{L}(V)\text{,} \\[2mm]
& \quad \text{and let } v_1, \dots, v_n \text{ be a basis of } V. \text{ Then the following three conditions are equivalent:} \\[3.5mm]
& \qquad \text{(a) The matrix } \mathcal{M}\big(T, (v_1, \dots, v_n)\big) \text{ is upper triangular.} \\[2mm]
& \qquad \text{(b) } \operatorname{span}(v_1, \dots, v_k) \text{ is invariant under } T \text{ for every } k \in \{1, \dots, n\}. \\[2mm]
& \qquad \text{(c) } T v_k \in \operatorname{span}(v_1, \dots, v_k) \text{ for every } k \in \{1, \dots, n\}.
\end{align}
$$
(see [[Proof of Equivalent Flag Conditions for Upper-Triangular Matrices]])

```easy-tikz
title $\text{Nested } T\text{-Invariant Flag Mapped onto Upper-Triangular Matrix Sparsity}$
xlabel $x_1$
ylabel $x_2$
show x from 0.0 to 12.5 and y from 0.0 to 6.8
axes on the edges
equal scale
size 12 x 8
draw a segment from (0.6, 5.4) to (4.8, 5.4) in teal, very thick
draw a segment from (0.6, 3.8) to (4.8, 3.8) in green, very thick
draw a segment from (0.6, 2.2) to (4.8, 2.2) in orange, very thick
draw a segment from (0.6, 0.7) to (4.8, 0.7) in purple, very thick
mark (0.6, 5.4), in teal, large
mark (0.6, 3.8), in green, large
mark (0.6, 2.2), in orange, large
mark (0.6, 0.7), in purple, large
write "$V_1 = \\operatorname{span}(v_1)$" at (2.7, 5.75) in teal, above
write "$V_2 = \\operatorname{span}(v_1, v_2)$" at (2.7, 4.15) in green, above
write "$V_k = \\operatorname{span}(v_1, \\dots, v_k)$" at (2.7, 2.55) in orange, above
write "$V_n = \\operatorname{span}(v_1, \\dots, v_n)$" at (2.7, 1.05) in purple, above
draw an arrow from (2.7, 5.3) to (2.7, 4.55) in teal, dashed
draw an arrow from (2.7, 3.7) to (2.7, 2.95) in green, dashed
draw an arrow from (2.7, 2.1) to (2.7, 1.45) in orange, dashed
write "$\\subsetneq$" at (2.3, 4.9) in black, left
write "$\\subsetneq$" at (2.3, 3.3) in black, left
write "$\\subsetneq$" at (2.3, 1.75) in black, left
draw a segment from (6.6, 0.8) to (6.6, 5.8) in black, very thick
draw a segment from (6.6, 5.8) to (6.95, 5.8) in black, very thick
draw a segment from (6.6, 0.8) to (6.95, 0.8) in black, very thick
draw a segment from (11.6, 0.8) to (11.6, 5.8) in black, very thick
draw a segment from (11.25, 5.8) to (11.6, 5.8) in black, very thick
draw a segment from (11.25, 0.8) to (11.6, 0.8) in black, very thick
draw a segment from (7.2, 5.3) to (11.1, 1.4) in red, dashed
draw a segment from (7.2, 5.5) to (7.9, 5.5) in teal, very thick
draw a segment from (7.9, 5.5) to (7.9, 4.8) in teal, very thick
draw a segment from (7.2, 4.8) to (7.9, 4.8) in teal, very thick
draw a segment from (7.2, 5.5) to (7.2, 4.8) in teal, very thick
draw a segment from (7.2, 5.6) to (8.8, 5.6) in green, thick
draw a segment from (8.8, 5.6) to (8.8, 3.9) in green, thick
draw a segment from (7.2, 3.9) to (8.8, 3.9) in green, thick
draw a segment from (7.2, 5.6) to (7.2, 3.9) in green, thick
draw a segment from (7.2, 5.7) to (9.8, 5.7) in orange, thick
draw a segment from (9.8, 5.7) to (9.8, 2.9) in orange, thick
draw a segment from (7.2, 2.9) to (9.8, 2.9) in orange, thick
draw a segment from (7.2, 5.7) to (7.2, 2.9) in orange, thick
write "$\\lambda_1$" at (7.55, 5.0) in teal, above
write "$\\lambda_2$" at (8.45, 4.1) in green, above
write "$\\lambda_k$" at (9.45, 3.1) in orange, above
write "$\\lambda_n$" at (10.85, 1.4) in purple, above
write "$\\mathbf{0}$" at (8.2, 2.0) in red, above
write "$Tv_k \\in V_k$" at (9.1, 6.05) in orange, above
write "$\\mathcal{M}(T) =$" at (5.3, 3.3) in black, left
```

Reversing the nesting direction—requiring the trailing spans $\operatorname{span}(v_k, \dots, v_n)$ rather than the leading spans $\operatorname{span}(v_1, \dots, v_k)$ to be $T$-invariant—produces an exact dual characterization of lower-triangular matrices:
$$
\begin{align}
& \textbf{Proposition: Equivalent Flag Conditions for Lower-Triangular Matrices} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional vector space over } \mathbb{F} \text{ with } n := \dim V \ge 1\text{, let } T \in \mathcal{L}(V)\text{,} \\[2mm]
& \quad \text{and let } v_1, \dots, v_n \text{ be a basis of } V. \text{ Then the following three conditions are equivalent:} \\[3.5mm]
& \qquad \text{(a) The matrix } \mathcal{M}\big(T, (v_1, \dots, v_n)\big) \text{ is lower triangular.} \\[2mm]
& \qquad \text{(b) } \operatorname{span}(v_k, \dots, v_n) \text{ is invariant under } T \text{ for every } k \in \{1, \dots, n\}. \\[2mm]
& \qquad \text{(c) } T v_k \in \operatorname{span}(v_k, \dots, v_n) \text{ for every } k \in \{1, \dots, n\}.
\end{align}
$$
(see [[Proof of Equivalent Flag Conditions for Lower-Triangular Matrices]])

>[!info]+ Remark: Basis-Reversal Duality Between Upper and Lower Triangularity
>Condition (b) of *Theorem: Equivalent Flag Conditions for Upper-Triangular Matrices* and condition (b) of *Proposition: Equivalent Flag Conditions for Lower-Triangular Matrices* are linked by reversing the order of the basis vectors: $\mathcal{M}\big(T, (v_1, \dots, v_n)\big)$ is lower triangular if and only if $\mathcal{M}\big(T, (v_n, \dots, v_1)\big)$ is upper triangular, because $\operatorname{span}(v_k, \dots, v_n) = \operatorname{span}(v_n, \dots, v_k)$ for every $k \in \{1, \dots, n\}$.

---
# Polynomials and Eigenvalues of Upper-Triangular Operators

### Annihilating Polynomial and Diagonal Spectrum Readout
When $T \in \mathcal{L}(V)$ admits an upper-triangular matrix with main diagonal entries $\lambda_1, \dots, \lambda_n$, applying the product $(T - \lambda_1 I_V)\cdots(T - \lambda_k I_V)$ strips away the first $k$ basis directions inductively until the entire operator vanishes on $V$:
$$
\begin{align}
& \textbf{Proposition: Annihilating Polynomial of an Upper-Triangular Operator} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional vector space over } \mathbb{F} \text{ with } n := \dim V \ge 1\text{, and let } T \in \mathcal{L}(V). \\[2mm]
& \quad \text{Suppose } V \text{ has a basis } v_1, \dots, v_n \text{ with respect to which } \mathcal{M}\big(T, (v_1, \dots, v_n)\big) \text{ is upper triangular} \\[2mm]
& \quad \text{with main diagonal entries } \lambda_1, \dots, \lambda_n \in \mathbb{F}. \text{ Then:} \\[3.5mm]
& \qquad \qquad (T - \lambda_1 I_V)(T - \lambda_2 I_V)\cdots(T - \lambda_n I_V) = 0_{\mathcal{L}(V)}.
\end{align}
$$
(see [[Proof of Annihilating Polynomial of an Upper-Triangular Operator]])

As noted in *Remark: Abel–Ruffini Obstruction to Exact Algebraic Eigenvalue Formulas* in [[Chapter 2 - The Minimal Polynomial]], no general algebraic formula computes the eigenvalues of an arbitrary $n$-by-$n$ matrix when $n \ge 5$. Whenever a basis is found in which $\mathcal{M}(T)$ is upper triangular, however, combining *Proposition: Annihilating Polynomial of an Upper-Triangular Operator* with dimension counting on the nested flag $\operatorname{span}(v_1, \dots, v_k)$ identifies the entire spectrum $\sigma(T)$ immediately as the set of diagonal entries:
$$
\begin{align}
& \textbf{Theorem: Determination of Eigenvalues from an Upper-Triangular Matrix} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional vector space over } \mathbb{F} \text{ with } n := \dim V \ge 1\text{, and let } T \in \mathcal{L}(V). \\[2mm]
& \quad \text{Suppose } V \text{ has a basis } v_1, \dots, v_n \text{ with respect to which } \mathcal{M}\big(T, (v_1, \dots, v_n)\big) \text{ is upper triangular} \\[2mm]
& \quad \text{with main diagonal entries } \lambda_1, \dots, \lambda_n \in \mathbb{F}. \text{ Then:} \\[3.5mm]
& \qquad \qquad \sigma(T) = \{\lambda_1, \lambda_2, \dots, \lambda_n\}.
\end{align}
$$
(see [[Proof of Determination of Eigenvalues from an Upper-Triangular Matrix]])

By *Remark: Basis-Reversal Duality Between Upper and Lower Triangularity*, the exact same conclusion holds for lower-triangular representations: if $\mathcal{M}\big(T, (v_1, \dots, v_n)\big)$ is lower triangular with diagonal entries $\mu_1, \dots, \mu_n$, then $\mathcal{M}\big(T, (v_n, \dots, v_1)\big)$ is upper triangular with diagonal entries $\mu_n, \dots, \mu_1$, so $\sigma(T) = \{\mu_1, \dots, \mu_n\}$.

>[!warning]+ Warning: Three Traps Involving Row-Echelon Form, Basis Eigenvectors, and Non-Triangular Diagonals
>Misinterpreting *Theorem: Determination of Eigenvalues from an Upper-Triangular Matrix* produces three classic errors:
>1. **Row-Echelon Reduction Destroys Eigenvalues:** Gaussian elimination reduces any square matrix $B \in \mathbb{F}^{n, n}$ to an upper-triangular *row-echelon* matrix $R = E B$ via left multiplication by an invertible matrix $E$ encoding elementary row operations. Left multiplication $B \mapsto E B$ replaces the operator $T$ by a different operator $S \circ T$, whereas changing bases transforms $B \mapsto C^{-1} B C$ by *Theorem: Change-of-Basis Formula* in [[Chapter 4 - Invertibility and Isomorphisms]]. For instance, $B := \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ represents $T(x, y) := (y, x)$ on $\mathbb{R}^2$ with $\sigma(T) = \{1, -1\}$, whereas swapping rows gives the upper-triangular row-echelon form $I_2 = \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}$ with diagonal entries $1, 1$.
>2. **Basis Vectors $v_2, \dots, v_n$ Need Not Be Eigenvectors:** When $\mathcal{M}\big(T, (v_1, \dots, v_n)\big)$ is upper triangular, $Tv_1 = \lambda_1 v_1$ forces $v_1$ to be an eigenvector for $\lambda_1$, yet $v_k$ ($k \ge 2$) is an eigenvector of $T$ if and only if all strictly off-diagonal entries $A_{1, k}, \dots, A_{k-1, k}$ in column $k$ vanish. For $T(x, y) := (2x + y, 2y)$ on $\mathbb{F}^2$, the standard-basis matrix $\begin{pmatrix} 2 & 1 \\ 0 & 2 \end{pmatrix}$ is upper triangular, yet $T(0, 1) = (1, 2) \notin \operatorname{span}\big((0, 1)\big)$.
>3. **Diagonal Entries Fail Without Triangularity:** Without the upper- or lower-triangularity hypothesis, diagonal entries convey no spectral or invertibility information whatsoever:
>   - *Zero Diagonal Yet Invertible:* The coordinate-swap operator $T(x, y) := (y, x)$ on $\mathbb{F}^2$ has standard-basis matrix $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ with all main diagonal entries equal to $0_{\mathbb{F}}$, yet $T^2 = I_{\mathbb{F}^2}$ shows $T$ is invertible ($0_{\mathbb{F}} \notin \sigma(T)$).
>   - *Nonzero Diagonal Yet Non-Invertible:* The rank-one operator $S(x, y) := (x + y, x + y)$ on $\mathbb{F}^2$ has standard-basis matrix $\begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$ with all main diagonal entries equal to $1_{\mathbb{F}}$, yet $S(1, -1) = (0, 0)$ shows $S$ is not invertible ($0_{\mathbb{F}} \in \sigma(S)$).

```easy-tikz
title $\text{Similarity Conjugation } C^{-1}BC \text{ (Preserves } \sigma(T)\text{) vs. Row-Echelon Reduction } EB \text{ (Alters } \sigma(T)\text{)}$
xlabel $x_1$
ylabel $x_2$
show x from 0.0 to 12.5 and y from 0.0 to 6.6
axes on the edges
equal scale
size 12 x 8
draw an arrow from (2.8, 3.6) to (6.2, 5.2) in teal, very thick
draw an arrow from (2.8, 2.8) to (6.2, 1.2) in red, very thick
mark (2.1, 3.2), in black, large
mark (7.2, 5.4), in teal, large
mark (7.2, 1.0), in red, large
write "$B = \\begin{pmatrix} 0 & 1 \\\\ 1 & 0 \\end{pmatrix}$" at (1.5, 4.1) in black, above
write "$\\sigma(B) = \\{1, -1\\}$" at (1.5, 2.15) in black, below
write "$C^{-1}BC = \\begin{pmatrix} 1 & 0 \\\\ 0 & -1 \\end{pmatrix}$" at (9.6, 5.55) in teal, above
write "$\\text{Same } T \\text{ in basis } ((1,1), (1,-1))$" at (9.6, 4.75) in teal, below
write "$EB = \\begin{pmatrix} 1 & 0 \\\\ 0 & 1 \\end{pmatrix}$" at (9.6, 1.2) in red, above
write "$\\text{New operator } E\\circ T \\text{ with } \\sigma = \\{1\\}$" at (9.6, 0.45) in red, below
write "$\\text{Similarity (Basis Change)}$" at (4.4, 4.85) in teal, above
write "$\\text{Row Swap } E$" at (4.4, 1.55) in red, below
```

---
# Minimal-Polynomial Splitting, Complex Triangularizability, and Flags

### Minimal-Polynomial Splitting Criterion for Upper-Triangularizability
Over $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$, an operator $T \in \mathcal{L}(V)$ need not possess an upper-triangular matrix in *any* basis when $\mathbb{F} = \mathbb{R}$. *Proposition: Annihilating Polynomial of an Upper-Triangular Operator* together with *Theorem: Divisibility Characterization of Annihilating Polynomials* in [[Chapter 2 - The Minimal Polynomial]] already reveals the obstruction: any upper-triangularizable operator must have its minimal polynomial $p_T$ divide a product of degree-one polynomials $(z - \alpha_1)\cdots(z - \alpha_n)$ over $\mathbb{F}$, forcing $p_T$ itself to split completely into linear factors over $\mathbb{F}$. Remarkably, this necessary algebraic condition is also sufficient:
$$
\begin{align}
& \textbf{Theorem: Minimal-Polynomial Splitting Criterion for Upper-Triangularizability} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional vector space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\} \text{ and let } T \in \mathcal{L}(V). \\[3.5mm]
& \quad \text{Then } T \text{ has an upper-triangular matrix with respect to some basis of } V \text{ if and only if} \\[2mm]
& \quad \text{the minimal polynomial } p_T \in \mathcal{P}(\mathbb{F}) \text{ splits completely into linear factors over } \mathbb{F}\text{;} \\[2mm]
& \quad \text{that is, either } \dim V = 0 \text{ (so } p_T = 1_{\mathbb{F}}\text{) or there exist scalars } \lambda_1, \dots, \lambda_m \in \mathbb{F} \text{ (with } m := \deg p_T \ge 1\text{)} \\[2mm]
& \quad \text{such that:} \\[3.5mm]
& \qquad \qquad p_T(z) = (z - \lambda_1)(z - \lambda_2)\cdots(z - \lambda_m) \qquad \text{for all } z \in \mathbb{F}.
\end{align}
$$
(see [[Proof of Minimal-Polynomial Splitting Criterion for Upper-Triangularizability]])

>[!danger]+ Intuition: Inductively Peeling Off One Linear Factor via $\operatorname{range}(T - \lambda_m I_V)$
>In the sufficiency proof of *Theorem: Minimal-Polynomial Splitting Criterion for Upper-Triangularizability*, writing $p_T(z) = (z - \lambda_1)\cdots(z - \lambda_m)$ and setting $U := \operatorname{range}(T - \lambda_m I_V)$ guarantees two properties simultaneously: first, $U$ is $T$-invariant and $(T|_U - \lambda_1 I_U)\cdots(T|_U - \lambda_{m-1} I_U) = 0_{\mathcal{L}(U)}$, allowing induction on $m$ to triangularize $T|_U$ on a basis $u_1, \dots, u_M$ of $U$; second, for every extension vector $v_k$ completing $u_1, \dots, u_M$ to a basis of $V$, the vector $(T - \lambda_m I_V)v_k$ lands inside $U$, placing $Tv_k = (T - \lambda_m I_V)v_k + \lambda_m v_k$ inside $\operatorname{span}(u_1, \dots, u_M, v_1, \dots, v_k)$.

### Complex Triangularizability, Matrix Similarity, and Complete Flags
Over $\mathbb{C}$, *Theorem: Unique Linear Factorization of Complex Polynomials* in [[Chapter 1 - Polynomials and Factorization]] guarantees that every monic polynomial of positive degree splits completely into linear factors. Combining that factorization with *Theorem: Minimal-Polynomial Splitting Criterion for Upper-Triangularizability* and *Remark: Basis-Reversal Duality Between Upper and Lower Triangularity* yields one of the cornerstones of finite-dimensional operator theory:
$$
\begin{align}
& \textbf{Theorem: Complex Upper- and Lower-Triangularizability} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional vector space over } \mathbb{C} \text{ and let } T \in \mathcal{L}(V). \text{ Then:} \\[3.5mm]
& \qquad \text{1. There exists a basis of } V \text{ with respect to which } \mathcal{M}(T) \text{ is upper triangular.} \\[2mm]
& \qquad \text{2. There exists a basis of } V \text{ with respect to which } \mathcal{M}(T) \text{ is lower triangular.}
\end{align}
$$
(see [[Proof of Complex Upper- and Lower-Triangularizability]])

Translating *Theorem: Complex Upper- and Lower-Triangularizability* to operators on $\mathbb{C}^n$ via *Theorem: Change-of-Basis Formula* in [[Chapter 4 - Invertibility and Isomorphisms]] proves that every complex square matrix is similar to an upper-triangular (and to a lower-triangular) matrix:
$$
\begin{align}
& \textbf{Corollary: Matrix Similarity to an Upper-Triangular Matrix over C} \\[5mm]
& \quad \text{Let } n \ge 1 \text{ be a positive integer and let } B \in \mathbb{C}^{n, n} \text{ be a square matrix with complex entries.} \\[3.5mm]
& \quad \text{Then there exists an invertible matrix } A \in \mathbb{C}^{n, n} \text{ such that } A^{-1} B A \text{ is upper triangular} \\[2mm]
& \quad \text{(and likewise an invertible matrix } \widetilde{A} \in \mathbb{C}^{n, n} \text{ such that } \widetilde{A}^{-1} B \widetilde{A} \text{ is lower triangular).}
\end{align}
$$
(see [[Proof of Matrix Similarity to an Upper-Triangular Matrix over C]])

Furthermore, pairing *Theorem: Complex Upper- and Lower-Triangularizability* with *Theorem: Equivalent Flag Conditions for Upper-Triangular Matrices* guarantees that complex operators admit $T$-invariant subspaces of *every* intermediate dimension from $0$ up to $\dim V$, forming a complete invariant flag:
$$
\begin{align}
& \textbf{Corollary: Existence of Complete Invariant Flags over C} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional vector space over } \mathbb{C} \text{ with } n := \dim V \ge 1 \text{ and let } T \in \mathcal{L}(V). \text{ Then:} \\[3.5mm]
& \qquad \text{1. For every integer } k \in \{1, \dots, n\}\text{, } V \text{ contains a } T\text{-invariant subspace } U_k \text{ with } \dim U_k = k. \\[2mm]
& \qquad \text{2. There exists a nested chain of } T\text{-invariant subspaces} \\[3.5mm]
& \qquad \qquad \{0_V\} = U_0 \subsetneq U_1 \subsetneq U_2 \subsetneq \cdots \subsetneq U_n = V \qquad \text{with } \dim U_k = k \text{ for every } k \in \{0, 1, \dots, n\}.
\end{align}
$$
(see [[Proof of Existence of Complete Invariant Flags over C]])

>[!info]+ Remark: Real-Field Obstructions, Quadratic Equations, and Triangular Squares
>Over $\mathbb{R}$, three subtle phenomena distinguish real operators from complex operators:
>1. **Quadratic Annihilators Block Real Triangularizability:** Suppose $T \in \mathcal{L}(V)$ on finite-dimensional $V$ admits a nonzero vector $v \in V \setminus \{0_V\}$ satisfying $T^2 v + 2Tv = -2v$. Then the two-dimensional Krylov subspace $W := \operatorname{span}(v, Tv)$ is $T$-invariant (because $T(Tv) = -2v - 2Tv \in W$, and $v, Tv$ are linearly independent since $z^2 + 2z + 2$ has discriminant $-4 < 0$ and no real zeros) with $p_{T|_W}(z) = z^2 + 2z + 2 = (z + 1)^2 + 1$. Since $p_{T|_W} \mid p_T$ by *Proposition: Minimal Polynomial Divisibility for Restrictions and Quotients* in [[Chapter 2 - The Minimal Polynomial]], $p_T$ contains the irreducible quadratic factor $z^2 + 2z + 2$ over $\mathbb{R}$ and hence cannot split over $\mathbb{R}$; thus *Theorem: Minimal-Polynomial Splitting Criterion for Upper-Triangularizability* forbids $T$ from having an upper-triangular matrix over $\mathbb{R}$. Over $\mathbb{C}$, by contrast, $z^2 + 2z + 2 = \big(z - (-1 + i)\big)\big(z - (-1 - i)\big)$ factors completely, so at least one of $-1 + i$ or $-1 - i$ must belong to $\sigma(T)$ and hence appear on the diagonal of every upper-triangular matrix of $T$.
>2. **Upper-Triangularity of $T^2$ Does Not Imply Upper-Triangularity of $T$ Over $\mathbb{R}$:** Consider the $90^\circ$ rotation $R \in \mathcal{L}(\mathbb{R}^2)$ given by $R(x, y) := (-y, x)$. Then $R^2 = -I_{\mathbb{R}^2}$ has an upper-triangular (diagonal) matrix $\begin{pmatrix} -1 & 0 \\ 0 & -1 \end{pmatrix}$ in every basis of $\mathbb{R}^2$, whereas $p_R(z) = z^2 + 1$ does not split over $\mathbb{R}$, so $R$ has no upper-triangular matrix in any basis of $\mathbb{R}^2$.

---
# Algebra Closure, Subspace Inheritance, Duality, and Local Minimal Polynomials

### Subalgebra and Inverse Closure of Upper-Triangular Matrices
Upper-triangular matrices of fixed size $n \times n$ are closed under scalar multiplication, addition, multiplication, and (when invertible) inversion, and every operation acts *independently* on the main diagonal entries—making the diagonal a scalar-wise homomorphism:
$$
\begin{align}
& \textbf{Proposition: Subalgebra and Inverse Closure of Upper-Triangular Matrices} \\[5mm]
& \quad \text{1. \textit{Matrix Subalgebra Closure:}} \quad \text{Let } n \ge 1\text{, let } A, B \in \mathbb{F}^{n, n} \text{ be upper-triangular matrices with main diagonal} \\[2mm]
& \qquad \text{entries } \alpha_1, \dots, \alpha_n \in \mathbb{F} \text{ and } \beta_1, \dots, \beta_n \in \mathbb{F}\text{, respectively, and let } c \in \mathbb{F}. \text{ Then:} \\[2mm]
& \qquad \text{(a) } cA \text{ is upper triangular with main diagonal entries } c\alpha_1, \dots, c\alpha_n. \\[2mm]
& \qquad \text{(b) } A + B \text{ is upper triangular with main diagonal entries } \alpha_1 + \beta_1, \dots, \alpha_n + \beta_n. \\[2mm]
& \qquad \text{(c) } AB \text{ is upper triangular with main diagonal entries } \alpha_1 \beta_1, \dots, \alpha_n \beta_n. \\[3.5mm]
& \quad \text{2. \textit{Operator and Matrix Inverse Closure:}} \quad \text{Suppose } V \text{ is finite-dimensional with basis } v_1, \dots, v_n \text{ (}n \ge 1\text{),} \\[2mm]
& \qquad \text{and } T \in \mathcal{L}(V) \text{ is invertible such that } \mathcal{M}\big(T, (v_1, \dots, v_n)\big) \text{ is upper triangular with main diagonal entries} \\[2mm]
& \qquad \lambda_1, \dots, \lambda_n \in \mathbb{F}. \text{ Then } \lambda_k \neq 0_{\mathbb{F}} \text{ for all } k \in \{1, \dots, n\}\text{, and } \mathcal{M}\big(T^{-1}, (v_1, \dots, v_n)\big) \text{ is also} \\[2mm]
& \qquad \text{upper triangular with main diagonal entries } \lambda_1^{-1}, \dots, \lambda_n^{-1}.
\end{align}
$$
(see [[Proof of Subalgebra and Inverse Closure of Upper-Triangular Matrices]])

>[!info]+ Remark: Foundation for Simultaneous Triangularization
>Part 1 of *Proposition: Subalgebra and Inverse Closure of Upper-Triangular Matrices* shows that the set of $n$-by-$n$ upper-triangular matrices forms a subalgebra of $\mathbb{F}^{n, n}$ on which each diagonal projection $A \mapsto A_{k, k}$ respects linear combinations and matrix products. When two operators $S, T \in \mathcal{L}(V)$ commute ($ST = TS$), this subalgebra structure will be used in Chapter 5 to control common upper-triangularizations and eigenvalue sums/products.

### Inheritance, Quotient Lifting, and Duality of Upper-Triangularizability
Because upper-triangularizability is governed by complete splitting of the minimal polynomial (*Theorem: Minimal-Polynomial Splitting Criterion for Upper-Triangularizability*), the divisibility laws $p_{T|_U} \mid p_T$, $p_{T/U} \mid p_T$, $p_T \mid p_{T|_U} p_{T/U}$, and $p_{T'} = p_T$ from [[Chapter 2 - The Minimal Polynomial]]—together with direct basis lifting from [[Chapter 5 - Products and Quotients of Vector Spaces]]—imply that upper-triangularizability passes freely to invariant restrictions, quotient operators, extensions, and dual operators:
$$
\begin{align}
& \textbf{Theorem: Inheritance, Quotient Lifting, and Duality of Upper-Triangularizability} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional vector space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\} \text{ and let } T \in \mathcal{L}(V). \text{ Then:} \\[3.5mm]
& \qquad \text{1. \textit{Restriction and Quotient Inheritance:}} \quad \text{If } T \text{ has an upper-triangular matrix with respect to some basis of } V \\[2mm]
& \qquad \quad \text{and } U \text{ is a } T\text{-invariant subspace of } V\text{, then } T|_U \in \mathcal{L}(U) \text{ has an upper-triangular matrix with respect to} \\[2mm]
& \qquad \quad \text{some basis of } U\text{, and } T/U \in \mathcal{L}(V/U) \text{ has an upper-triangular matrix with respect to some basis of } V/U. \\[2mm]
& \qquad \text{2. \textit{Extension from Subspace and Quotient:}} \quad \text{Conversely, if } U \text{ is a } T\text{-invariant subspace of } V \text{ such that } T|_U \\[2mm]
& \qquad \quad \text{has an upper-triangular matrix with respect to some basis of } U \text{ and } T/U \text{ has an upper-triangular matrix} \\[2mm]
& \qquad \quad \text{with respect to some basis of } V/U\text{, then } T \text{ has an upper-triangular matrix with respect to some basis of } V. \\[2mm]
& \qquad \text{3. \textit{Duality Equivalence:}} \quad T \text{ has an upper-triangular matrix with respect to some basis of } V \text{ if and only if} \\[2mm]
& \qquad \quad \text{the dual operator } T' \in \mathcal{L}(V') \text{ has an upper-triangular matrix with respect to some basis of } V'.
\end{align}
$$
(see [[Proof of Inheritance, Quotient Lifting, and Duality of Upper-Triangularizability]])

### Local Minimal Polynomials at a Vector
Whereas the global minimal polynomial $p_T$ annihilates $T$ across the entire space $V$, restricting attention to the Krylov orbit $\{v, Tv, T^2 v, \dots\}$ of a single vector $v \in V$ defines a *local minimal polynomial* $p_v$ that always divides $p_T$:
$$
\begin{align}
& \textbf{Definition: Local Minimal Polynomial at a Vector} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional vector space over } \mathbb{F}\text{, let } T \in \mathcal{L}(V)\text{, and let } v \in V. \\[3.5mm]
& \quad \text{A monic polynomial } p_v \in \mathcal{P}(\mathbb{F}) \text{ of smallest degree satisfying } p_v(T)v = 0_V \\[2mm]
& \quad \text{is called the \textit{local minimal polynomial} of } T \text{ at } v.
\end{align}
$$

Just like the global minimal polynomial $p_T$, the local minimal polynomial $p_v$ exists, is unique, characterizes all polynomials annihilating $v$ under $T$, and divides $p_T$:
$$
\begin{align}
& \textbf{Proposition: Existence, Uniqueness, and Divisibility of Local Minimal Polynomials} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional vector space over } \mathbb{F} \text{ with } n := \dim V \ge 0\text{, let } T \in \mathcal{L}(V)\text{, and let } v \in V. \text{ Then:} \\[3.5mm]
& \qquad \text{1. There exists a unique monic polynomial } p_v \in \mathcal{P}(\mathbb{F}) \text{ of smallest degree such that } p_v(T)v = 0_V\text{,} \\[2mm]
& \qquad \quad \text{and } \deg p_v \le n \text{ (with } p_{0_V} = 1_{\mathbb{F}}\text{).} \\[2mm]
& \qquad \text{2. For every polynomial } q \in \mathcal{P}(\mathbb{F})\text{, } q(T)v = 0_V \text{ if and only if } p_v \text{ divides } q \text{ in } \mathcal{P}(\mathbb{F}). \\[2mm]
& \qquad \text{3. In particular, the minimal polynomial } p_T \text{ is a polynomial multiple of } p_v \text{ (that is, } p_v \mid p_T \text{ in } \mathcal{P}(\mathbb{F})\text{).}
\end{align}
$$
(see [[Proof of Existence, Uniqueness, and Divisibility of Local Minimal Polynomials]])

---
# Worked Examples Across Physics, Engineering, Biology, and Finance

>[!example]- Example: Second-Order Differential Operator on Cubic Polynomials (Physics — Wave Mechanics)
>In one-dimensional wave and transport mechanics, the linear differential operator $T \in \mathcal{L}\big(\mathcal{P}_3(\mathbb{R})\big)$ acting on univariate cubic polynomials $p \in \mathcal{P}_3(\mathbb{R})$ is defined by:
>$$
>\begin{gather}
>T(p) := 2p'' - 3p' + 5p, \tag{2}
>\end{gather}
>$$
>where $p'$ and $p''$ denote the first and second ordinary derivatives of $p$. Compute $\mathcal{M}(T)$ in the standard monomial basis $(1, x, x^2, x^3)$, verify *Theorem: Equivalent Flag Conditions for Upper-Triangular Matrices*, determine $\sigma(T)$ and $p_T$, and test whether the basis monomials are eigenvectors of $T$.
>
>**Step 1 (Construct $\mathcal{M}(T)$ in the Standard Monomial Basis):**
>Evaluating step 2 on each vector of the ordered basis $(1, x, x^2, x^3)$ of $\mathcal{P}_3(\mathbb{R})$ yields:
>$$
>\begin{align}
>T(1) &= 5 \cdot 1, \tag{3} \\[1.5mm]
>T(x) &= -3 \cdot 1 + 5x, \tag{4} \\[1.5mm]
>T(x^2) &= 4 \cdot 1 - 6x + 5x^2, \tag{5} \\[1.5mm]
>T(x^3) &= 12x - 9x^2 + 5x^3. \tag{6}
>\end{align}
>$$
>Recording the coordinate vectors from steps 3 through 6 as columns produces the $4$-by-$4$ upper-triangular matrix:
>$$
>\begin{gather}
>\mathcal{M}\big(T, (1, x, x^2, x^3)\big) = \begin{pmatrix} 5 & -3 & 4 & 0 \\ 0 & 5 & -6 & 12 \\ 0 & 0 & 5 & -9 \\ 0 & 0 & 0 & 5 \end{pmatrix}. \tag{7}
>\end{gather}
>$$
>
>**Step 2 (Verify the Invariant Degree Flag and Read Off $\sigma(T)$):**
>By steps 3 through 6, $T(x^k) \in \operatorname{span}(1, \dots, x^k) = \mathcal{P}_k(\mathbb{R})$ for each $k \in \{0, 1, 2, 3\}$, so the degree subspaces $\mathcal{P}_0(\mathbb{R}) \subsetneq \mathcal{P}_1(\mathbb{R}) \subsetneq \mathcal{P}_2(\mathbb{R}) \subsetneq \mathcal{P}_3(\mathbb{R})$ form a complete $T$-invariant flag in accordance with *Theorem: Equivalent Flag Conditions for Upper-Triangular Matrices*. Applying *Theorem: Determination of Eigenvalues from an Upper-Triangular Matrix* to step 7 immediately gives:
>$$
>\begin{gather}
>\sigma(T) = \{5\}. \tag{8}
>\end{gather}
>$$
>Notice that the constant polynomial $1$ is an eigenvector for $\lambda = 5$, whereas $x$, $x^2$, and $x^3$ are *not* eigenvectors of $T$ because columns $2$, $3$, and $4$ of step 7 contain nonzero off-diagonal entries.
>
>**Step 3 (Verify the Annihilating Polynomial and Minimal Polynomial $p_T$):**
>By *Proposition: Annihilating Polynomial of an Upper-Triangular Operator* applied to step 7, $(T - 5I_{\mathcal{P}_3(\mathbb{R})})^4 = 0_{\mathcal{L}(\mathcal{P}_3(\mathbb{R}))}$, so $p_T(z)$ divides $(z - 5)^4$ by *Theorem: Divisibility Characterization of Annihilating Polynomials* in [[Chapter 2 - The Minimal Polynomial]]. Because $T - 5I_{\mathcal{P}_3(\mathbb{R})} = 2D^2 - 3D$ (where $Dp := p'$ satisfies $D^4 = 0$ on $\mathcal{P}_3(\mathbb{R})$), expanding $(2D^2 - 3D)^3$ gives $-27 D^3$ plus terms involving $D^4, D^5, D^6$ that vanish on $\mathcal{P}_3(\mathbb{R})$. Applying this to $x^3$ gives:
>$$
>\begin{gather}
>(T - 5I_{\mathcal{P}_3(\mathbb{R})})^3(x^3) = -27 D^3(x^3) = -27(6) = -162 \neq 0. \tag{9}
>\end{gather}
>$$
>By step 9 and unique factorization in $\mathcal{P}(\mathbb{R})$ ([[Chapter 1 - Polynomials and Factorization]]), $p_T(z) = (z - 5)^4$, which splits completely over $\mathbb{R}$ as required by *Theorem: Minimal-Polynomial Splitting Criterion for Upper-Triangularizability*.

>[!example]- Example: Three-Stage Unidirectional Cascaded Stirred-Tank Reactor Network (Chemical Engineering)
>In a chemical plant, three continuously stirred tank reactors (CSTRs) operate in a unidirectional forward cascade without recycle. Across one discrete sampling interval, solute concentration deviations $(c_1, c_2, c_3) \in \mathbb{R}^3$ evolve under the linear operator $T \in \mathcal{L}(\mathbb{R}^3)$ given by:
>$$
>\begin{gather}
>T(c_1, c_2, c_3) := \left(\frac{1}{2} c_1,\; \frac{1}{4} c_1 + \frac{1}{3} c_2,\; \frac{1}{5} c_2 + \frac{1}{4} c_3\right). \tag{10}
>\end{gather}
>$$
>Express $\mathcal{M}(T)$ in the standard basis $(e_1, e_2, e_3)$ and in the reversed downstream-to-upstream basis $(e_3, e_2, e_1)$, extract $\sigma(T)$ and $p_T$, and compute the local minimal polynomials $p_{e_3}$ and $p_{e_2}$.
>
>**Step 1 (Lower-Triangular Representation and Downstream Flag):**
>Evaluating step 10 on $(e_1, e_2, e_3)$ gives $Te_1 = (\frac{1}{2}, \frac{1}{4}, 0)$, $Te_2 = (0, \frac{1}{3}, \frac{1}{5})$, and $Te_3 = (0, 0, \frac{1}{4})$, so:
>$$
>\begin{gather}
>\mathcal{M}\big(T, (e_1, e_2, e_3)\big) = \begin{pmatrix} \frac{1}{2} & 0 & 0 \\ \frac{1}{4} & \frac{1}{3} & 0 \\ 0 & \frac{1}{5} & \frac{1}{4} \end{pmatrix}. \tag{11}
>\end{gather}
>$$
>Step 11 is lower triangular, reflecting the physical fact that the downstream sub-cascades $\operatorname{span}(e_3)$ and $\operatorname{span}(e_2, e_3)$ are $T$-invariant because upstream tanks never receive backflow from downstream tanks (*Proposition: Equivalent Flag Conditions for Lower-Triangular Matrices*).
>
>**Step 2 (Basis Reversal to Upper-Triangular Form and Spectrum Readout):**
>Reordering the basis to $(e_3, e_2, e_1)$ puts $Te_3 = \frac{1}{4} e_3$, $Te_2 = \frac{1}{5} e_3 + \frac{1}{3} e_2$, and $Te_1 = \frac{1}{4} e_2 + \frac{1}{2} e_1$ into upper-triangular form (*Remark: Basis-Reversal Duality Between Upper and Lower Triangularity*):
>$$
>\begin{gather}
>\mathcal{M}\big(T, (e_3, e_2, e_1)\big) = \begin{pmatrix} \frac{1}{4} & \frac{1}{5} & 0 \\ 0 & \frac{1}{3} & \frac{1}{4} \\ 0 & 0 & \frac{1}{2} \end{pmatrix}. \tag{12}
>\end{gather}
>$$
>By *Theorem: Determination of Eigenvalues from an Upper-Triangular Matrix* applied to step 12, the decay eigenvalues of the cascade are $\sigma(T) = \{\frac{1}{4}, \frac{1}{3}, \frac{1}{2}\}$. Since $T$ has three distinct eigenvalues, $\deg p_T \ge 3$ by *Theorem: Identification of Eigenvalues with Zeros of the Minimal Polynomial* and *Theorem: Degree Upper Bound on Polynomial Zeros* ([[Chapter 1 - Polynomials and Factorization]]), while $\deg p_T \le 3$ and *Proposition: Annihilating Polynomial of an Upper-Triangular Operator* force:
>$$
>\begin{gather}
>p_T(z) = \left(z - \frac{1}{4}\right)\left(z - \frac{1}{3}\right)\left(z - \frac{1}{2}\right). \tag{13}
>\end{gather}
>$$
>
>**Step 3 (Compute Local Minimal Polynomials $p_{e_3}$ and $p_{e_2}$):**
>For $v = e_3$, $(T - \frac{1}{4}I_{\mathbb{R}^3})e_3 = 0_{\mathbb{R}^3}$, so $p_{e_3}(z) = z - \frac{1}{4}$. For $v = e_2$, $(T - \frac{1}{3}I_{\mathbb{R}^3})e_2 = \frac{1}{5}e_3 \neq 0_{\mathbb{R}^3}$, while $(T - \frac{1}{4}I_{\mathbb{R}^3})(T - \frac{1}{3}I_{\mathbb{R}^3})e_2 = \frac{1}{5}(T - \frac{1}{4}I_{\mathbb{R}^3})e_3 = 0_{\mathbb{R}^3}$. Because no degree-$1$ polynomial annihilates $e_2$ at $T$, *Proposition: Existence, Uniqueness, and Divisibility of Local Minimal Polynomials* gives:
>$$
>\begin{gather}
>p_{e_2}(z) = \left(z - \frac{1}{4}\right)\left(z - \frac{1}{3}\right), \tag{14}
>\end{gather}
>$$
>confirming $p_{e_3} \mid p_{e_2} \mid p_T$ in step 13 and step 14.

>[!example]- Example: Coupled Gyroscopic Quadrature and Critically Damped Pitch Mode Over $\mathbb{R}$ vs. $\mathbb{C}$ (Aerospace Engineering)
>A four-state discrete-time linearized attitude operator $T \in \mathcal{L}(\mathbb{F}^4)$ couples a scaled $90^\circ$ gyroscopic quadrature mode in the first two coordinates with a critically damped pitch-rate subsystem in the last two coordinates:
>$$
>\begin{gather}
>T(x_1, x_2, x_3, x_4) := \left(-2x_2,\; 2x_1,\; x_1 + \frac{1}{2}x_3 + x_4,\; \frac{1}{2}x_4\right). \tag{15}
>\end{gather}
>$$
>Determine $p_T$, show via *Theorem: Minimal-Polynomial Splitting Criterion for Upper-Triangularizability* and *Theorem: Inheritance, Quotient Lifting, and Duality of Upper-Triangularizability* why $T$ has no upper-triangular matrix over $\mathbb{R}$, and construct an explicit complex basis of $\mathbb{C}^4$ that upper-triangularizes $T$.
>
>**Step 1 (Compute $p_T$ via Restriction and Quotient Divisibility):**
>With respect to the standard basis $(e_1, e_2, e_3, e_4)$ of $\mathbb{F}^4$, step 15 has matrix:
>$$
>\begin{gather}
>\mathcal{M}(T) = \begin{pmatrix} 0 & -2 & 0 & 0 \\ 2 & 0 & 0 & 0 \\ 1 & 0 & \frac{1}{2} & 1 \\ 0 & 0 & 0 & \frac{1}{2} \end{pmatrix}. \tag{16}
>\end{gather}
>$$
>The subspace $U := \operatorname{span}(e_3, e_4)$ is $T$-invariant because $Te_3 = \frac{1}{2}e_3 \in U$ and $Te_4 = e_3 + \frac{1}{2}e_4 \in U$. On $U$, $(T|_U - \frac{1}{2}I_U)e_4 = e_3 \neq 0$ and $(T|_U - \frac{1}{2}I_U)^2 = 0_{\mathcal{L}(U)}$, so $p_{T|_U}(z) = (z - \frac{1}{2})^2$. On the quotient space $\mathbb{F}^4 / U$ with basis $(e_1 + U, e_2 + U)$, $(T/U)(e_1 + U) = 2e_2 + U$ and $(T/U)(e_2 + U) = -2e_1 + U$, so $(T/U)^2 + 4I_{\mathbb{F}^4/U} = 0$ and $p_{T/U}(z) = z^2 + 4$.
>
>By *Proposition: Minimal Polynomial Divisibility for Restrictions and Quotients* in [[Chapter 2 - The Minimal Polynomial]], both $(z - \frac{1}{2})^2$ and $z^2 + 4$ divide $p_T(z)$, and $p_T(z)$ divides $(z^2 + 4)(z - \frac{1}{2})^2$. Since $z^2 + 4$ has no common linear factor with $(z - \frac{1}{2})^2$ over $\mathbb{R}$ or $\mathbb{C}$, unique factorization forces:
>$$
>\begin{gather}
>p_T(z) = (z^2 + 4)\left(z - \frac{1}{2}\right)^2. \tag{17}
>\end{gather}
>$$
>
>**Step 2 (Obstruction Over $\mathbb{R}$):**
>Over $\mathbb{F} = \mathbb{R}$, the factor $z^2 + 4$ in step 17 is irreducible because $0^2 - 4(1)(4) = -16 < 0$. By *Theorem: Minimal-Polynomial Splitting Criterion for Upper-Triangularizability*, $T$ has *no* upper-triangular matrix in any basis of $\mathbb{R}^4$ (and likewise $T/U$ fails to be upper-triangularizable over $\mathbb{R}$, consistent with item 1 of *Theorem: Inheritance, Quotient Lifting, and Duality of Upper-Triangularizability*).
>
>**Step 3 (Construct an Explicit Upper-Triangularizing Basis Over $\mathbb{C}$):**
>Over $\mathbb{F} = \mathbb{C}$, step 17 splits completely as $p_T(z) = (z - 2i)(z + 2i)(z - \frac{1}{2})^2$, so *Theorem: Complex Upper- and Lower-Triangularizability* guarantees an upper-triangular basis of $\mathbb{C}^4$. Solving $(T - 2i I_{\mathbb{C}^4})(z_1, z_2, z_3, 0) = (0, 0, 0, 0)$ yields $-2z_2 = 2i z_1$ (so $z_2 = -i z_1$) and $z_1 + (\frac{1}{2} - 2i)z_3 = 0$. Setting $z_3 = -2$ gives $z_1 = 1 - 4i$ and $z_2 = -i(1 - 4i) = -4 - i$, producing an eigenvector $u_1 := (1 - 4i, -4 - i, -2, 0)$ with $Tu_1 = 2i\, u_1$. Complex-conjugating step 15 yields a second eigenvector $u_2 := (1 + 4i, -4 + i, -2, 0)$ with $Tu_2 = -2i\, u_2$. Appending $u_3 := e_3$ ($Tu_3 = \frac{1}{2}u_3$) and $u_4 := e_4$ ($Tu_4 = u_3 + \frac{1}{2}u_4$) gives a basis $(u_1, u_2, u_3, u_4)$ of $\mathbb{C}^4$ (since $u_1, u_2$ project to linearly independent eigenvectors in $\operatorname{span}(e_1, e_2)$), yielding:
>$$
>\begin{gather}
>\mathcal{M}\big(T, (u_1, u_2, u_3, u_4)\big) = \begin{pmatrix} 2i & 0 & 0 & 0 \\ 0 & -2i & 0 & 0 \\ 0 & 0 & \frac{1}{2} & 1 \\ 0 & 0 & 0 & \frac{1}{2} \end{pmatrix}. \tag{18}
>\end{gather}
>$$
>From step 18, *Theorem: Determination of Eigenvalues from an Upper-Triangular Matrix* confirms $\sigma(T) = \{2i, -2i, \frac{1}{2}\}$ over $\mathbb{C}$, while $u_4$ illustrates the warning that basis vectors beyond $u_1$ need not be eigenvectors.

>[!example]- Example: Acyclic Four-Level Trophic Biomass Cascade and Dual Sensitivity (Ecology)
>In an aquatic food web ordered from apex predators ($x_1$), secondary consumers ($x_2$), and herbivores ($x_3$) down to phytoplankton ($x_4$), single-season biomass persistence and upward trophic transfer act on biomass deviations $x = (x_1, x_2, x_3, x_4) \in \mathbb{R}^4$ via $T \in \mathcal{L}(\mathbb{R}^4)$:
>$$
>\begin{gather}
>T(x_1, x_2, x_3, x_4) := \left(\frac{4}{5} x_1 + \frac{3}{20} x_2,\; \frac{3}{5} x_2 + \frac{1}{5} x_3,\; \frac{1}{2} x_3 + \frac{1}{10} x_4,\; \frac{2}{5} x_4\right). \tag{19}
>\end{gather}
>$$
>Exhibit the upper-triangular matrix $\mathcal{M}(T)$ and complete $T$-invariant trophic flag, verify restriction and quotient triangularizability on the upper food web $U := \operatorname{span}(e_1, e_2)$, and construct an upper-triangularizing basis for the dual trophic-value operator $T' \in \mathcal{L}((\mathbb{R}^4)')$.
>
>**Step 1 (Standard-Basis Upper-Triangular Matrix and Trophic Flag):**
>Evaluating step 19 on $(e_1, e_2, e_3, e_4)$ produces:
>$$
>\begin{gather}
>\mathcal{M}\big(T, (e_1, e_2, e_3, e_4)\big) = \begin{pmatrix} \frac{4}{5} & \frac{3}{20} & 0 & 0 \\ 0 & \frac{3}{5} & \frac{1}{5} & 0 \\ 0 & 0 & \frac{1}{2} & \frac{1}{10} \\ 0 & 0 & 0 & \frac{2}{5} \end{pmatrix}. \tag{20}
>\end{gather}
>$$
>By *Theorem: Equivalent Flag Conditions for Upper-Triangular Matrices*, the nested subspaces $U_k := \operatorname{span}(e_1, \dots, e_k)$ ($1 \le k \le 4$) are $T$-invariant: biomass deviations confined to the top $k$ trophic levels never generate perturbations in lower trophic levels. By *Theorem: Determination of Eigenvalues from an Upper-Triangular Matrix*, the ecological turnover eigenvalues are $\sigma(T) = \{\frac{4}{5}, \frac{3}{5}, \frac{1}{2}, \frac{2}{5}\}$.
>
>**Step 2 (Restriction and Quotient Upper-Triangularizability):**
>On the $T$-invariant upper-trophic subspace $U := \operatorname{span}(e_1, e_2)$, $T|_U$ has matrix $\begin{pmatrix} 4/5 & 3/20 \\ 0 & 3/5 \end{pmatrix}$ in $(e_1, e_2)$, while on the lower-trophic quotient $\mathbb{R}^4 / U$ with basis $(e_3 + U, e_4 + U)$, $T/U$ satisfies $(T/U)(e_3 + U) = \frac{1}{2}(e_3 + U)$ and $(T/U)(e_4 + U) = \frac{1}{10}(e_3 + U) + \frac{2}{5}(e_4 + U)$, yielding the upper-triangular quotient matrix $\begin{pmatrix} 1/2 & 1/10 \\ 0 & 2/5 \end{pmatrix}$, directly illustrating items 1 and 2 of *Theorem: Inheritance, Quotient Lifting, and Duality of Upper-Triangularizability*.
>
>**Step 3 (Triangularizing the Dual Operator $T'$):**
>Let $\varphi_1, \varphi_2, \varphi_3, \varphi_4$ be the dual basis of $(\mathbb{R}^4)'$ corresponding to $(e_1, e_2, e_3, e_4)$ ([[Chapter 6 - Duality]]). By *Theorem: Matrix of the Dual Map* in [[Chapter 6 - Duality]], $\mathcal{M}\big(T', (\varphi_1, \varphi_2, \varphi_3, \varphi_4)\big) = \big(\mathcal{M}(T, (e_1, e_2, e_3, e_4))\big)^{\mathrm{t}}$, which is lower triangular. Reversing the dual basis order to $(\varphi_4, \varphi_3, \varphi_2, \varphi_1)$ (*Remark: Basis-Reversal Duality Between Upper and Lower Triangularity*) produces the upper-triangular dual matrix:
>$$
>\begin{gather}
>\mathcal{M}\big(T', (\varphi_4, \varphi_3, \varphi_2, \varphi_1)\big) = \begin{pmatrix} \frac{2}{5} & \frac{1}{10} & 0 & 0 \\ 0 & \frac{1}{2} & \frac{1}{5} & 0 \\ 0 & 0 & \frac{3}{5} & \frac{3}{20} \\ 0 & 0 & 0 & \frac{4}{5} \end{pmatrix}, \tag{21}
>\end{gather}
>$$
>confirming item 3 of *Theorem: Inheritance, Quotient Lifting, and Duality of Upper-Triangularizability*.

>[!example]- Example: Deterministic Term-Structure Discounting and Roll-Down Inversion on a Maturity Ladder (Quantitative Finance)
>On a deterministic three-tenor fixed-income maturity ladder spanning $1$-year, $2$-year, and $3$-year cash-flow buckets $c = (c_1, c_2, c_3) \in \mathbb{R}^3$, single-period discounting with deterministic tenor discount factors $\lambda_1 = \frac{20}{21}$, $\lambda_2 = \frac{10}{11}$, $\lambda_3 = \frac{5}{6}$ and coupon roll-down bleed acts via the linear operator $T \in \mathcal{L}(\mathbb{R}^3)$ defined by:
>$$
>\begin{gather}
>T(c_1, c_2, c_3) := \left(\frac{20}{21} c_1 + \frac{1}{20} c_2,\; \frac{10}{11} c_2 + \frac{1}{15} c_3,\; \frac{5}{6} c_3\right). \tag{22}
>\end{gather}
>$$
>Compute $\mathcal{M}(T)$, verify the subalgebra diagonal law for $T^2$, and use *Proposition: Subalgebra and Inverse Closure of Upper-Triangular Matrices* to construct the exact unwinding operator $T^{-1}$ in upper-triangular form.
>
>**Step 1 (Upper-Triangular Structure and Discount-Factor Spectrum):**
>With respect to the standard basis $(e_1, e_2, e_3)$ of $\mathbb{R}^3$, step 22 has upper-triangular matrix:
>$$
>\begin{gather}
>A := \mathcal{M}(T) = \begin{pmatrix} \frac{20}{21} & \frac{1}{20} & 0 \\ 0 & \frac{10}{11} & \frac{1}{15} \\ 0 & 0 & \frac{5}{6} \end{pmatrix}. \tag{23}
>\end{gather}
>$$
>By *Theorem: Determination of Eigenvalues from an Upper-Triangular Matrix*, $\sigma(T) = \{\frac{20}{21}, \frac{10}{11}, \frac{5}{6}\}$, all nonzero, so $T$ is invertible by *Theorem: Equivalent Conditions for Eigenvalues on Finite-Dimensional Spaces* in [[Chapter 1 - Invariant Subspaces]].
>
>**Step 2 (Two-Step Roll-Down $T^2$ via Subalgebra Closure):**
>By item 1(c) of *Proposition: Subalgebra and Inverse Closure of Upper-Triangular Matrices* and *Theorem: Matrix of a Product of Linear Maps* in [[Chapter 3 - Matrices]], $\mathcal{M}(T^2) = A^2$ is upper triangular with squared diagonal entries:
>$$
>\begin{gather}
>\mathcal{M}(T^2) = \begin{pmatrix} \frac{400}{441} & \frac{1}{21} + \frac{1}{22} & \frac{1}{300} \\ 0 & \frac{100}{121} & \frac{2}{33} + \frac{1}{18} \\ 0 & 0 & \frac{25}{36} \end{pmatrix} = \begin{pmatrix} \frac{400}{441} & \frac{43}{462} & \frac{1}{300} \\ 0 & \frac{100}{121} & \frac{23}{198} \\ 0 & 0 & \frac{25}{36} \end{pmatrix}. \tag{24}
>\end{gather}
>$$
>
>**Step 3 (Construct the Exact Unwinding Operator $T^{-1}$):**
>By item 2 of *Proposition: Subalgebra and Inverse Closure of Upper-Triangular Matrices*, $\mathcal{M}(T^{-1}) = A^{-1}$ is upper triangular with reciprocal diagonal entries $\lambda_1^{-1} = \frac{21}{20}$, $\lambda_2^{-1} = \frac{11}{10}$, and $\lambda_3^{-1} = \frac{6}{5}$ (the one-period compounding factors). Solving $T(x_1, x_2, x_3) = (y_1, y_2, y_3)$ from the bottom bucket upward gives:
>$$
>\begin{align}
>x_3 &= \frac{6}{5} y_3, \tag{25} \\[1.5mm]
>x_2 &= \frac{11}{10}\left(y_2 - \frac{1}{15} x_3\right) = \frac{11}{10} y_2 - \frac{11}{125} y_3, \tag{26} \\[1.5mm]
>x_1 &= \frac{21}{20}\left(y_1 - \frac{1}{20} x_2\right) = \frac{21}{20} y_1 - \frac{231}{4000} y_2 + \frac{231}{50000} y_3. \tag{27}
>\end{align}
>$$
>Steps 25 through 27 assemble into the upper-triangular inverse matrix:
>$$
>\begin{gather}
>\mathcal{M}(T^{-1}) = \begin{pmatrix} \frac{21}{20} & -\frac{231}{4000} & \frac{231}{50000} \\ 0 & \frac{11}{10} & -\frac{11}{125} \\ 0 & 0 & \frac{6}{5} \end{pmatrix}, \tag{28}
>\end{gather}
>$$
>confirming upper-triangular inverse closure with main diagonal $(\frac{21}{20}, \frac{11}{10}, \frac{6}{5})$ in accordance with *Proposition: Subalgebra and Inverse Closure of Upper-Triangular Matrices*.
