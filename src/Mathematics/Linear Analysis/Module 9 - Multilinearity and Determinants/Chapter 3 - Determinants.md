---
dg-publish: true
---
# Determinants
In [[Chapter 2 - Alternating Multilinear Forms]], the space $V^{(m)}_{\mathrm{alt}}$ of alternating $m$-linear forms on a finite-dimensional nonzero vector space $V$ over $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ was constructed and shown to satisfy $\dim V^{(\dim V)}_{\mathrm{alt}} = 1$. That one-dimensionality at top degree $m = \dim V$ is the structural key to defining the *determinant* of a linear operator $T \in \mathcal{L}(V)$ without choosing a basis: pulling back any alternating $(\dim V)$-linear form $\alpha$ along $T$ induces a linear map on the one-dimensional space $V^{(\dim V)}_{\mathrm{alt}}$, which must act as multiplication by a single intrinsic scalar $\det T \in \mathbb{F}$.

Throughout this chapter, $\mathbb{F}$ denotes either $\mathbb{R}$ or $\mathbb{C}$ in the sense of [[Chapter 1 - Scalar Fields and Coordinate Spaces]], and $V$ and $W$ denote finite-dimensional nonzero vector spaces over $\mathbb{F}$. Notation such as $\mathcal{L}(V)$, $I_V$, $V'$, $T'$, $T^*$, $\operatorname{tr} T$, $\mathcal{M}(T)$, and $\operatorname{perm}_n$ retains its meaning from [[Chapter 3 - Dimension]], [[Chapter 1 - Vector Space of Linear Maps]], [[Chapter 3 - Matrices]], [[Chapter 6 - Duality]], and [[Chapter 2 - Alternating Multilinear Forms]]. Starting from the pullback definition on $V^{(\dim V)}_{\mathrm{alt}}$, this chapter develops the determinant of a square matrix and its Leibniz permutation expansion, establishes multiplicativity, invertibility, similarity invariance, and spectral product formulas, connects $|\det T|$ to singular values and $n$-dimensional volume scaling, extends the characteristic polynomial and Cayley–Hamilton theorem to both $\mathbb{R}$ and $\mathbb{C}$, and derives Hadamard's inequality, the Vandermonde determinant, cofactor expansion, Cramer's rule, and multiplicative uniqueness.

---
# Defining the Determinant of Operators and Matrices

### Pullback Action and Operator Determinant
Given an operator $T \in \mathcal{L}(V)$ and an alternating $m$-linear form $\alpha \in V^{(m)}_{\mathrm{alt}}$, composing each slot of $\alpha$ with $T$ produces a new alternating $m$-linear form $\alpha_T$. When $m = \dim V$, the ambient space $V^{(\dim V)}_{\mathrm{alt}}$ is one-dimensional ([[Chapter 2 - Alternating Multilinear Forms]]), so the linear map $\alpha \mapsto \alpha_T$ acts as scalar multiplication by a unique number $\det T \in \mathbb{F}$:
$$
\begin{align}
& \textbf{Definition: Pullback Action } \alpha_T \textbf{ and Determinant of a Linear Operator} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional nonzero vector space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\} \text{ with } n := \dim V \ge 1\text{, and let } T \in \mathcal{L}(V). \\[2mm]
& \quad \text{1. \textit{Pullback Action } } \alpha_T\text{:} \quad \text{For any positive integer } m \ge 1 \text{ and any } \alpha \in V^{(m)}_{\mathrm{alt}}\text{, the pullback } \alpha_T \in V^{(m)}_{\mathrm{alt}} \text{ is defined by} \\[3.5mm]
& \qquad \qquad \alpha_T(v_1, \dots, v_m) := \alpha(T v_1, \dots, T v_m) \qquad \text{for all } v_1, \dots, v_m \in V. \\[3.5mm]
& \quad \text{2. \textit{Determinant of } } T\text{:} \quad \text{Because } \alpha \mapsto \alpha_T \text{ is a linear operator on the one-dimensional space } V^{(n)}_{\mathrm{alt}}\text{,} \\[2mm]
& \qquad \quad \text{the \textit{determinant} of } T\text{, denoted } \det T\text{, is the unique scalar in } \mathbb{F} \text{ such that} \\[3.5mm]
& \qquad \qquad \alpha_T = (\det T)\alpha \qquad \text{for all } \alpha \in V^{(n)}_{\mathrm{alt}}.
\end{align}
$$

>[!danger]+ Intuition: Intrinsic Volume-Scaling Factor on the Top-Degree Line
>A nonzero alternating $n$-linear form $\alpha \in V^{(n)}_{\mathrm{alt}}$ acts as an oriented $n$-dimensional volume gauge on $V$. Applying $T \in \mathcal{L}(V)$ to every edge of a parallelepiped $(v_1, \dots, v_n)$ produces a new gauge $\alpha_T(v_1, \dots, v_n) = \alpha(Tv_1, \dots, Tv_n)$ that still vanishes whenever two inputs coincide. Because every oriented volume gauge on an $n$-dimensional space is a scalar multiple of a single reference gauge $\alpha_0$ ($\dim V^{(n)}_{\mathrm{alt}} = 1$), the transformed gauge $\alpha_T$ must equal $(\det T)\alpha$ uniformly for every $\alpha \in V^{(n)}_{\mathrm{alt}}$. Thus $\det T$ measures the universal signed factor by which $T$ scales top-dimensional oriented volume, completely independent of any basis.

```easy-tikz
title $\text{Pullback Scaling on the One-Dimensional Line } V^{(n)}_{\mathrm{alt}}$
xlabel $\text{Coordinate Along Reference Form } \alpha_0$
ylabel $\text{Action on } (v_1, \dots, v_n)$
show x from -3.5 to 4.5 and y from -2.0 to 3.0
axes at the origin
equal scale
size 12 x 7
draw a segment from (-3.0, 0.0) to (4.0, 0.0) in teal, thick
mark (1.0, 0.0), in teal, large
write "$\\alpha_0$" at (1.0, -0.35) in teal, below
mark (2.2, 0.0), in orange, large
write "$(\\alpha_0)_T = (\\det T)\\alpha_0$" at (2.2, 0.45) in orange, above
draw an arrow from (1.0, 0.2) to (2.2, 0.2) in orange, very thick
mark (-1.5, 0.0), in purple, large
write "$(\\alpha_0)_{ST} = (\\det S)(\\det T)\\alpha_0$" at (-1.5, -0.45) in purple, below
draw an arrow from (2.2, -0.15) to (-1.5, -0.15) in purple, dashed
write "$V^{(n)}_{\\mathrm{alt}} = \\operatorname{span}(\\alpha_0)$" at (3.2, 2.2) in teal, above
write "$\\alpha \\mapsto \\alpha_T \\text{ is multiplication by } \\det T$" at (0.5, 1.5) in orange, above
```

Evaluating the pullback definition directly on scalar multiples of the identity, scalar multiples of an arbitrary operator, and diagonalizable operators yields the foundational scaling and eigenbasis identities:
$$
\begin{align}
& \textbf{Proposition: Elementary Scaling and Eigenbasis Identities for Operator Determinants} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional nonzero vector space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\} \text{ with } n := \dim V \ge 1\text{.} \\[2mm]
& \quad \text{1. \textit{Identity Operator:}} \quad \det I_V = 1. \\[2mm]
& \quad \text{2. \textit{Scalar Multiples:}} \quad \text{For all } \lambda \in \mathbb{F} \text{ and } T \in \mathcal{L}(V)\text{, } \det(\lambda I_V) = \lambda^n \text{ and } \det(\lambda T) = \lambda^n \det T. \\[2mm]
& \quad \text{3. \textit{Eigenbasis Product:}} \quad \text{If } V \text{ admits a basis } (e_1, \dots, e_n) \text{ of eigenvectors of } T \text{ with} \\[2mm]
& \qquad \quad \text{corresponding eigenvalues } \lambda_1, \dots, \lambda_n \in \mathbb{F}\text{, then } \det T = \lambda_1 \cdots \lambda_n.
\end{align}
$$
(see [[Proof of Elementary Scaling and Eigenbasis Identities for Operator Determinants]])

### Matrix Determinant and the Leibniz Expansion
Every $n \times n$ matrix $A \in \mathbb{F}^{n, n}$ corresponds canonically to an operator $T \in \mathcal{L}(\mathbb{F}^n)$ via the standard basis of $\mathbb{F}^n$ ([[Chapter 3 - Matrices]]). Defining the determinant of $A$ as the determinant of this associated operator transfers the basis-free theory directly to matrices:
$$
\begin{align}
& \textbf{Definition: Determinant of a Square Matrix} \\[5mm]
& \quad \text{Let } n \ge 1 \text{ be a positive integer and let } A \in \mathbb{F}^{n, n} \text{ be an } n \times n \text{ matrix with entries in } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}. \\[2mm]
& \quad \text{Let } T \in \mathcal{L}(\mathbb{F}^n) \text{ be the unique linear operator whose matrix with respect to the standard basis of } \mathbb{F}^n \text{ is } A. \\[2mm]
& \quad \text{The \textit{determinant} of } A\text{, denoted } \det A\text{, is defined by:} \\[3.5mm]
& \qquad \qquad \det A := \det T.
\end{align}
$$

>[!danger]+ Intuition: Matrix Columns as Transformed Standard Basis Vectors
>If $A = \begin{pmatrix} v_1 & \cdots & v_n \end{pmatrix}$ has columns $v_1, \dots, v_n \in \mathbb{F}^n$, then the associated operator $T \in \mathcal{L}(\mathbb{F}^n)$ sends the $k$-th standard basis vector $e_k$ to the $k$-th column $v_k$. Consequently, $\det A$ measures the signed $n$-dimensional volume of the parallelepiped spanned by the columns of $A$ relative to the unit cube spanned by $(e_1, \dots, e_n)$. In particular, the identity matrix $I_n$ satisfies $\det I_n = 1$, and any diagonal matrix $\operatorname{diag}(\lambda_1, \dots, \lambda_n)$ has determinant $\lambda_1 \cdots \lambda_n$.

Viewing an $n \times n$ matrix $A = \begin{pmatrix} v_1 & \cdots & v_n \end{pmatrix}$ as an ordered $n$-tuple of column vectors in $\mathbb{F}^n$ reveals that the matrix determinant is itself the canonical normalized alternating $n$-linear form on $\mathbb{F}^n$:
$$
\begin{align}
& \textbf{Proposition: Column-Alternating Multilinearity of the Matrix Determinant} \\[5mm]
& \quad \text{Let } n \ge 1 \text{ be a positive integer. For vectors } v_1, \dots, v_n \in \mathbb{F}^n\text{, let } \begin{pmatrix} v_1 & \cdots & v_n \end{pmatrix} \in \mathbb{F}^{n, n} \\[2mm]
& \quad \text{denote the } n \times n \text{ matrix whose } k\text{-th column is } v_k \text{ for each } k \in \{1, \dots, n\}. \\[2mm]
& \quad \text{Then the map } (\mathbb{F}^n)^n \to \mathbb{F} \text{ given by} \\[3.5mm]
& \qquad \qquad (v_1, \dots, v_n) \longmapsto \det \begin{pmatrix} v_1 & \cdots & v_n \end{pmatrix} \\[3.5mm]
& \quad \text{is an alternating } n\text{-linear form on } \mathbb{F}^n \text{ satisfying } \det \begin{pmatrix} e_1 & \cdots & e_n \end{pmatrix} = \det I_n = 1.
\end{align}
$$
(see [[Proof of Column-Alternating Multilinearity of the Matrix Determinant]])

Combining *Proposition: Column-Alternating Multilinearity of the Matrix Determinant* with the coordinate expansion formula for top-degree alternating forms ([[Chapter 2 - Alternating Multilinear Forms]]) yields the explicit Leibniz permutation sum for $\det A$:
$$
\begin{align}
& \textbf{Theorem: Leibniz Permutation Expansion Formula for the Matrix Determinant} \\[5mm]
& \quad \text{Let } n \ge 1 \text{ be a positive integer and let } A \in \mathbb{F}^{n, n} \text{ be an } n \times n \text{ square matrix with } (j, k)\text{-entry } A_{j, k}. \\[2mm]
& \quad \text{Then:} \\[3.5mm]
& \qquad \qquad \det A = \sum_{(j_1, \dots, j_n) \in \operatorname{perm}_n} \big(\operatorname{sign}(j_1, \dots, j_n)\big) A_{j_1, 1} \cdots A_{j_n, n}.
\end{align}
$$
(see [[Proof of Leibniz Permutation Expansion Formula for the Matrix Determinant]])

For $n = 2$, the Leibniz expansion gives $\det A = A_{1,1} A_{2,2} - A_{2,1} A_{1,2}$; for $n = 3$, it expands into $3! = 6$ signed products. Because $\operatorname{perm}_n$ has $n!$ elements, direct evaluation via the Leibniz sum requires factorial arithmetic and becomes computationally infeasible even for $n = 15$ or $n = 20$. Triangular structure collapses the $n!$ sum to a single diagonal product, and more generally block upper-triangular structure factorizes the determinant into the product of its diagonal block determinants:
$$
\begin{align}
& \textbf{Proposition: Determinant of Upper-Triangular and Block Upper-Triangular Matrices} \\[5mm]
& \quad \text{1. \textit{Upper-Triangular Matrix:}} \quad \text{If } A \in \mathbb{F}^{n, n} \text{ is upper-triangular with diagonal entries } \lambda_1, \dots, \lambda_n \in \mathbb{F}\text{, then} \\[3.5mm]
& \qquad \qquad \det A = \lambda_1 \cdots \lambda_n. \\[3.5mm]
& \quad \text{2. \textit{Block Upper-Triangular Matrix:}} \quad \text{If } A \in \mathbb{F}^{n, n} \text{ is a block upper-triangular matrix} \\[3.5mm]
& \qquad \qquad A = \begin{pmatrix} A_1 & & * \\ & \ddots & \\ 0 & & A_m \end{pmatrix}, \\[3.5mm]
& \qquad \quad \text{where each diagonal block } A_k \text{ is a square matrix, then:} \\[3.5mm]
& \qquad \qquad \det A = (\det A_1) \cdots (\det A_m).
\end{align}
$$
(see [[Proof of Determinant of Upper-Triangular and Block Upper-Triangular Matrices]])

---
# Algebraic Properties and Spectral Identities

### Multiplicativity, Invertibility, and Similarity
Because composing two operators $S$ and $T$ pulls back top-degree alternating forms sequentially ($\alpha_{ST} = (\alpha_S)_T$), the pullback definition immediately proves that the determinant is multiplicative:
$$
\begin{align}
& \textbf{Theorem: Multiplicativity of the Determinant for Operators and Matrices} \\[5mm]
& \quad \text{1. \textit{Operators:}} \quad \text{For all } S, T \in \mathcal{L}(V)\text{, } \det(ST) = (\det S)(\det T). \\[2mm]
& \quad \text{2. \textit{Matrices:}} \quad \text{For all } A, B \in \mathbb{F}^{n, n}\text{, } \det(AB) = (\det A)(\det B).
\end{align}
$$
(see [[Proof of Multiplicativity of the Determinant for Operators and Matrices]])

>[!warning]+ Warning: The Determinant Is Not Additive
>Although $\det(ST) = (\det S)(\det T)$, the determinant is *not* linear and does *not* distribute over addition: $\det(S + T) \neq \det S + \det T$ in general. For example, on $V = \mathbb{R}^2$ ($n = 2$), taking $S = T = I_2$ gives $\det(S + T) = \det(2I_2) = 2^2 = 4$, whereas $\det S + \det T = 1 + 1 = 2 \neq 4$. Even more strikingly, $\det S$ and $\det T$ can both vanish while $\det(S + T) \neq 0$: for $A = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$ and $B = \begin{pmatrix} 0 & 0 \\ 0 & 1 \end{pmatrix}$, $\det A = \det B = 0$, yet $\det(A + B) = \det I_2 = 1$.

Multiplicativity pairs with the top-degree linear independence criterion ([[Chapter 2 - Alternating Multilinear Forms]]) to yield the fundamental algebraic test for invertibility:
$$
\begin{align}
& \textbf{Theorem: Invertibility Criterion and Inverse Determinant Identity} \\[5mm]
& \quad \text{An operator } T \in \mathcal{L}(V) \text{ is invertible if and only if } \det T \neq 0. \text{ Moreover, if } T \text{ is invertible, then:} \\[3.5mm]
& \qquad \qquad \det(T^{-1}) = \frac{1}{\det T}. \\[3.5mm]
& \quad \text{Equivalently, a square matrix } A \in \mathbb{F}^{n, n} \text{ is invertible if and only if } \det A \neq 0\text{, in which case } \det(A^{-1}) = \frac{1}{\det A}.
\end{align}
$$
(see [[Proof of Invertibility Criterion and Inverse Determinant Identity]])

Applying *Theorem: Invertibility Criterion and Inverse Determinant Identity* to the shifted operator $\lambda I_V - T$ characterizes the eigenvalues of $T$ as the zeros of $\lambda \mapsto \det(\lambda I_V - T)$:
$$
\begin{align}
& \textbf{Corollary: Eigenvalue Characterization via the Determinant} \\[5mm]
& \quad \text{Let } T \in \mathcal{L}(V) \text{ and } \lambda \in \mathbb{F}. \text{ Then } \lambda \text{ is an eigenvalue of } T \text{ if and only if:} \\[3.5mm]
& \qquad \qquad \det(\lambda I_V - T) = 0.
\end{align}
$$
(see [[Proof of Eigenvalue Characterization via the Determinant]])

Because the determinant of an operator is defined without reference to a basis, conjugating $T \in \mathcal{L}(V)$ by any invertible linear map $S : W \to V$ (even when $W \neq V$ so that $\det S$ is undefined) leaves the determinant unchanged:
$$
\begin{align}
& \textbf{Theorem: Similarity Invariance of the Operator Determinant} \\[5mm]
& \quad \text{Let } V \text{ and } W \text{ be finite-dimensional nonzero vector spaces over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}. \\[2mm]
& \quad \text{If } T \in \mathcal{L}(V) \text{ and } S : W \to V \text{ is an invertible linear map, then:} \\[3.5mm]
& \qquad \qquad \det(S^{-1} T S) = \det T.
\end{align}
$$
(see [[Proof of Similarity Invariance of the Operator Determinant]])

Applying *Theorem: Similarity Invariance of the Operator Determinant* to the coordinate isomorphism $S : \mathbb{F}^n \to V$ induced by an arbitrary basis $(e_1, \dots, e_n)$ of $V$ proves that the matrix determinant $\det \mathcal{M}(T, (e_1, \dots, e_n))$ is independent of the chosen basis and equals $\det T$:
$$
\begin{align}
& \textbf{Theorem: Equality of Operator Determinant and Matrix Determinant} \\[5mm]
& \quad \text{Let } T \in \mathcal{L}(V) \text{ and let } (e_1, \dots, e_n) \text{ be any basis of } V. \text{ Then:} \\[3.5mm]
& \qquad \qquad \det T = \det \mathcal{M}\big(T, (e_1, \dots, e_n)\big).
\end{align}
$$
(see [[Proof of Equality of Operator Determinant and Matrix Determinant]])

### Eigenvalue Products, Duals, Adjoints, and Row Operations
Over the complex field $\mathbb{F} = \mathbb{C}$, every operator $T \in \mathcal{L}(V)$ admits a basis with respect to which its matrix is upper-triangular with the eigenvalues of $T$ (repeated according to algebraic multiplicity) along the diagonal. Combining *Theorem: Equality of Operator Determinant and Matrix Determinant* with *Proposition: Determinant of Upper-Triangular and Block Upper-Triangular Matrices* yields the complex spectral product formula:
$$
\begin{align}
& \textbf{Theorem: Spectral Product Formula for Complex Operator Determinants} \\[5mm]
& \quad \text{Suppose } \mathbb{F} = \mathbb{C} \text{ and } T \in \mathcal{L}(V). \text{ Then } \det T \text{ equals the product of the eigenvalues of } T\text{,} \\[2mm]
& \quad \text{with each eigenvalue included as many times as its algebraic multiplicity.}
\end{align}
$$
(see [[Proof of Spectral Product Formula for Complex Operator Determinants]])

The determinant also behaves cleanly under matrix transposition, dualization on $V'$, and Hilbert-space adjunction on inner product spaces:
$$
\begin{align}
& \textbf{Theorem: Determinant of Transpose, Dual, and Adjoint} \\[5mm]
& \quad \text{1. \textit{Matrix Transpose:}} \quad \text{If } A \in \mathbb{F}^{n, n}\text{, then } \det(A^{\mathrm{t}}) = \det A. \\[2mm]
& \quad \text{2. \textit{Dual Operator:}} \quad \text{If } T \in \mathcal{L}(V)\text{, then } \det(T') = \det T. \\[2mm]
& \quad \text{3. \textit{Adjoint Operator:}} \quad \text{If } V \text{ is a finite-dimensional nonzero inner product space over } \mathbb{F} \text{ and } T \in \mathcal{L}(V)\text{, then:} \\[3.5mm]
& \qquad \qquad \det(T^*) = \overline{\det T}.
\end{align}
$$
(see [[Proof of Determinant of Transpose, Dual, and Adjoint]])

Because both $A \mapsto \det A$ and $A \mapsto \det(A^{\mathrm{t}})$ are alternating multilinear functions of the columns of $A$, elementary row operations and elementary column operations affect $\det A$ identically. Tracking these operations reduces the evaluation of concrete numerical determinants from $O(n!)$ arithmetic operations in the Leibniz formula to $O(n^3)$ operations via Gaussian elimination to upper-triangular form:
$$
\begin{align}
& \textbf{Proposition: Elementary Row and Column Operations on Determinants} \\[5mm]
& \quad \text{Let } A \in \mathbb{F}^{n, n} \text{ be a square matrix.} \\[2mm]
& \quad \text{1. \textit{Equal Rows or Columns:}} \quad \text{If either two columns or two rows of } A \text{ are equal, then } \det A = 0. \\[2mm]
& \quad \text{2. \textit{Swapping Two Rows or Columns:}} \quad \text{If } B \text{ is obtained from } A \text{ by swapping two rows or two columns, then } \det B = -\det A. \\[2mm]
& \quad \text{3. \textit{Scaling a Row or Column:}} \quad \text{Multiplying one row or one column of } A \text{ by } c \in \mathbb{F} \text{ multiplies } \det A \text{ by } c. \\[2mm]
& \quad \text{4. \textit{Row or Column Addition:}} \quad \text{Adding a scalar multiple of one row (respectively, column) of } A \\[2mm]
& \qquad \quad \text{to another row (respectively, column) leaves } \det A \text{ unchanged.}
\end{align}
$$
(see [[Proof of Elementary Row and Column Operations on Determinants]])

>[!warning]+ Warning: Symbolic $\det(zI - A)$ and Gaussian Elimination with Divisions
>While Gaussian elimination with row swaps and row additions computes $\det A$ efficiently for matrices with concrete numerical entries, applying naive floating-point or division-based Gaussian elimination to a *symbolic* matrix such as $zI_n - A$ is hazardous. Eliminating below a diagonal pivot requires dividing by an expression containing the indeterminate $z$ (for example, $z - A_{1,1}$), which introduces rational functions in $z$ and requires branching on whether the pivot vanishes for particular values of $z$. Moreover, for $n \ge 5$, Abel–Ruffini obstructions prevent solving $\det(zI_n - A) = 0$ by radicals in general, so numerical eigenvalue algorithms (such as the QR algorithm) avoid forming $\det(zI_n - A)$ altogether.

---
# Inner-Product Geometry, Volume, and Perturbation

### Unitary, Positive, and Singular-Value Determinant Formulas
When $V$ is a finite-dimensional inner product space over $\mathbb{F}$, the determinant reflects metric geometry: unitary operators preserve volume up to a unit-modulus phase, positive operators have nonnegative determinant compatible with the positive square root $\sqrt{T}$, and the modulus $|\det T|$ of any operator equals the product of its singular values:
$$
\begin{align}
& \textbf{Proposition: Determinant Modulus of Unitary Operators and Positivity for Positive Operators} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional nonzero inner product space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}. \\[2mm]
& \quad \text{1. \textit{Unitary Operators:}} \quad \text{If } S \in \mathcal{L}(V) \text{ is unitary, then } |\det S| = 1. \\[2mm]
& \quad \text{2. \textit{Positive Operators:}} \quad \text{If } T \in \mathcal{L}(V) \text{ is a positive operator, then } \det T \ge 0 \text{ and:} \\[3.5mm]
& \qquad \qquad \det \sqrt{T} = \sqrt{\det T}.
\end{align}
$$
(see [[Proof of Determinant of Unitary and Positive Operators]])

>[!warning]+ Warning: Positive Determinant Over $\mathbb{R}$ Does Not Imply a Real Square Root
>Over $\mathbb{C}$, every invertible operator $T \in \mathcal{L}(V)$ ($\det T \neq 0$) admits a square root. Over $\mathbb{R}$, however, the condition $\det T > 0$ does *not* guarantee that $T$ has a real square root. For example, consider $T \in \mathcal{L}(\mathbb{R}^2)$ with standard-basis matrix $A = \begin{pmatrix} -1 & 0 \\ 0 & -4 \end{pmatrix}$. Here $\det T = (-1)(-4) = 4 > 0$, yet $T$ has two distinct negative eigenvalues $-1$ and $-4$ with one-dimensional eigenspaces. Any real operator $S \in \mathcal{L}(\mathbb{R}^2)$ satisfying $S^2 = T$ would commute with $T$, preserve each one-dimensional eigenspace of $T$, and hence possess real eigenvalues $\mu_1, \mu_2 \in \mathbb{R}$ satisfying $\mu_1^2 = -1$ and $\mu_2^2 = -4$, which is impossible in $\mathbb{R}$.

Combining $\det(T^*) = \overline{\det T}$ with multiplicativity and the spectral decomposition of the positive operator $T^* T$ expresses $|\det T|$ directly in terms of the singular values of $T$:
$$
\begin{align}
& \textbf{Theorem: Singular-Value Product Formula for Determinant Modulus} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional nonzero inner product space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\} \text{ with } n := \dim V \ge 1\text{,} \\[2mm]
& \quad \text{and let } T \in \mathcal{L}(V). \text{ If } s_1, \dots, s_n \text{ are the singular values of } T \text{ (repeated according to multiplicity), then:} \\[3.5mm]
& \qquad \qquad |\det T| = \sqrt{\det(T^* T)} = s_1 \cdots s_n.
\end{align}
$$
(see [[Proof of Singular-Value Product Formula for Determinant Modulus]])

### Volume Scaling in $\mathbb{R}^n$
Because any operator $T \in \mathcal{L}(\mathbb{R}^n)$ scales $n$-dimensional volume by the product of its singular values, *Theorem: Singular-Value Product Formula for Determinant Modulus* immediately establishes the volume-scaling law underlying the change-of-variables formula in multivariable integration:
$$
\begin{align}
& \textbf{Theorem: Volume Scaling Law for Linear Operators on } \mathbb{R}^n \\[5mm]
& \quad \text{Let } n \ge 1 \text{ be a positive integer, } T \in \mathcal{L}(\mathbb{R}^n)\text{, and } \Omega \subseteq \mathbb{R}^n \text{ a measurable subset.} \\[2mm]
& \quad \text{Then:} \\[3.5mm]
& \qquad \qquad \operatorname{volume}\big(T(\Omega)\big) = |\det T| \, \operatorname{volume}(\Omega).
\end{align}
$$
(see [[Proof of Volume Scaling Law for Linear Operators on Rn]])

### Characteristic Polynomial, Cayley–Hamilton, and Jacobi's Identity
Over $\mathbb{C}$, the characteristic polynomial was previously defined as the product of linear factors $(z - \lambda_k)^{d_k}$ over the distinct eigenvalues $\lambda_k$ of $T$ with multiplicities $d_k$. Evaluating $\det(z I_V - T)$ in an upper-triangular basis recovers this polynomial directly:
$$
\begin{align}
& \textbf{Theorem: Determinant Representation of the Complex Characteristic Polynomial} \\[5mm]
& \quad \text{Suppose } \mathbb{F} = \mathbb{C} \text{ and } T \in \mathcal{L}(V). \text{ Let } \lambda_1, \dots, \lambda_m \text{ denote the distinct eigenvalues of } T\text{,} \\[2mm]
& \quad \text{and let } d_1, \dots, d_m \text{ denote their algebraic multiplicities. Then:} \\[3.5mm]
& \qquad \qquad \det(z I_V - T) = (z - \lambda_1)^{d_1} \cdots (z - \lambda_m)^{d_m} \qquad \text{for all } z \in \mathbb{C}.
\end{align}
$$
(see [[Proof of Determinant Representation of the Complex Characteristic Polynomial]])

Because a real operator $T \in \mathcal{L}(V)$ need not possess any eigenvalues in $\mathbb{R}$, the factored form $(z - \lambda_1)^{d_1} \cdots (z - \lambda_m)^{d_m}$ cannot serve as a general definition over $\mathbb{R}$. The determinant representation $\det(z I_V - T)$, however, is well-defined over both $\mathbb{R}$ and $\mathbb{C}$ and agrees with the factored definition when $\mathbb{F} = \mathbb{C}$:
$$
\begin{align}
& \textbf{Definition: Characteristic Polynomial of a Linear Operator over } \mathbb{F} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional nonzero vector space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}\text{, and let } T \in \mathcal{L}(V). \\[2mm]
& \quad \text{The \textit{characteristic polynomial} of } T \text{ is the polynomial } p \in \mathcal{P}(\mathbb{F}) \text{ defined by:} \\[3.5mm]
& \qquad \qquad p(z) := \det(z I_V - T) \qquad \text{for all } z \in \mathbb{F}.
\end{align}
$$

>[!danger]+ Intuition: Unified Spectral Polynomial Across $\mathbb{R}$ and $\mathbb{C}$
>By the Leibniz formula (*Theorem: Leibniz Permutation Expansion Formula for the Matrix Determinant*) applied to $z I_n - \mathcal{M}(T)$, the function $z \mapsto \det(z I_V - T)$ is always a monic polynomial of degree $n = \dim V$ with coefficients in $\mathbb{F}$. By *Corollary: Eigenvalue Characterization via the Determinant*, its zeros in $\mathbb{F}$ are precisely the eigenvalues of $T$, even when the polynomial has fewer than $n$ roots in $\mathbb{R}$ (for instance, $\det(z I_2 - R_{\pi/2}) = z^2 + 1$ for a $90^\circ$ rotation on $\mathbb{R}^2$).

Complexifying the matrix of a real operator extends the Cayley–Hamilton theorem from $\mathbb{C}$ to $\mathbb{R}$ without requiring real eigenvalues:
$$
\begin{align}
& \textbf{Theorem: General Cayley–Hamilton Theorem over } \mathbb{R} \textbf{ and } \mathbb{C} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional nonzero vector space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}\text{, let } T \in \mathcal{L}(V)\text{,} \\[2mm]
& \quad \text{and let } q(z) := \det(z I_V - T) \text{ be the characteristic polynomial of } T. \text{ Then:} \\[3.5mm]
& \qquad \qquad q(T) = 0.
\end{align}
$$
(see [[Proof of General Cayley-Hamilton Theorem over R and C]])

Inspecting the identity-permutation term $(z - A_{1,1}) \cdots (z - A_{n,n})$ and evaluating at $z = 0$ extracts the next-to-leading coefficient and the constant term of $\det(z I_V - T)$ in terms of the trace and determinant:
$$
\begin{align}
& \textbf{Theorem: Trace and Determinant Coefficients of the Characteristic Polynomial} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional nonzero vector space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\} \text{ with } n := \dim V \ge 1\text{,} \\[2mm]
& \quad \text{and let } T \in \mathcal{L}(V). \text{ Then the characteristic polynomial of } T \text{ has the expansion:} \\[3.5mm]
& \qquad \qquad \det(z I_V - T) = z^n - (\operatorname{tr} T) z^{n-1} + \cdots + (-1)^n (\det T).
\end{align}
$$
(see [[Proof of Trace and Determinant Coefficients of the Characteristic Polynomial]])

Rewriting $\det(I_V + x T)$ via the characteristic polynomial (or expanding directly in $x$) yields the first-order variational derivative of the determinant at the identity, known as Jacobi's trace identity:
$$
\begin{align}
& \textbf{Proposition: First-Order Determinant Perturbation Formula (Jacobi's Trace Identity)} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional nonzero vector space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\} \text{ and let } T \in \mathcal{L}(V). \\[2mm]
& \quad \text{Define } g : \mathbb{F} \to \mathbb{F} \text{ by } g(x) := \det(I_V + x T). \text{ Then } g \text{ is differentiable at } x = 0 \text{ with:} \\[3.5mm]
& \qquad \qquad g'(0) = \operatorname{tr} T, \qquad \text{or equivalently,} \qquad \det(I_V + x T) = 1 + x \operatorname{tr} T + O(x^2) \text{ as } x \to 0.
\end{align}
$$
(see [[Proof of First-Order Determinant Perturbation Formula]])

---
# Classical Determinant Inequalities and Explicit Formulas

### Hadamard's Determinant Inequality
For an $n \times n$ matrix $A \in \mathbb{F}^{n, n}$, the QR factorization decomposes $A = QR$ into a unitary matrix $Q$ and an upper-triangular matrix $R$ whose diagonal entries are dominated by the Euclidean norms of its columns. This yields Hadamard's determinant inequality, its geometric equality characterization, and its entrywise growth bound:
$$
\begin{align}
& \textbf{Theorem: Hadamard's Determinant Inequality and Equality Characterization} \\[5mm]
& \quad \text{Let } n \ge 1 \text{ be a positive integer and let } A \in \mathbb{F}^{n, n} \text{ have columns } v_1, \dots, v_n \in \mathbb{F}^n\text{,} \\[2mm]
& \quad \text{equipped with the standard Euclidean norm } \|\cdot\|. \\[2mm]
& \quad \text{1. \textit{Hadamard's Inequality:}} \quad |\det A| \le \prod_{k=1}^n \|v_k\|. \\[2mm]
& \quad \text{2. \textit{Equality Characterization:}} \quad \text{Equality holds if and only if either } v_k = 0 \text{ for some } k \in \{1, \dots, n\} \\[2mm]
& \qquad \quad \text{or the columns } v_1, \dots, v_n \text{ are pairwise orthogonal (that is, } \langle v_j, v_k \rangle = 0 \text{ for all } j \neq k\text{).} \\[2mm]
& \quad \text{3. \textit{Entrywise Bound:}} \quad \text{If } c \ge 0 \text{ satisfies } |A_{j, k}| \le c \text{ for all } j, k \in \{1, \dots, n\}\text{, then:} \\[3.5mm]
& \qquad \qquad |\det A| \le c^n n^{n/2}.
\end{align}
$$
(see [[Proof of Hadamards Determinant Inequality and Equality Characterization]])

```easy-tikz
title $\text{Geometric Volume Scaling and Hadamard's Inequality in } \mathbb{R}^2$
xlabel $x_1$
ylabel $x_2$
show x from -0.5 to 6.5 and y from -0.5 to 4.5
axes at the origin
equal scale
size 12 x 7
draw a segment from (0.0, 0.0) to (1.0, 0.0) in teal, very thick
draw a segment from (1.0, 0.0) to (1.0, 1.0) in teal, very thick
draw a segment from (1.0, 1.0) to (0.0, 1.0) in teal, very thick
draw a segment from (0.0, 1.0) to (0.0, 0.0) in teal, very thick
write "$P(e_1, e_2), \\text{ Area } = 1$" at (0.5, 0.5) in teal, above
draw an arrow from (0.0, 0.0) to (3.0, 0.0) in orange, very thick
write "$v_1 = T e_1$" at (1.5, -0.3) in orange, below
draw an arrow from (0.0, 0.0) to (1.5, 2.0) in purple, very thick
write "$v_2 = T e_2$" at (0.6, 1.2) in purple, left
draw a segment from (3.0, 0.0) to (4.5, 2.0) in orange, dashed
draw a segment from (1.5, 2.0) to (4.5, 2.0) in purple, dashed
write "$\\text{Area} = |\\det A| = \\|v_1\\|\\|v_2\\|\\sin\\theta$" at (2.8, 1.1) in orange, above
draw a segment from (0.0, 2.5) to (3.0, 2.5) in green, dashed
draw a segment from (3.0, 0.0) to (3.0, 2.5) in green, dashed
write "$\\text{Orthogonal Bound: } \\|v_1\\|\\|v_2\\|$" at (4.6, 2.8) in green, above
draw an arrow from (1.5, 2.0) to (1.5, 0.0) in red, dotted
write "$h = \\|v_2\\|\\sin\\theta \\le \\|v_2\\|$" at (1.6, 0.8) in red, right
```

### Vandermonde Matrices, Cofactor Expansion, and Uniqueness
In polynomial interpolation and discrete harmonic analysis, evaluating polynomials of degree at most $n - 1$ at nodes $\beta_1, \dots, \beta_n \in \mathbb{F}$ produces the *Vandermonde matrix*, whose determinant factors completely into pairwise differences of the nodes:
$$
\begin{align}
& \textbf{Theorem: Determinant of the Vandermonde Matrix} \\[5mm]
& \quad \text{Let } n \ge 2 \text{ be an integer and let } \beta_1, \dots, \beta_n \in \mathbb{F}. \text{ Then:} \\[3.5mm]
& \qquad \qquad \det \begin{pmatrix} 1 & \beta_1 & \beta_1^2 & \cdots & \beta_1^{n-1} \\ 1 & \beta_2 & \beta_2^2 & \cdots & \beta_2^{n-1} \\ \vdots & \vdots & \vdots & \ddots & \vdots \\ 1 & \beta_n & \beta_n^2 & \cdots & \beta_n^{n-1} \end{pmatrix} = \prod_{1 \le j < k \le n} (\beta_k - \beta_j).
\end{align}
$$
(see [[Proof of Determinant of the Vandermonde Matrix]])

In particular, a Vandermonde matrix is invertible if and only if its nodes $\beta_1, \dots, \beta_n$ are pairwise distinct. Returning to general square matrices, partitioning the Leibniz sum according to which row pairs with a fixed column (or which column pairs with a fixed row) yields Laplace's cofactor expansion, the classical adjugate identity, and Cramer's rule for solving linear systems explicitly:
$$
\begin{align}
& \textbf{Theorem: Cofactor Expansion, Classical Adjugate Identity, and Cramer's Rule} \\[5mm]
& \quad \text{Let } n \ge 2 \text{ be an integer and } A \in \mathbb{F}^{n, n}. \text{ For each } j, k \in \{1, \dots, n\}\text{, let } A^{(j, k)} \in \mathbb{F}^{n-1, n-1} \\[2mm]
& \quad \text{denote the } (n - 1) \times (n - 1) \text{ submatrix obtained by deleting row } j \text{ and column } k \text{ of } A\text{,} \\[2mm]
& \quad \text{and define the } (j, k)\text{-cofactor by } C_{j, k} := (-1)^{j + k} \det A^{(j, k)}. \\[2mm]
& \quad \text{1. \textit{Cofactor Expansion:}} \quad \text{For every fixed row } j \text{ and every fixed column } k\text{,} \\[3.5mm]
& \qquad \qquad \det A = \sum_{\ell=1}^n A_{j, \ell} C_{j, \ell} = \sum_{r=1}^n A_{r, k} C_{r, k}. \\[3.5mm]
& \quad \text{2. \textit{Classical Adjugate Identity:}} \quad \text{Defining the adjugate matrix } \operatorname{adj}(A) \in \mathbb{F}^{n, n} \text{ by } \big(\operatorname{adj}(A)\big)_{j, k} := C_{k, j}\text{,} \\[3.5mm]
& \qquad \qquad A \, \operatorname{adj}(A) = \operatorname{adj}(A) \, A = (\det A) I_n. \\[3.5mm]
& \quad \text{3. \textit{Cramer's Rule:}} \quad \text{If } \det A \neq 0 \text{ and } b \in \mathbb{F}^n\text{, the unique solution } x = (x_1, \dots, x_n)^{\mathrm{t}} \in \mathbb{F}^n \text{ to } Ax = b \\[2mm]
& \qquad \quad \text{satisfies, for each } k \in \{1, \dots, n\}\text{,} \\[3.5mm]
& \qquad \qquad x_k = \frac{\det A_{[k \leftarrow b]}}{\det A}, \\[3.5mm]
& \qquad \quad \text{where } A_{[k \leftarrow b]} \text{ is the matrix obtained by replacing column } k \text{ of } A \text{ with } b.
\end{align}
$$
(see [[Proof of Cofactor Expansion, Classical Adjugate Identity, and Cramers Rule]])

Finally, over $\mathbb{C}$, the determinant is uniquely characterized among all scalar-valued functions on $\mathbb{C}^{n, n}$ solely by multiplicativity and its behavior on diagonal matrices:
$$
\begin{align}
& \textbf{Theorem: Multiplicative Uniqueness of the Matrix Determinant over } \mathbb{C} \\[5mm]
& \quad \text{Let } n \ge 1 \text{ be a positive integer and suppose } \delta : \mathbb{C}^{n, n} \to \mathbb{C} \text{ satisfies:} \\[2mm]
& \quad \text{1. } \delta(AB) = \delta(A)\delta(B) \text{ for all } A, B \in \mathbb{C}^{n, n}\text{; and} \\[2mm]
& \quad \text{2. } \delta(D) = D_{1,1} \cdots D_{n,n} \text{ for every diagonal matrix } D \in \mathbb{C}^{n, n}. \\[2mm]
& \quad \text{Then } \delta(A) = \det A \text{ for all } A \in \mathbb{C}^{n, n}.
\end{align}
$$
(see [[Proof of Multiplicative Uniqueness of the Matrix Determinant over C]])

---
# Applied Worked Examples

>[!example]- Example: Liouville Phase-Space Volume Conservation (Statistical Mechanics)
>In classical statistical mechanics, a one-dimensional harmonic oscillator of unit mass and natural angular frequency $\omega = 2$ evolves in phase space $V = \mathbb{R}^2$ with state vector $z(t) = \big(q(t), p(t)\big)^{\mathrm{t}}$ under the linear differential equation $\dot{z}(t) = A z(t)$, where:
>$$
>\begin{gather}
>A := \begin{pmatrix} 0 & 1 \\ -4 & 0 \end{pmatrix}. \tag{1}
>\end{gather}
>$$
>The time-$t$ Hamiltonian flow operator $\Phi_t \in \mathcal{L}(\mathbb{R}^2)$ has standard-basis matrix:
>$$
>\begin{gather}
>M(t) := \begin{pmatrix} \cos(2t) & \frac{1}{2}\sin(2t) \\ -2\sin(2t) & \cos(2t) \end{pmatrix}. \tag{2}
>\end{gather}
>$$
>Verify that $\Phi_t$ preserves two-dimensional phase-space area for all $t \in \mathbb{R}$ via *Theorem: Volume Scaling Law for Linear Operators on $\mathbb{R}^n$*, compute the image of the initial ensemble $\Omega_0 := [0, 2] \times [0, 3]$ at $t = \frac{\pi}{4}$ explicitly, and confirm infinitesimal volume conservation at $t = 0$ via *Proposition: First-Order Determinant Perturbation Formula (Jacobi's Trace Identity)*.
>
>**Step 1 (Compute $\det \Phi_t$ for All $t \in \mathbb{R}$):**
>By *Definition: Determinant of a Square Matrix* and *Theorem: Leibniz Permutation Expansion Formula for the Matrix Determinant* applied to step 2 for $n = 2$:
>$$
>\det \Phi_t = \det M(t) = \cos(2t)\cos(2t) - (-2\sin(2t))\left(\frac{1}{2}\sin(2t)\right) = \cos^2(2t) + \sin^2(2t) = 1.
>$$
>Because $|\det \Phi_t| = 1$ for every $t \in \mathbb{R}$, *Theorem: Volume Scaling Law for Linear Operators on $\mathbb{R}^n$* guarantees that for every measurable ensemble $\Omega_0 \subseteq \mathbb{R}^2$,
>$$
>\operatorname{volume}\big(\Phi_t(\Omega_0)\big) = |\det \Phi_t| \operatorname{volume}(\Omega_0) = 1 \cdot \operatorname{volume}(\Omega_0) = \operatorname{volume}(\Omega_0),
>$$
>which is Liouville's theorem for this linear Hamiltonian flow.
>
>**Step 2 (Explicit Ensemble Evolution at $t = \frac{\pi}{4}$):**
>The initial ensemble $\Omega_0 = [0, 2] \times [0, 3]$ has area $\operatorname{volume}(\Omega_0) = 2 \cdot 3 = 6$. At $t = \frac{\pi}{4}$, step 2 becomes:
>$$
>M\!\left(\frac{\pi}{4}\right) = \begin{pmatrix} 0 & \frac{1}{2} \\ -2 & 0 \end{pmatrix}.
>$$
>An arbitrary point $(q, p)^{\mathrm{t}} \in [0, 2] \times [0, 3]$ maps to $\left(\frac{1}{2}p, -2q\right)^{\mathrm{t}}$, so $\Phi_{\pi/4}(\Omega_0) = \left[0, \frac{3}{2}\right] \times [-4, 0]$. Its area is $\frac{3}{2} \cdot 4 = 6 = \operatorname{volume}(\Omega_0)$, even though $M(\pi/4)$ shears the aspect ratio of the rectangle and is not orthogonal.
>
>**Step 3 (Infinitesimal Incompressibility via Jacobi's Trace Identity):**
>For small $t$, $\Phi_t = I_2 + t A + O(t^2)$. Applying *Proposition: First-Order Determinant Perturbation Formula (Jacobi's Trace Identity)* to $A$ in step 1 gives:
>$$
>\left.\frac{d}{dt}\right|_{t=0} \det(I_2 + t A) = \operatorname{tr} A = 0 + 0 = 0,
>$$
>confirming that the phase-space volume expansion rate vanishes identically at $t = 0$.

>[!example]- Example: Invertibility of the Discrete Fourier Transform via Vandermonde Determinant (Digital Signal Processing)
>In digital signal processing, the $4$-point Discrete Fourier Transform (DFT) on $\mathbb{C}^4$ maps a time-domain signal $x \in \mathbb{C}^4$ to its frequency-domain spectrum $y = F_4 x$, where $F_4 \in \mathbb{C}^{4, 4}$ is constructed from the primitive $4$-th root of unity $\omega := e^{-2\pi i / 4} = -i$ via $(F_4)_{j, k} := \omega^{(j-1)(k-1)}$:
>$$
>\begin{gather}
>F_4 := \begin{pmatrix} 1 & 1 & 1 & 1 \\ 1 & -i & -1 & i \\ 1 & -1 & 1 & -1 \\ 1 & i & -1 & -i \end{pmatrix}. \tag{3}
>\end{gather}
>$$
>Compute $\det F_4$ using *Theorem: Determinant of the Vandermonde Matrix*, certify invertibility and find $\det(F_4^{-1})$ via *Theorem: Invertibility Criterion and Inverse Determinant Identity*, and verify consistency with the unitary normalized DFT matrix $U_4 := \frac{1}{2} F_4$ via *Proposition: Determinant Modulus of Unitary Operators and Positivity for Positive Operators*.
>
>**Step 1 (Recognize Vandermonde Structure and Compute $\det F_4$):**
>In step 3, row $j$ has entries $(1, \beta_j, \beta_j^2, \beta_j^3)$ with nodes $\beta_1 = 1$, $\beta_2 = -i$, $\beta_3 = -1$, and $\beta_4 = i$. Applying *Theorem: Determinant of the Vandermonde Matrix* gives:
>$$
>\det F_4 = \prod_{1 \le j < k \le 4} (\beta_k - \beta_j).
>$$
>Grouping the six factors by $j \in \{1, 2, 3\}$:
>- For $j = 1$: $(\beta_2 - \beta_1)(\beta_3 - \beta_1)(\beta_4 - \beta_1) = (-i - 1)(-1 - 1)(i - 1) = (-2)\big((-1)^2 - i^2\big) = (-2)(2) = -4$.
>- For $j = 2$: $(\beta_3 - \beta_2)(\beta_4 - \beta_2) = (-1 + i)(i + i) = (-1 + i)(2i) = -2(1 + i)$.
>- For $j = 3$: $\beta_4 - \beta_3 = i - (-1) = 1 + i$.
>
>Multiplying all factors yields:
>$$
>\det F_4 = (-4)\big(-2(1 + i)\big)(1 + i) = 8(1 + i)^2 = 8(1 + 2i - 1) = 16i.
>$$
>
>**Step 2 (Certify Invertibility and $\det(F_4^{-1})$):**
>Because $\det F_4 = 16i \neq 0$, *Theorem: Invertibility Criterion and Inverse Determinant Identity* guarantees that $F_4$ is invertible—ensuring exact signal recovery via the inverse DFT—and gives:
>$$
>\det(F_4^{-1}) = \frac{1}{\det F_4} = \frac{1}{16i} = -\frac{i}{16}.
>$$
>
>**Step 3 (Verify via the Unitary Normalized DFT $U_4 = \frac{1}{2} F_4$):**
>Direct inner products of columns of $F_4$ show $F_4^* F_4 = 4 I_4$, so $U_4 := \frac{1}{2} F_4$ satisfies $U_4^* U_4 = I_4$ and is therefore unitary. By *Proposition: Elementary Scaling and Eigenbasis Identities for Operator Determinants* on $\mathbb{C}^4$ ($n = 4$):
>$$
>\det U_4 = \left(\frac{1}{2}\right)^4 \det F_4 = \frac{1}{16}(16i) = i,
>$$
>so $|\det U_4| = |i| = 1$, in agreement with *Proposition: Determinant Modulus of Unitary Operators and Positivity for Positive Operators*.

>[!example]- Example: Aeroelastic Flutter Stability via Characteristic Polynomial and Block-Triangular Determinants (Aerospace Engineering)
>In linear aeroelasticity, a coupled wing-bending and torsion model with one-way aerodynamic coupling is governed by the state-space matrix $A \in \mathbb{R}^{4, 4}$:
>$$
>\begin{gather}
>A := \begin{pmatrix} A_1 & B \\ 0 & A_2 \end{pmatrix}, \qquad A_1 := \begin{pmatrix} 0 & 1 \\ -5 & -2 \end{pmatrix}, \qquad A_2 := \begin{pmatrix} 0 & 1 \\ -13 & -4 \end{pmatrix}, \qquad B := \begin{pmatrix} 0 & 2 \\ 1 & -1 \end{pmatrix}. \tag{4}
>\end{gather}
>$$
>Compute the characteristic polynomial $p(z) := \det(z I_4 - A)$ via *Proposition: Determinant of Upper-Triangular and Block Upper-Triangular Matrices*, find all eigenvalues to assess flutter stability ($\operatorname{Re}(\lambda) < 0$), and verify the trace and determinant coefficients via *Theorem: Trace and Determinant Coefficients of the Characteristic Polynomial*.
>
>**Step 1 (Factorize $\det(z I_4 - A)$ via Block Upper-Triangularity):**
>From step 4, the matrix $z I_4 - A$ is block upper-triangular:
>$$
>z I_4 - A = \begin{pmatrix} z I_2 - A_1 & -B \\ 0 & z I_2 - A_2 \end{pmatrix}.
>$$
>By *Definition: Characteristic Polynomial of a Linear Operator over $\mathbb{F}$* and *Proposition: Determinant of Upper-Triangular and Block Upper-Triangular Matrices*:
>$$
>p(z) = \det(z I_2 - A_1)\det(z I_2 - A_2).
>$$
>Evaluating each $2 \times 2$ block determinant directly:
>$$
>\det(z I_2 - A_1) = \det \begin{pmatrix} z & -1 \\ 5 & z + 2 \end{pmatrix} = z(z + 2) + 5 = z^2 + 2z + 5,
>$$
>$$
>\det(z I_2 - A_2) = \det \begin{pmatrix} z & -1 \\ 13 & z + 4 \end{pmatrix} = z(z + 4) + 13 = z^2 + 4z + 13.
>$$
>
>**Step 2 (Determine Eigenvalues and Assess Flutter Stability):**
>By *Corollary: Eigenvalue Characterization via the Determinant* (applied over $\mathbb{C}$), the complex eigenvalues are the roots of $z^2 + 2z + 5 = 0$ and $z^2 + 4z + 13 = 0$:
>$$
>\lambda_{1, 2} = \frac{-2 \pm \sqrt{4 - 20}}{2} = -1 \pm 2i, \qquad \lambda_{3, 4} = \frac{-4 \pm \sqrt{16 - 52}}{2} = -2 \pm 3i.
>$$
>Because every eigenvalue has strictly negative real part ($\operatorname{Re}(\lambda) \in \{-1, -2\} < 0$), all aeroelastic perturbations decay exponentially and the wing is flutter-stable.
>
>**Step 3 (Verify Trace and Determinant Coefficients):**
>Expanding $p(z) = (z^2 + 2z + 5)(z^2 + 4z + 13)$ yields:
>$$
>p(z) = z^4 + (2 + 4)z^3 + (13 + 8 + 5)z^2 + (26 + 20)z + 65 = z^4 + 6z^3 + 26z^2 + 46z + 65.
>$$
>From step 4, $\operatorname{tr} A = 0 + (-2) + 0 + (-4) = -6$ and $\det A = (\det A_1)(\det A_2) = 5 \cdot 13 = 65$. Thus the coefficient of $z^3$ is $-\operatorname{tr} A = 6$ and the constant term is $(-1)^4 \det A = 65$, matching *Theorem: Trace and Determinant Coefficients of the Characteristic Polynomial*.

>[!example]- Example: Hadamard Matrix Optimality for Maximum-Volume Signal Constellations (Information Theory & Coding)
>In four-channel orthogonal code-division multiplexing, a signal constellation matrix $A \in \mathbb{R}^{4, 4}$ has entries constrained by peak amplitude $|A_{j, k}| \le c = 2$ for all $j, k \in \{1, 2, 3, 4\}$. Consider the scaled Sylvester–Hadamard matrix:
>$$
>\begin{gather}
>A := 2 \begin{pmatrix} 1 & 1 & 1 & 1 \\ 1 & -1 & 1 & -1 \\ 1 & 1 & -1 & -1 \\ 1 & -1 & -1 & 1 \end{pmatrix} = \begin{pmatrix} 2 & 2 & 2 & 2 \\ 2 & -2 & 2 & -2 \\ 2 & 2 & -2 & -2 \\ 2 & -2 & -2 & 2 \end{pmatrix}. \tag{5}
>\end{gather}
>$$
>Determine the upper bound on $|\det A|$ from *Theorem: Hadamard's Determinant Inequality and Equality Characterization*, verify that $A$ achieves exact equality in both Hadamard's inequality and the entrywise bound, and compute $\det A$ directly using *Proposition: Elementary Row and Column Operations on Determinants*.
>
>**Step 1 (Evaluate Hadamard's Upper Bound):**
>For $n = 4$ and $c = 2$, the entrywise bound in *Theorem: Hadamard's Determinant Inequality and Equality Characterization* gives:
>$$
>|\det A| \le c^n n^{n/2} = 2^4 \cdot 4^{4/2} = 16 \cdot 16 = 256.
>$$
>
>**Step 2 (Verify Column Orthogonality and Equality):**
>Denote the columns of $A$ in step 5 by $v_1, v_2, v_3, v_4 \in \mathbb{R}^4$. Each column has Euclidean norm:
>$$
>\|v_k\| = \sqrt{2^2 + 2^2 + 2^2 + 2^2} = \sqrt{16} = 4,
>$$
>so $\prod_{k=1}^4 \|v_k\| = 4^4 = 256$. Direct dot products show $\langle v_j, v_k \rangle = 0$ for all $j \neq k$, meaning $A^{\mathrm{t}} A = 16 I_4$. Taking determinants via *Theorem: Multiplicativity of the Determinant for Operators and Matrices* and *Theorem: Determinant of Transpose, Dual, and Adjoint* gives:
>$$
>(\det A)^2 = (\det A^{\mathrm{t}})(\det A) = \det(A^{\mathrm{t}} A) = \det(16 I_4) = 16^4,
>$$
>whence $|\det A| = 16^2 = 256 = \prod_{k=1}^4 \|v_k\|$. Thus $A$ attains the theoretical maximum volume under the peak-amplitude constraint $|A_{j, k}| \le 2$.
>
>**Step 3 (Compute $\det A$ with Sign via Row Operations):**
>Factoring $2$ out of each of the $4$ rows of $A$ multiplies the determinant by $2^4 = 16$ (*Proposition: Elementary Row and Column Operations on Determinants*). On the remaining $\pm 1$ matrix, subtracting row 1 from rows 2, 3, and 4 leaves the determinant unchanged and yields:
>$$
>\det A = 16 \det \begin{pmatrix} 1 & 1 & 1 & 1 \\ 0 & -2 & 0 & -2 \\ 0 & 0 & -2 & -2 \\ 0 & -2 & -2 & 0 \end{pmatrix}.
>$$
>Subtracting row 2 from row 4 and then subtracting row 3 from row 4 yields an upper-triangular matrix with diagonal entries $(1, -2, -2, 4)$, so by *Proposition: Determinant of Upper-Triangular and Block Upper-Triangular Matrices*:
>$$
>\det A = 16 \det \begin{pmatrix} 1 & 1 & 1 & 1 \\ 0 & -2 & 0 & -2 \\ 0 & 0 & -2 & -2 \\ 0 & 0 & 0 & 4 \end{pmatrix} = 16 \cdot 1 \cdot (-2) \cdot (-2) \cdot 4 = 256.
>$$

>[!example]- Example: Comparative Statics in a Multi-Sector Leontief Input–Output Model via Cramer's Rule (Quantitative Economics)
>Consider a three-sector economy (Manufacturing, Energy, Services) modeled by the Leontief equilibrium system $L x = d$, where $L := I_3 - C \in \mathbb{R}^{3, 3}$ is the Leontief matrix and $d \in \mathbb{R}^3$ is the final demand vector:
>$$
>\begin{gather}
>L := \begin{pmatrix} 0.8 & -0.2 & 0 \\ -0.2 & 0.8 & -0.2 \\ 0 & -0.2 & 0.8 \end{pmatrix}, \qquad d := \begin{pmatrix} 112 \\ 56 \\ 56 \end{pmatrix}. \tag{6}
>\end{gather}
>$$
>Using *Theorem: Cofactor Expansion, Classical Adjugate Identity, and Cramer's Rule*, compute $\det L$ via cofactor expansion, solve for the equilibrium Manufacturing output $x_1$, and determine the comparative-statics sensitivity $\frac{\partial x_1}{\partial d_2} = (L^{-1})_{1, 2}$ via the adjugate matrix $\operatorname{adj}(L)$.
>
>**Step 1 (Compute $\det L$ via Cofactor Expansion):**
>To work with integer entries, set $M := 10 L = \begin{pmatrix} 8 & -2 & 0 \\ -2 & 8 & -2 \\ 0 & -2 & 8 \end{pmatrix}$. By *Proposition: Elementary Scaling and Eigenbasis Identities for Operator Determinants*, $\det M = 10^3 \det L = 1000 \det L$. Expanding $\det M$ along row 1 via *Theorem: Cofactor Expansion, Classical Adjugate Identity, and Cramer's Rule*:
>$$
>C_{1, 1} = \det \begin{pmatrix} 8 & -2 \\ -2 & 8 \end{pmatrix} = 64 - 4 = 60, \qquad C_{1, 2} = -\det \begin{pmatrix} -2 & -2 \\ 0 & 8 \end{pmatrix} = -(-16) = 16.
>$$
>Because $M_{1, 3} = 0$, the expansion along row 1 gives:
>$$
>\det M = 8(60) + (-2)(16) = 480 - 32 = 448,
>$$
>and therefore $\det L = \frac{448}{1000} = 0.448 \neq 0$.
>
>**Step 2 (Solve for $x_1$ via Cramer's Rule):**
>The system $L x = d$ is equivalent to $M x = 10 d = (1120, 560, 560)^{\mathrm{t}}$. Replacing column 1 of $M$ with $10 d$ yields:
>$$
>M_{[1 \leftarrow 10d]} = \begin{pmatrix} 1120 & -2 & 0 \\ 560 & 8 & -2 \\ 560 & -2 & 8 \end{pmatrix}.
>$$
>Expanding along row 1 gives:
>$$
>\det M_{[1 \leftarrow 10d]} = 1120(64 - 4) - (-2)\big(560(8) - (-2)(560)\big) = 1120(60) + 2(5600) = 67200 + 11200 = 78400.
>$$
>By Cramer's rule (*Theorem: Cofactor Expansion, Classical Adjugate Identity, and Cramer's Rule*):
>$$
>x_1 = \frac{\det M_{[1 \leftarrow 10d]}}{\det M} = \frac{78400}{448} = 175.
>$$
>(By the same procedure, $x_2 = 140$ and $x_3 = 105$.)
>
>**Step 3 (Comparative Statics via the Classical Adjugate Identity):**
>By the classical adjugate identity $M \operatorname{adj}(M) = (\det M) I_3$, the $(1, 2)$-entry of $M^{-1}$ is $\frac{(\operatorname{adj}(M))_{1, 2}}{\det M} = \frac{C_{2, 1}(M)}{\det M}$, where:
>$$
>C_{2, 1}(M) = (-1)^{2+1} \det \begin{pmatrix} -2 & 0 \\ -2 & 8 \end{pmatrix} = -(-16) = 16.
>$$
>Because $L^{-1} = 10 M^{-1}$, the sensitivity of Manufacturing output $x_1$ to a unit increase in Energy final demand $d_2$ is:
>$$
>\frac{\partial x_1}{\partial d_2} = (L^{-1})_{1, 2} = 10 \cdot \frac{16}{448} = \frac{160}{448} = \frac{5}{14} \approx 0.3571.
>$$
