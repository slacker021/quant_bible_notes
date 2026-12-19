---
dg-publish: true
---
# Bilinear Forms and Quadratic Forms
An [[Chapter 1 - Inner Products and Norms|inner product]] on a real vector space $V$ is a map $V \times V \to \mathbb{R}$ that is linear in each argument separately, symmetric, and positive definite. Dropping symmetry and positive definiteness—while permitting the scalar field $\mathbb{F}$ to be either $\mathbb{R}$ or $\mathbb{C}$—yields the general notion of a *bilinear form* on $V$. Bilinear forms provide the natural algebraic setting for coordinate-independent pairings, metric tensors, and skew-symmetric area elements, and they serve as the two-variable foundation for the multilinear alternating forms that govern determinants.

Throughout this chapter, $\mathbb{F}$ denotes either $\mathbb{R}$ or $\mathbb{C}$ ([[Chapter 1 - Formal Vector Fields|scalar fields]]), $V$ and $W$ denote finite-dimensional nonzero vector spaces over $\mathbb{F}$, and $\mathcal{L}(V)$, $I_V$, $V'$, $\mathcal{M}\big(T, (e_1, \dots, e_n)\big)$, and $C^{\mathrm{t}}$ denote [[Chapter 1 - Vector Space of Linear Maps|linear maps]], [[Chapter 4 - Invertibility and Isomorphisms|identity operators]], [[Chapter 6 - Duality|dual spaces]], and [[Chapter 3 - Matrices|matrices and transposes]]. Building on [[Chapter 3 - Subspaces, Sums, and Direct Sums|direct sums]], [[Chapter 3 - Dimension|dimension]], [[Chapter 5 - Products and Quotients of Vector Spaces|product spaces]], [[Chapter 1 - Inner Products and Norms|inner products]], the [[Chapter 2 - The Spectral Theorem|spectral theorem]], and [[Chapter 3 - Positive Operators|positive operators]], this chapter develops the vector space $V^{(2)}$ of bilinear forms, establishes its matrix isomorphism and congruence transformation law under basis change, decomposes $V^{(2)}$ into symmetric and alternating subspaces $V^{(2)}_{\mathrm{sym}} \oplus V^{(2)}_{\mathrm{alt}}$, characterizes quadratic forms via polarization, and proves diagonalization and Sylvester's Law of Inertia.

---
# Bilinear Forms and Matrix Representations

### Definition and Vector Space Structure of $V^{(2)}$
A bilinear form on $V$ is a scalar-valued function of two vector arguments that becomes a linear functional whenever either argument is held fixed:
$$
\begin{align}
& \textbf{Definition: Bilinear Form and the Space } V^{(2)} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional nonzero vector space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}. \\[2mm]
& \quad \text{A \textit{bilinear form} on } V \text{ is a function } \beta : V \times V \to \mathbb{F} \text{ such that the maps} \\[3.5mm]
& \qquad \qquad v \mapsto \beta(v, u) \qquad \text{and} \qquad v \mapsto \beta(u, v) \\[3.5mm]
& \quad \text{are both linear functionals on } V \text{ (elements of } V'\text{) for every } u \in V. \\[2mm]
& \quad \text{The set of all bilinear forms on } V \text{ is denoted by } V^{(2)}.
\end{align}
$$

>[!danger]+ Intuition: Two-Slot Coupling Linear in Each Channel
>A linear functional $\varphi \in V'$ measures a single vector against a fixed covector direction. A bilinear form $\beta \in V^{(2)}$ couples two vectors $(u, v) \in V \times V$ into a scalar $\beta(u, v)$ so that scaling or summing either input independently scales or sums the output. Over $\mathbb{F} = \mathbb{R}$, a real inner product $\langle \cdot, \cdot \rangle$ is a special case that additionally enforces symmetry and positivity; over $\mathbb{F} = \mathbb{C}$, a complex inner product is *not* a bilinear form because complex scalars emerge from the second slot as their complex conjugates rather than linearly.

Because $V \times V$ is itself a [[Chapter 5 - Products and Quotients of Vector Spaces|product vector space]] under componentwise operations, one might ask whether a nonzero bilinear form can simultaneously be a linear functional on $V \times V$. Scaling both arguments by $\lambda \in \mathbb{F}$ multiplies a bilinear form by $\lambda^2$ rather than $\lambda$, forcing any map that is simultaneously bilinear and linear on $V \times V$ to vanish identically:
$$
\begin{align}
& \textbf{Proposition: Vector Space Structure of } V^{(2)} \textbf{ and Zero-Intersection with Linear Functionals on } V \times V \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional nonzero vector space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}. \text{ Then:} \\[3.5mm]
& \qquad \text{1. \textit{Vector Space Structure:}} \quad \text{Under pointwise addition } (\beta_1 + \beta_2)(u, v) := \beta_1(u, v) + \beta_2(u, v) \\[2mm]
& \qquad \quad \text{and pointwise scalar multiplication } (\lambda \beta)(u, v) := \lambda \beta(u, v)\text{, the set } V^{(2)} \text{ is a vector space over } \mathbb{F}. \\[2mm]
& \qquad \text{2. \textit{Trivial Intersection with } } (V \times V)'\text{:} \quad \text{If } \beta \in V^{(2)} \text{ is also a linear functional on the product} \\[2mm]
& \qquad \quad \text{vector space } V \times V\text{, then } \beta = 0.
\end{align}
$$
(see [[Proof of Vector Space Structure of Bilinear Forms and Linear-Bilinear Triviality]])

### Matrix of a Bilinear Form and Isomorphism with $\mathbb{F}^{n, n}$
Just as a linear operator $T \in \mathcal{L}(V)$ is encoded relative to an ordered basis $(e_1, \dots, e_n)$ by its [[Chapter 3 - Matrices|matrix]] $\mathcal{M}\big(T, (e_1, \dots, e_n)\big) \in \mathbb{F}^{n, n}$, a bilinear form $\beta \in V^{(2)}$ is completely determined by its pairwise evaluations on the basis vectors:
$$
\begin{align}
& \textbf{Definition: Matrix of a Bilinear Form} \\[5mm]
& \quad \text{Suppose } \beta \in V^{(2)} \text{ is a bilinear form on } V \text{ and } (e_1, \dots, e_n) \text{ is an ordered basis of } V. \\[2mm]
& \quad \text{The \textit{matrix of } } \beta \text{ \textit{with respect to } } (e_1, \dots, e_n)\text{, denoted } \mathcal{M}(\beta) \text{ or } \mathcal{M}\big(\beta, (e_1, \dots, e_n)\big) \in \mathbb{F}^{n, n}\text{,} \\[2mm]
& \quad \text{is the } n\text{-by-}n \text{ matrix whose entry in row } j\text{, column } k \text{ is:} \\[3.5mm]
& \qquad \qquad \mathcal{M}(\beta)_{j, k} := \beta(e_j, e_k) \qquad \text{for all } j, k \in \{1, \dots, n\}.
\end{align}
$$

>[!danger]+ Intuition: Interaction Table Across Basis Vectors
>If $(e_1, \dots, e_n)$ represents $n$ elementary modes of $V$, then $\mathcal{M}(\beta)_{j, k} = \beta(e_j, e_k)$ records the coupling coefficient between mode $e_j$ in the left slot and mode $e_k$ in the right slot. Expanding any two vectors $u = \sum_{j=1}^n x_j e_j$ and $v = \sum_{k=1}^n y_k e_k$ by bilinearity gives $\beta(u, v) = \sum_{k=1}^n \sum_{j=1}^n \mathcal{M}(\beta)_{j, k} x_j y_k = x^{\mathrm{t}} \mathcal{M}(\beta) y$, so the $n^2$ entries of $\mathcal{M}(\beta)$ encode $\beta$ without loss of information.

This coordinate encoding establishes a linear isomorphism between $V^{(2)}$ and $\mathbb{F}^{n, n}$, immediately fixing the dimension of $V^{(2)}$:
$$
\begin{align}
& \textbf{Theorem: Matrix Isomorphism and Dimension of } V^{(2)} \\[5mm]
& \quad \text{Let } (e_1, \dots, e_n) \text{ be a basis of } V \text{ (so } n = \dim V \ge 1\text{). Then the map} \\[3.5mm]
& \qquad \qquad \beta \longmapsto \mathcal{M}\big(\beta, (e_1, \dots, e_n)\big) \\[3.5mm]
& \quad \text{is a linear isomorphism of } V^{(2)} \text{ onto } \mathbb{F}^{n, n}\text{, with inverse } A \longmapsto \beta_A \text{ given by} \\[3.5mm]
& \qquad \qquad \beta_A\left(\sum_{j=1}^n x_j e_j,\, \sum_{k=1}^n y_k e_k\right) := \sum_{k=1}^n \sum_{j=1}^n A_{j, k} x_j y_k. \\[3.5mm]
& \quad \text{Furthermore, } \dim V^{(2)} = (\dim V)^2 = n^2.
\end{align}
$$
(see [[Proof of Matrix Isomorphism and Dimension of Bilinear Forms]])

### Composition with Operators and Congruence Under Basis Change
Precomposing either slot of a bilinear form $\beta \in V^{(2)}$ with a linear operator $T \in \mathcal{L}(V)$ produces a new bilinear form whose matrix is obtained by right-multiplying by $\mathcal{M}(T)$ or left-multiplying by $\mathcal{M}(T)^{\mathrm{t}}$:
$$
\begin{align}
& \textbf{Proposition: Matrix of a Bilinear Form Composed with an Operator} \\[5mm]
& \quad \text{Suppose } \beta \in V^{(2)} \text{ and } T \in \mathcal{L}(V). \text{ Define bilinear forms } \alpha, \rho \in V^{(2)} \text{ by} \\[3.5mm]
& \qquad \qquad \alpha(u, v) := \beta(u, Tv) \qquad \text{and} \qquad \rho(u, v) := \beta(Tu, v) \qquad \text{for all } u, v \in V. \\[3.5mm]
& \quad \text{For any basis } (e_1, \dots, e_n) \text{ of } V\text{, the matrices with respect to } (e_1, \dots, e_n) \text{ satisfy:} \\[3.5mm]
& \qquad \qquad \mathcal{M}(\alpha) = \mathcal{M}(\beta)\mathcal{M}(T) \qquad \text{and} \qquad \mathcal{M}(\rho) = \mathcal{M}(T)^{\mathrm{t}} \mathcal{M}(\beta).
\end{align}
$$
(see [[Proof of Matrix of a Bilinear Form Composed with an Operator]])

Applying the [[Proof of Matrix of a Bilinear Form Composed with an Operator|matrix-composition formula for bilinear forms]] to both slots simultaneously with the change-of-basis operator $T$ sending $f_k \mapsto e_k$ yields the fundamental transformation law for matrices of bilinear forms—*congruence*, in contrast to the [[Chapter 4 - Invertibility and Isomorphisms|similarity]] law $C^{-1}BC$ for linear operators:
$$
\begin{align}
& \textbf{Theorem: Change-of-Basis Congruence Formula for Bilinear Forms} \\[5mm]
& \quad \text{Suppose } \beta \in V^{(2)}\text{, and let } (e_1, \dots, e_n) \text{ and } (f_1, \dots, f_n) \text{ be bases of } V. \text{ Set} \\[3.5mm]
& \qquad \qquad A := \mathcal{M}\big(\beta, (e_1, \dots, e_n)\big), \qquad B := \mathcal{M}\big(\beta, (f_1, \dots, f_n)\big), \\[2mm]
& \qquad \qquad C := \mathcal{M}\big(I_V, (e_1, \dots, e_n), (f_1, \dots, f_n)\big). \\[3.5mm]
& \quad \text{Then:} \\[3.5mm]
& \qquad \qquad A = C^{\mathrm{t}} B C.
\end{align}
$$
(see [[Proof of Change-of-Basis Congruence Formula for Bilinear Forms]])

```easy-tikz
title $\text{Basis-Matrix Congruence vs. Operator Similarity}$
xlabel $x_1$
ylabel $x_2$
show x from -1.5 to 13.5 and y from -0.8 to 7.6
axes on the edges
equal scale
size 12 x 8
mark (2.2, 5.5), in teal, large
write "$f\\text{-basis: } (f_1, \\dots, f_n)$" at (2.2, 6.6) in teal, above
write "$B = \\mathcal{M}(\\beta, f)$ or $\\mathcal{M}(T, f)$" at (2.2, 5.85) in teal, above
mark (9.8, 5.5), in orange, large
write "$e\\text{-basis: } (e_1, \\dots, e_n)$" at (9.8, 6.6) in orange, above
write "$e_k = \\sum_m C_{m,k} f_m$" at (9.8, 5.85) in orange, above
mark (2.2, 1.5), in purple, large
write "$\\text{Linear Operator } T \\in \\mathcal{L}(V)$" at (2.2, 1.1) in purple, below
write "$\\mathcal{M}(T, e) = C^{-1} B C \\text{ (Similarity)}$" at (2.2, 0.3) in purple, below
mark (9.8, 1.5), in green, large
write "$\\text{Bilinear Form } \\beta \\in V^{(2)}$" at (9.8, 1.1) in green, below
write "$\\mathcal{M}(\\beta, e) = C^{\\mathrm{t}} B C \\text{ (Congruence)}$" at (9.8, 0.3) in green, below
draw an arrow from (2.6, 5.5) to (9.4, 5.5) in teal, very thick
write "$C = \\mathcal{M}(I_V, e, f)$" at (6.0, 5.3) in teal, below
draw an arrow from (2.2, 5.1) to (2.2, 1.9) in purple, very thick
write "$\\text{Contravariant output}$" at (2.45, 3.1) in purple, right
draw an arrow from (9.8, 5.1) to (9.8, 1.9) in green, very thick
write "$\\text{Two covariant slots}$" at (9.55, 4.0) in green, left
draw an arrow from (2.6, 1.5) to (9.4, 1.5) in red, dashed
write "$C^{\\mathrm{t}} = C^{-1} \\iff C \\text{ orthogonal}$" at (6.0, 1.7) in red, above
```

>[!info]+ Remark: Why Congruence Uses $C^{\mathrm{t}}$ Instead of $C^{-1}$
>For a linear operator $T \in \mathcal{L}(V)$, changing bases transforms input coordinates by $C$ and output coordinates by $C^{-1}$, yielding $\mathcal{M}(T, e) = C^{-1} B C$. For a bilinear form $\beta \in V^{(2)}$, the output is a basis-independent scalar in $\mathbb{F}$, whereas *both* input slots transform covariantly via $C$: if $[u]_f = C [u]_e$ and $[v]_f = C [v]_e$, then $\beta(u, v) = [u]_f^{\mathrm{t}} B [v]_f = [u]_e^{\mathrm{t}} (C^{\mathrm{t}} B C) [v]_e$. Consequently, similarity and congruence coincide precisely when $C^{\mathrm{t}} = C^{-1}$—that is, when $C$ is a real orthogonal matrix.

### Operator Representation on Real Inner Product Spaces
When $V$ is a finite-dimensional real [[Chapter 1 - Inner Products and Norms|inner product space]], the Riesz representation mechanism locks every bilinear form on $V$ to a unique linear operator on $V$ and characterizes inner products via [[Chapter 3 - Positive Operators|positive operators]]:
$$
\begin{align}
& \textbf{Proposition: Operator Representation of Bilinear Forms on Real Inner Product Spaces} \\[5mm]
& \quad \text{Suppose } V \text{ is a finite-dimensional nonzero real inner product space with inner product } \langle \cdot, \cdot \rangle\text{,} \\[2mm]
& \quad \text{and let } \beta \in V^{(2)}. \text{ Then:} \\[3.5mm]
& \qquad \text{1. \textit{Unique Operator Representation:}} \quad \text{There exists a unique operator } T \in \mathcal{L}(V) \text{ such that} \\[3.5mm]
& \qquad \qquad \beta(u, v) = \langle u, Tv \rangle \qquad \text{for all } u, v \in V. \\[3.5mm]
& \qquad \text{2. \textit{Inner Product Characterization:}} \quad \beta \text{ is an inner product on } V \text{ if and only if } T \text{ is an} \\[2mm]
& \qquad \quad \text{invertible positive operator on } V.
\end{align}
$$
(see [[Proof of Operator Representation of Bilinear Forms on Real Inner Product Spaces]])

---
# Symmetric and Alternating Bilinear Forms

### Symmetric Bilinear Forms and Diagonalization
Symmetry of a bilinear form mirrors the symmetry of a real inner product without requiring positive definiteness:
$$
\begin{align}
& \textbf{Definition: Symmetric Bilinear Form, } V^{(2)}_{\mathrm{sym}}\textbf{, and Symmetric Matrix} \\[5mm]
& \quad \text{A bilinear form } \rho \in V^{(2)} \text{ is called \textit{symmetric} if} \\[3.5mm]
& \qquad \qquad \rho(u, w) = \rho(w, u) \qquad \text{for all } u, w \in V. \\[3.5mm]
& \quad \text{The set of all symmetric bilinear forms on } V \text{ is denoted by } V^{(2)}_{\mathrm{sym}}. \\[2mm]
& \quad \text{A square matrix } A \in \mathbb{F}^{n, n} \text{ is called \textit{symmetric} if } A = A^{\mathrm{t}}.
\end{align}
$$

>[!danger]+ Intuition: Order-Independent Pairings and Self-Adjoint Couplings
>A symmetric bilinear form $\rho \in V^{(2)}_{\mathrm{sym}}$ assigns identical scalar values regardless of which vector enters the left slot and which enters the right slot. On a real inner product space, $\rho(u, w) = \langle u, Tw \rangle$ is symmetric if and only if $T$ is self-adjoint; on $\mathcal{L}(V)$, the [[Chapter 4 - Trace and Its Connection Between Matrices and Operators|trace]] pairing $(S, T) \mapsto \operatorname{tr}(ST)$ is symmetric because $\operatorname{tr}(ST) = \operatorname{tr}(TS)$.

Unlike a linear operator—whose matrix can be symmetric in one basis and non-symmetric in another—a bilinear form has a symmetric matrix in *every* basis or in *no* basis, and symmetry is completely equivalent to diagonalizability:
$$
\begin{align}
& \textbf{Theorem: Diagonalizability and Symmetry Equivalence for Bilinear Forms} \\[5mm]
& \quad \text{Suppose } \rho \in V^{(2)} \text{ is a bilinear form on } V. \text{ Then the following conditions are equivalent:} \\[3.5mm]
& \qquad \text{(a)} \quad \rho \text{ is a symmetric bilinear form on } V\text{.} \\[2mm]
& \qquad \text{(b)} \quad \mathcal{M}\big(\rho, (e_1, \dots, e_n)\big) \text{ is a symmetric matrix for every basis } (e_1, \dots, e_n) \text{ of } V\text{.} \\[2mm]
& \qquad \text{(c)} \quad \mathcal{M}\big(\rho, (e_1, \dots, e_n)\big) \text{ is a symmetric matrix for some basis } (e_1, \dots, e_n) \text{ of } V\text{.} \\[2mm]
& \qquad \text{(d)} \quad \mathcal{M}\big(\rho, (e_1, \dots, e_n)\big) \text{ is a diagonal matrix for some basis } (e_1, \dots, e_n) \text{ of } V.
\end{align}
$$
(see [[Proof of Diagonalizability and Symmetry Equivalence for Bilinear Forms]])

When $V$ is a real inner product space, the [[Chapter 2 - The Spectral Theorem|Real Spectral Theorem]] upgrades the [[Proof of Diagonalizability and Symmetry Equivalence for Bilinear Forms|diagonalizability and symmetry equivalence for bilinear forms]] so that the diagonalizing basis can be chosen *orthonormal* with respect to the inner product on $V$, even when the inner product and the bilinear form $\rho$ are unrelated:
$$
\begin{align}
& \textbf{Theorem: Orthonormal Diagonalization of Symmetric Bilinear Forms on Real Inner Product Spaces} \\[5mm]
& \quad \text{Suppose } V \text{ is a finite-dimensional nonzero real inner product space and } \rho \in V^{(2)}_{\mathrm{sym}} \\[2mm]
& \quad \text{is a symmetric bilinear form on } V. \text{ Then there exists an orthonormal basis } (e_1, \dots, e_n) \text{ of } V \\[2mm]
& \quad \text{such that } \mathcal{M}\big(\rho, (e_1, \dots, e_n)\big) \text{ is a diagonal matrix.}
\end{align}
$$
(see [[Proof of Orthonormal Diagonalization of Symmetric Bilinear Forms on Real Inner Product Spaces]])

>[!warning]+ Warning: Why $\mathbb{F} = \mathbb{R}$ Cannot Be Dropped in Orthonormal Diagonalization
>The proof of [[Proof of Orthonormal Diagonalization of Symmetric Bilinear Forms on Real Inner Product Spaces|orthonormal diagonalization of symmetric bilinear forms on real inner product spaces]] relies on two facts that hold over $\mathbb{R}$ but fail over $\mathbb{C}$:
>1. **Symmetric Versus Self-Adjoint:** Over $\mathbb{R}$, a matrix $B = B^{\mathrm{t}}$ equals its conjugate transpose $B^*$, so the operator $T$ with $\mathcal{M}(T, f) = B$ in an orthonormal basis $f$ is self-adjoint. Over $\mathbb{C}$, a complex symmetric matrix ($B = B^{\mathrm{t}}$) need not be Hermitian ($B = B^*$) and need not even be normal ($B^* B = B B^*$). For instance,
>$$
>\begin{gather}
>B := \begin{pmatrix} 1 & i \\ i & -1 \end{pmatrix} \tag{1}
>\end{gather}
>$$
>satisfies $B^{\mathrm{t}} = B$, yet $B^* B = \begin{pmatrix} 2 & -2i \\ 2i & 2 \end{pmatrix} \neq \begin{pmatrix} 2 & 2i \\ -2i & 2 \end{pmatrix} = B B^*$; indeed $B^2 = 0$, so $B$ is a nonzero nilpotent matrix and cannot be unitarily diagonalized.
>2. **Unitary Congruence Versus Unitary Similarity:** For a unitary change-of-basis matrix $U$ over $\mathbb{C}$, $U^{-1} = U^*$, whereas the [[Proof of Change-of-Basis Congruence Formula for Bilinear Forms|change-of-basis congruence formula]] uses $U^{\mathrm{t}}$ rather than $U^*$. Thus $U^{\mathrm{t}} B U$ does not equal $U^{-1} B U$ for nonreal unitary matrices $U$.

### Alternating Bilinear Forms and the Direct-Sum Decomposition
At the opposite extreme from symmetric bilinear forms lie the *alternating* bilinear forms, which vanish whenever both inputs are equal:
$$
\begin{align}
& \textbf{Definition: Alternating Bilinear Form and } V^{(2)}_{\mathrm{alt}} \\[5mm]
& \quad \text{A bilinear form } \alpha \in V^{(2)} \text{ is called \textit{alternating} if} \\[3.5mm]
& \qquad \qquad \alpha(v, v) = 0 \qquad \text{for all } v \in V. \\[3.5mm]
& \quad \text{The set of all alternating bilinear forms on } V \text{ is denoted by } V^{(2)}_{\mathrm{alt}}.
\end{align}
$$

>[!danger]+ Intuition: Signed Area and Vanishing Self-Pairing
>An alternating bilinear form $\alpha \in V^{(2)}_{\mathrm{alt}}$ measures oriented two-dimensional area or flux: if both arguments point along the same vector $v$, the spanned parallelogram collapses to zero area, forcing $\alpha(v, v) = 0$. Expanding $\alpha(u + w, u + w) = 0$ shows that swapping the two inputs reverses the sign of the form.

Over $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$, vanishing on the diagonal is equivalent to antisymmetry under argument exchange:
$$
\begin{align}
& \textbf{Proposition: Antisymmetry Characterization of Alternating Bilinear Forms} \\[5mm]
& \quad \text{A bilinear form } \alpha \in V^{(2)} \text{ is alternating if and only if} \\[3.5mm]
& \qquad \qquad \alpha(u, w) = -\alpha(w, u) \qquad \text{for all } u, w \in V.
\end{align}
$$
(see [[Proof of Antisymmetry Characterization of Alternating Bilinear Forms]])

Every bilinear form splits uniquely into the sum of a symmetric bilinear form and an alternating bilinear form, partitioning $V^{(2)}$ into a [[Chapter 3 - Subspaces, Sums, and Direct Sums|direct sum]] with exact subspace dimensions:
$$
\begin{align}
& \textbf{Theorem: Direct-Sum Decomposition of Bilinear Forms into Symmetric and Alternating Parts} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional nonzero vector space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\} \text{ with } n := \dim V \ge 1. \\[2mm]
& \quad \text{Then } V^{(2)}_{\mathrm{sym}} \text{ and } V^{(2)}_{\mathrm{alt}} \text{ are subspaces of } V^{(2)}\text{,} \\[3.5mm]
& \qquad \qquad V^{(2)} = V^{(2)}_{\mathrm{sym}} \oplus V^{(2)}_{\mathrm{alt}}, \\[3.5mm]
& \quad \text{and their dimensions are given by:} \\[3.5mm]
& \qquad \qquad \dim V^{(2)}_{\mathrm{sym}} = \frac{n(n + 1)}{2} \qquad \text{and} \qquad \dim V^{(2)}_{\mathrm{alt}} = \frac{n(n - 1)}{2}.
\end{align}
$$
(see [[Proof of Direct-Sum Decomposition of Bilinear Forms into Symmetric and Alternating Parts]])

>[!info]+ Remark: Role of $\operatorname{char}(\mathbb{F}) \neq 2$ in Symmetrization and Polarization
>The direct-sum decomposition $\beta = \rho + \alpha$ in the [[Proof of Direct-Sum Decomposition of Bilinear Forms into Symmetric and Alternating Parts|direct-sum decomposition of bilinear forms into symmetric and alternating parts]] writes $\rho(u, w) = \frac{1}{2}\big(\beta(u, w) + \beta(w, u)\big)$ and $\alpha(u, w) = \frac{1}{2}\big(\beta(u, w) - \beta(w, u)\big)$, while the [[Proof of Antisymmetry Characterization of Alternating Bilinear Forms|antisymmetry characterization of alternating bilinear forms]] deduces $\alpha(v, v) = 0$ from $2\alpha(v, v) = 0$. Both steps divide by $2$, which is always valid because $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ has characteristic $0 \neq 2$. Over a field of characteristic $2$ (such as $\mathbb{F}_2$), $1 + 1 = 0$, so antisymmetry $\alpha(u, w) = -\alpha(w, u)$ reduces to symmetry, $\alpha(v, v) = 0$ is strictly stronger than $\alpha(u, w) = -\alpha(w, u)$, and $V^{(2)}$ does not split as $V^{(2)}_{\mathrm{sym}} \oplus V^{(2)}_{\mathrm{alt}}$.

---
# Quadratic Forms and Sylvester's Law of Inertia

### Quadratic Forms and Coordinate Representation
Restricting a bilinear form $\beta \in V^{(2)}$ to the diagonal $\{(v, v) : v \in V\}$ produces a homogeneous degree-$2$ scalar function on $V$:
$$
\begin{align}
& \textbf{Definition: Quadratic Form Associated with a Bilinear Form} \\[5mm]
& \quad \text{For a bilinear form } \beta \in V^{(2)}\text{, the function } q_\beta : V \to \mathbb{F} \text{ is defined by} \\[3.5mm]
& \qquad \qquad q_\beta(v) := \beta(v, v) \qquad \text{for all } v \in V. \\[3.5mm]
& \quad \text{A function } q : V \to \mathbb{F} \text{ is called a \textit{quadratic form} on } V \text{ if there exists a bilinear form} \\[2mm]
& \quad \beta \in V^{(2)} \text{ such that } q = q_\beta.
\end{align}
$$

>[!danger]+ Intuition: Energy Functionals and Diagonal Collapse of Skew Parts
>In mechanics, statistics, and optimization, quadratic forms measure kinetic energy $\frac{1}{2}\omega^{\mathrm{t}} I \omega$, portfolio variance $w^{\mathrm{t}} \Sigma w$, or squared distance. Because any alternating bilinear form satisfies $\alpha(v, v) = 0$ for all $v \in V$, decomposing $\beta = \rho + \alpha$ via the [[Proof of Direct-Sum Decomposition of Bilinear Forms into Symmetric and Alternating Parts|direct-sum decomposition of bilinear forms into symmetric and alternating parts]] yields $q_\beta(v) = \rho(v, v) + \alpha(v, v) = q_\rho(v)$: the alternating part is completely invisible on the diagonal.

>[!warning]+ Warning: The Isotropic Cone Is Generally Not a Subspace
>For a symmetric bilinear form $\rho \in V^{(2)}_{\mathrm{sym}}$, the *isotropic cone* (or null cone) $\{v \in V : \rho(v, v) = 0\}$ is closed under scalar multiplication—since $\rho(\lambda v, \lambda v) = \lambda^2 \rho(v, v) = 0$—but it is generally *not* closed under vector addition and therefore is not a subspace of $V$. For example, on $V = \mathbb{R}^2$ with $\rho\big((x_1, x_2), (y_1, y_2)\big) := x_1 y_1 - x_2 y_2$, the vectors $u = (1, 1)$ and $w = (1, -1)$ both lie in the isotropic cone because $\rho(u, u) = 1 - 1 = 0$ and $\rho(w, w) = 1 - 1 = 0$, whereas their sum $u + w = (2, 0)$ satisfies $\rho(u + w, u + w) = 4 \neq 0$. Geometrically, the isotropic cone is the union of two intersecting lines $x_1 = \pm x_2$.

In standard coordinates on $\mathbb{F}^n$, quadratic forms coincide precisely with homogeneous polynomials of degree $2$:
$$
\begin{align}
& \textbf{Proposition: Coordinate Representation of Quadratic Forms on } \mathbb{F}^n \\[5mm]
& \quad \text{Suppose } n \ge 1 \text{ is a positive integer and } q : \mathbb{F}^n \to \mathbb{F} \text{ is a function.} \\[2mm]
& \quad \text{Then } q \text{ is a quadratic form on } \mathbb{F}^n \text{ if and only if there exist scalars } A_{j, k} \in \mathbb{F} \text{ for } j, k \in \{1, \dots, n\} \\[2mm]
& \quad \text{such that} \\[3.5mm]
& \qquad \qquad q(x_1, \dots, x_n) = \sum_{k=1}^n \sum_{j=1}^n A_{j, k} x_j x_k \qquad \text{for all } (x_1, \dots, x_n) \in \mathbb{F}^n.
\end{align}
$$
(see [[Proof of Coordinate Representation of Quadratic Forms on Fn]])

### Polarization and Diagonalization of Quadratic Forms
Although infinitely many non-symmetric bilinear forms $\beta = \rho + \alpha$ ($\alpha \in V^{(2)}_{\mathrm{alt}}$) induce the same quadratic form $q_\beta = q_\rho$, the symmetric representative $\rho \in V^{(2)}_{\mathrm{sym}}$ is *unique* and can be recovered directly from $q$ via the polarization identity:
$$
\begin{align}
& \textbf{Theorem: Polarization Characterization of Quadratic Forms} \\[5mm]
& \quad \text{Suppose } q : V \to \mathbb{F} \text{ is a function. Then the following conditions are equivalent:} \\[3.5mm]
& \qquad \text{(a)} \quad q \text{ is a quadratic form on } V\text{.} \\[2mm]
& \qquad \text{(b)} \quad \text{There exists a unique symmetric bilinear form } \rho \in V^{(2)}_{\mathrm{sym}} \text{ such that } q = q_\rho\text{.} \\[2mm]
& \qquad \text{(c)} \quad q(\lambda v) = \lambda^2 q(v) \text{ for all } \lambda \in \mathbb{F} \text{ and } v \in V\text{, and the map} \\[2mm]
& \qquad \quad (u, w) \longmapsto q(u + w) - q(u) - q(w) \text{ is a symmetric bilinear form on } V\text{.} \\[2mm]
& \qquad \text{(d)} \quad q(2v) = 4q(v) \text{ for all } v \in V\text{, and the map} \\[2mm]
& \qquad \quad (u, w) \longmapsto q(u + w) - q(u) - q(w) \text{ is a symmetric bilinear form on } V.
\end{align}
$$
(see [[Proof of Polarization Characterization of Quadratic Forms]])

Combining the [[Proof of Polarization Characterization of Quadratic Forms|polarization characterization of quadratic forms]] with the [[Proof of Diagonalizability and Symmetry Equivalence for Bilinear Forms|diagonalizability and symmetry equivalence for bilinear forms]] and [[Proof of Orthonormal Diagonalization of Symmetric Bilinear Forms on Real Inner Product Spaces|orthonormal diagonalization of symmetric bilinear forms on real inner product spaces]] eliminates all cross terms $x_j x_k$ ($j \neq k$) from any quadratic form:
$$
\begin{align}
& \textbf{Theorem: Diagonalization of Quadratic Forms} \\[5mm]
& \quad \text{Suppose } q : V \to \mathbb{F} \text{ is a quadratic form on } V \text{ (with } n = \dim V \ge 1\text{). Then:} \\[3.5mm]
& \qquad \text{(a)} \quad \text{There exist a basis } (e_1, \dots, e_n) \text{ of } V \text{ and scalars } \lambda_1, \dots, \lambda_n \in \mathbb{F} \text{ such that} \\[3.5mm]
& \qquad \qquad q(x_1 e_1 + \cdots + x_n e_n) = \lambda_1 x_1^2 + \cdots + \lambda_n x_n^2 \qquad \text{for all } x_1, \dots, x_n \in \mathbb{F}. \\[3.5mm]
& \qquad \text{(b)} \quad \text{If } \mathbb{F} = \mathbb{R} \text{ and } V \text{ is a real inner product space, then the basis } (e_1, \dots, e_n) \text{ in (a)} \\[2mm]
& \qquad \quad \text{can be chosen to be an orthonormal basis of } V.
\end{align}
$$
(see [[Proof of Diagonalization of Quadratic Forms]])

### Sylvester's Law of Inertia
Over $\mathbb{F} = \mathbb{R}$, the individual diagonal coefficients $\lambda_1, \dots, \lambda_n$ in the [[Proof of Diagonalization of Quadratic Forms|diagonalization of quadratic forms]] can be rescaled by replacing $e_k$ with $c_k e_k$ ($c_k \neq 0$), which multiplies $\lambda_k$ by $c_k^2 > 0$. However, the *signs* of the coefficients are invariant: no invertible real change of basis can alter the counts of positive, negative, and zero diagonal terms:
$$
\begin{align}
& \textbf{Theorem: Sylvester's Law of Inertia for Real Quadratic Forms} \\[5mm]
& \quad \text{Suppose } V \text{ is a finite-dimensional nonzero real vector space (}\mathbb{F} = \mathbb{R}\text{, } n := \dim V \ge 1\text{)} \\[2mm]
& \quad \text{and } q : V \to \mathbb{R} \text{ is a quadratic form on } V \text{ with associated symmetric bilinear form } \rho \in V^{(2)}_{\mathrm{sym}}\text{.} \\[2mm]
& \quad \text{For any basis } (e_1, \dots, e_n) \text{ of } V \text{ in which } \mathcal{M}\big(\rho, (e_1, \dots, e_n)\big) = \operatorname{diag}(\lambda_1, \dots, \lambda_n) \text{ is diagonal,} \\[2mm]
& \quad \text{let } n_+ \text{ be the number of indices } k \text{ with } \lambda_k > 0\text{, } n_- \text{ be the number with } \lambda_k < 0\text{,} \\[2mm]
& \quad \text{and } n_0 \text{ be the number with } \lambda_k = 0 \text{ (so } n_+ + n_- + n_0 = n\text{).} \\[3.5mm]
& \quad \text{Then the \textit{inertia triple} } (n_+, n_-, n_0) \text{ is independent of the choice of diagonalizing basis } (e_1, \dots, e_n). \\[2mm]
& \quad \text{Equivalently, if } A \in \mathbb{R}^{n, n} \text{ is symmetric and } D_1 = C_1^{\mathrm{t}} A C_1\text{, } D_2 = C_2^{\mathrm{t}} A C_2 \text{ are diagonal} \\[2mm]
& \quad \text{matrices with } C_1, C_2 \in \mathbb{R}^{n, n} \text{ invertible, then } D_1 \text{ and } D_2 \text{ have the same number of positive,} \\[2mm]
& \quad \text{negative, and zero diagonal entries.}
\end{align}
$$
(see [[Proof of Sylvesters Law of Inertia for Real Quadratic Forms]])

```easy-tikz
title $\text{Sylvester Signatures and Level Sets on } \mathbb{R}^2$
xlabel $x_1$
ylabel $x_2$
show x from -1.0 to 19.0 and y from -0.5 to 6.5
axes on the edges
equal scale
size 14 x 6
plot outer(t) = (2.5 + 1.2*cos(t), 3.4 + 1.2*sin(t)), from t = 0 to 6.283185, in teal, very thick
plot inner(t) = (2.5 + 0.6*cos(t), 3.4 + 0.6*sin(t)), from t = 0 to 6.283185, in teal, dashed
mark (2.5, 3.4), in teal
write "$\\text{Elliptic } (2, 0, 0)$" at (2.5, 5.1) in teal, above
write "$\\lambda_1 x_1^2 + \\lambda_2 x_2^2 = c$" at (2.5, 1.5) in teal, below
write "$\\text{Pos. def. (compact)}$" at (2.5, 0.75) in teal, below
draw a segment from (7.8, 2.2) to (10.2, 4.6) in red, dashed
draw a segment from (7.8, 4.6) to (10.2, 2.2) in red, dashed
draw an arrow from (8.3, 4.5) to (9.0, 3.8) in orange, very thick
draw an arrow from (9.0, 3.8) to (9.7, 4.5) in orange, very thick
draw an arrow from (8.3, 2.3) to (9.0, 3.0) in orange, very thick
draw an arrow from (9.0, 3.0) to (9.7, 2.3) in orange, very thick
mark (9.0, 3.4), in red
write "$\\text{Hyperbolic } (1, 1, 0)$" at (9.0, 5.1) in orange, above
write "$\\lambda_1 x_1^2 - \\mu_2 x_2^2 = c$" at (9.0, 1.5) in orange, below
write "$\\text{Indefinite; cone (red)}$" at (9.0, 0.75) in orange, below
draw a segment from (14.9, 2.1) to (14.9, 4.7) in green, very thick
draw a segment from (16.1, 2.1) to (16.1, 4.7) in green, very thick
draw a segment from (15.5, 2.1) to (15.5, 4.7) in purple, dashed
mark (15.5, 3.4), in purple
write "$\\text{Degenerate } (1, 0, 1)$" at (15.5, 5.1) in green, above
write "$\\lambda_1 x_1^2 + 0\\cdot x_2^2 = c$" at (15.5, 1.5) in green, below
write "$\\text{Semidef.; null line}$" at (15.5, 0.75) in green, below
```

>[!question]+ Application: Principal-Axis Inertia and Definiteness Certification
>[[Proof of Sylvesters Law of Inertia for Real Quadratic Forms|Sylvester's Law of Inertia for Real Quadratic Forms]] implies that the qualitative geometry of a real quadratic form $q$—whether $q$ is positive definite ($n_+ = n$), negative definite ($n_- = n$), positive semidefinite ($n_- = 0$), or indefinite ($n_+ \ge 1$ and $n_- \ge 1$)—is an intrinsic invariant of $q$. Moreover, one need not compute eigenvalues to determine $(n_+, n_-, n_0)$: any finite sequence of elementary congruence operations (completing the square) suffices.

---
# Applied Worked Examples

>[!example]- Example: Rigid-Body Rotational Kinetic Energy and Principal Axes (Classical Mechanics)
>In three-dimensional rigid-body dynamics on $V = \mathbb{R}^3$ equipped with the standard Euclidean inner product, the rotational kinetic energy of a rigid body rotating with angular velocity $\omega = (\omega_1, \omega_2, \omega_3)^{\mathrm{t}} \in \mathbb{R}^3$ is the quadratic form $T(\omega) := \frac{1}{2} q_I(\omega) = \frac{1}{2} \omega^{\mathrm{t}} I \omega$, where the inertia tensor in the body-fixed standard basis is:
>$$
>\begin{gather}
>I := \begin{pmatrix} 5 & 0 & -2 \\ 0 & 4 & 0 \\ -2 & 0 & 2 \end{pmatrix}. \tag{2}
>\end{gather}
>$$
>Find an orthonormal basis of principal axes $(u_1, u_2, u_3)$ of $\mathbb{R}^3$ diagonalizing $T(\omega)$ via [[Proof of Orthonormal Diagonalization of Symmetric Bilinear Forms on Real Inner Product Spaces|orthonormal diagonalization of symmetric bilinear forms on real inner product spaces]] and [[Proof of Diagonalization of Quadratic Forms|diagonalization of quadratic forms]], write $T(\omega)$ in principal coordinates, and determine its Sylvester inertia.
>
>**Step 1 (Verify Symmetry and Identify the Associated Bilinear Form):**
>By inspection of step 2, $I^{\mathrm{t}} = I$, so the bilinear form $\rho(u, v) := u^{\mathrm{t}} I v$ belongs to $(\mathbb{R}^3)^{(2)}_{\mathrm{sym}}$ by the [[Proof of Diagonalizability and Symmetry Equivalence for Bilinear Forms|diagonalizability and symmetry equivalence for bilinear forms]], and $q_I(\omega) = \rho(\omega, \omega)$ is its unique symmetric polarization via the [[Proof of Polarization Characterization of Quadratic Forms|polarization characterization of quadratic forms]].
>
>**Step 2 (Compute Orthonormal Principal Axes via the Real Spectral Theorem):**
>Because $I = I^{\mathrm{t}}$ is real symmetric, the operator $L \in \mathcal{L}(\mathbb{R}^3)$ with standard matrix $I$ is self-adjoint. Direct evaluation shows that $e_2 = (0, 1, 0)^{\mathrm{t}}$ is an eigenvector with eigenvalue $\lambda_2 = 4$. On $\operatorname{span}(e_1, e_3)$, the restricted $2 \times 2$ block $B = \begin{pmatrix} 5 & -2 \\ -2 & 2 \end{pmatrix}$ has trace $7$ and determinant $10 - 4 = 6$, giving characteristic polynomial $\lambda^2 - 7\lambda + 6 = (\lambda - 6)(\lambda - 1)$ and eigenvalues $\lambda_1 = 6$, $\lambda_3 = 1$. Solving $(B - 6I_2)x = 0$ gives $u_1 := \frac{1}{\sqrt{5}}(2, 0, -1)^{\mathrm{t}}$, and solving $(B - I_2)x = 0$ gives $u_3 := \frac{1}{\sqrt{5}}(1, 0, 2)^{\mathrm{t}}$. Thus:
>$$
>u_1 = \frac{1}{\sqrt{5}}\begin{pmatrix} 2 \\ 0 \\ -1 \end{pmatrix}, \qquad u_2 = \begin{pmatrix} 0 \\ 1 \\ 0 \end{pmatrix}, \qquad u_3 = \frac{1}{\sqrt{5}}\begin{pmatrix} 1 \\ 0 \\ 2 \end{pmatrix}
>$$
>form an orthonormal basis of $\mathbb{R}^3$ satisfying $I u_1 = 6 u_1$, $I u_2 = 4 u_2$, and $I u_3 = u_3$.
>
>**Step 3 (Verify Congruence Diagonalization and Principal Kinetic Energy):**
>Setting the orthogonal change-of-basis matrix $Q := \begin{pmatrix} u_1 & u_2 & u_3 \end{pmatrix}$ (so $Q^{\mathrm{t}} = Q^{-1}$), the [[Proof of Change-of-Basis Congruence Formula for Bilinear Forms|change-of-basis congruence formula for bilinear forms]] gives:
>$$
>\mathcal{M}\big(\rho, (u_1, u_2, u_3)\big) = Q^{\mathrm{t}} I Q = \begin{pmatrix} 6 & 0 & 0 \\ 0 & 4 & 0 \\ 0 & 0 & 1 \end{pmatrix}.
>$$
>Writing $\omega = \tilde{\omega}_1 u_1 + \tilde{\omega}_2 u_2 + \tilde{\omega}_3 u_3$ in principal-axis coordinates yields:
>$$
>T(\omega) = \frac{1}{2}\big(6\tilde{\omega}_1^2 + 4\tilde{\omega}_2^2 + \tilde{\omega}_3^2\big) = 3\tilde{\omega}_1^2 + 2\tilde{\omega}_2^2 + \frac{1}{2}\tilde{\omega}_3^2.
>$$
>All three principal moments of inertia $(6, 4, 1)$ are strictly positive, so by [[Proof of Sylvesters Law of Inertia for Real Quadratic Forms|Sylvester's Law of Inertia for Real Quadratic Forms]] the Sylvester inertia is $(n_+, n_-, n_0) = (3, 0, 0)$, confirming that $T(\omega) > 0$ for every nonzero angular velocity $\omega \neq 0$.

>[!example]- Example: Minkowski Spacetime Metric, Signature $(3, 1, 0)$, and the Non-Subspace Light Cone (Special Relativity)
>On four-dimensional Minkowski spacetime $V = \mathbb{R}^4$ with coordinates $x = (x^0, x^1, x^2, x^3)^{\mathrm{t}} = (ct, x, y, z)^{\mathrm{t}}$, the Minkowski metric is the bilinear form $\eta : \mathbb{R}^4 \times \mathbb{R}^4 \to \mathbb{R}$ defined in the standard basis by:
>$$
>\begin{gather}
>\eta(u, v) := -u^0 v^0 + u^1 v^1 + u^2 v^2 + u^3 v^3, \qquad \mathcal{M}(\eta) = \begin{pmatrix} -1 & 0 & 0 & 0 \\ 0 & 1 & 0 & 0 \\ 0 & 0 & 1 & 0 \\ 0 & 0 & 0 & 1 \end{pmatrix}. \tag{3}
>\end{gather}
>$$
>Determine the Sylvester inertia of the spacetime interval $q_\eta(x) = \eta(x, x)$, prove that the light cone $\{x \in \mathbb{R}^4 : q_\eta(x) = 0\}$ is not a subspace of $\mathbb{R}^4$, and verify via the [[Proof of Change-of-Basis Congruence Formula for Bilinear Forms|change-of-basis congruence formula for bilinear forms]] that a Lorentz boost preserves $\mathcal{M}(\eta)$.
>
>**Step 1 (Determine Signature and Classify Spacetime Vectors):**
>Because $\mathcal{M}(\eta) = \operatorname{diag}(-1, 1, 1, 1)$ in step 3 is already diagonal with three $+1$ entries and one $-1$ entry, [[Proof of Sylvesters Law of Inertia for Real Quadratic Forms|Sylvester's Law of Inertia for Real Quadratic Forms]] fixes the inertia triple as $(n_+, n_-, n_0) = (3, 1, 0)$ across every basis of $\mathbb{R}^4$. In particular, $q_\eta$ is indefinite: vectors with $q_\eta(x) > 0$ are spacelike, vectors with $q_\eta(x) < 0$ are timelike, and vectors with $q_\eta(x) = 0$ are lightlike (null).
>
>**Step 2 (Demonstrate That the Light Cone Is Not a Subspace):**
>Consider the two lightlike vectors $u := (1, 1, 0, 0)^{\mathrm{t}}$ and $w := (1, -1, 0, 0)^{\mathrm{t}}$ in $\mathbb{R}^4$. Evaluating $q_\eta$ gives:
>$$
>q_\eta(u) = -1^2 + 1^2 = 0, \qquad q_\eta(w) = -1^2 + (-1)^2 = 0.
>$$
>However, their sum $u + w = (2, 0, 0, 0)^{\mathrm{t}}$ satisfies:
>$$
>q_\eta(u + w) = -2^2 + 0 = -4 \neq 0,
>$$
>which is strictly timelike. Thus the light cone $\{x \in \mathbb{R}^4 : q_\eta(x) = 0\}$ is not closed under vector addition and is not a subspace of $\mathbb{R}^4$.
>
>**Step 3 (Verify Congruence Invariance Under a Lorentz Boost):**
>For a boost of velocity parameter $\theta \in \mathbb{R}$ along the $x^1$-axis, the change-of-basis matrix is:
>$$
>L(\theta) := \begin{pmatrix} \cosh\theta & \sinh\theta & 0 & 0 \\ \sinh\theta & \cosh\theta & 0 & 0 \\ 0 & 0 & 1 & 0 \\ 0 & 0 & 0 & 1 \end{pmatrix}.
>$$
>By the [[Proof of Change-of-Basis Congruence Formula for Bilinear Forms|change-of-basis congruence formula for bilinear forms]], the matrix of $\eta$ in the boosted frame is $L(\theta)^{\mathrm{t}} \mathcal{M}(\eta) L(\theta)$. Computing the upper-left $2 \times 2$ block gives:
>$$
>\begin{pmatrix} \cosh\theta & \sinh\theta \\ \sinh\theta & \cosh\theta \end{pmatrix} \begin{pmatrix} -1 & 0 \\ 0 & 1 \end{pmatrix} \begin{pmatrix} \cosh\theta & \sinh\theta \\ \sinh\theta & \cosh\theta \end{pmatrix} = \begin{pmatrix} -\cosh^2\theta + \sinh^2\theta & 0 \\ 0 & -\sinh^2\theta + \cosh^2\theta \end{pmatrix} = \begin{pmatrix} -1 & 0 \\ 0 & 1 \end{pmatrix},
>$$
>since $\cosh^2\theta - \sinh^2\theta = 1$. Hence $L(\theta)^{\mathrm{t}} \mathcal{M}(\eta) L(\theta) = \mathcal{M}(\eta)$, proving that Lorentz transformations preserve both the bilinear form $\eta$ and its signature $(3, 1, 0)$.

>[!example]- Example: Cauchy Rate-of-Strain and Vorticity Decomposition of a 3D Velocity Gradient (Continuum Mechanics)
>In three-dimensional fluid mechanics, the spatial velocity gradient $L \in \mathbb{R}^{3, 3}$ at a fluid point defines a bilinear form $\beta \in (\mathbb{R}^3)^{(2)}$ by $\beta(u, w) := u^{\mathrm{t}} L w$, where $\mathcal{M}(\beta) = L$ in the standard basis of $\mathbb{R}^3$. Consider the incompressible velocity gradient:
>$$
>\begin{gather}
>L := \begin{pmatrix} 2 & 3 & -1 \\ 1 & -2 & 4 \\ 3 & 0 & 0 \end{pmatrix}. \tag{4}
>\end{gather}
>$$
>Decompose $\beta = \rho + \alpha$ into its symmetric part $\rho \in (\mathbb{R}^3)^{(2)}_{\mathrm{sym}}$ (rate-of-strain tensor $D$) and alternating part $\alpha \in (\mathbb{R}^3)^{(2)}_{\mathrm{alt}}$ (vorticity tensor $W$) using the [[Proof of Direct-Sum Decomposition of Bilinear Forms into Symmetric and Alternating Parts|direct-sum decomposition of bilinear forms into symmetric and alternating parts]], verify that vorticity contributes zero to the fiber-stretching quadratic form $q_\beta(v)$, and compute the dimensions of the symmetric and alternating spaces.
>
>**Step 1 (Compute the Symmetric Rate-of-Strain and Alternating Vorticity Parts):**
>Applying $\rho(u, w) = \frac{1}{2}\big(\beta(u, w) + \beta(w, u)\big)$ and $\alpha(u, w) = \frac{1}{2}\big(\beta(u, w) - \beta(w, u)\big)$ to step 4 translates to $D = \frac{1}{2}(L + L^{\mathrm{t}})$ and $W = \frac{1}{2}(L - L^{\mathrm{t}})$:
>$$
>D = \frac{1}{2}\left[\begin{pmatrix} 2 & 3 & -1 \\ 1 & -2 & 4 \\ 3 & 0 & 0 \end{pmatrix} + \begin{pmatrix} 2 & 1 & 3 \\ 3 & -2 & 0 \\ -1 & 4 & 0 \end{pmatrix}\right] = \begin{pmatrix} 2 & 2 & 1 \\ 2 & -2 & 2 \\ 1 & 2 & 0 \end{pmatrix},
>$$
>$$
>W = \frac{1}{2}\left[\begin{pmatrix} 2 & 3 & -1 \\ 1 & -2 & 4 \\ 3 & 0 & 0 \end{pmatrix} - \begin{pmatrix} 2 & 1 & 3 \\ 3 & -2 & 0 \\ -1 & 4 & 0 \end{pmatrix}\right] = \begin{pmatrix} 0 & 1 & -2 \\ -1 & 0 & 2 \\ 2 & -2 & 0 \end{pmatrix}.
>$$
>Direct addition confirms $D + W = L$, with $D^{\mathrm{t}} = D$ and $W^{\mathrm{t}} = -W$.
>
>**Step 2 (Verify Vanishing of Vorticity in the Stretching Quadratic Form):**
>For any unit direction $v = (v_1, v_2, v_3)^{\mathrm{t}} \in \mathbb{R}^3$, the instantaneous rate of stretching along $v$ is $q_\beta(v) = v^{\mathrm{t}} L v$. Because $W^{\mathrm{t}} = -W$, the antisymmetric bilinear form $\alpha(u, w) = u^{\mathrm{t}} W w$ is alternating by the [[Proof of Antisymmetry Characterization of Alternating Bilinear Forms|antisymmetry characterization of alternating bilinear forms]], so:
>$$
>\alpha(v, v) = v^{\mathrm{t}} W v = (v_1 v_2 - v_2 v_1) + (-2 v_1 v_3 + 2 v_3 v_1) + (2 v_2 v_3 - 2 v_3 v_2) = 0.
>$$
>Therefore $q_\beta(v) = q_\rho(v) = v^{\mathrm{t}} D v = 2v_1^2 - 2v_2^2 + 4v_1 v_2 + 2v_1 v_3 + 4v_2 v_3$, showing that pure rigid-body rotation ($W$) produces zero linear stretching.
>
>**Step 3 (Verify Subspace Dimensions):**
>Here $n = \dim \mathbb{R}^3 = 3$. By the [[Proof of Direct-Sum Decomposition of Bilinear Forms into Symmetric and Alternating Parts|direct-sum decomposition of bilinear forms into symmetric and alternating parts]], $(\mathbb{R}^3)^{(2)} = (\mathbb{R}^3)^{(2)}_{\mathrm{sym}} \oplus (\mathbb{R}^3)^{(2)}_{\mathrm{alt}}$ with:
>$$
>\dim (\mathbb{R}^3)^{(2)}_{\mathrm{sym}} = \frac{3(3 + 1)}{2} = 6, \qquad \dim (\mathbb{R}^3)^{(2)}_{\mathrm{alt}} = \frac{3(3 - 1)}{2} = 3, \qquad 6 + 3 = 9 = 3^2 = \dim (\mathbb{R}^3)^{(2)}.
>$$

>[!example]- Example: Coupled RLC Power Dissipation and Passivity Certification (Electrical Engineering)
>In a three-loop linear passive resistive network, the instantaneous Joule power dissipated by loop currents $i = (i_1, i_2, i_3)^{\mathrm{t}} \in \mathbb{R}^3$ is given by the quadratic form $P(i) := i^{\mathrm{t}} R i$, where the symmetric resistance matrix is:
>$$
>\begin{gather}
>R := \begin{pmatrix} 4 & -2 & 0 \\ -2 & 5 & -2 \\ 0 & -2 & 5 \end{pmatrix}. \tag{5}
>\end{gather}
>$$
>Diagonalize $P(i)$ via congruence (using the [[Proof of Change-of-Basis Congruence Formula for Bilinear Forms|change-of-basis congruence formula for bilinear forms]] and [[Proof of Diagonalization of Quadratic Forms|diagonalization of quadratic forms]]) by completing the square, determine the Sylvester inertia of $R$ via [[Proof of Sylvesters Law of Inertia for Real Quadratic Forms|Sylvester's Law of Inertia for Real Quadratic Forms]], and certify strict passivity via the [[Proof of Operator Representation of Bilinear Forms on Real Inner Product Spaces|operator representation of bilinear forms on real inner product spaces]].
>
>**Step 1 (Expand $P(i)$ and Complete the Square):**
>Writing out $P(i) = i^{\mathrm{t}} R i$ from step 5 yields:
>$$
>P(i) = 4i_1^2 - 4i_1 i_2 + 5i_2^2 - 4i_2 i_3 + 5i_3^2.
>$$
>Grouping terms containing $i_1$ and completing the square gives:
>$$
>P(i) = 4\left(i_1 - \frac{1}{2}i_2\right)^2 + 4i_2^2 - 4i_2 i_3 + 5i_3^2.
>$$
>Grouping the remaining terms containing $i_2$ and completing the square a second time yields:
>$$
>\begin{gather}
>P(i) = 4\left(i_1 - \frac{1}{2}i_2\right)^2 + 4\left(i_2 - \frac{1}{2}i_3\right)^2 + 4i_3^2. \tag{6}
>\end{gather}
>$$
>
>**Step 2 (Construct the Explicit Congruence Matrix $C$):**
>Define new coordinates $y = (y_1, y_2, y_3)^{\mathrm{t}}$ by $y_1 := i_1 - \frac{1}{2}i_2$, $y_2 := i_2 - \frac{1}{2}i_3$, and $y_3 := i_3$. Inverting this upper-triangular system gives $i = C y$ with:
>$$
>C := \begin{pmatrix} 1 & \frac{1}{2} & \frac{1}{4} \\[1mm] 0 & 1 & \frac{1}{2} \\[1mm] 0 & 0 & 1 \end{pmatrix}.
>$$
>Direct matrix multiplication verifies the [[Proof of Change-of-Basis Congruence Formula for Bilinear Forms|change-of-basis congruence formula for bilinear forms]]:
>$$
>C^{\mathrm{t}} R C = \begin{pmatrix} 1 & 0 & 0 \\[1mm] \frac{1}{2} & 1 & 0 \\[1mm] \frac{1}{4} & \frac{1}{2} & 1 \end{pmatrix} \begin{pmatrix} 4 & -2 & 0 \\ -2 & 5 & -2 \\ 0 & -2 & 5 \end{pmatrix} \begin{pmatrix} 1 & \frac{1}{2} & \frac{1}{4} \\[1mm] 0 & 1 & \frac{1}{2} \\[1mm] 0 & 0 & 1 \end{pmatrix} = \begin{pmatrix} 4 & 0 & 0 \\ 0 & 4 & 0 \\ 0 & 0 & 4 \end{pmatrix}.
>$$
>
>**Step 3 (Certify Inertia and Strict Passivity):**
>Because $C$ is invertible and $C^{\mathrm{t}} R C = 4 I_3$ has three strictly positive diagonal entries, [[Proof of Sylvesters Law of Inertia for Real Quadratic Forms|Sylvester's Law of Inertia for Real Quadratic Forms]] assigns $P(i)$ the inertia triple $(n_+, n_-, n_0) = (3, 0, 0)$. Hence $P(i) > 0$ for every nonzero current vector $i \neq 0$, certifying that the network is strictly passive. Furthermore, by the [[Proof of Operator Representation of Bilinear Forms on Real Inner Product Spaces|operator representation of bilinear forms on real inner product spaces]], $\beta(i, j) := i^{\mathrm{t}} R j$ defines an authentic inner product on $\mathbb{R}^3$ and $R$ represents an invertible positive operator on $\mathbb{R}^3$.

>[!example]- Example: Markowitz Portfolio Variance Quadratic Form and Rank-Deficient Covariance (Quantitative Finance)
>In Markowitz mean-variance portfolio theory on $n = 3$ assets with portfolio weight vector $w = (w_1, w_2, w_3)^{\mathrm{t}} \in \mathbb{R}^3$, suppose asset returns are driven by two orthogonal risk factors with factor-loading matrix $F \in \mathbb{R}^{3, 2}$ and rank-deficient covariance matrix $\Sigma := F F^{\mathrm{t}} \in \mathbb{R}^{3, 3}$ given by:
>$$
>\begin{gather}
>F := \begin{pmatrix} 2 & 1 \\ 1 & -2 \\ 1 & 3 \end{pmatrix}, \qquad \Sigma = F F^{\mathrm{t}} = \begin{pmatrix} 5 & 0 & 5 \\ 0 & 5 & -5 \\ 5 & -5 & 10 \end{pmatrix}. \tag{7}
>\end{gather}
>$$
>The portfolio variance is the quadratic form $q_\Sigma(w) := w^{\mathrm{t}} \Sigma w$. Orthonormalize $\Sigma$ into principal-risk portfolios via [[Proof of Orthonormal Diagonalization of Symmetric Bilinear Forms on Real Inner Product Spaces|orthonormal diagonalization of symmetric bilinear forms on real inner product spaces]] and [[Proof of Diagonalization of Quadratic Forms|diagonalization of quadratic forms]], determine its Sylvester inertia $(r, 0, n - r)$, and identify the zero-variance hedge portfolio.
>
>**Step 1 (Find the Orthonormal Principal-Risk Basis):**
>Because $\Sigma$ in step 7 is real symmetric, it has an orthonormal basis of eigenvectors in $\mathbb{R}^3$ equipped with the standard inner product. Direct multiplication verifies that:
>$$
>v_1 := \frac{1}{\sqrt{6}}\begin{pmatrix} 1 \\ -1 \\ 2 \end{pmatrix}, \qquad v_2 := \frac{1}{\sqrt{2}}\begin{pmatrix} 1 \\ 1 \\ 0 \end{pmatrix}, \qquad v_3 := \frac{1}{\sqrt{3}}\begin{pmatrix} 1 \\ -1 \\ -1 \end{pmatrix}
>$$
>are mutually orthogonal unit vectors satisfying:
>$$
>\Sigma v_1 = \frac{1}{\sqrt{6}}\begin{pmatrix} 15 \\ -15 \\ 30 \end{pmatrix} = 15 v_1, \qquad \Sigma v_2 = \frac{1}{\sqrt{2}}\begin{pmatrix} 5 \\ 5 \\ 0 \end{pmatrix} = 5 v_2, \qquad \Sigma v_3 = \frac{1}{\sqrt{3}}\begin{pmatrix} 0 \\ 0 \\ 0 \end{pmatrix} = 0.
>$$
>
>**Step 2 (Diagonalize Portfolio Variance and Determine Sylvester Inertia):**
>Expanding any portfolio $w = \tilde{w}_1 v_1 + \tilde{w}_2 v_2 + \tilde{w}_3 v_3$ in the principal-risk basis $(v_1, v_2, v_3)$ yields the diagonalized variance form by [[Proof of Diagonalization of Quadratic Forms|diagonalization of quadratic forms]]:
>$$
>q_\Sigma(w) = 15 \tilde{w}_1^2 + 5 \tilde{w}_2^2 + 0 \cdot \tilde{w}_3^2.
>$$
>Since $\operatorname{rank}(\Sigma) = r = 2$ and $n = 3$, [[Proof of Sylvesters Law of Inertia for Real Quadratic Forms|Sylvester's Law of Inertia for Real Quadratic Forms]] gives the inertia triple:
>$$
>(n_+, n_-, n_0) = (2, 0, 1) = (r, 0, n - r).
>$$
>Because $n_- = 0$, $q_\Sigma(w) \ge 0$ for all $w \in \mathbb{R}^3$ (positive semidefiniteness of covariance).
>
>**Step 3 (Interpret the Null Portfolio):**
>Because $n_0 = 1$, the portfolio $v_3 = \frac{1}{\sqrt{3}}(1, -1, -1)^{\mathrm{t}}$ satisfies $F^{\mathrm{t}} v_3 = (0, 0)^{\mathrm{t}}$ and hence $q_\Sigma(v_3) = 0$: taking one unit long in asset 1, one unit short in asset 2, and one unit short in asset 3 completely neutralizes both risk factors, creating a zero-variance redundant portfolio.
