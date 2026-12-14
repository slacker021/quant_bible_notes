---
dg-publish: true
---
# The Minimal Polynomial
[[Chapter 1 - Invariant Subspaces|The previous chapter]] established the fundamental mechanics of invariant subspaces, eigenvalues, eigenvectors, quotient operators, similarity, duality, complexification, and operator polynomials $p(T)$ for $T \in \mathcal{L}(V)$. Yet two central structural questions remained open: first, when is an operator guaranteed to possess at least one eigenvalue in $\mathbb{F}$, and second, how do all polynomials annihilating $T$—that is, satisfying $p(T) = 0_{\mathcal{L}(V)}$—organize themselves algebraically? Both questions are resolved by a single canonical invariant attached to every operator on a finite-dimensional space: the *minimal polynomial* $p_T \in \mathcal{P}(\mathbb{F})$.

Throughout this chapter, $\mathbb{F}$ denotes either [[Chapter 1 - Scalar Fields and Coordinate Spaces|real or complex scalars]], $V$ denotes a vector space over $\mathbb{F}$ (assumed finite-dimensional whenever minimal polynomials are invoked, and arbitrary when explicitly noted), and $\mathcal{L}(V)$, $I_V$, $\sigma(T)$, and $p(T)$ retain their standard meanings for [[Chapter 1 - Vector Space of Linear Maps|linear maps]] and [[Chapter 1 - Invariant Subspaces|invariant subspaces]]. This chapter establishes the existence of eigenvalues on finite-dimensional complex spaces, constructs the minimal polynomial and its Krylov subspace interpretation, characterizes annihilating polynomials and invertibility via $p_T$, proves the polynomial spectral mapping theorem over $\mathbb{C}$, realizes arbitrary monic polynomials as companion matrices, and proves that every operator on an odd-dimensional real space admits a real eigenvalue.

---
# Existence of Eigenvalues on Finite-Dimensional Complex Spaces

### Orbit Dependence and the Fundamental Theorem of Algebra
On a finite-dimensional nonzero complex vector space $V$ of dimension $n \ge 1$, iterating an operator $T \in \mathcal{L}(V)$ on any nonzero vector $v \in V \setminus \{0_V\}$ produces the $(n + 1)$-element list $v, Tv, \dots, T^n v$, which must be [[Chapter 1 - Span and Linear Independence|linearly dependent]] in $V$. That linear dependence encodes a nonconstant complex polynomial $p \in \mathcal{P}(\mathbb{C})$ annihilating $v$ under $p(T)$. Factoring out a complex zero $\lambda \in \mathbb{C}$ of $p$ via the [[Chapter 1 - Polynomials and Factorization|Fundamental Theorem of Algebra]] yields an eigenvector of $T$:
$$
\begin{align}
& \textbf{Theorem: Existence of Eigenvalues on Finite-Dimensional Complex Vector Spaces} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional nonzero vector space over } \mathbb{C} \text{ (so } \dim V \ge 1\text{) and let } T \in \mathcal{L}(V). \\[3.5mm]
& \quad \text{Then } T \text{ has at least one eigenvalue in } \mathbb{C} \text{ (that is, } \sigma(T) \neq \emptyset\text{).}
\end{align}
$$
(see [[Proof of Existence of Eigenvalues on Finite-Dimensional Complex Vector Spaces]])

>[!danger]+ Intuition: Factoring a Linear Relation Down to an Eigenvector
>Choosing a polynomial $p$ of *minimal* degree satisfying $p(T)v = 0_V$ prevents premature collapse when a linear factor is peeled off: writing $p(z) = (z - \lambda)q(z)$ gives $(T - \lambda I_V)\big(q(T)v\big) = 0_V$. Because $\deg q < \deg p$, the vector $w := q(T)v$ cannot vanish, automatically exhibiting an eigenvector $w \neq 0_V$ for $\lambda$.

### Necessity of Both the Complex Field and Finite Dimensionality
Both standing hypotheses for [[Proof of Existence of Eigenvalues on Finite-Dimensional Complex Vector Spaces|complex eigenvalue existence]] are essential. Replacing $\mathbb{C}$ with $\mathbb{R}$ fails even in dimension two, as shown by the $90^\circ$ counterclockwise rotation $R(x, y) := (-y, x)$ on $\mathbb{R}^2$ discussed [[Chapter 1 - Invariant Subspaces|earlier]]. Removing finite dimensionality over $\mathbb{C}$ also breaks the theorem: multiplication by the indeterminate $z$ on $\mathcal{P}(\mathbb{C})$ raises the degree of every nonzero polynomial by one, preventing any nonzero polynomial from mapping to a scalar multiple of itself:
$$
\begin{align}
& \textbf{Proposition: Absence of Eigenvalues for Multiplication on Complex Polynomials} \\[5mm]
& \quad \text{Define the linear operator } T \in \mathcal{L}\big(\mathcal{P}(\mathbb{C})\big) \text{ by } (Tp)(z) := z p(z) \text{ for all } p \in \mathcal{P}(\mathbb{C}) \text{ and } z \in \mathbb{C}. \\[3.5mm]
& \quad \text{Then } T \text{ has no eigenvalues (that is, } \sigma(T) = \emptyset\text{).}
\end{align}
$$
(see [[Proof of Absence of Eigenvalues for Multiplication on Complex Polynomials]])

>[!warning]+ Warning: Infinite-Dimensional Subspaces Invariant Under Eigenvalue-Free Operators
>By [[Proof of One-Dimensional Invariant Subspace Correspondence|one-dimensional invariant subspace correspondence]] and [[Proof of Existence of Eigenvalues on Finite-Dimensional Complex Vector Spaces|complex eigenvalue existence]], if an operator $T \in \mathcal{L}(V)$ on an arbitrary complex vector space $V$ satisfies $\sigma(T) = \emptyset$ (such as multiplication by $z$ on $\mathcal{P}(\mathbb{C})$), then every $T$-invariant subspace $U$ of $V$ must be either $\{0_V\}$ or infinite-dimensional; any nonzero finite-dimensional $T$-invariant subspace $U$ would yield an eigenvalue of $T|_U$ in $\mathbb{C}$ and hence an eigenvalue of $T$.

---
# Monic Polynomials, the Minimal Polynomial, and Krylov Subspaces

### Monic Polynomials and Existence of the Minimal Polynomial
To single out a canonical polynomial of minimal degree annihilating an operator $T \in \mathcal{L}(V)$, scalar normalization is imposed on the leading coefficient:
$$
\begin{align}
& \textbf{Definition: Monic Polynomial} \\[5mm]
& \quad \text{A nonzero polynomial } p \in \mathcal{P}(\mathbb{F}) \text{ of degree } m \ge 0\text{, written } p(z) = \sum_{k=0}^m a_k z^k \text{ with } a_m \neq 0_{\mathbb{F}}\text{,} \\[2mm]
& \quad \text{is called \textit{monic} if its highest-degree coefficient equals } 1_{\mathbb{F}} \text{ (that is, } a_m = 1_{\mathbb{F}}\text{).}
\end{align}
$$

On any finite-dimensional vector space $V$ over $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$, an operator $T \in \mathcal{L}(V)$ is annihilated by a unique monic polynomial of minimal degree, and that minimal degree never exceeds $\dim V$:
$$
\begin{align}
& \textbf{Theorem: Existence, Uniqueness, and Degree Bound of the Minimal Polynomial} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional vector space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\} \text{ and let } T \in \mathcal{L}(V). \\[3.5mm]
& \quad \text{Then there exists a unique monic polynomial } p \in \mathcal{P}(\mathbb{F}) \text{ of smallest degree such that } p(T) = 0_{\mathcal{L}(V)}. \\[2mm]
& \quad \text{Furthermore, } \deg p \le \dim V.
\end{align}
$$
(see [[Proof of Existence, Uniqueness, and Degree Bound of the Minimal Polynomial]])

>[!info]+ Remark: Validity Across Both Real and Complex Scalar Fields
>Unlike [[Proof of Existence of Eigenvalues on Finite-Dimensional Complex Vector Spaces|complex eigenvalue existence]], [[Proof of Existence, Uniqueness, and Degree Bound of the Minimal Polynomial|minimal polynomial existence and uniqueness]] requires no algebraic closure hypothesis and holds identically over both $\mathbb{R}$ and $\mathbb{C}$. The inductive proof uses only the [[Proof of the Linear Dependence Lemma|Linear Dependence Lemma]], the [[Proof of the Fundamental Theorem of Linear Maps|Fundamental Theorem of Linear Maps]], and the [[Proof of Invariance of Null Spaces, Ranges, and Subspaces under Operator Polynomials|$T$-invariance of $\operatorname{range} q(T)$]].

[[Proof of Existence, Uniqueness, and Degree Bound of the Minimal Polynomial|Uniqueness]] justifies designating this polynomial as an intrinsic invariant of $T$:
$$
\begin{align}
& \textbf{Definition: Minimal Polynomial of a Linear Operator} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional vector space over } \mathbb{F} \text{ and let } T \in \mathcal{L}(V). \\[3.5mm]
& \quad \text{The \textit{minimal polynomial} of } T\text{, denoted } p_T \in \mathcal{P}(\mathbb{F})\text{, is the unique monic polynomial} \\[2mm]
& \quad \text{of smallest degree such that } p_T(T) = 0_{\mathcal{L}(V)}.
\end{align}
$$

### Krylov Subspaces and Computation of $p_T$
Determining $p_T$ directly from the operator equation $c_0 I_V + c_1 T + \cdots + c_{m-1} T^{m-1} = -T^m$ amounts, after fixing a basis of $V$, to solving $(\dim V)^2$ linear equations in $m$ unknowns for successive $m = 1, 2, \dots, \dim V$. A far leaner approach tracks the forward orbit of a single vector $v \in V$ through its *Krylov subspaces*:
$$
\begin{align}
& \textbf{Definition: Krylov Subspace of a Vector and Operator} \\[5mm]
& \quad \text{Let } V \text{ be a vector space over } \mathbb{F}\text{, let } T \in \mathcal{L}(V)\text{, let } v \in V\text{, and let } m \ge 1 \text{ be a positive integer.} \\[3.5mm]
& \quad \text{The } m\text{th \textit{Krylov subspace} generated by } T \text{ and } v \text{ is defined by:} \\[3.5mm]
& \qquad \qquad \mathcal{K}_m(T, v) := \operatorname{span}(v, Tv, T^2 v, \dots, T^{m-1}v).
\end{align}
$$

When $\dim V = n \ge 1$, the nested chain $\mathcal{K}_1(T, v) \subseteq \mathcal{K}_2(T, v) \subseteq \cdots$ must stabilize no later than $\mathcal{K}_n(T, v)$, turning $\mathcal{K}_n(T, v)$ into a $T$-invariant subspace; whenever the $n$-dimensional Krylov system has a unique solution, its coefficients directly yield $p_T$:
$$
\begin{align}
& \textbf{Proposition: Krylov Subspace Stabilization and Minimal Polynomial Computation} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional vector space over } \mathbb{F} \text{ with } n := \dim V \ge 1\text{, let } T \in \mathcal{L}(V)\text{, and let } v \in V. \text{ Then:} \\[3.5mm]
& \qquad \text{1. \textit{Invariance at Ambient Dimension:}} \quad \mathcal{K}_n(T, v) = \operatorname{span}(v, Tv, \dots, T^{n-1}v) \text{ is invariant under } T. \\[2mm]
& \qquad \text{2. \textit{Stabilization of Higher Krylov Subspaces:}} \quad \mathcal{K}_{m+1}(T, v) = \mathcal{K}_n(T, v) \text{ for every integer } m \ge n - 1. \\[2mm]
& \qquad \text{3. \textit{Single-Vector Minimal Polynomial Criterion:}} \quad \text{If the vector equation} \\[3.5mm]
& \qquad \qquad c_0 v + c_1 Tv + \cdots + c_{n-1} T^{n-1} v = -T^n v \\[3.5mm]
& \qquad \quad \text{admits a unique solution } (c_0, c_1, \dots, c_{n-1}) \in \mathbb{F}^n\text{, then } p_T(z) = c_0 + c_1 z + \cdots + c_{n-1} z^{n-1} + z^n.
\end{align}
$$
(see [[Proof of Krylov Subspace Stabilization and Minimal Polynomial Computation]])

```easy-tikz
title $\mathcal{K}_1(T,v) \subsetneq \cdots \subsetneq \mathcal{K}_m(T,v) = \mathcal{K}_{m+1}(T,v)$
xlabel $k$
ylabel $d$
show x from 0.0 to 12.0 and y from 0.0 to 6.5
axes on the edges
equal scale
size 12 x 8
draw a segment from (1.5, 1.5) to (5.5, 4.5) in teal, very thick
draw a segment from (5.5, 4.5) to (10.5, 4.5) in green, very thick
draw a segment from (0.8, 5.6) to (11.0, 5.6) in orange, dashed
draw a segment from (5.5, 1.0) to (5.5, 4.5) in purple, dashed
mark (1.5, 1.5), in teal, large
mark (2.83, 2.5), in teal, large
mark (4.17, 3.5), in teal, large
mark (5.5, 4.5), in green, large
mark (7.5, 4.5), in green, large
mark (9.5, 4.5), in green, large
write "$v \\neq 0_V$" at (1.5, 1.05), below
write "$\\dim \\mathcal{K}_1 = 1$" at (1.3, 2.25) in teal, above
write "$\\dim \\mathcal{K}_2 = 2$" at (2.4, 3.25) in teal, above
write "$\\dim \\mathcal{K}_m = m$" at (5.5, 4.7) in green, above
write "$\\mathcal{K}_{m+1} = \\mathcal{K}_m \\text{ (} T\\text{-invariant)}$" at (8.7, 3.9) in green, below
write "$\\dim V = n \\ge m$" at (9.6, 5.75) in orange, above
write "$T^m v \\in \\mathcal{K}_m(T,v)$" at (5.5, 0.95) in purple, below
```

### Zeros of $p_T$ and the Divisibility Ideal of Annihilating Polynomials
Every eigenvalue of $T$ is a zero of $p_T$, and conversely every zero of $p_T$ in $\mathbb{F}$ is an eigenvalue of $T$. Over $\mathbb{C}$, the [[Proof of Unique Linear Factorization of Complex Polynomials|Unique Linear Factorization Theorem]] therefore factors $p_T$ completely into linear factors indexed by $\sigma(T)$:
$$
\begin{align}
& \textbf{Theorem: Identification of Eigenvalues with Zeros of the Minimal Polynomial} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional vector space over } \mathbb{F} \text{ and let } T \in \mathcal{L}(V). \text{ Then:} \\[3.5mm]
& \qquad \text{(a) A scalar } \lambda \in \mathbb{F} \text{ is an eigenvalue of } T \text{ if and only if } p_T(\lambda) = 0_{\mathbb{F}} \text{ (that is, } \sigma(T) = \{\lambda \in \mathbb{F} : p_T(\lambda) = 0_{\mathbb{F}}\}\text{).} \\[2mm]
& \qquad \text{(b) If } \mathbb{F} = \mathbb{C} \text{ and } \dim V \ge 1\text{, then there exist scalars } \lambda_1, \dots, \lambda_m \in \sigma(T) \text{ (possibly with repetitions)} \\[2mm]
& \qquad \quad \text{such that every element of } \sigma(T) \text{ appears at least once and} \\[3.5mm]
& \qquad \qquad p_T(z) = (z - \lambda_1)(z - \lambda_2)\cdots(z - \lambda_m) \qquad \text{for all } z \in \mathbb{C}.
\end{align}
$$
(see [[Proof of Identification of Eigenvalues with Zeros of the Minimal Polynomial]])

Combining [[Proof of Identification of Eigenvalues with Zeros of the Minimal Polynomial|the eigenvalue-zero identification]] with [[Proof of Degree Upper Bound on Polynomial Zeros|the degree bound on polynomial zeros]] and $\deg p_T \le \dim V$ recovers [[Proof of Finite-Dimensional Upper Bound on Distinct Eigenvalues|the finite-dimensional bound on distinct eigenvalues]]. Even more importantly, the [[Proof of the Division Algorithm for Polynomials|Division Algorithm for Polynomials]] shows that $p_T$ generates all polynomials annihilating $T$:
$$
\begin{align}
& \textbf{Theorem: Divisibility Characterization of Annihilating Polynomials} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional vector space over } \mathbb{F}\text{, let } T \in \mathcal{L}(V)\text{, and let } q \in \mathcal{P}(\mathbb{F}). \\[3.5mm]
& \quad \text{Then } q(T) = 0_{\mathcal{L}(V)} \text{ if and only if } q \text{ is a polynomial multiple of } p_T \text{ (that is, } p_T \mid q \text{ in } \mathcal{P}(\mathbb{F})\text{).}
\end{align}
$$
(see [[Proof of Divisibility Characterization of Annihilating Polynomials]])

Dividing any polynomial $q \in \mathcal{P}(\mathbb{F})$ by $p_T$ leaves a remainder $r$ with $\deg r < \deg p_T$ satisfying $q(T) = r(T)$, showing that the commutative subalgebra $\mathcal{E}_T := \{q(T) : q \in \mathcal{P}(\mathbb{F})\} \subseteq \mathcal{L}(V)$ has exact dimension $\deg p_T$:
$$
\begin{align}
& \textbf{Corollary: Unique Low-Degree Representative and Operator Algebra Dimension} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional vector space over } \mathbb{F}\text{, let } T \in \mathcal{L}(V)\text{, and set } m := \deg p_T. \text{ Then:} \\[3.5mm]
& \qquad \text{1. For every } q \in \mathcal{P}(\mathbb{F})\text{, there exists a unique polynomial } r \in \mathcal{P}(\mathbb{F}) \text{ such that } q(T) = r(T) \text{ and } \deg r < m \\[2mm]
& \qquad \quad \text{(where } \deg 0_{\mathcal{P}(\mathbb{F})} := -\infty\text{).} \\[2mm]
& \qquad \text{2. The subset } \mathcal{E}_T := \{q(T) : q \in \mathcal{P}(\mathbb{F})\} \text{ is a subspace of } \mathcal{L}(V) \text{ of dimension } \dim \mathcal{E}_T = \deg p_T = m\text{;} \\[2mm]
& \qquad \quad \text{specifically, when } m \ge 1\text{, the list } I_V, T, T^2, \dots, T^{m-1} \text{ is a basis of } \mathcal{E}_T.
\end{align}
$$
(see [[Proof of Unique Low-Degree Representative and Operator Algebra Dimension]])

### Restrictions, Quotients, Invariance, Invertibility, and Rank Bounds
When $U$ is a $T$-invariant subspace of $V$, any polynomial annihilating $T$ annihilates both $T|_U$ and $T/U$, while the product $p_{T|_U} \, p_{T/U}$ annihilates $T$ across the two-step filtration $\{0_V\} \subseteq U \subseteq V$. By [[Proof of Divisibility Characterization of Annihilating Polynomials|divisibility of annihilating polynomials]], these relations translate directly into polynomial divisibility and full spectral decomposition:
$$
\begin{align}
& \textbf{Proposition: Minimal Polynomial Divisibility for Restrictions and Quotients} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional vector space over } \mathbb{F}\text{, let } T \in \mathcal{L}(V)\text{, and let } U \text{ be a } T\text{-invariant subspace of } V. \text{ Then:} \\[3.5mm]
& \qquad \text{1. } p_{T|_U} \text{ divides } p_T \text{ in } \mathcal{P}(\mathbb{F}). \\[2mm]
& \qquad \text{2. } p_{T/U} \text{ divides } p_T \text{ in } \mathcal{P}(\mathbb{F}). \\[2mm]
& \qquad \text{3. } p_T \text{ divides the product } p_{T|_U} \, p_{T/U} \text{ in } \mathcal{P}(\mathbb{F}). \\[2mm]
& \qquad \text{4. } \sigma(T) = \sigma(T|_U) \cup \sigma(T/U).
\end{align}
$$
(see [[Proof of Minimal Polynomial Divisibility for Restrictions and Quotients]])

```easy-tikz
title $\text{Divisibility for } T\text{-Invariant } U \subseteq V$
xlabel $x$
ylabel $y$
show x from 0.0 to 12.0 and y from 0.0 to 6.8
axes on the edges
equal scale
size 12 x 8
draw an arrow from (3.3, 4.1) to (5.7, 5.5) in teal, very thick
draw an arrow from (8.7, 4.1) to (6.3, 5.5) in orange, very thick
draw an arrow from (3.3, 3.3) to (5.7, 1.9) in green, very thick
draw an arrow from (8.7, 3.3) to (6.3, 1.9) in green, very thick
mark (6.0, 5.8), in purple, large
mark (3.0, 3.7), in teal, large
mark (9.0, 3.7), in orange, large
mark (6.0, 1.6), in green, large
write "$p_{T|_U} \\, p_{T/U}$" at (6.0, 6.2) in purple, above
write "$p_{T|_U}$" at (2.8, 3.7) in teal, left
write "$p_{T/U}$" at (9.15, 3.7) in orange, right
write "$p_T$" at (6.0, 1.65) in green, below
write "$\\text{divides}$" at (4.45, 5.1) in teal, left
write "$\\text{divides}$" at (7.3, 5.2) in orange, right
write "$\\text{divides}$" at (4.45, 2.35) in green, left
write "$\\text{divides}$" at (7.5, 2.35) in green, right
write "$p_T \\mid p_{T|_U} p_{T/U} \\implies \\sigma(T) = \\sigma(T|_U) \\cup \\sigma(T/U)$" at (5.95, 0.95), below
```

Just as similarity, duality, and complexification preserve [[Chapter 1 - Invariant Subspaces|spectral structure]], each of these transformations leaves the minimal polynomial completely invariant:
$$
\begin{align}
& \textbf{Proposition: Minimal Polynomial under Similarity, Duality, and Complexification} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional vector space over } \mathbb{F} \text{ and let } T \in \mathcal{L}(V). \text{ Then:} \\[3.5mm]
& \qquad \text{1. \textit{Similarity and Product Commutation:}} \quad \text{If } S \in \mathcal{L}(V) \text{ is invertible, then } p_{S^{-1}TS} = p_T. \\[2mm]
& \qquad \quad \text{Moreover, if } A, B \in \mathcal{L}(V) \text{ and at least one of } A, B \text{ is invertible, then } p_{AB} = p_{BA}. \\[2mm]
& \qquad \text{2. \textit{Duality Invariance:}} \quad p_{T'} = p_T\text{, where } T' \in \mathcal{L}(V') \text{ is the dual operator of } T. \\[2mm]
& \qquad \text{3. \textit{Complexification Invariance:}} \quad \text{If } \mathbb{F} = \mathbb{R}\text{, then } p_{T_{\mathbb{C}}} = p_T\text{, viewing } p_T \in \mathcal{P}(\mathbb{R}) \text{ as an element of } \mathcal{P}(\mathbb{C}).
\end{align}
$$
(see [[Proof of Minimal Polynomial under Similarity, Duality, and Complexification]])

Because $T$ fails to be invertible on finite-dimensional $V$ precisely when $0_{\mathbb{F}} \in \sigma(T)$, [[Proof of Identification of Eigenvalues with Zeros of the Minimal Polynomial|the eigenvalue-zero identification]] reads off invertibility directly from the constant term $p_T(0_{\mathbb{F}})$ and produces an explicit polynomial formula for $T^{-1}$ whenever $p_T(0_{\mathbb{F}}) \neq 0_{\mathbb{F}}$:
$$
\begin{align}
& \textbf{Proposition: Invertibility and Polynomial Inverse Formula via the Minimal Polynomial} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional vector space over } \mathbb{F} \text{ and let } T \in \mathcal{L}(V). \text{ Then:} \\[3.5mm]
& \qquad \text{1. } T \text{ is not invertible if and only if the constant term of } p_T \text{ vanishes (that is, } p_T(0_{\mathbb{F}}) = 0_{\mathbb{F}}\text{).} \\[2mm]
& \qquad \text{2. If } T \text{ is invertible and } \dim V \ge 1\text{, writing } p_T(z) = \sum_{k=0}^m c_k z^k \text{ with } c_m = 1_{\mathbb{F}} \text{ and } c_0 = p_T(0_{\mathbb{F}}) \neq 0_{\mathbb{F}}\text{,} \\[2mm]
& \qquad \quad \text{the inverse operator } T^{-1} \text{ is a polynomial in } T \text{ given by:} \\[3.5mm]
& \qquad \qquad T^{-1} = -\frac{1}{c_0}\left(c_1 I_V + c_2 T + \cdots + c_{m-1} T^{m-2} + T^{m-1}\right), \\[3.5mm]
& \qquad \quad \text{and the minimal polynomial of } T^{-1} \text{ is } p_{T^{-1}}(z) = c_0^{-1}\big(c_m + c_{m-1} z + \cdots + c_1 z^{m-1} + c_0 z^m\big). \\[2mm]
& \qquad \text{3. } T \text{ is invertible if and only if } I_V \in \operatorname{span}(T, T^2, \dots, T^{\dim V})\text{.}
\end{align}
$$
(see [[Proof of Invertibility and Polynomial Inverse Formula via the Minimal Polynomial]])

Restricting $T$ to $\operatorname{range} T$ tightens the degree bound $\deg p_T \le \dim V$ to $1 + \dim \operatorname{range} T$ whenever $T$ is not surjective, and in dimension two any $2 \times 2$ matrix representation gives $p_T$ in closed form:
$$
\begin{align}
& \textbf{Proposition: Rank-Tight Degree Bound and Two-Dimensional Minimal Polynomial} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional vector space over } \mathbb{F} \text{ and let } T \in \mathcal{L}(V). \text{ Then:} \\[3.5mm]
& \qquad \text{1. } \deg p_T \le 1 + \dim \operatorname{range} T. \\[2mm]
& \qquad \text{2. If } \dim V = 2 \text{ and } \mathcal{M}(T) = \begin{pmatrix} a & c \\ b & d \end{pmatrix} \text{ with respect to some basis of } V\text{, then } T^2 - (a + d)T + (ad - bc)I_V = 0_{\mathcal{L}(V)}\text{,} \\[2mm]
& \qquad \quad \text{and the minimal polynomial of } T \text{ is:} \\[3.5mm]
& \qquad \qquad p_T(z) = \begin{cases} z - a & \text{if } b = c = 0_{\mathbb{F}} \text{ and } a = d, \\[1.5mm] z^2 - (a + d)z + (ad - bc) & \text{otherwise.} \end{cases}
\end{align}
$$
(see [[Proof of Rank-Tight Degree Bound and Two-Dimensional Minimal Polynomial]])

---
# Spectral Mapping and Companion Matrices

### Polynomial Spectral Mapping Over $\mathbb{C}$
[[Proof of Invariance of Null Spaces, Ranges, and Subspaces under Operator Polynomials|Operator polynomial invariance]] established the forward inclusion $p(\sigma(T)) \subseteq \sigma(p(T))$ over both $\mathbb{R}$ and $\mathbb{C}$. Over $\mathbb{C}$, whenever $V$ is finite-dimensional (or whenever $p$ is nonconstant on an arbitrary complex space), the reverse inclusion also holds:
$$
\begin{align}
& \textbf{Theorem: Polynomial Spectral Mapping on Complex Vector Spaces} \\[5mm]
& \quad \text{Let } V \text{ be a vector space over } \mathbb{C}\text{, let } T \in \mathcal{L}(V)\text{, and let } p \in \mathcal{P}(\mathbb{C}). \\[3.5mm]
& \quad \text{Assume that either } V \text{ is finite-dimensional or } p \text{ is nonconstant (}\deg p \ge 1\text{).} \\[3.5mm]
& \quad \text{Then } \sigma\big(p(T)\big) = p\big(\sigma(T)\big) := \{p(\lambda) : \lambda \in \sigma(T)\}\text{;} \\[2mm]
& \quad \text{that is, } \alpha \in \mathbb{C} \text{ is an eigenvalue of } p(T) \text{ if and only if } \alpha = p(\lambda) \text{ for some } \lambda \in \sigma(T).
\end{align}
$$
(see [[Proof of Polynomial Spectral Mapping on Complex Vector Spaces]])

>[!warning]+ Warning: Failure Over $\mathbb{R}$ and for Constant Polynomials in Infinite Dimensions
>Both assumptions in [[Proof of Polynomial Spectral Mapping on Complex Vector Spaces|complex polynomial spectral mapping]] are indispensable:
>1. **Failure Over $\mathbb{R}$:** Let $R \in \mathcal{L}(\mathbb{R}^2)$ be the $90^\circ$ rotation $R(x, y) := (-y, x)$ and take $p(z) := z^2$. Then $\sigma(R) = \emptyset$ so $p(\sigma(R)) = \emptyset$, whereas $p(R) = R^2 = -I_{\mathbb{R}^2}$ has eigenvalue $-1 \in \sigma(p(R))$.
>2. **Constant Polynomials on Infinite-Dimensional Spaces:** On $V = \mathcal{P}(\mathbb{C})$, the multiplication operator $(Tf)(z) := zf(z)$ satisfies $\sigma(T) = \emptyset$ (as [[Proof of Absence of Eigenvalues for Multiplication on Complex Polynomials|multiplication by $z$ has no eigenvalues]]). Taking the constant polynomial $p(z) := 1_{\mathbb{C}}$ yields $p(T) = I_V$, for which $\sigma(p(T)) = \{1_{\mathbb{C}}\} \neq \emptyset = p(\sigma(T))$.

### Companion Matrices and Obstructions to Closed-Form Eigenvalues
Every monic polynomial in $\mathcal{P}(\mathbb{F})$ arises as the minimal polynomial of an explicit linear operator on $\mathbb{F}^n$:
$$
\begin{align}
& \textbf{Definition: Companion Matrix of a Monic Polynomial} \\[5mm]
& \quad \text{Let } n \ge 1 \text{ be a positive integer and let } p(z) = a_0 + a_1 z + \cdots + a_{n-1} z^{n-1} + z^n \in \mathcal{P}(\mathbb{F}) \text{ be a monic polynomial of degree } n. \\[3.5mm]
& \quad \text{The \textit{companion matrix} of } p\text{, denoted } C(p) \in \mathbb{F}^{n, n}\text{, is defined by } C(p) := (-a_0) \text{ if } n = 1\text{, and for } n \ge 2 \text{ by:} \\[3.5mm]
& \qquad \qquad C(p) := \begin{pmatrix} 0_{\mathbb{F}} & 0_{\mathbb{F}} & \cdots & 0_{\mathbb{F}} & -a_0 \\ 1_{\mathbb{F}} & 0_{\mathbb{F}} & \cdots & 0_{\mathbb{F}} & -a_1 \\ 0_{\mathbb{F}} & 1_{\mathbb{F}} & \cdots & 0_{\mathbb{F}} & -a_2 \\ \vdots & \vdots & \ddots & \vdots & \vdots \\ 0_{\mathbb{F}} & 0_{\mathbb{F}} & \cdots & 1_{\mathbb{F}} & -a_{n-1} \end{pmatrix}.
\end{align}
$$

Applying [[Proof of Krylov Subspace Stabilization and Minimal Polynomial Computation|Krylov subspace stabilization]] to the first standard basis vector $e_1$ of $\mathbb{F}^n$ proves that the operator induced by $C(p)$ has minimal polynomial equal to $p$:
$$
\begin{align}
& \textbf{Theorem: Companion Matrix Realization of Monic Polynomials} \\[5mm]
& \quad \text{Let } n \ge 1 \text{ be a positive integer, let } p(z) = a_0 + a_1 z + \cdots + a_{n-1} z^{n-1} + z^n \in \mathcal{P}(\mathbb{F})\text{,} \\[2mm]
& \quad \text{and let } T \in \mathcal{L}(\mathbb{F}^n) \text{ be the operator whose matrix with respect to the standard basis of } \mathbb{F}^n \text{ is } C(p). \\[3.5mm]
& \quad \text{Then the minimal polynomial of } T \text{ is } p_T = p.
\end{align}
$$
(see [[Proof of Companion Matrix Realization of Monic Polynomials]])

>[!info]+ Remark: Abel–Ruffini Obstruction to Exact Algebraic Eigenvalue Formulas
>By [[Proof of Companion Matrix Realization of Monic Polynomials|companion matrix realization]] and [[Proof of Identification of Eigenvalues with Zeros of the Minimal Polynomial|the eigenvalue-zero identification]], computing exact eigenvalues of a general $n \times n$ operator is equivalent to finding exact zeros of an arbitrary monic polynomial of degree $n$. For example, the operator $T \in \mathcal{L}(\mathbb{C}^5)$ defined by $T(z_1, z_2, z_3, z_4, z_5) := (-3z_5, z_1 + 6z_5, z_2, z_3, z_4)$ has companion minimal polynomial $p_T(z) = z^5 - 6z + 3$. By the Abel–Ruffini theorem of Galois theory, no zero of $z^5 - 6z + 3$ can be expressed using rational numbers, radicals, and elementary arithmetic operations; consequently, exact radical formulas for general operator eigenvalues do not exist for $\dim V \ge 5$, and numerical approximation algorithms are required in applications.

---
# Eigenvalues on Odd-Dimensional and Real Vector Spaces

### Even-Dimensionality of Irreducible Quadratic Null Spaces Over $\mathbb{R}$
Over $\mathbb{R}$, every polynomial factors into linear factors and [[Chapter 1 - Polynomials and Factorization|irreducible real quadratics]] $z^2 + bz + c$ with $b^2 < 4c$. Whenever an operator $T \in \mathcal{L}(V)$ on a finite-dimensional real space admits a quadratic factor $T^2 + bT + cI_V$ with $b^2 < 4c$, its null space is forced to have even dimension because $T$ acts on it without real eigenvectors:
$$
\begin{align}
& \textbf{Lemma: Even-Dimensionality of Irreducible Quadratic Null Spaces over R} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional vector space over } \mathbb{R}\text{, let } T \in \mathcal{L}(V)\text{, and let } b, c \in \mathbb{R} \text{ satisfy } b^2 < 4c. \\[3.5mm]
& \quad \text{Then } \dim \operatorname{null}(T^2 + bT + cI_V) \text{ is an even integer.}
\end{align}
$$
(see [[Proof of Even-Dimensionality of Irreducible Quadratic Null Spaces over R]])

### Eigenvalues on Odd-Dimensional Spaces and Low-Dimensional Invariant Subspaces
Combining [[Proof of Even-Dimensionality of Irreducible Quadratic Null Spaces over R|even-dimensionality of irreducible quadratic null spaces]] with [[Proof of Unique Irreducible Factorization of Polynomials over R|unique irreducible factorization over $\mathbb{R}$]] and the [[Proof of the Fundamental Theorem of Linear Maps|Fundamental Theorem of Linear Maps]] forces every operator on an odd-dimensional real vector space to possess at least one real eigenvalue:
$$
\begin{align}
& \textbf{Theorem: Existence of Eigenvalues on Odd-Dimensional Real Vector Spaces} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional vector space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\} \text{ whose dimension } \dim V \text{ is an odd integer,} \\[2mm]
& \quad \text{and let } T \in \mathcal{L}(V). \text{ Then } T \text{ has at least one eigenvalue in } \mathbb{F}.
\end{align}
$$
(see [[Proof of Existence of Eigenvalues on Odd-Dimensional Real Vector Spaces]])

Every linear operator on a finite-dimensional space of dimension at least two—regardless of whether $\mathbb{F} = \mathbb{R}$ or $\mathbb{F} = \mathbb{C}$, and regardless of parity—possesses a two-dimensional invariant subspace; over $\mathbb{R}$, every nonzero finite-dimensional operator therefore admits an invariant subspace of dimension $1$ or $2$:
$$
\begin{align}
& \textbf{Corollary: Existence of Low-Dimensional Invariant Subspaces} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional vector space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\} \text{ and let } T \in \mathcal{L}(V). \text{ Then:} \\[3.5mm]
& \qquad \text{1. If } \dim V \ge 2\text{, then } V \text{ contains a } T\text{-invariant subspace } W \text{ with } \dim W = 2. \\[2mm]
& \qquad \text{2. If } \mathbb{F} = \mathbb{R} \text{ and } \dim V \ge 1\text{, then } V \text{ contains a } T\text{-invariant subspace of dimension } 1 \text{ or } 2.
\end{align}
$$
(see [[Proof of Existence of Low-Dimensional Invariant Subspaces]])

---
# Applications of the Minimal Polynomial

>[!example]- Example: Spatial Rigid-Body Rotation Axis and Minimal Polynomial (Physics — Kinematics)
>In rigid-body kinematics, a $90^\circ$ counterclockwise rotation around the unit axis $\hat{u} = \frac{1}{3}(1, 2, 2)$ acts on spatial displacement vectors $x = (x_1, x_2, x_3)^{\mathrm{t}} \in \mathbb{R}^{3, 1}$ via the operator $R \in \mathcal{L}(\mathbb{R}^{3, 1})$ defined by $Rx := Ax$, where:
>$$
>\begin{gather}
>A := \frac{1}{9}\begin{pmatrix} 1 & -4 & 8 \\ 8 & 4 & 1 \\ -4 & 7 & 4 \end{pmatrix}. \tag{1}
>\end{gather}
>$$
>Use [[Proof of Existence of Eigenvalues on Odd-Dimensional Real Vector Spaces|real eigenvalue existence in odd dimensions]], [[Proof of Even-Dimensionality of Irreducible Quadratic Null Spaces over R|even-dimensionality of irreducible quadratic null spaces]], and [[Proof of Minimal Polynomial Divisibility for Restrictions and Quotients|minimal polynomial divisibility]] to exhibit the Euler rotation axis, construct a two-dimensional $R$-invariant plane, and find the minimal polynomial $p_R \in \mathcal{P}(\mathbb{R})$.
>
>**Step 1 (Locate the Real Axis Eigenvalue Guaranteed by Odd Dimension):**
>Because $\dim \mathbb{R}^{3, 1} = 3$ is odd, [[Proof of Existence of Eigenvalues on Odd-Dimensional Real Vector Spaces|odd-dimensional eigenvalue existence]] guarantees $\sigma(R) \neq \emptyset$. Direct multiplication on $u := (1, 2, 2)^{\mathrm{t}}$ using step 1 gives:
>$$
>\begin{gather}
>Ru = \frac{1}{9}\begin{pmatrix} 1 - 8 + 16 \\ 8 + 8 + 2 \\ -4 + 14 + 8 \end{pmatrix} = \frac{1}{9}\begin{pmatrix} 9 \\ 18 \\ 18 \end{pmatrix} = u. \tag{2}
>\end{gather}
>$$
>Hence $\lambda_1 = 1 \in \sigma(R)$ with eigenvector $u$ along the rotation axis, and $U := \operatorname{span}(u)$ is a one-dimensional $R$-invariant subspace with $p_{R|_U}(z) = z - 1$.
>
>**Step 2 (Identify the $90^\circ$ Rotation Plane via $(R^2 + I)$):**
>Consider $v := (2, -1, 0)^{\mathrm{t}} \in \mathbb{R}^{3, 1}$. Applying step 1 twice produces:
>$$
>\begin{gather}
>Rv = \frac{1}{3}\begin{pmatrix} 2 \\ 4 \\ -5 \end{pmatrix}, \qquad R^2 v = \frac{1}{27}\begin{pmatrix} 2 - 16 - 40 \\ 16 + 16 - 5 \\ -8 + 28 - 20 \end{pmatrix} = \begin{pmatrix} -2 \\ 1 \\ 0 \end{pmatrix} = -v. \tag{3}
>\end{gather}
>$$
>Step 3 shows $(R^2 + I_{\mathbb{R}^{3, 1}})v = 0_{\mathbb{R}^{3, 1}}$. Moreover, $v$ and $Rv$ are linearly independent (if $a v + b Rv = 0$, applying $R$ gives $a Rv - b v = 0$, whence $(a^2 + b^2)v = 0$ and $a = b = 0$), so $W := \operatorname{span}(v, Rv)$ is a two-dimensional $R$-invariant subspace (since $R(Rv) = -v \in W$) on which $R|_W$ satisfies $(R|_W)^2 + I_W = 0_{\mathcal{L}(W)}$ with no real eigenvectors, so $p_{R|_W}(z) = z^2 + 1$. Note that $W = \operatorname{null}(R^2 + I_{\mathbb{R}^{3, 1}})$ because $(R^2 + I_{\mathbb{R}^{3, 1}})u = 2u \neq 0$ and $\dim \operatorname{null}(R^2 + I_{\mathbb{R}^{3, 1}}) \le 2$ is even by [[Proof of Even-Dimensionality of Irreducible Quadratic Null Spaces over R|even-dimensionality of irreducible quadratic null spaces]].
>
>**Step 3 (Determine $p_R$ via Divisibility):**
>Because $u \notin W$ (as $u$ is fixed by $R$ while $W$ contains no eigenvectors of $R$) and $\dim U + \dim W = 1 + 2 = 3$, $\mathbb{R}^{3, 1} = U \oplus W$. Every $x \in \mathbb{R}^{3, 1}$ splits as $x = x_U + x_W$ ($x_U \in U$, $x_W \in W$), so:
>$$
>\begin{gather}
>(R - I_{\mathbb{R}^{3, 1}})(R^2 + I_{\mathbb{R}^{3, 1}})x = (R^2 + I_{\mathbb{R}^{3, 1}})(R - I_{\mathbb{R}^{3, 1}})x_U + (R - I_{\mathbb{R}^{3, 1}})(R^2 + I_{\mathbb{R}^{3, 1}})x_W = 0_{\mathbb{R}^{3, 1}}. \tag{4}
>\end{gather}
>$$
>By step 4 and [[Proof of Divisibility Characterization of Annihilating Polynomials|divisibility of annihilating polynomials]], $p_R(z)$ divides $(z - 1)(z^2 + 1)$. Conversely, by [[Proof of Minimal Polynomial Divisibility for Restrictions and Quotients|restriction divisibility]], both $p_{R|_U}(z) = z - 1$ and $p_{R|_W}(z) = z^2 + 1$ divide $p_R(z)$. Writing $p_R(z) = s(z)(z^2 + 1)$ for some monic $s \in \mathcal{P}(\mathbb{R})$, evaluating at $1$ via $p_R(1) = 0$ (since $1 \in \sigma(R)$) forces $2s(1) = 0$, so $s(1) = 0$. Since $\deg p_R \le 3$, $\deg s \le 1$, forcing $s(z) = z - 1$ and therefore $p_R(z) = (z - 1)(z^2 + 1) = z^3 - z^2 + z - 1$.

>[!example]- Example: Third-Order Discrete LTI Observer Filter in Companion Form (Electrical Engineering)
>A discrete-time third-order autoregressive filter in observer canonical form updates its internal state $x[k] \in \mathbb{R}^{3, 1}$ via $x[k+1] = T x[k]$, where the matrix of $T \in \mathcal{L}(\mathbb{R}^{3, 1})$ with respect to the standard basis $e_1, e_2, e_3$ is:
>$$
>\begin{gather}
>C := \begin{pmatrix} 0 & 0 & -\frac{1}{4} \\ 1 & 0 & \frac{1}{4} \\ 0 & 1 & 1 \end{pmatrix}. \tag{5}
>\end{gather}
>$$
>Compute $p_T$, find all eigenvalues of $T$ via [[Proof of Identification of Eigenvalues with Zeros of the Minimal Polynomial|the zeros of $p_T$]], and derive the exact one-step backward state reconstructor $T^{-1}$ using [[Proof of Invertibility and Polynomial Inverse Formula via the Minimal Polynomial|the polynomial inverse formula]].
>
>**Step 1 (Extract $p_T$ via the Krylov Orbit of $e_1$ and Companion Matrix Realization):**
>Directly reading the columns of $C$ in step 5 gives $T e_1 = e_2$, $T^2 e_1 = T e_2 = e_3$, and $T^3 e_1 = T e_3 = -\frac{1}{4}e_1 + \frac{1}{4}e_2 + e_3$. Consequently:
>$$
>\begin{gather}
>\frac{1}{4} e_1 - \frac{1}{4} T e_1 - T^2 e_1 = -T^3 e_1. \tag{6}
>\end{gather}
>$$
>Because $e_1, Te_1, T^2 e_1 = e_1, e_2, e_3$ is the standard basis of $\mathbb{R}^{3, 1}$, step 6 has a unique coefficient triple $(\frac{1}{4}, -\frac{1}{4}, -1)$. Both [[Proof of Krylov Subspace Stabilization and Minimal Polynomial Computation|Krylov subspace stabilization]] and [[Proof of Companion Matrix Realization of Monic Polynomials|companion matrix realization]] identify the minimal polynomial as:
>$$
>\begin{gather}
>p_T(z) = z^3 - z^2 - \frac{1}{4}z + \frac{1}{4}. \tag{7}
>\end{gather}
>$$
>
>**Step 2 (Identify All Eigenvalues from the Zeros of $p_T$):**
>Factoring step 7 yields:
>$$
>\begin{gather}
>p_T(z) = z^2(z - 1) - \frac{1}{4}(z - 1) = (z - 1)\left(z^2 - \frac{1}{4}\right) = (z - 1)\left(z - \frac{1}{2}\right)\left(z + \frac{1}{2}\right). \tag{8}
>\end{gather}
>$$
>By [[Proof of Identification of Eigenvalues with Zeros of the Minimal Polynomial|the eigenvalue-zero identification]], the exact eigenvalue set of the filter is $\sigma(T) = \{1, \frac{1}{2}, -\frac{1}{2}\}$, revealing a persistent unit-gain mode at $\lambda = 1$ alongside two decaying modes at $\lambda = \pm \frac{1}{2}$.
>
>**Step 3 (Construct the Backward Reconstructor $T^{-1}$ and Its Minimal Polynomial):**
>From step 7, the constant term is $c_0 = p_T(0) = \frac{1}{4} \neq 0$, so $T$ is invertible by [[Proof of Invertibility and Polynomial Inverse Formula via the Minimal Polynomial|the constant-term criterion]]. Applying item 2 of the same proposition with $c_0 = \frac{1}{4}$, $c_1 = -\frac{1}{4}$, $c_2 = -1$, and $m = 3$ produces:
>$$
>\begin{gather}
>T^{-1} = -\frac{1}{1/4}\left(-\frac{1}{4} I_{\mathbb{R}^{3, 1}} - T + T^2\right) = I_{\mathbb{R}^{3, 1}} + 4T - 4T^2, \tag{9}
>\end{gather}
>$$
>and the minimal polynomial of $T^{-1}$ is $p_{T^{-1}}(z) = 4(1 - z - \frac{1}{4}z^2 + \frac{1}{4}z^3) = z^3 - z^2 - 4z + 4 = (z - 1)(z - 2)(z + 2)$, whose zeros $\{1, 2, -2\}$ are precisely the reciprocals of $\sigma(T)$.

>[!example]- Example: $C_3$ Molecular Point Symmetry Over $\mathbb{R}$ vs. $\mathbb{C}$ (Chemistry — Molecular Orbitals)
>In a planar $X_3$ triangular molecule (such as $\mathrm{H}_3^+$), the threefold cyclic point-symmetry operation $C_3$ permutes atomic orbital coefficients $(x_1, x_2, x_3) \in \mathbb{F}^3$ via the operator $T \in \mathcal{L}(\mathbb{F}^3)$ defined by:
>$$
>\begin{gather}
>T(x_1, x_2, x_3) := (x_3, x_1, x_2). \tag{10}
>\end{gather}
>$$
>Compute $p_T$ over $\mathbb{R}$ and over $\mathbb{C}$, verify [[Proof of Minimal Polynomial under Similarity, Duality, and Complexification|complexification invariance]], classify the real invariant symmetry subspaces via [[Proof of Even-Dimensionality of Irreducible Quadratic Null Spaces over R|even-dimensionality of irreducible quadratic null spaces]], and verify [[Proof of Polynomial Spectral Mapping on Complex Vector Spaces|complex polynomial spectral mapping]] for the filter $q(z) = z^2 + z$.
>
>**Step 1 (Determine $p_T$ Over $\mathbb{R}$ and $p_{T_{\mathbb{C}}}$ Over $\mathbb{C}$):**
>Over $\mathbb{F} = \mathbb{R}$, taking $v = e_1 = (1, 0, 0)$ in step 10 gives $T e_1 = (0, 1, 0) = e_2$, $T^2 e_1 = (0, 0, 1) = e_3$, and $T^3 e_1 = (1, 0, 0) = e_1$. Hence $-e_1 + 0\cdot T e_1 + 0\cdot T^2 e_1 = -T^3 e_1$. Because $e_1, e_2, e_3$ is a basis of $\mathbb{R}^3$, [[Proof of Krylov Subspace Stabilization and Minimal Polynomial Computation|Krylov subspace stabilization]] gives:
>$$
>\begin{gather}
>p_T(z) = z^3 - 1. \tag{11}
>\end{gather}
>$$
>By [[Proof of Minimal Polynomial under Similarity, Duality, and Complexification|complexification invariance]], the complexification $T_{\mathbb{C}}$ (acting by step 10 on $\mathbb{C}^3$ via the canonical identification $(\mathbb{R}^3)_{\mathbb{C}} \cong \mathbb{C}^3$) has the exact same minimal polynomial $p_{T_{\mathbb{C}}}(z) = z^3 - 1$. Moreover, $p_T(0) = -1 \neq 0$, so [[Proof of Invertibility and Polynomial Inverse Formula via the Minimal Polynomial|the polynomial inverse formula]] yields $T^{-1} = -(-1)^{-1}(0\cdot I + 0\cdot T + T^2) = T^2$, the $-120^\circ$ reverse permutation.
>
>**Step 2 (Compare Real vs. Complex Orbital Modes):**
>Over $\mathbb{R}$, step 11 factors as $p_T(z) = (z - 1)(z^2 + z + 1)$, where $z^2 + z + 1$ has discriminant $1^2 - 4(1)(1) = -3 < 0$ and is therefore [[Chapter 1 - Polynomials and Factorization|irreducible over $\mathbb{R}$]]. By [[Proof of Identification of Eigenvalues with Zeros of the Minimal Polynomial|the eigenvalue-zero identification]], $\sigma(T) = \{1\}$ (the totally symmetric $A_1'$ molecular orbital $\operatorname{span}(1, 1, 1)$). Meanwhile, $(T^2 + T + I_{\mathbb{R}^3})(x_1, x_2, x_3) = (s, s, s)$ with $s := x_1 + x_2 + x_3$, so $\operatorname{null}(T^2 + T + I_{\mathbb{R}^3}) = \{(x_1, x_2, x_3) \in \mathbb{R}^3 : x_1 + x_2 + x_3 = 0\}$ is the $2$-dimensional $T$-invariant $E'$ orbital plane, whose even dimension agrees with [[Proof of Even-Dimensionality of Irreducible Quadratic Null Spaces over R|even-dimensionality of irreducible quadratic null spaces]].
>
>Over $\mathbb{C}$, $z^2 + z + 1 = (z - \omega)(z - \omega^2)$ where $\omega := -\frac{1}{2} + i\frac{\sqrt{3}}{2}$ and $\omega^2 = \overline{\omega} = -\frac{1}{2} - i\frac{\sqrt{3}}{2}$, giving $\sigma(T_{\mathbb{C}}) = \{1, \omega, \omega^2\}$ with complex symmetry-adapted orbitals $(1, 1, 1)$, $(1, \omega^2, \omega)$, and $(1, \omega, \omega^2)$.
>
>**Step 3 (Verify Complex Polynomial Spectral Mapping for $q(z) = z^2 + z$):**
>Applying $q(z) := z^2 + z$ to $T_{\mathbb{C}}$ yields $q(T_{\mathbb{C}})(x_1, x_2, x_3) = (x_2 + x_3, x_3 + x_1, x_1 + x_2)$. On the three complex eigenvalues $1, \omega, \omega^2$:
>$$
>\begin{gather}
>q(1) = 2, \qquad q(\omega) = \omega^2 + \omega = -1, \qquad q(\omega^2) = \omega^4 + \omega^2 = \omega + \omega^2 = -1. \tag{12}
>\end{gather}
>$$
>Notice that $q(T_{\mathbb{C}})(x) = (x_1 + x_2 + x_3)(1, 1, 1) - x$, which sends $(1, 1, 1) \mapsto 2(1, 1, 1)$ and sends every vector with $x_1 + x_2 + x_3 = 0$ to $-x$. Thus $\sigma\big(q(T_{\mathbb{C}})\big) = \{2, -1\} = q\big(\sigma(T_{\mathbb{C}})\big)$, verifying [[Proof of Polynomial Spectral Mapping on Complex Vector Spaces|complex polynomial spectral mapping]].

>[!example]- Example: Closed-Form Polynomial Inverse of a $4$-Stage Pipeline Operator (Computer Science — Numerical Engineering)
>A four-stage buffered pipeline operator $T \in \mathcal{L}(\mathbb{R}^4)$ combines a uniform scaling factor $2$ with a two-stage shift $N \in \mathcal{L}(\mathbb{R}^4)$ defined by $N(x_1, x_2, x_3, x_4) := (0, x_1, x_2, 0)$:
>$$
>\begin{gather}
>T(x_1, x_2, x_3, x_4) := (2x_1,\; x_1 + 2x_2,\; x_2 + 2x_3,\; 2x_4). \tag{13}
>\end{gather}
>$$
>Find the minimal polynomial $p_T$, show that $\deg p_T < \dim \mathbb{R}^4$, and compute the exact inverse operator $T^{-1}$ using [[Proof of Invertibility and Polynomial Inverse Formula via the Minimal Polynomial|the polynomial inverse formula]] without performing Gaussian elimination.
>
>**Step 1 (Compute Powers of $N = T - 2I_{\mathbb{R}^4}$ to Identify $p_T$):**
>By step 13, $N = T - 2I_{\mathbb{R}^4}$ satisfies:
>$$
>\begin{gather}
>N(x_1, x_2, x_3, x_4) = (0, x_1, x_2, 0), \qquad N^2(x_1, x_2, x_3, x_4) = (0, 0, x_1, 0), \qquad N^3(x_1, x_2, x_3, x_4) = (0, 0, 0, 0). \tag{14}
>\end{gather}
>$$
>Therefore $(T - 2I_{\mathbb{R}^4})^3 = N^3 = 0_{\mathcal{L}(\mathbb{R}^4)}$, whereas $(T - 2I_{\mathbb{R}^4})^2(1, 0, 0, 0) = (0, 0, 1, 0) \neq 0_{\mathbb{R}^4}$. By [[Proof of Divisibility Characterization of Annihilating Polynomials|divisibility of annihilating polynomials]], $p_T(z)$ divides $(z - 2)^3$. Because the only monic divisors of $(z - 2)^3$ in $\mathcal{P}(\mathbb{R})$ are $1$, $z - 2$, $(z - 2)^2$, and $(z - 2)^3$ (by [[Chapter 1 - Polynomials and Factorization|unique factorization]]), and $(T - 2I_{\mathbb{R}^4})^2 \neq 0_{\mathcal{L}(\mathbb{R}^4)}$, the minimal polynomial must be:
>$$
>\begin{gather}
>p_T(z) = (z - 2)^3 = z^3 - 6z^2 + 12z - 8, \tag{15}
>\end{gather}
>$$
>which has degree $3 < 4 = \dim \mathbb{R}^4$, giving $\dim \mathcal{E}_T = 3$ by [[Proof of Unique Low-Degree Representative and Operator Algebra Dimension|the operator algebra dimension formula]].
>
>**Step 2 (Extract $T^{-1}$ Directly from $p_T$):**
>The constant term of step 15 is $c_0 = p_T(0) = -8 \neq 0$, so $T$ is invertible by [[Proof of Invertibility and Polynomial Inverse Formula via the Minimal Polynomial|the constant-term criterion]]. Applying item 2 of the same proposition with $c_0 = -8$, $c_1 = 12$, $c_2 = -6$, and $m = 3$ gives:
>$$
>\begin{gather}
>T^{-1} = -\frac{1}{-8}\big(12 I_{\mathbb{R}^4} - 6T + T^2\big) = \frac{1}{8}\big(T^2 - 6T + 12 I_{\mathbb{R}^4}\big). \tag{16}
>\end{gather}
>$$
>Expanding $T = 2I_{\mathbb{R}^4} + N$ in step 16 gives $T^2 - 6T + 12I_{\mathbb{R}^4} = (4I_{\mathbb{R}^4} + 4N + N^2) - (12I_{\mathbb{R}^4} + 6N) + 12I_{\mathbb{R}^4} = 4I_{\mathbb{R}^4} - 2N + N^2$, so in coordinates:
>$$
>\begin{gather}
>T^{-1}(y_1, y_2, y_3, y_4) = \left(\frac{1}{2}y_1,\; -\frac{1}{4}y_1 + \frac{1}{2}y_2,\; \frac{1}{8}y_1 - \frac{1}{4}y_2 + \frac{1}{2}y_3,\; \frac{1}{2}y_4\right). \tag{17}
>\end{gather}
>$$
>Direct composition confirms $T\big(T^{-1}(y_1, y_2, y_3, y_4)\big) = (y_1, y_2, y_3, y_4)$, and item 2 gives $p_{T^{-1}}(z) = -\frac{1}{8}(1 - 6z + 12z^2 - 8z^3) = (z - \frac{1}{2})^3$.

>[!example]- Example: Three-Lag Macroeconomic Multiplier-Accelerator Dynamics (Economics)
>In a deterministic discrete-time macroeconomic model, deviations $Y_t \in \mathbb{R}$ of national output from trend satisfy the three-lag multiplier-accelerator recurrence:
>$$
>\begin{gather}
>Y_{t+3} = \frac{3}{2}Y_{t+2} - Y_{t+1} + \frac{1}{4}Y_t \qquad (t \ge 0). \tag{18}
>\end{gather}
>$$
>Representing the state at period $t$ by $x_t := (Y_t, Y_{t+1}, Y_{t+2})^{\mathrm{t}} \in \mathbb{R}^{3, 1}$, step 18 advances via $x_{t+1} = M x_t$, where $M \in \mathcal{L}(\mathbb{R}^{3, 1})$ has matrix:
>$$
>\begin{gather}
>A := \begin{pmatrix} 0 & 1 & 0 \\ 0 & 0 & 1 \\ \frac{1}{4} & -1 & \frac{3}{2} \end{pmatrix}. \tag{19}
>\end{gather}
>$$
>Compute the minimal polynomial $p_M$, verify duality invariance against the companion matrix of $p_M$, and determine the real and complex eigenvalues governing monotone vs. oscillatory convergence.
>
>**Step 1 (Compute $p_M$ via Krylov Iteration and Verify Duality with Companion Form):**
>Applying $A$ in step 19 repeatedly to $e_1 = (1, 0, 0)^{\mathrm{t}}$ yields:
>$$
>\begin{gather}
>M e_1 = \left(0, 0, \frac{1}{4}\right)^{\mathrm{t}}, \qquad M^2 e_1 = \left(0, \frac{1}{4}, \frac{3}{8}\right)^{\mathrm{t}}, \qquad M^3 e_1 = \left(\frac{1}{4}, \frac{3}{8}, \frac{5}{16}\right)^{\mathrm{t}}. \tag{20}
>\end{gather}
>$$
>The list $e_1, M e_1, M^2 e_1$ is linearly independent (hence a basis of $\mathbb{R}^{3, 1}$) because $c_0 e_1 + c_1 M e_1 + c_2 M^2 e_1 = (c_0, \frac{1}{4}c_2, \frac{1}{4}c_1 + \frac{3}{8}c_2)^{\mathrm{t}} = 0_{\mathbb{R}^{3, 1}}$ forces $c_0 = c_2 = c_1 = 0$. Checking the linear combination in step 20 shows:
>$$
>\begin{gather}
>-\frac{1}{4}e_1 + M e_1 - \frac{3}{2} M^2 e_1 = \left(-\frac{1}{4},\; -\frac{3}{8},\; \frac{1}{4} - \frac{9}{16}\right)^{\mathrm{t}} = -\left(\frac{1}{4}, \frac{3}{8}, \frac{5}{16}\right)^{\mathrm{t}} = -M^3 e_1. \tag{21}
>\end{gather}
>$$
>By [[Proof of Krylov Subspace Stabilization and Minimal Polynomial Computation|Krylov subspace stabilization]], the minimal polynomial of $M$ is:
>$$
>\begin{gather}
>p_M(z) = z^3 - \frac{3}{2}z^2 + z - \frac{1}{4} = \left(z - \frac{1}{2}\right)\left(z^2 - z + \frac{1}{2}\right). \tag{22}
>\end{gather}
>$$
>Notice that $A$ in step 19 is precisely the transpose of the companion matrix $C(p_M)$ from [[Chapter 2 - The Minimal Polynomial|Companion Matrix of a Monic Polynomial]]. Letting $T_C \in \mathcal{L}(\mathbb{R}^{3, 1})$ denote the companion operator with standard-basis matrix $C(p_M)$, the matrix of the dual operator $T_C'$ with respect to the dual basis is $C(p_M)^{\mathrm{t}} = A$ (by [[Chapter 6 - Duality|duality]]), so $M$ is similar to $T_C'$ via the dual-basis isomorphism; hence [[Proof of Minimal Polynomial under Similarity, Duality, and Complexification|duality invariance]] and [[Proof of Companion Matrix Realization of Monic Polynomials|companion matrix realization]] independently confirm $p_M = p_{T_C'} = p_{T_C} = p_M$.
>
>**Step 2 (Extract Real and Complex Business-Cycle Modes):**
>In step 22, the quadratic factor $z^2 - z + \frac{1}{2}$ has discriminant $(-1)^2 - 4(1)(\frac{1}{2}) = -1 < 0$, so it is irreducible over $\mathbb{R}$ and factors over $\mathbb{C}$ as $(z - \lambda_+)(z - \lambda_-)$ with $\lambda_\pm := \frac{1}{2} \pm \frac{1}{2}i$. By [[Proof of Identification of Eigenvalues with Zeros of the Minimal Polynomial|the eigenvalue-zero identification]] and [[Proof of Minimal Polynomial under Similarity, Duality, and Complexification|complexification invariance]]:
>- Over $\mathbb{R}$: $\sigma(M) = \{\frac{1}{2}\}$, corresponding to the monotonically decaying equilibrium trend $v_1 = (4, 2, 1)^{\mathrm{t}}$ ($M v_1 = \frac{1}{2}v_1$), while $\operatorname{null}(M^2 - M + \frac{1}{2}I_{\mathbb{R}^{3, 1}})$ is a two-dimensional $M$-invariant oscillatory subspace (even-dimensional by [[Proof of Even-Dimensionality of Irreducible Quadratic Null Spaces over R|even-dimensionality of irreducible quadratic null spaces]]).
>- Over $\mathbb{C}$: $\sigma(M_{\mathbb{C}}) = \{\frac{1}{2}, \frac{1}{2} + \frac{1}{2}i, \frac{1}{2} - \frac{1}{2}i\}$. Because $|\frac{1}{2} \pm \frac{1}{2}i| = \frac{1}{\sqrt{2}} < 1$ and $\frac{1}{2} < 1$, all characteristic modes decay geometrically toward zero output gap.
