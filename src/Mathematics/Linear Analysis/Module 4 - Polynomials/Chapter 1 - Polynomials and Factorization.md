---
dg-publish: true
---
# Polynomials and Factorization
Modules 1, 2, and 3 established the axiomatic architecture of vector spaces over $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$, the invariants of finite-dimensional spaces, and the algebra of linear mappings, quotients, products, and dual spaces. To investigate how a single linear operator acts repeatedly on a vector space—forming powers $T^k$ and polynomial combinations $a_0 I + a_1 T + \cdots + a_m T^m$—requires a rigorous algebraic command of polynomials themselves.

Throughout this chapter, $\mathbb{F}$ denotes either $\mathbb{R}$ or $\mathbb{C}$ in the sense of [[Chapter 1 - Scalar Fields and Coordinate Spaces]], and the vector spaces $\mathcal{P}(\mathbb{F})$ and $\mathcal{P}_m(\mathbb{F})$ denote the polynomial function spaces defined in [[Chapter 1 - Span and Linear Independence]]. Drawing on the arithmetic and analytic foundations of $\mathbb{C}$ in [[Chapter 5 - Complex Numbers and Elementary Functions]] alongside the finite-dimensional linear algebra of [[Chapter 3 - Dimension]], [[Chapter 4 - Invertibility and Isomorphisms]], [[Chapter 5 - Products and Quotients of Vector Spaces]], and [[Chapter 6 - Duality]], this chapter develops complex conjugation identities, degree arithmetic, root bounds, the division algorithm and polynomial quotient spaces, Lagrange interpolation, unique complex linear factorization, formal differentiation, Bézout's identity, and unique irreducible factorization over $\mathbb{R}$.

---
# Complex Conjugation, Modulus Identities, and Complex Linear Functionals

### Algebraic and Modulus Properties of Complex Conjugation
In [[Chapter 5 - Complex Numbers and Elementary Functions]], each complex number $z = a + bi \in \mathbb{C}$ ($a, b \in \mathbb{R}$) is equipped with its real part $\operatorname{Re}(z) := a$, imaginary part $\operatorname{Im}(z) := b$, complex conjugate $\overline{z} := a - bi$, and modulus $|z| := \sqrt{a^2 + b^2} = \sqrt{z\overline{z}}$. Together with the triangle and reverse triangle inequalities established in [[Proof of Cauchy-Schwarz and Triangle Inequalities in C]], complex conjugation and the modulus obey a complete suite of algebraic and bounding identities needed throughout polynomial factorization:
$$
\begin{align}
& \textbf{Proposition: Algebraic and Modulus Identities for Complex Conjugation} \\[5mm]
& \quad \text{Let } w, z \in \mathbb{C}. \text{ Then the following equalities and inequalities hold:} \\[3.5mm]
& \qquad \text{1. \textit{Sum with Conjugate:}} \quad z + \overline{z} = 2\operatorname{Re}(z). \\[2mm]
& \qquad \text{2. \textit{Difference with Conjugate:}} \quad z - \overline{z} = 2i\operatorname{Im}(z). \\[2mm]
& \qquad \text{3. \textit{Modulus-Square Identity:}} \quad z\overline{z} = |z|^2. \\[2mm]
& \qquad \text{4. \textit{Field Automorphism Laws:}} \quad \overline{w + z} = \overline{w} + \overline{z} \quad \text{and} \quad \overline{wz} = \overline{w}\,\overline{z}. \\[2mm]
& \qquad \text{5. \textit{Involution and Real-Axis Fixed Points:}} \quad \overline{\overline{z}} = z, \text{ and } \overline{z} = z \text{ if and only if } z \in \mathbb{R}. \\[2mm]
& \qquad \text{6. \textit{Component Bounds:}} \quad |\operatorname{Re}(z)| \le |z| \quad \text{and} \quad |\operatorname{Im}(z)| \le |z|. \\[2mm]
& \qquad \text{7. \textit{Conjugate Modulus Invariance:}} \quad |\overline{z}| = |z|. \\[2mm]
& \qquad \text{8. \textit{Multiplicativity of Modulus:}} \quad |wz| = |w||z|. \\[2mm]
& \qquad \text{9. \textit{Triangle and Reverse Triangle Inequalities:}} \quad |w + z| \le |w| + |z| \quad \text{and} \quad \big||w| - |z|\big| \le |w - z|.
\end{align}
$$
(see [[Proof of Algebraic and Modulus Identities for Complex Conjugation]])

>[!danger]+ Intuition: Reflection Symmetry Across the Real Axis
>Identifying $z \in \mathbb{C}$ with the point $(\operatorname{Re}(z), \operatorname{Im}(z)) \in \mathbb{R}^2$ interprets $\mathbb{C}$ simultaneously as a one-dimensional complex vector space and a two-dimensional real Euclidean plane. Under this identification, complex conjugation $z \mapsto \overline{z}$ is specular reflection across the horizontal real axis: distances from the origin remain invariant ($|\overline{z}| = |z|$), points on the real axis remain fixed ($\overline{z} = z \iff z \in \mathbb{R}$), and adding $z$ to $\overline{z}$ cancels the vertical imaginary offsets to leave twice the horizontal projection $2\operatorname{Re}(z)$.

```easy-tikz
title $\text{Complex Conjugation, Modulus, and Real-Axis Symmetry in } \mathbb{C}$
xlabel $\operatorname{Re}(z)$
ylabel $\operatorname{Im}(z)$
show x from -1.0 to 5.0 and y from -3.5 to 3.5
axes on the edges
equal scale
size 12 x 8
draw a line from (-1.0, 0.0) to (5.0, 0.0) in black, dashed
draw an arrow from (0.0, 0.0) to (3.2, 2.2) in teal, very thick
draw an arrow from (0.0, 0.0) to (3.2, -2.2) in orange, very thick
draw a segment from (3.2, 2.2) to (3.2, -2.2) in green, dashed
draw a segment from (0.0, 0.0) to (3.2, 0.0) in red, thick
mark (3.2, 2.2), in teal, large
mark (3.2, -2.2), in orange, large
mark (3.2, 0.0), in red, large
write "$z = a + bi$" at (3.35, 2.35) in teal, right
write "$\\overline{z} = a - bi$" at (3.35, -2.35) in orange, right
write "$\\operatorname{Re}(z) = \\frac{z + \\overline{z}}{2}$" at (2, -0.4) in red, center
write "$|z| = |\\overline{z}|$" at (1.3, 1.45) in teal, left
write "$2i\\operatorname{Im}(z) = z - \\overline{z}$" at (3.35, 0.9) in green, right
```

### Real-Part Reconstruction of Complex Linear Functionals
Complex linearity couples the real and imaginary components of a linear functional $\varphi \in V'$ (in the sense of [[Chapter 6 - Duality]]) through multiplication by $i$. Consequently, the entire complex-valued functional $\varphi : V \to \mathbb{C}$ is uniquely and explicitly determined by its real part $\sigma(v) := \operatorname{Re}(\varphi(v))$:
$$
\begin{align}
& \textbf{Proposition: Real-Part Reconstruction of Complex Linear Functionals} \\[5mm]
& \quad \text{Let } V \text{ be a complex vector space, let } \varphi \in V' = \mathcal{L}(V, \mathbb{C})\text{, and define } \sigma : V \to \mathbb{R} \text{ by} \\[3.5mm]
& \qquad \qquad \sigma(v) := \operatorname{Re}\big(\varphi(v)\big) \qquad \text{for every } v \in V. \\[3.5mm]
& \quad \text{Then } \sigma \text{ is }\mathbb{R}\text{-linear and } \varphi \text{ is reconstructed from } \sigma \text{ by:} \\[3.5mm]
& \qquad \qquad \varphi(v) = \sigma(v) - i\sigma(iv) \qquad \text{for every } v \in V.
\end{align}
$$
(see [[Proof of Real-Part Reconstruction of Complex Linear Functionals]])

>[!danger]+ Intuition: Recovering Quadrature Phase from In-Phase Sampling
>Applying $\varphi$ to the rotated vector $iv$ shifts the complex phase of $\varphi(v)$ by $90^\circ$ counterclockwise because $\varphi(iv) = i\varphi(v) = -\operatorname{Im}(\varphi(v)) + i\operatorname{Re}(\varphi(v))$. Taking the real part of $\varphi(iv)$ therefore isolates $-\operatorname{Im}(\varphi(v))$, allowing the imaginary channel of $\varphi$ to be reconstructed without loss of information from real-valued measurements alone.

---
# Degree Arithmetic, Zeros, and the Factor Theorem

### Degree Arithmetic and the Integral-Domain Property
Recall from *Definition: Polynomial Spaces $\mathcal{P}(\mathbb{F})$ and $\mathcal{P}_m(\mathbb{F})$ and Polynomial Degree* in [[Chapter 1 - Span and Linear Independence]] that a polynomial $p \in \mathcal{P}(\mathbb{F})$ has well-defined coefficients and degree $\deg p \in \{0, 1, 2, \dots\}$ when $p \neq 0_{\mathcal{P}(\mathbb{F})}$, while the identically zero polynomial is assigned $\deg 0_{\mathcal{P}(\mathbb{F})} := -\infty$ ([[Proof of Structure and Dimensionality of Polynomial Spaces]]). Under the extended-integer arithmetic rules $-\infty < m$, $-\infty + m = -\infty$, and $(-\infty) + (-\infty) = -\infty$ for every integer $m$, polynomial addition and pointwise multiplication behave predictably with respect to degree, and $\mathcal{P}(\mathbb{F})$ possesses no zero divisors:
$$
\begin{align}
& \textbf{Proposition: Degree Arithmetic and Integral-Domain Property of Polynomials} \\[5mm]
& \quad \text{Let } p, q \in \mathcal{P}(\mathbb{F}) \text{ and } \lambda \in \mathbb{F}. \text{ Then:} \\[3.5mm]
& \qquad \text{1. \textit{Scaling:}} \quad \deg(\lambda p) = \deg p \text{ whenever } \lambda \neq 0_{\mathbb{F}}, \text{ and } \deg(0_{\mathbb{F}} p) = -\infty. \\[2mm]
& \qquad \text{2. \textit{Sum Bound:}} \quad \deg(p + q) \le \max(\deg p, \deg q), \text{ with equality whenever } \deg p \neq \deg q. \\[2mm]
& \qquad \text{3. \textit{Product Additivity:}} \quad \deg(pq) = \deg p + \deg q. \\[2mm]
& \qquad \text{4. \textit{Integral-Domain Property:}} \quad pq = 0_{\mathcal{P}(\mathbb{F})} \text{ if and only if } p = 0_{\mathcal{P}(\mathbb{F})} \text{ or } q = 0_{\mathcal{P}(\mathbb{F})}.
\end{align}
$$
(see [[Proof of Degree Arithmetic and Integral-Domain Property of Polynomials]])

>[!warning]+ Warning: Exact-Degree and Parity Subsets Are Not Subspaces
>While $\mathcal{P}_m(\mathbb{F}) = \{p \in \mathcal{P}(\mathbb{F}) : \deg p \le m\}$ is a subspace of $\mathcal{P}(\mathbb{F})$ by item 2 of *Proposition: Degree Arithmetic and Integral-Domain Property of Polynomials*, exact-degree and degree-parity subsets fail closure under addition:
>1. **Exact Degree ($S_m := \{0_{\mathcal{P}(\mathbb{F})}\} \cup \{p \in \mathcal{P}(\mathbb{F}) : \deg p = m\}$ for $m \ge 1$):** Selecting $p(z) := z^m + z \in S_m$ and $q(z) := -z^m \in S_m$ yields $(p + q)(z) = z$, which has degree $1 \neq m$ (or for $m = 1$, taking $p(z) := z + 1$ and $q(z) := -z$ yields $(p + q)(z) = 1$ of degree $0 \neq 1$). Thus $p + q \notin S_m$, so $S_m$ is not a subspace of $\mathcal{P}(\mathbb{F})$.
>2. **Even Degree ($E := \{0_{\mathcal{P}(\mathbb{F})}\} \cup \{p \in \mathcal{P}(\mathbb{F}) : \deg p \text{ is even}\}$):** Selecting $p(z) := z^2 + z \in E$ and $q(z) := -z^2 \in E$ yields $(p + q)(z) = z$ of odd degree $1$, so $p + q \notin E$ and $E$ is not a subspace of $\mathcal{P}(\mathbb{F})$.

### Zeros, the Factor Theorem, and Degree Upper Bounds
The scalar inputs at which a polynomial vanishes govern its algebraic divisibility and coordinate uniqueness:
$$
\begin{gather}
\textbf{Definition: Zero (Root) of a Polynomial} \\[5mm]
\text{Let } p \in \mathcal{P}(\mathbb{F}). \text{ A scalar } \lambda \in \mathbb{F} \text{ is called a \textit{zero} (or \textit{root}) of } p \text{ if } p(\lambda) = 0_{\mathbb{F}}.
\end{gather}
$$

Whenever a nonconstant polynomial $p \in \mathcal{P}(\mathbb{F})$ vanishes at $\lambda \in \mathbb{F}$, subtracting $p(\lambda) = 0_{\mathbb{F}}$ from $p(z)$ factors $(z - \lambda)$ out of every term $z^k - \lambda^k$, equating zeros of $p$ with degree-one factors of $p$:
$$
\begin{align}
& \textbf{Theorem: The Factor Theorem (Degree-One Factor Correspondence)} \\[5mm]
& \quad \text{Let } m \text{ be a positive integer, let } p \in \mathcal{P}(\mathbb{F}) \text{ satisfy } \deg p = m\text{, and let } \lambda \in \mathbb{F}. \\[3.5mm]
& \quad \text{Then } p(\lambda) = 0_{\mathbb{F}} \text{ if and only if there exists a polynomial } q \in \mathcal{P}(\mathbb{F}) \text{ with } \deg q = m - 1 \text{ such that:} \\[3.5mm]
& \qquad \qquad p(z) = (z - \lambda)q(z) \qquad \text{for every } z \in \mathbb{F}.
\end{align}
$$
(see [[Proof of the Factor Theorem]])

>[!danger]+ Intuition: Removing One Root Lowers the Degree by One
>Dividing out $(z - \lambda)$ when $p(\lambda) = 0_{\mathbb{F}}$ peels a single linear layer off the polynomial without losing any remaining roots other than possibly $\lambda$ itself. Because each peel drops the degree by exactly $1$, a degree-$m$ polynomial has only $m$ layers of degree available to peel before reaching a nonzero constant.

Iterating *Theorem: The Factor Theorem (Degree-One Factor Correspondence)* by induction on $m = \deg p$ shows that a nonzero polynomial cannot vanish more times than its degree:
$$
\begin{gather}
\textbf{Theorem: Degree Upper Bound on Polynomial Zeros} \\[5mm]
\text{Suppose } m \text{ is a positive integer and } p \in \mathcal{P}(\mathbb{F}) \text{ satisfies } \deg p = m. \\[2mm]
\text{Then } p \text{ has at most } m \text{ distinct zeros in } \mathbb{F}.
\end{gather}
$$
(see [[Proof of Degree Upper Bound on Polynomial Zeros]])

Applying *Theorem: Degree Upper Bound on Polynomial Zeros* to the difference $p - q$ of two polynomials of bounded degree establishes a finite-point rigidity principle: two polynomials in $\mathcal{P}_m(\mathbb{F})$ cannot agree at $m + 1$ distinct points unless they coincide identically:
$$
\begin{align}
& \textbf{Corollary: Finite-Point Polynomial Identity Principle} \\[5mm]
& \quad \text{Let } m \text{ be a nonnegative integer, and suppose } p, q \in \mathcal{P}_m(\mathbb{F}). \\[3.5mm]
& \quad \text{If there exist } m + 1 \text{ distinct scalars } z_1, \dots, z_{m+1} \in \mathbb{F} \text{ such that } p(z_k) = q(z_k) \text{ for every } k \in \{1, \dots, m + 1\}, \\[2mm]
& \quad \text{then } p = q \text{ identically in } \mathcal{P}_m(\mathbb{F}).
\end{align}
$$
(see [[Proof of Finite-Point Polynomial Identity Principle]])

---
# The Division Algorithm, Quotient Spaces, and Interpolation

### Polynomial Division via Basis Expansion in $\mathcal{P}_n(\mathbb{F})$
In integer arithmetic, dividing an integer $p$ by a nonzero divisor $s$ decomposes $p = sq + r$ with remainder strictly smaller than $|s|$. In $\mathcal{P}(\mathbb{F})$, degree plays the exact role of integer magnitude. Rather than appealing to long-division recursion, linear algebra resolves polynomial division in a single stroke: when $n = \deg p \ge m = \deg s$, the graded-degree list $1, z, \dots, z^{m-1}, s, zs, \dots, z^{n-m}s$ hits every degree $0, 1, \dots, n$ once and therefore forms a basis of $\mathcal{P}_n(\mathbb{F})$ by *Proposition: Graded-Degree Basis Criterion for $\mathcal{P}_m(\mathbb{F})$* in [[Chapter 3 - Dimension]]:
$$
\begin{align}
& \textbf{Theorem: Division Algorithm for Polynomials} \\[5mm]
& \quad \text{Suppose } p, s \in \mathcal{P}(\mathbb{F}) \text{ with } s \neq 0_{\mathcal{P}(\mathbb{F})}. \\[3.5mm]
& \quad \text{Then there exist unique polynomials } q, r \in \mathcal{P}(\mathbb{F}) \text{ such that:} \\[3.5mm]
& \qquad \qquad p = sq + r \qquad \text{and} \qquad \deg r < \deg s.
\end{align}
$$
(see [[Proof of the Division Algorithm for Polynomials]])

>[!danger]+ Intuition: Splitting $\mathcal{P}_n(\mathbb{F})$ into Remainder Modes and Divisor Multiples
>The basis $1, z, \dots, z^{m-1}, s, zs, \dots, z^{n-m}s$ partitions the $(n+1)$-dimensional polynomial space $\mathcal{P}_n(\mathbb{F})$ into two complementary subspaces: the $m$-dimensional remainder subspace $\mathcal{P}_{m-1}(\mathbb{F}) = \operatorname{span}(1, \dots, z^{m-1})$ and the $(n - m + 1)$-dimensional multiple subspace $\{sq : q \in \mathcal{P}_{n-m}(\mathbb{F})\} = \operatorname{span}(s, zs, \dots, z^{n-m}s)$. Because a basis yields unique coordinates, every $p \in \mathcal{P}_n(\mathbb{F})$ decomposes in exactly one way as a remainder $r$ plus a multiple $sq$.

```easy-tikz
title $\text{Division Algorithm as a Graded-Degree Basis Split of } \mathcal{P}_n(\mathbb{F})$
xlabel $\text{Degree Index } k$
ylabel $\text{Basis Structure}$
show x from -0.978 to 10.021 and y from -0.912 to 3.788
axes on the edges
size 12 x 8
draw a line from (4.5, 0.3) to (4.5, 3.5) in red, dashed
mark (1.0, 1.9), in teal, large
mark (2.25, 1.9) in teal, large
mark (3.45, 1.9) in teal, large
mark (5.5, 1.9), in orange, large
mark (6.8, 1.9) in orange, large
mark (8.05, 1.9) in orange, large
draw a line from (0.2, 1.0) to (4.3, 1.0) in teal
draw a line from (0.2, 2.8) to (4.3, 2.8) in teal
draw a line from (0.2, 1) to (0.2, 2.8) in teal
draw a line from (4.3, 1) to (4.3, 2.8) in teal
draw a line from (4.7, 1.0) to (8.8, 1.0) in orange
draw a line from (4.7, 2.8) to (8.8, 2.8) in orange
draw a line from (4.7, 1) to (4.7, 2.8) in orange
draw a line from (8.8, 1) to (8.8, 2.8) in orange
write "$1, \\; z, \\; \\dots, \\; z^{m-1}$" at (2.25, 2.47) in teal, center
write "$s, \\; zs, \\; \\dots, \\; z^{n-m}s$" at (6.7, 2.4) in orange, center
write "$r \\in \\mathcal{P}_{m-1}(\\mathbb{F})$" at (2.25, 1.35) in teal, center
write "$sq \\in \\operatorname{span}(s, \\dots, z^{n-m}s)$" at (6.7, 1.35) in orange, center
write "$\\deg = m \\text{ Boundary}$" at (4.5, 3.85) in red, center
write "$\\mathcal{P}_n(\\mathbb{F}) = \\mathcal{P}_{m-1}(\\mathbb{F}) \\oplus \\{sq : q \\in \\mathcal{P}_{n-m}(\\mathbb{F})\\}$" at (4.6, 0) in green, center
```

Specializing *Theorem: Division Algorithm for Polynomials* to a degree-one divisor $s(z) = z - \lambda$ forces $\deg r < 1$, making the remainder $r$ a constant equal to $p(\lambda)$:
$$
\begin{align}
& \textbf{Corollary: Polynomial Remainder Theorem} \\[5mm]
& \quad \text{Let } p \in \mathcal{P}(\mathbb{F}) \text{ and } \lambda \in \mathbb{F}. \\[3.5mm]
& \quad \text{When } p \text{ is divided by } s(z) := z - \lambda\text{, the unique remainder polynomial is the constant } r(z) = p(\lambda); \\[2mm]
& \quad \text{that is, there exists a unique } q \in \mathcal{P}(\mathbb{F}) \text{ satisfying:} \\[3.5mm]
& \qquad \qquad p(z) = (z - \lambda)q(z) + p(\lambda) \qquad \text{for every } z \in \mathbb{F}.
\end{align}
$$
(see [[Proof of the Polynomial Remainder Theorem]])

### Polynomial Quotient Spaces
Although $\mathcal{P}(\mathbb{F})$ is infinite-dimensional, quotienting $\mathcal{P}(\mathbb{F})$ by the principal subspace $U := \{pq : q \in \mathcal{P}(\mathbb{F})\}$ generated by a nonzero polynomial $p \in \mathcal{P}(\mathbb{F})$ collapses every polynomial onto its remainder modulo $p$ via *Theorem: Division Algorithm for Polynomials*, yielding a finite-dimensional quotient space $\mathcal{P}(\mathbb{F})/U$ in the sense of [[Chapter 5 - Products and Quotients of Vector Spaces]]:
$$
\begin{align}
& \textbf{Theorem: Dimension and Basis of Polynomial Quotient Spaces} \\[5mm]
& \quad \text{Let } p \in \mathcal{P}(\mathbb{F}) \setminus \{0_{\mathcal{P}(\mathbb{F})}\} \text{ with } m := \deg p \ge 0\text{, and define } U := \{pq : q \in \mathcal{P}(\mathbb{F})\}. \\[3.5mm]
& \quad \text{Then:} \\[2mm]
& \qquad \text{1. } U \text{ is a subspace of } \mathcal{P}(\mathbb{F}). \\[2mm]
& \qquad \text{2. } \dim\big(\mathcal{P}(\mathbb{F})/U\big) = m = \deg p. \\[2mm]
& \qquad \text{3. If } m = 0\text{, then } U = \mathcal{P}(\mathbb{F}) \text{ and } \mathcal{P}(\mathbb{F})/U = \{0_{\mathcal{P}(\mathbb{F})/U}\} \text{ has the empty basis } (). \\[2mm]
& \qquad \text{4. If } m \ge 1\text{, then the list } 1 + U,\, z + U,\, \dots,\, z^{m-1} + U \text{ is a basis of } \mathcal{P}(\mathbb{F})/U.
\end{align}
$$
(see [[Proof of Dimension and Basis of Polynomial Quotient Spaces]])

>[!example]- Example: Cyclic Redundancy Check Remainder and Quotient Basis in Digital Communications
>In digital packet transmission, a binary-coefficient message block is often encoded over $\mathbb{R}$ as a polynomial whose remainder modulo a fixed degree-$3$ generator polynomial $s(z) := z^3 + z + 1$ forms the checksum frame. Consider the received message polynomial $p \in \mathcal{P}_6(\mathbb{R})$ given by:
>$$
>\begin{gather}
>p(z) := z^6 + 2z^4 - z^3 + 3z + 5 \tag{1}
>\end{gather}
>$$
>and let $U := \{sq : q \in \mathcal{P}(\mathbb{R})\}$. Determine the unique quotient $q$ and remainder $r$ of $p$ upon division by $s$ via the graded-degree basis method of *Theorem: Division Algorithm for Polynomials*, and express the coset $p + U \in \mathcal{P}(\mathbb{R})/U$ in the canonical quotient basis of *Theorem: Dimension and Basis of Polynomial Quotient Spaces*.
>
>**Step 1 (Set up the Graded-Degree Basis Decomposition in $\mathcal{P}_6(\mathbb{R})$):**
>Here $n = \deg p = 6$ and $m = \deg s = 3$, so $n - m = 3$. By *Theorem: Division Algorithm for Polynomials*, $p$ expands uniquely in the basis $1, z, z^2, s, zs, z^2s, z^3s$ of $\mathcal{P}_6(\mathbb{R})$ as:
>$$
>\begin{gather}
>p(z) = (a_0 + a_1 z + a_2 z^2) + (b_0 + b_1 z + b_2 z^2 + b_3 z^3)(z^3 + z + 1) \tag{2}
>\end{gather}
>$$
>
>**Step 2 (Match Coefficients from Highest Degree Downward):**
>Expanding the divisor-multiple term gives:
>$$
>\begin{gather}
>s(z)q(z) = b_3 z^6 + b_2 z^5 + (b_3 + b_1)z^4 + (b_3 + b_2 + b_0)z^3 + (b_2 + b_1)z^2 + (b_1 + b_0)z + b_0 \tag{3}
>\end{gather}
>$$
>Equating coefficients of $z^6, z^5, z^4, z^3$ between step 1 and step 3 (since $\deg r \le 2$ contributes nothing to degrees $3$ through $6$) yields:
>- Coefficient of $z^6$: $b_3 = 1$.
>- Coefficient of $z^5$: $b_2 = 0$.
>- Coefficient of $z^4$: $b_3 + b_1 = 2 \implies b_1 = 2 - 1 = 1$.
>- Coefficient of $z^3$: $b_3 + b_2 + b_0 = -1 \implies b_0 = -1 - 1 - 0 = -2$.
>
>Hence $q(z) = z^3 + z - 2$, and substituting $b_0, b_1, b_2, b_3$ into step 3 yields:
>$$
>\begin{gather}
>s(z)q(z) = z^6 + 2z^4 - z^3 + z^2 - z - 2 \tag{4}
>\end{gather}
>$$
>
>**Step 3 (Isolate the Remainder and Quotient-Space Coordinates):**
>Subtracting step 4 from step 1 gives:
>$$
>\begin{gather}
>r(z) = p(z) - s(z)q(z) = -z^2 + 4z + 7 \tag{5}
>\end{gather}
>$$
>Since $\deg r = 2 < 3 = \deg s$, step 5 verifies $p = sq + r$ uniquely. Because $p - r = sq \in U$, *Lemma: Equality and Disjointness Criterion for Translates* in [[Chapter 5 - Products and Quotients of Vector Spaces]] yields $p + U = r + U$. By *Theorem: Dimension and Basis of Polynomial Quotient Spaces*, $\dim(\mathcal{P}(\mathbb{R})/U) = 3$ with basis $1 + U, z + U, z^2 + U$, in which the coset expands uniquely as:
>$$
>\begin{gather}
>p + U = 7(1 + U) + 4(z + U) - 1(z^2 + U). \tag{6}
>\end{gather}
>$$

### Lagrange Polynomial Interpolation and Real-Sampling Rigidity
Evaluating a polynomial $p \in \mathcal{P}_m(\mathbb{F})$ at $m + 1$ distinct nodes $z_1, \dots, z_{m+1} \in \mathbb{F}$ defines a linear map $E : \mathcal{P}_m(\mathbb{F}) \to \mathbb{F}^{m+1}$ between two vector spaces of identical dimension $m + 1$. By *Theorem: Degree Upper Bound on Polynomial Zeros*, $\operatorname{null} E = \{0_{\mathcal{P}_m(\mathbb{F})}\}$, so *Theorem: Equivalence of Invertibility, Injectivity, and Surjectivity on Equidimensional Spaces* in [[Chapter 4 - Invertibility and Isomorphisms]] forces $E$ to be an isomorphism—guaranteeing both existence and uniqueness of polynomial interpolants:
$$
\begin{align}
& \textbf{Theorem: Lagrange Polynomial Interpolation} \\[5mm]
& \quad \text{Let } m \text{ be a nonnegative integer, let } z_1, \dots, z_{m+1} \in \mathbb{F} \text{ be distinct scalars,} \\[2mm]
& \quad \text{and let } w_1, \dots, w_{m+1} \in \mathbb{F} \text{ be arbitrary target values.} \\[3.5mm]
& \quad \text{Then there exists a unique polynomial } p \in \mathcal{P}_m(\mathbb{F}) \text{ such that } p(z_k) = w_k \text{ for every } k \in \{1, \dots, m + 1\}, \\[2mm]
& \quad \text{given explicitly when } m \ge 1 \text{ by the \textit{Lagrange interpolation formula}:} \\[3.5mm]
& \qquad \qquad p(z) = \sum_{k=1}^{m+1} w_k L_k(z), \qquad L_k(z) := \prod_{\substack{j=1 \\ j \neq k}}^{m+1} \frac{z - z_j}{z_k - z_j}, \\[3.5mm]
& \quad \text{and by the constant polynomial } p(z) := w_1 \text{ when } m = 0.
\end{align}
$$
(see [[Proof of Lagrange Polynomial Interpolation]])

```easy-tikz
title $\text{Unique Cubic Lagrange Interpolant } p \in \mathcal{P}_3(\mathbb{R}) \text{ Through Four Nodes}$
xlabel $z$
ylabel $p(z)$
show x from -1.8 to 3.4 and y from -2.0 to 26.0
axes on the edges
size 12 x 8
plot p(x) = 2*x^3 + x^2 + 1, from x = -1.6 to 2.4, in teal, very thick
mark (-1.0, 0.0), in orange, large
mark (0.0, 1.0), in orange, large
mark (1.0, 4.0), in orange, large
mark (2.0, 21.0), in orange, large
mark (2.0, 12.0), in red, large
write "$(-1, 0)$" at (-1.0, 2.2) in orange, center
write "$(0, 1)$" at (0.0, 3.1) in orange, center
write "$(1, 4)$" at (1.0, 6.4) in orange, center
write "$(2, 21)$" at (2.37, 20.8) in orange, center
write "$p(z) = 2z^3 + z^2 + 1$" at (1.8, 17.7) in teal, left
write "$\\text{Discrepant } 5\\text{th point falsifies } \\mathcal{P}_3(\\mathbb{R})$" at (0.1, 12) in red, center
```

>[!example]- Example: Wind-Tunnel Thermal Profile Reconstruction in Aerospace Engineering
>During hypersonic boundary-layer testing, four surface thermocouples placed along a wing chord at dimensionless positions $z_1 = -1$, $z_2 = 0$, $z_3 = 1$, and $z_4 = 2$ record normalized excess temperatures $w_1 = 0$, $w_2 = 1$, $w_3 = 4$, and $w_4 = 21$. Construct the unique cubic thermal profile $p \in \mathcal{P}_3(\mathbb{R})$ matching these four stations via *Theorem: Lagrange Polynomial Interpolation*, and determine whether an additional fifth sensor placed at $z_5 = 3$ reading $w_5 = 58$ is compatible with a cubic polynomial profile.
>
>**Step 1 (Construct the Four Lagrange Basis Polynomials):**
>With $m = 3$ and nodes $(z_1, z_2, z_3, z_4) = (-1, 0, 1, 2)$, each $L_k \in \mathcal{P}_3(\mathbb{R})$ satisfies $L_k(z_j) = \delta_{k,j}$:
>$$
>\begin{align}
>L_1(z) &= \frac{(z - 0)(z - 1)(z - 2)}{(-1 - 0)(-1 - 1)(-1 - 2)} = -\frac{1}{6}z(z - 1)(z - 2), \\[2mm]
>L_2(z) &= \frac{(z + 1)(z - 1)(z - 2)}{(0 + 1)(0 - 1)(0 - 2)} = \frac{1}{2}(z^2 - 1)(z - 2), \\[2mm]
>L_3(z) &= \frac{(z + 1)(z - 0)(z - 2)}{(1 + 1)(1 - 0)(1 - 2)} = -\frac{1}{2}z(z + 1)(z - 2), \\[2mm]
>L_4(z) &= \frac{(z + 1)(z - 0)(z - 1)}{(2 + 1)(2 - 0)(2 - 1)} = \frac{1}{6}z(z^2 - 1). \tag{7}
>\end{align}
>$$
>
>**Step 2 (Assemble the Unique Interpolant in $\mathcal{P}_3(\mathbb{R})$):**
>Substituting $w_1 = 0$, $w_2 = 1$, $w_3 = 4$, and $w_4 = 21$ into $p(z) = \sum_{k=1}^4 w_k L_k(z)$ eliminates $L_1$ and gives:
>$$
>\begin{align}
>p(z) &= \frac{1}{2}(z^3 - 2z^2 - z + 2) - 2(z^3 - z^2 - 2z) + \frac{7}{2}(z^3 - z) \\[2mm]
>     &= \left(\frac{1}{2} - 2 + \frac{7}{2}\right)z^3 + (-1 + 2)z^2 + \left(-\frac{1}{2} + 4 - \frac{7}{2}\right)z + 1 \\[2mm]
>     &= 2z^3 + z^2 + 1. \tag{8}
>\end{align}
>$$
>Direct evaluation confirms $p(-1) = 0$, $p(0) = 1$, $p(1) = 4$, and $p(2) = 21$. By *Theorem: Lagrange Polynomial Interpolation*, $p$ in step 8 is the sole polynomial in $\mathcal{P}_3(\mathbb{R})$ interpolating these four readings.
>
>**Step 3 (Test Compatibility with the Fifth Sensor via Finite-Point Rigidity):**
>Evaluating step 8 at $z_5 = 3$ yields $p(3) = 2(27) + 9 + 1 = 64 \neq 58$. If any polynomial $\tilde{p} \in \mathcal{P}_3(\mathbb{R})$ interpolated all five readings, then $\tilde{p}$ and $p$ would agree at the four distinct nodes $-1, 0, 1, 2$, forcing $\tilde{p} = p$ identically by *Corollary: Finite-Point Polynomial Identity Principle* and hence $\tilde{p}(3) = 64 \neq 58$. Thus no cubic polynomial in $\mathcal{P}_3(\mathbb{R})$ can explain all five measurements simultaneously.

When a complex polynomial $p \in \mathcal{P}_m(\mathbb{C})$ takes real values at $m + 1$ distinct real points, applying uniqueness of interpolation over $\mathbb{R}$ versus $\mathbb{C}$ forces every coefficient of $p$ to be real:
$$
\begin{align}
& \textbf{Proposition: Real-Coefficient Criterion via Real-Valued Sampling} \\[5mm]
& \quad \text{Let } m \text{ be a nonnegative integer, and suppose } p \in \mathcal{P}_m(\mathbb{C}). \\[3.5mm]
& \quad \text{If there exist } m + 1 \text{ distinct real numbers } x_0, x_1, \dots, x_m \in \mathbb{R} \text{ such that } p(x_k) \in \mathbb{R} \\[2mm]
& \quad \text{for every } k \in \{0, 1, \dots, m\}\text{, then all coefficients of } p \text{ belong to } \mathbb{R} \text{ (that is, } p \in \mathcal{P}_m(\mathbb{R})\text{).}
\end{align}
$$
(see [[Proof of Real-Coefficient Criterion via Real-Valued Sampling]])

---
# Factorization over $\mathbb{C}$, Multiplicity, Formal Derivatives, and Bézout's Identity

### The Fundamental Theorem of Algebra and Unique Complex Linear Factorization
Over $\mathbb{R}$, nonconstant polynomials such as $p(x) = x^2 + 1$ can fail to possess any root. Over $\mathbb{C}$, however, *The Fundamental Theorem of Complex Algebra (Minimum Modulus Principle)* established in [[Chapter 5 - Complex Numbers and Elementary Functions]] (see [[Proof of the Fundamental Theorem of Algebra (Minimum Modulus Principle)]]) guarantees that every nonconstant polynomial $p \in \mathcal{P}(\mathbb{C})$ has at least one zero $\lambda \in \mathbb{C}$: its continuous modulus $|p(z)|$ grows unboundedly as $|z| \to \infty$, attains a global minimum at some $\zeta \in \mathbb{C}$, and any assumption $p(\zeta) \neq 0$ permits a local $k$-th-root perturbation lowering $|p(\zeta + t\beta)| < |p(\zeta)|$.

>[!info]+ Remark: Existence Versus Explicit Formulae by Radicals
>The Fundamental Theorem of Algebra is purely an existence theorem: it certifies that zeros exist in $\mathbb{C}$ without supplying a closed-form algebraic recipe to compute them. While linear, quadratic, cubic, and quartic equations admit radical formulas, the Abel–Ruffini theorem proves that no general formula using finitely many field operations and $n$-th roots exists for polynomials of degree $5$ or higher. Computational approximations of such roots rely on iterative numerical solvers, whose algorithms belong to numerical analysis rather than the algebraic theory developed here.

Combining root existence from *The Fundamental Theorem of Complex Algebra (Minimum Modulus Principle)* with degree-one factor extraction (*Theorem: The Factor Theorem (Degree-One Factor Correspondence)*) and induction on $\deg p$ decomposes every nonconstant complex polynomial uniquely into linear factors:
$$
\begin{align}
& \textbf{Theorem: Fundamental Theorem of Algebra, Second Version (Unique Linear Factorization over } \mathbb{C}\textbf{)} \\[5mm]
& \quad \text{Let } p \in \mathcal{P}(\mathbb{C}) \text{ be a nonconstant polynomial of degree } m \ge 1. \\[3.5mm]
& \quad \text{Then } p \text{ admits a factorization of the form:} \\[3.5mm]
& \qquad \qquad p(z) = c(z - \lambda_1)(z - \lambda_2)\cdots(z - \lambda_m) \qquad \text{for all } z \in \mathbb{C}, \\[3.5mm]
& \quad \text{where } c \in \mathbb{C} \setminus \{0\} \text{ and } \lambda_1, \dots, \lambda_m \in \mathbb{C}. \text{ Moreover, } c \text{ is unique (the leading coefficient of } p\text{)} \\[2mm]
& \quad \text{and the list } (\lambda_1, \dots, \lambda_m) \text{ is unique up to permutation of its entries.}
\end{align}
$$
(see [[Proof of Unique Linear Factorization of Complex Polynomials]])

Grouping identical factors $(z - \lambda)$ in the complex linear factorization defines the algebraic multiplicity of each root:
$$
\begin{align}
& \textbf{Definition: Algebraic Multiplicity of a Zero and Simple Zeros} \\[5mm]
& \quad \text{Let } p \in \mathcal{P}(\mathbb{C}) \text{ be a nonconstant polynomial and let } \lambda \in \mathbb{C} \text{ be a zero of } p. \\[3.5mm]
& \qquad \text{1. The \textit{algebraic multiplicity} of } \lambda \text{ as a zero of } p\text{, denoted } m_p(\lambda) \in \mathbb{N}\text{, is the exact number of} \\[2mm]
& \qquad \quad \text{times the factor } (z - \lambda) \text{ appears in the unique linear factorization of } p \text{ over } \mathbb{C}\text{;} \\[2mm]
& \qquad \quad \text{equivalently, the largest integer } k \ge 1 \text{ such that } p(z) = (z - \lambda)^k q(z) \text{ for some } q \in \mathcal{P}(\mathbb{C}). \\[3.5mm]
& \qquad \text{2. A zero } \lambda \text{ of } p \text{ is called \textit{simple} if } m_p(\lambda) = 1\text{, and \textit{multiple} (or \textit{repeated}) if } m_p(\lambda) \ge 2.
\end{align}
$$

Expanding the product $c\prod_{j=1}^m (z - \lambda_j)$ and equating coefficients with $a_0 + a_1 z + \cdots + a_m z^m$ relates the coefficients of $p$ directly to the elementary symmetric polynomials of its roots:
$$
\begin{align}
& \textbf{Proposition: Vieta's Formulas for Complex Polynomials} \\[5mm]
& \quad \text{Let } p(z) = \sum_{k=0}^m a_k z^k \in \mathcal{P}(\mathbb{C}) \text{ have degree } m \ge 1 \text{ (so } a_m \neq 0\text{), with complex linear factorization} \\[3.5mm]
& \qquad \qquad p(z) = a_m \prod_{j=1}^m (z - \lambda_j). \\[3.5mm]
& \quad \text{Then for every } k \in \{1, \dots, m\}\text{, the } k\text{-th elementary symmetric sum of the roots } \lambda_1, \dots, \lambda_m \\[2mm]
& \quad \text{(counted with multiplicity) satisfies:} \\[3.5mm]
& \qquad \qquad \sum_{1 \le j_1 < j_2 < \cdots < j_k \le m} \lambda_{j_1} \lambda_{j_2} \cdots \lambda_{j_k} = (-1)^k \frac{a_{m - k}}{a_m}. \\[3.5mm]
& \quad \text{In particular, } \sum_{j=1}^m \lambda_j = -\frac{a_{m-1}}{a_m} \quad \text{and} \quad \prod_{j=1}^m \lambda_j = (-1)^m \frac{a_0}{a_m}.
\end{align}
$$
(see [[Proof of Vieta's Formulas for Complex Polynomials]])

### Formal Differentiation and Repeated-Root Characterization
Separating simple roots from multiple roots does not require computing all zeros explicitly; it is governed algebraically by the *formal derivative* of a polynomial, defined purely through its unique coefficients over $\mathbb{F}$:
$$
\begin{align}
& \textbf{Definition: Formal Derivative of a Polynomial} \\[5mm]
& \quad \text{Let } p \in \mathcal{P}(\mathbb{F}) \text{ have unique representation } p(z) = \sum_{k=0}^m a_k z^k. \\[3.5mm]
& \quad \text{The \textit{formal derivative} of } p \text{ is the polynomial } p' \in \mathcal{P}(\mathbb{F}) \text{ defined by } p' := 0_{\mathcal{P}(\mathbb{F})} \text{ if } m = 0 \\[2mm]
& \quad \text{(or } p = 0_{\mathcal{P}(\mathbb{F})}\text{), and otherwise by:} \\[3.5mm]
& \qquad \qquad p'(z) := \sum_{k=1}^m k a_k z^{k-1} = a_1 + 2a_2 z + \cdots + m a_m z^{m-1} \qquad \text{for all } z \in \mathbb{F}.
\end{align}
$$

When $\mathbb{F} = \mathbb{R}$, $p'$ coincides with the ordinary calculus derivative from [[Chapter 1 - Differentiable Functions]]; when $\mathbb{F} = \mathbb{C}$, $p'$ coincides with the complex power-series derivative in *Theorem: Term-by-Term Differentiation of Power Series* of [[Chapter 5 - Complex Numbers and Elementary Functions]]. Purely from coefficient algebra, formal differentiation is a linear map on $\mathcal{P}(\mathbb{F})$ obeying the Leibniz product rule:
$$
\begin{align}
& \textbf{Proposition: Linearity and Product Rule for Formal Polynomial Differentiation} \\[5mm]
& \quad \text{Let } D : \mathcal{P}(\mathbb{F}) \to \mathcal{P}(\mathbb{F}) \text{ be defined by } D(p) := p'. \text{ Then:} \\[3.5mm]
& \qquad \text{1. \textit{Linearity:}} \quad D \in \mathcal{L}(\mathcal{P}(\mathbb{F}))\text{; that is, } (p + q)' = p' + q' \text{ and } (\lambda p)' = \lambda p' \\[2mm]
& \qquad \quad \text{for all } p, q \in \mathcal{P}(\mathbb{F}) \text{ and } \lambda \in \mathbb{F}. \\[3.5mm]
& \qquad \text{2. \textit{Product Rule:}} \quad (pq)' = p'q + pq' \quad \text{for all } p, q \in \mathcal{P}(\mathbb{F}).
\end{align}
$$
(see [[Proof of Linearity and Product Rule for Formal Polynomial Differentiation]])

Applying the product rule to $p(z) = (z - \lambda)^k q(z)$ gives $p'(z) = k(z - \lambda)^{k-1}q(z) + (z - \lambda)^k q'(z)$, which vanishes at $z = \lambda$ if and only if $k \ge 2$. Together with *Theorem: Fundamental Theorem of Algebra, Second Version (Unique Linear Factorization over $\mathbb{C}$)*, this characterizes when a complex polynomial of degree $m$ has $m$ distinct roots:
$$
\begin{align}
& \textbf{Theorem: Derivative Criterion for Distinct Complex Zeros} \\[5mm]
& \quad \text{Let } m \text{ be a positive integer and let } p \in \mathcal{P}(\mathbb{C}) \text{ satisfy } \deg p = m. \\[3.5mm]
& \quad \text{Then } p \text{ has } m \text{ distinct zeros in } \mathbb{C} \text{ if and only if } p \text{ and } p' \text{ have no zeros in common.}
\end{align}
$$
(see [[Proof of Derivative Criterion for Distinct Complex Zeros]])

>[!example]- Example: Buckling-Mode Coalescence in Structural Mechanics
>In a one-parameter nonlinear buckling balance model, equilibrium amplitudes satisfy the cubic equation $p_\alpha(z) = 0$, where $\alpha \in \mathbb{C}$ is a dimensionless preload parameter and:
>$$
>\begin{gather}
>p_\alpha(z) := z^3 - 3\alpha z + 2 \in \mathcal{P}(\mathbb{C}). \tag{9}
>\end{gather}
>$$
>Using *Theorem: Derivative Criterion for Distinct Complex Zeros*, determine the exact set of critical parameter values $\alpha \in \mathbb{C}$ for which $p_\alpha$ fails to have three distinct complex roots, and identify the multiplicity structure at $\alpha = 1$.
>
>**Step 1 (Compute the Formal Derivative and Its Roots):**
>Applying *Definition: Formal Derivative of a Polynomial* to step 9 gives:
>$$
>\begin{gather}
>p_\alpha'(z) = 3z^2 - 3\alpha = 3(z^2 - \alpha). \tag{10}
>\end{gather}
>$$
>Thus $z_0 \in \mathbb{C}$ is a zero of $p_\alpha'$ if and only if $z_0^2 = \alpha$.
>
>**Step 2 (Impose the Common-Zero Condition of *Theorem: Derivative Criterion for Distinct Complex Zeros*):**
>By *Theorem: Derivative Criterion for Distinct Complex Zeros*, $p_\alpha$ fails to have $3$ distinct zeros in $\mathbb{C}$ if and only if there exists $z_0 \in \mathbb{C}$ satisfying both $p_\alpha'(z_0) = 0$ and $p_\alpha(z_0) = 0$. Substituting $z_0^2 = \alpha$ into $p_\alpha(z_0)$ yields:
>$$
>\begin{gather}
>p_\alpha(z_0) = z_0(z_0^2) - 3\alpha z_0 + 2 = z_0\alpha - 3\alpha z_0 + 2 = 2(1 - \alpha z_0). \tag{11}
>\end{gather}
>$$
>Setting step 11 to zero forces $\alpha z_0 = 1$ (which rules out $\alpha = 0$). Squaring both sides and substituting $z_0^2 = \alpha$ gives:
>$$
>\begin{gather}
>\alpha^2 z_0^2 = 1 \iff \alpha^3 = 1. \tag{12}
>\end{gather}
>$$
>Conversely, whenever $\alpha^3 = 1$, taking $z_0 := \alpha^{-1} = \alpha^2$ satisfies $z_0^2 = \alpha^4 = \alpha$ (so $p_\alpha'(z_0) = 0$) and $\alpha z_0 = 1$ (so $p_\alpha(z_0) = 0$). Writing $1 = e^{2\pi i k}$ via [[Chapter 5 - Complex Numbers and Elementary Functions]], the critical parameter values are precisely the cube roots of unity $\alpha \in \{1,\, e^{2\pi i / 3},\, e^{4\pi i / 3}\}$.
>
>**Step 3 (Verify Multiplicity at $\alpha = 1$):**
>At $\alpha = 1$, step 10 gives $z_0 = 1$, and factoring out $(z - 1)$ yields:
>$$
>\begin{gather}
>p_1(z) = z^3 - 3z + 2 = (z - 1)^2 (z + 2). \tag{13}
>\end{gather}
>$$
>By *Definition: Algebraic Multiplicity of a Zero and Simple Zeros*, $z = 1$ has algebraic multiplicity $m_{p_1}(1) = 2$ (a multiple zero) while $z = -2$ is simple ($m_{p_1}(-2) = 1$).

### Bézout's Identity for Coprime Complex Polynomials
Just as coprime integers $p, q$ satisfy $rp + sq = 1$, two nonconstant complex polynomials sharing no common root admit polynomial multipliers $r, s$ combining to $1$. Remarkably, linear algebra proves this existence and degree-bounded uniqueness directly: if $p, q \in \mathcal{P}(\mathbb{C})$ have degrees $m, n \ge 1$ and no common zero, then the linear map $T : \mathcal{P}_{n-1}(\mathbb{C}) \times \mathcal{P}_{m-1}(\mathbb{C}) \to \mathcal{P}_{m+n-1}(\mathbb{C})$ defined by $T(r, s) := rp + sq$ maps between two vector spaces of equal dimension $m + n$. Because $p$ and $q$ share no root, *Theorem: Fundamental Theorem of Algebra, Second Version (Unique Linear Factorization over $\mathbb{C}$)* forces every root of $q$ (with multiplicity) to divide $r$ whenever $rp + sq = 0$, driving $\operatorname{null} T = \{(0, 0)\}$ and making $T$ surjective by *Theorem: Equivalence of Invertibility, Injectivity, and Surjectivity on Equidimensional Spaces*:
$$
\begin{align}
& \textbf{Theorem: Bézout's Identity for Coprime Complex Polynomials} \\[5mm]
& \quad \text{Let } p, q \in \mathcal{P}(\mathbb{C}) \text{ be nonconstant polynomials with } m := \deg p \ge 1 \text{ and } n := \deg q \ge 1. \\[3.5mm]
& \quad \text{If } p \text{ and } q \text{ have no zeros in common in } \mathbb{C}\text{, then there exist unique polynomials} \\[2mm]
& \quad r \in \mathcal{P}_{n-1}(\mathbb{C}) \text{ and } s \in \mathcal{P}_{m-1}(\mathbb{C}) \text{ such that:} \\[3.5mm]
& \qquad \qquad rp + sq = 1.
\end{align}
$$
(see [[Proof of Bezout's Identity for Coprime Complex Polynomials]])

>[!example]- Example: Spectral Channel Decoupling in a Chemical Reaction Network
>In a linear response model of two coupled chemical reaction stages, the denominator polynomials governing two isolated frequency channels are $p(z) := z^2 + 1$ ($m = 2$) and $q(z) := z - 2$ ($n = 1$) in $\mathcal{P}(\mathbb{C})$. Since the zeros $\pm i$ of $p$ differ from the zero $2$ of $q$, *Theorem: Bézout's Identity for Coprime Complex Polynomials* guarantees unique polynomials $r \in \mathcal{P}_0(\mathbb{C})$ and $s \in \mathcal{P}_1(\mathbb{C})$ satisfying $rp + sq = 1$, which decouple the rational transfer response $\frac{1}{p(z)q(z)} = \frac{r(z)}{q(z)} + \frac{s(z)}{p(z)}$. Determine $r$ and $s$ by solving the equidimensional linear isomorphism $T(r, s) = rp + sq$.
>
>**Step 1 (Parameterize the Domain $\mathcal{P}_0(\mathbb{C}) \times \mathcal{P}_1(\mathbb{C})$):**
>Write $r(z) := c_0 \in \mathcal{P}_0(\mathbb{C})$ and $s(z) := d_0 + d_1 z \in \mathcal{P}_1(\mathbb{C})$ for unknown scalars $c_0, d_0, d_1 \in \mathbb{C}$. Evaluating $T(r, s) = rp + sq \in \mathcal{P}_2(\mathbb{C})$ gives:
>$$
>\begin{align}
>(rp + sq)(z) &= c_0(z^2 + 1) + (d_0 + d_1 z)(z - 2) \\[2mm]
>             &= (c_0 + d_1)z^2 + (d_0 - 2d_1)z + (c_0 - 2d_0). \tag{14}
>\end{align}
>$$
>
>**Step 2 (Invert $T$ on the Target $1 \in \mathcal{P}_2(\mathbb{C})$):**
>Equating step 14 to the constant polynomial $1 = 0z^2 + 0z + 1$ via coefficient uniqueness yields the $3 \times 3$ linear system:
>$$
>\begin{gather}
>c_0 + d_1 = 0, \qquad d_0 - 2d_1 = 0, \qquad c_0 - 2d_0 = 1. \tag{15}
>\end{gather}
>$$
>From the first two equations of step 15, $d_1 = -c_0$ and $d_0 = 2d_1 = -2c_0$. Substituting into the third equation gives $c_0 - 2(-2c_0) = 5c_0 = 1$, hence $c_0 = \frac{1}{5}$, $d_0 = -\frac{2}{5}$, and $d_1 = -\frac{1}{5}$.
>
>**Step 3 (Verify the Bézout Identity):**
>With $r(z) := \frac{1}{5}$ and $s(z) := -\frac{1}{5}z - \frac{2}{5}$, direct multiplication gives:
>$$
>\begin{gather}
>\frac{1}{5}(z^2 + 1) + \left(-\frac{1}{5}z - \frac{2}{5}\right)(z - 2) = \frac{1}{5}\big((z^2 + 1) - (z^2 - 4)\big) = 1. \tag{16}
>\end{gather}
>$$
>This yields the unique partial-fraction channel decoupling $\frac{1}{(z^2 + 1)(z - 2)} = \frac{1/5}{z - 2} - \frac{(z + 2)/5}{z^2 + 1}$.

---
# Conjugate Symmetry and Irreducible Factorization over $\mathbb{R}$

### Conjugate-Pair Symmetry and Real Quadratic Discriminants
Every polynomial $p \in \mathcal{P}(\mathbb{R})$ embeds naturally inside $\mathcal{P}(\mathbb{C})$ by viewing its real coefficients as elements of $\mathbb{C}$ and extending evaluation from $\mathbb{R}$ to $\mathbb{C}$. Because complex conjugation fixes every real coefficient ($\overline{a_k} = a_k$) and preserves sums and products (*Proposition: Algebraic and Modulus Identities for Complex Conjugation*), nonreal complex roots of real polynomials always occur in conjugate pairs:
$$
\begin{align}
& \textbf{Proposition: Conjugate-Pair Symmetry of Nonreal Zeros} \\[5mm]
& \quad \text{Let } p \in \mathcal{P}(\mathbb{C}) \text{ be a polynomial whose coefficients are all real numbers (that is, } p|_{\mathbb{R}} \in \mathcal{P}(\mathbb{R})\text{).} \\[3.5mm]
& \quad \text{If } \lambda \in \mathbb{C} \text{ is a zero of } p\text{, then } \overline{\lambda} \text{ is also a zero of } p.
\end{align}
$$
(see [[Proof of Conjugate-Pair Symmetry of Nonreal Zeros]])

Whenever $\lambda \in \mathbb{C} \setminus \mathbb{R}$ is a nonreal zero, multiplying the conjugate linear factors $(x - \lambda)(x - \overline{\lambda})$ yields the real quadratic polynomial $x^2 - 2\operatorname{Re}(\lambda)x + |\lambda|^2$, whose coefficients are real and satisfy $(-2\operatorname{Re}(\lambda))^2 < 4|\lambda|^2$ because $\operatorname{Im}(\lambda) \neq 0$. Completing the square establishes the exact discriminant threshold separating reducible from irreducible monic real quadratics:
$$
\begin{align}
& \textbf{Proposition: Discriminant Criterion for Real Quadratic Factorization} \\[5mm]
& \quad \text{Let } b, c \in \mathbb{R}. \text{ There exists a factorization over } \mathbb{R} \text{ of the form} \\[3.5mm]
& \qquad \qquad x^2 + bx + c = (x - \lambda_1)(x - \lambda_2) \qquad \text{for all } x \in \mathbb{R}, \\[3.5mm]
& \quad \text{with } \lambda_1, \lambda_2 \in \mathbb{R}\text{, if and only if } b^2 \ge 4c.
\end{align}
$$
(see [[Proof of Discriminant Criterion for Real Quadratic Factorization]])

```easy-tikz
title $\text{Real Quadratic Discriminant Regimes for } p(x) = x^2 + bx + c$
xlabel $x$
ylabel $p(x)$
show x from -2.6 to 3.6 and y from -2.2 to 4.5
axes on the edges
size 12 x 8
draw a line from (-2.6, 0.0) to (3.6, 0.0) in black, dashed
plot red1(x) = x^2 - 2*x + 2, from x = -0.8 to 2.8, in red, very thick
plot tang(x) = x^2 - 2*x + 1, from x = -0.9 to 2.9, in orange, very thick
plot two(x) = x^2 - 2*x - 1, from x = -1.2 to 3.2, in teal, very thick
mark (-0.414, 0.0), in teal, large
mark (2.414, 0.0), in teal, large
mark (1.0, 0.0), in orange, large
write "$b^2 < 4c \\text{ (irreducible over } \\mathbb{R}\\text{)}$" at (0.98, 2.75) in red, center
write "$b^2 = 4c \\text{ (double real root)}$" at (-0.17, -0.4) in orange, right
write "$b^2 > 4c \\text{ (two real roots)}$" at (-2.2, -1.2) in teal, right
```

### Unique Irreducible Factorization over $\mathbb{R}$ and Odd-Degree Roots
Pairing each nonreal zero $\lambda$ with its conjugate $\overline{\lambda}$ in the complex factorization of a real polynomial $p \in \mathcal{P}(\mathbb{R})$—and verifying by real-valued evaluation that the quotient $p(x) / \big(x^2 - 2\operatorname{Re}(\lambda)x + |\lambda|^2\big)$ retains strictly real coefficients—yields the real analog of the Fundamental Theorem of Algebra: every nonconstant real polynomial decomposes uniquely into linear factors and irreducible real quadratics:
$$
\begin{align}
& \textbf{Theorem: Unique Irreducible Factorization of Polynomials over } \mathbb{R} \\[5mm]
& \quad \text{Let } p \in \mathcal{P}(\mathbb{R}) \text{ be a nonconstant polynomial of degree } n \ge 1. \\[3.5mm]
& \quad \text{Then } p \text{ admits a factorization of the form:} \\[3.5mm]
& \qquad \qquad p(x) = c(x - \lambda_1)\cdots(x - \lambda_m)(x^2 + b_1 x + c_1)\cdots(x^2 + b_M x + c_M) \qquad \text{for all } x \in \mathbb{R}, \\[3.5mm]
& \quad \text{where } m, M \ge 0 \text{ are nonnegative integers satisfying } m + 2M = n\text{, } c \in \mathbb{R} \setminus \{0\}\text{,} \\[2mm]
& \quad \lambda_1, \dots, \lambda_m \in \mathbb{R}\text{, and } b_1, \dots, b_M, c_1, \dots, c_M \in \mathbb{R} \text{ satisfy } b_k^2 < 4c_k \text{ for every } k \in \{1, \dots, M\}. \\[3.5mm]
& \quad \text{Moreover, } c \text{ is unique, the list } (\lambda_1, \dots, \lambda_m) \text{ is unique up to permutation, and the list of} \\[2mm]
& \quad \text{ordered coefficient pairs } \big((b_1, c_1), \dots, (b_M, c_M)\big) \text{ is unique up to permutation.}
\end{align}
$$
(see [[Proof of Unique Irreducible Factorization of Polynomials over R]])

>[!danger]+ Intuition: Why Real Irreducible Factors Cap at Degree Two
>Irreducible quadratic factors $x^2 + bx + c$ with $b^2 < 4c$ are precisely the real footprints of conjugate complex root pairs $\{\lambda, \overline{\lambda}\}$. Because every nonreal complex root enters with a mirror partner across the real axis, pairing them removes two complex roots at a time while keeping all coefficients real. No irreducible factor of degree $3$ or higher can survive over $\mathbb{R}$, because any higher-degree polynomial always harbors either a real root (peeling a degree-$1$ factor) or a conjugate nonreal pair (peeling a degree-$2$ factor).

Notice that the degree identity $m + 2M = \deg p$ in *Theorem: Unique Irreducible Factorization of Polynomials over $\mathbb{R}$* forces $m \equiv \deg p \pmod 2$. Whenever $\deg p$ is odd, $m$ cannot equal $0$, immediately yielding a purely algebraic proof that every odd-degree real polynomial vanishes at least once in $\mathbb{R}$:
$$
\begin{gather}
\textbf{Corollary: Existence of a Real Zero for Odd-Degree Real Polynomials} \\[5mm]
\text{Every polynomial } p \in \mathcal{P}(\mathbb{R}) \text{ of odd degree has at least one zero in } \mathbb{R}.
\end{gather}
$$
(see [[Proof of Existence of a Real Zero for Odd-Degree Real Polynomials]])

>[!question]+ Application: Spectral Pairing in Real Dynamical Models
>*Theorem: Unique Irreducible Factorization of Polynomials over $\mathbb{R}$* explains why real physical, mechanical, and macroeconomic linear systems exhibit only two elementary mode types: pure exponential modes tied to real roots $\lambda_j \in \mathbb{R}$, and oscillatory damped/amplified modes tied to conjugate pairs encoded by irreducible real quadratics $x^2 + b_k x + c_k$ ($b_k^2 < 4c_k$). In later modules, this real polynomial decomposition governs invariant subspaces of linear operators on real vector spaces without passing to $\mathbb{C}$.

>[!example]- Example: Real Irreducible Mode Factorization in a Fourth-Order RLC Feedback Circuit
>The characteristic polynomial of a coupled two-stage RLC feedback network with real component parameters is given by:
>$$
>\begin{gather}
>p(s) := s^4 + 4s^3 + 11s^2 + 14s + 10 \in \mathcal{P}(\mathbb{R}). \tag{17}
>\end{gather}
>$$
>Obtain the unique irreducible factorization of $p$ over $\mathbb{R}$ guaranteed by *Theorem: Unique Irreducible Factorization of Polynomials over $\mathbb{R}$*, verify the discriminant inequalities of *Proposition: Discriminant Criterion for Real Quadratic Factorization*, and determine the complex root pairs via *Proposition: Conjugate-Pair Symmetry of Nonreal Zeros*.
>
>**Step 1 (Eliminate the Cubic Term via Coordinate Shift):**
>Setting $u := s + 1$ (so $s = u - 1$) translates the polynomial center to remove the $s^3$ term:
>$$
>\begin{align}
>p(u - 1) &= (u - 1)^4 + 4(u - 1)^3 + 11(u - 1)^2 + 14(u - 1) + 10 \\[2mm]
>         &= (u^4 - 4u^3 + 6u^2 - 4u + 1) + (4u^3 - 12u^2 + 12u - 4) + (11u^2 - 22u + 11) + (14u - 14) + 10 \\[2mm]
>         &= u^4 + 5u^2 + 4. \tag{18}
>\end{align}
>$$
>
>**Step 2 (Factor the Quadratic in $u^2$ and Return to $s$):**
>In step 18, factoring $u^4 + 5u^2 + 4 = (u^2 + 4)(u^2 + 1)$ and substituting $u = s + 1$ yields:
>$$
>\begin{align}
>p(s) &= \big((s + 1)^2 + 4\big)\big((s + 1)^2 + 1\big) \\[2mm]
>     &= (s^2 + 2s + 5)(s^2 + 2s + 2). \tag{19}
>\end{align}
>$$
>
>**Step 3 (Verify Irreducibility and Extract Complex Conjugate Root Pairs):**
>For the two monic quadratic factors in step 19:
>- For $s^2 + 2s + 5$, $b_1 = 2$ and $c_1 = 5$, giving $b_1^2 = 4 < 20 = 4c_1$.
>- For $s^2 + 2s + 2$, $b_2 = 2$ and $c_2 = 2$, giving $b_2^2 = 4 < 8 = 4c_2$.
>
>By *Proposition: Discriminant Criterion for Real Quadratic Factorization*, neither quadratic factors over $\mathbb{R}$, so step 19 is the unique irreducible factorization of $p$ over $\mathbb{R}$ ($c = 1$, $m = 0$, $M = 2$). Solving $(s + 1)^2 = -4$ and $(s + 1)^2 = -1$ over $\mathbb{C}$ yields the four complex zeros $-1 + 2i$, $-1 - 2i$, $-1 + i$, and $-1 - i$, forming two conjugate pairs in agreement with *Proposition: Conjugate-Pair Symmetry of Nonreal Zeros* and matching the coefficients of step 17 under *Proposition: Vieta's Formulas for Complex Polynomials* (for instance, sum of roots $= -4 = -a_3/a_4$ and product of roots $= ((-1)^2 + 2^2)((-1)^2 + 1^2) = 5 \cdot 2 = 10 = a_0/a_4$).
