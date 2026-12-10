---
dg-publish: true
---
# Diagonalizable Operators
[[Chapter 3 - Upper-Triangular Matrices|Upper-triangular matrices]] established that every linear operator on a finite-dimensional complex vector space—and every operator over $\mathbb{R}$ whose minimal polynomial splits completely into linear factors—admits an upper-triangular matrix representation in a suitable basis. Yet upper-triangular matrices still couple coordinates through nonzero entries above the main diagonal, complicating high powers $T^N$, invariant subspace classification, and spectral projection decompositions. The cleanest coordinate representations eliminate all off-diagonal coupling entirely, leaving a *diagonal matrix* whose basis vectors are eigenvectors of $T$.

Throughout this chapter, $\mathbb{F}$ denotes a [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] ($\mathbb{R}$ or $\mathbb{C}$), $V$ denotes a finite-dimensional vector space over $\mathbb{F}$ unless explicitly stated otherwise, and the [[Chapter 1 - Vector Space of Linear Maps|operator space]] $\mathcal{L}(V)$, $I_V$, [[Chapter 1 - Invariant Subspaces|spectrum]] $\sigma(T)$, $p(T)$, [[Chapter 2 - The Minimal Polynomial|minimal polynomial]] $p_T$, and [[Chapter 3 - Upper-Triangular Matrices|matrix representation]] $\mathcal{M}\big(T, (v_1, \dots, v_n)\big)$ retain their standard meanings. Building upon [[Chapter 3 - Subspaces, Sums, and Direct Sums|direct sums]], [[Chapter 1 - Span and Linear Independence|linear independence]], [[Chapter 2 - Bases|bases]], [[Chapter 3 - Dimension|dimension]], [[Chapter 2 - Null Spaces and Ranges|null spaces and ranges]], [[Chapter 3 - Matrices|matrices]], [[Chapter 4 - Invertibility and Isomorphisms|invertibility]], [[Chapter 5 - Products and Quotients of Vector Spaces|quotient spaces]], [[Chapter 6 - Duality|duality]], [[Chapter 1 - Polynomials and Factorization|polynomial factorization]], and Chapters 1–3 of Module 5, this chapter develops diagonalizable operators and eigenspaces, establishes geometric, minimal-polynomial, derivative, coprimality, Lagrange-projection, and null-range characterizations, analyzes inheritance across invariant subspaces, quotients, and duals, constructs a basis of diagonalizable operators for $\mathcal{L}(V)$, and proves the row and column Gershgorin disk localization theorems together with the Levy–Desplanques strict diagonal dominance criterion.

---
# Diagonal Matrices, Diagonalizability, and Eigenspaces

### Diagonal Matrices and Diagonalizable Operators
Specializing the [[Chapter 3 - Upper-Triangular Matrices|definition of main diagonal, upper-triangular, and lower-triangular matrices]] to matrices that are simultaneously upper triangular and lower triangular isolates the *diagonal matrices* and the *diagonalizable* operators they represent:
$$
\begin{align}
& \textbf{Definition: Diagonal Matrix and Diagonalizable Operator} \\[5mm]
& \quad \text{1. \textit{Diagonal Matrix:}} \quad \text{Let } n \ge 0 \text{ be a nonnegative integer. A square matrix } A \in \mathbb{F}^{n, n} \text{ is called a \textit{diagonal matrix}} \\[2mm]
& \qquad \text{if all entries off the main diagonal equal } 0_{\mathbb{F}}\text{; that is, for } n \ge 1\text{, } A_{j, k} = 0_{\mathbb{F}} \text{ whenever } j \neq k \\[2mm]
& \qquad \text{(and the empty } 0\text{-by-}0 \text{ matrix is vacuously diagonal).} \\[3.5mm]
& \quad \text{2. \textit{Diagonalizable Operator:}} \quad \text{Let } V \text{ be a finite-dimensional vector space over } \mathbb{F}. \text{ A linear operator } T \in \mathcal{L}(V) \\[2mm]
& \qquad \text{is called \textit{diagonalizable} if } T \text{ has a diagonal matrix with respect to some basis of } V \\[2mm]
& \qquad \text{(in particular, when } \dim V = 0\text{, the unique operator } 0_{\mathcal{L}(\{0_V\})} \text{ is vacuously diagonalizable).}
\end{align}
$$

When $A \in \mathbb{F}^{n, n}$ ($n \ge 1$) is diagonal with main diagonal entries $\lambda_1, \dots, \lambda_n \in \mathbb{F}$, it is displayed as:
$$
\begin{gather}
A = \begin{pmatrix} \lambda_1 & & 0 \\ & \ddots & \\ 0 & & \lambda_n \end{pmatrix}, \tag{1}
\end{gather}
$$
where the large $0$ entries above and below the main diagonal signify that every off-diagonal entry equals $0_{\mathbb{F}}$. Because every diagonal matrix is upper triangular, the [[Proof of Determination of Eigenvalues from an Upper-Triangular Matrix|Determination of Eigenvalues from an Upper-Triangular Matrix]] guarantees immediately that if $\mathcal{M}\big(T, (v_1, \dots, v_n)\big)$ has the form in step 1, then $\sigma(T) = \{\lambda_1, \dots, \lambda_n\}$. Moreover, diagonalizability is basis-dependent: an operator whose matrix is dense in the standard basis may become diagonal in another basis. For instance, $T \in \mathcal{L}(\mathbb{R}^2)$ defined by $T(x, y) := (41x + 7y, -20x + 74y)$ has standard-basis matrix $\begin{pmatrix} 41 & 7 \\ -20 & 74 \end{pmatrix}$, yet in the basis $\big((1, 4), (7, 5)\big)$ it satisfies $T(1, 4) = 69(1, 4)$ and $T(7, 5) = 46(7, 5)$, yielding $\mathcal{M}\big(T, ((1, 4), (7, 5))\big) = \begin{pmatrix} 69 & 0 \\ 0 & 46 \end{pmatrix}$.

### Eigenspaces and Geometric Multiplicity Bounds
To organize all eigenvectors corresponding to a single scalar $\lambda \in \mathbb{F}$ into a subspace of $V$, adjoin the zero vector $0_V$ to form the *eigenspace* of $T$ at $\lambda$:
$$
\begin{align}
& \textbf{Definition: Eigenspace of a Linear Operator} \\[5mm]
& \quad \text{Let } V \text{ be a vector space over } \mathbb{F}\text{, let } T \in \mathcal{L}(V)\text{, and let } \lambda \in \mathbb{F}. \\[3.5mm]
& \quad \text{The \textit{eigenspace} of } T \text{ corresponding to } \lambda \text{ is the subspace } E(\lambda, T) \text{ of } V \text{ defined by:} \\[3.5mm]
& \qquad \qquad E(\lambda, T) := \operatorname{null}(T - \lambda I_V) = \{v \in V : Tv = \lambda v\}.
\end{align}
$$

>[!info]+ Remark: Invariance, Spectral Criterion, and Scalar Action on $E(\lambda, T)$
>For every operator $T \in \mathcal{L}(V)$ on an arbitrary vector space $V$ and every scalar $\lambda \in \mathbb{F}$:
>1. **Subspace and $T$-Invariance:** Because $E(\lambda, T) = \operatorname{null}(T - \lambda I_V)$ is the null space of the polynomial operator $p(T)$ for $p(z) := z - \lambda$, item 1 of [[Proof of Invariance of Null Spaces, Ranges, and Subspaces under Operator Polynomials|Invariance of Null Spaces, Ranges, and Subspaces under Operator Polynomials]] guarantees that $E(\lambda, T)$ is a $T$-invariant subspace of $V$.
>2. **Eigenvalue Criterion:** By the [[Chapter 1 - Invariant Subspaces|definition of eigenvalue and eigenvector of a linear operator]], $\lambda \in \sigma(T)$ if and only if $E(\lambda, T) \neq \{0_V\}$; when $\lambda \in \sigma(T)$, $E(\lambda, T) \setminus \{0_V\}$ is precisely the set of all eigenvectors of $T$ corresponding to $\lambda$, and the restriction $T|_{E(\lambda, T)}$ equals the scalar multiplication operator $\lambda I_{E(\lambda, T)}$.

By [[Proof of Linear Independence of Eigenvectors for Distinct Eigenvalues|Linear Independence of Eigenvectors for Distinct Eigenvalues]], nonzero vectors drawn from eigenspaces corresponding to distinct eigenvalues are linearly independent. Consequently, the sum of eigenspaces for distinct eigenvalues is always a [[Chapter 3 - Subspaces, Sums, and Direct Sums|direct sum]], bounding the sum of their dimensions by $\dim V$, bounding the dimensions of nonzero-eigenvalue eigenspaces by $\dim \operatorname{range} T$, and identifying the *geometric multiplicity* $\dim E(\lambda, T)$ with the exact diagonal-entry count of $\lambda$ whenever $\mathcal{M}(T)$ is diagonal:
$$
\begin{align}
& \textbf{Theorem: Direct Sum of Eigenspaces and Geometric Multiplicity Bound} \\[5mm]
& \quad \text{Let } V \text{ be a vector space over } \mathbb{F}\text{, let } T \in \mathcal{L}(V)\text{, and let } \lambda_1, \dots, \lambda_m \in \mathbb{F} \text{ (}m \ge 1\text{)} \\[2mm]
& \quad \text{be distinct eigenvalues of } T. \text{ Then:} \\[3.5mm]
& \qquad \text{1. \textit{Direct Sum of Eigenspaces:}} \quad E(\lambda_1, T) + E(\lambda_2, T) + \cdots + E(\lambda_m, T) \text{ is a direct sum in } V. \\[2mm]
& \qquad \text{2. \textit{Ambient Dimension and Range Bounds:}} \quad \text{If } V \text{ is finite-dimensional, then} \\[3.5mm]
& \qquad \qquad \sum_{k=1}^m \dim E(\lambda_k, T) \le \dim V, \\[3.5mm]
& \qquad \quad \text{and whenever } \lambda_1, \dots, \lambda_m \text{ are nonzero (}\lambda_k \neq 0_{\mathbb{F}} \text{ for all } k\text{),} \\[3.5mm]
& \qquad \qquad \sum_{k=1}^m \dim E(\lambda_k, T) \le \dim \operatorname{range} T. \\[3.5mm]
& \qquad \text{3. \textit{Diagonal Multiplicity Count:}} \quad \text{If } V \text{ is finite-dimensional with } n := \dim V \ge 1 \text{ and } A := \mathcal{M}\big(T, (v_1, \dots, v_n)\big) \\[2mm]
& \qquad \quad \text{is a diagonal matrix with respect to a basis } v_1, \dots, v_n \text{ of } V\text{, then every scalar } \lambda \in \mathbb{F} \text{ appears} \\[2mm]
& \qquad \quad \text{on the main diagonal of } A \text{ precisely } \dim E(\lambda, T) \text{ times.}
\end{align}
$$
(see [[Proof of Direct Sum of Eigenspaces and Geometric Multiplicity Bound]])

---
# Geometric, Spectral, and Polynomial Characterizations of Diagonalizability

### Equivalent Geometric Characterizations and Distinct-Eigenvalue Sufficiency
Diagonalizability of $T \in \mathcal{L}(V)$ on a finite-dimensional space $V$ is equivalent to the existence of a basis of eigenvectors, to a direct-sum decomposition of $V$ into the eigenspaces of $T$, and to saturation of the geometric multiplicity dimension bound:
$$
\begin{align}
& \textbf{Theorem: Equivalent Geometric Characterizations of Diagonalizability} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional vector space over } \mathbb{F} \text{ and let } T \in \mathcal{L}(V). \\[2mm]
& \quad \text{Let } \lambda_1, \dots, \lambda_m \in \mathbb{F} \text{ (}m \ge 0\text{) denote the distinct eigenvalues of } T \text{ (with } m = 0 \text{ when } \sigma(T) = \emptyset\text{).} \\[3.5mm]
& \quad \text{Then the following four conditions are equivalent:} \\[2mm]
& \qquad \text{(a) } T \text{ is diagonalizable.} \\[2mm]
& \qquad \text{(b) } V \text{ has a basis consisting of eigenvectors of } T. \\[2mm]
& \qquad \text{(c) } V = E(\lambda_1, T) \oplus E(\lambda_2, T) \oplus \cdots \oplus E(\lambda_m, T) \quad \text{(interpreting the empty sum as } \{0_V\}\text{).} \\[2mm]
& \qquad \text{(d) } \dim V = \dim E(\lambda_1, T) + \dim E(\lambda_2, T) + \cdots + \dim E(\lambda_m, T) \quad \text{(interpreting the empty sum as } 0\text{).}
\end{align}
$$
(see [[Proof of Equivalent Geometric Characterizations of Diagonalizability]])

```easy-tikz
title $V = E(\lambda_1, T) \oplus E(\lambda_2, T) \text{ and Decoupled Scaling}$
xlabel $x_1$
ylabel $x_2$
show x from -1.0 to 6.8 and y from -0.8 to 4.8
axes in the middle
equal scale
size 12 x 8
draw a line from (-0.9, -0.3) to (6.3, 2.1) in teal, dashed
draw a line from (-0.35, -0.7) to (2.25, 4.5) in orange, dashed
draw a segment from (2.1, 0.7) to (2.8, 2.1) in orange, dashed
draw a segment from (0.7, 1.4) to (2.8, 2.1) in teal, dashed
draw a segment from (4.2, 1.4) to (5.25, 3.5) in orange, dashed
draw a segment from (1.05, 2.1) to (5.25, 3.5) in teal, dashed
draw an arrow from (0.0, 0.0) to (2.1, 0.7) in teal, very thick
draw an arrow from (0.0, 0.0) to (0.7, 1.4) in orange, very thick
draw an arrow from (0.0, 0.0) to (2.8, 2.1) in green, very thick
draw an arrow from (2.1, 0.7) to (4.2, 1.4) in teal, thick
draw an arrow from (0.7, 1.4) to (1.05, 2.1) in orange, thick
draw an arrow from (0.0, 0.0) to (5.25, 3.5) in purple, very thick
mark (2.1, 0.7), in teal, large
mark (0.7, 1.4), in orange, large
mark (2.8, 2.1), in green, large
mark (4.2, 1.4), in teal, large
mark (1.05, 2.1), in orange, large
mark (5.25, 3.5), in purple, large
write "$E(\\lambda_1, T)$" at (5.9, 2.25) in teal, above
write "$E(\\lambda_2, T)$" at (2.15, 4.2) in orange, right
write "$v_1$" at (2.15, 0.7) in teal, below
write "$\\lambda_1 v_1$" at (4.3, 1.3) in teal, below
write "$v_2$" at (0.6, 1.45) in orange, left
write "$\\lambda_2 v_2$" at (0.9, 2.25) in orange, left
write "$v = v_1 + v_2$" at (3.45, 1.45) in green
write "$Tv = \\lambda_1 v_1 + \\lambda_2 v_2$" at (5.1, 3.7) in purple, above
```

>[!danger]+ Intuition: Decoupling Coupled Dynamics Along Oblique Eigenaxes
>Even when the eigenspaces $E(\lambda_1, T)$ and $E(\lambda_2, T)$ do not align with the standard coordinate axes, condition (c) of Equivalent Geometric Characterizations of Diagonalizability expresses every vector $v \in V$ uniquely as $v = v_1 + \cdots + v_m$ with $v_k \in E(\lambda_k, T)$. Under iteration, each component evolves strictly along its own eigenline via $T^r v_k = \lambda_k^r v_k$ without mixing into any other eigenspace, turning $T^r v = \sum_{k=1}^m \lambda_k^r v_k$ into pure scalar scaling along each invariant axis.

Whenever an operator $T \in \mathcal{L}(V)$ attains the maximum number of distinct eigenvalues permitted by the [[Proof of Finite-Dimensional Upper Bound on Distinct Eigenvalues|Finite-Dimensional Upper Bound on Distinct Eigenvalues]], choosing one eigenvector per eigenvalue immediately spans $V$:
$$
\begin{align}
& \textbf{Corollary: Distinct-Eigenvalue Sufficiency for Diagonalizability} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional vector space over } \mathbb{F} \text{ and let } T \in \mathcal{L}(V). \\[3.5mm]
& \quad \text{If } T \text{ has } \dim V \text{ distinct eigenvalues in } \mathbb{F}\text{, then } T \text{ is diagonalizable.}
\end{align}
$$
(see [[Proof of Distinct-Eigenvalue Sufficiency for Diagonalizability]])

The converse of Distinct-Eigenvalue Sufficiency for Diagonalizability is false: the operator $T(x, y, z) := (6x, 6y, 7z)$ on $\mathbb{F}^3$ is diagonalizable (in the standard basis) despite having only two distinct eigenvalues $6$ and $7$ on a three-dimensional space, because $\dim E(6, T) + \dim E(7, T) = 2 + 1 = 3$ satisfies condition (d) of Equivalent Geometric Characterizations of Diagonalizability.

### Minimal-Polynomial, Derivative, and Coprimality Characterizations
Comparing the [[Proof of Minimal-Polynomial Splitting Criterion for Upper-Triangularizability|Minimal-Polynomial Splitting Criterion for Upper-Triangularizability]] with diagonalizability reveals a sharp algebraic distinction: upper-triangularizability requires the minimal polynomial $p_T$ to split into linear factors over $\mathbb{F}$ (possibly with repetitions), whereas diagonalizability requires $p_T$ to split into *distinct* linear factors over $\mathbb{F}$:
$$
\begin{align}
& \textbf{Theorem: Minimal-Polynomial Characterization of Diagonalizability} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional vector space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\} \text{ and let } T \in \mathcal{L}(V). \\[3.5mm]
& \quad \text{Then } T \text{ is diagonalizable if and only if either } \dim V = 0 \text{ (so } p_T = 1_{\mathbb{F}}\text{) or there exist} \\[2mm]
& \quad \text{distinct scalars } \lambda_1, \dots, \lambda_m \in \mathbb{F} \text{ (}m \ge 1\text{) such that the minimal polynomial } p_T \in \mathcal{P}(\mathbb{F}) \text{ equals:} \\[3.5mm]
& \qquad \qquad p_T(z) = (z - \lambda_1)(z - \lambda_2)\cdots(z - \lambda_m) \qquad \text{for all } z \in \mathbb{F}.
\end{align}
$$
(see [[Proof of Minimal-Polynomial Characterization of Diagonalizability]])

Over $\mathbb{C}$, [[Proof of Unique Linear Factorization of Complex Polynomials|Unique Linear Factorization of Complex Polynomials]] guarantees that $p_T$ always factors completely into linear factors. Consequently, testing diagonalizability over $\mathbb{C}$ reduces to testing whether $p_T$ has any repeated zero—a property detected purely algebraically via the [[Chapter 1 - Polynomials and Factorization|formal derivative]] $p_T'$ and the greatest common divisor $\gcd(p_T, p_T')$, defined as the unique monic polynomial $g \in \mathcal{P}(\mathbb{C})$ of largest degree dividing both $p_T$ and $p_T'$:
$$
\begin{align}
& \textbf{Theorem: Derivative and Coprimality Criteria for Complex Diagonalizability} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional nonzero complex vector space (}\dim V \ge 1\text{), let } T \in \mathcal{L}(V)\text{,} \\[2mm]
& \quad \text{and let } p_T \in \mathcal{P}(\mathbb{C}) \text{ be the minimal polynomial of } T \text{ with formal derivative } p_T' \in \mathcal{P}(\mathbb{C}). \\[3.5mm]
& \quad \text{Then the following four conditions are equivalent:} \\[2mm]
& \qquad \text{(a) } T \text{ is diagonalizable.} \\[2mm]
& \qquad \text{(b) There does not exist } \lambda \in \mathbb{C} \text{ such that } (z - \lambda)^2 \text{ divides } p_T(z) \text{ in } \mathcal{P}(\mathbb{C}). \\[2mm]
& \qquad \text{(c) } p_T \text{ and } p_T' \text{ have no zeros in common in } \mathbb{C}. \\[2mm]
& \qquad \text{(d) } \gcd(p_T, p_T') = 1_{\mathbb{C}} \text{ (equivalently, there exist } r, s \in \mathcal{P}(\mathbb{C}) \text{ such that } r p_T + s p_T' = 1_{\mathbb{C}}\text{).}
\end{align}
$$
(see [[Proof of Derivative and Coprimality Criteria for Complex Diagonalizability]])

>[!info]+ Remark: Testing Diagonalizability Without Computing Eigenvalues
>Because no radical formula exists for the zeros of general polynomials of degree $5$ or higher (the [[Chapter 2 - The Minimal Polynomial|Abel–Ruffini obstruction to exact algebraic eigenvalue formulas]]), Derivative and Coprimality Criteria for Complex Diagonalizability is computationally indispensable:
>1. **Algorithmic Coprimality Test:** Repeated polynomial division (the Euclidean algorithm based on the [[Proof of the Division Algorithm for Polynomials|Division Algorithm for Polynomials]]) computes $\gcd(p_T, p_T')$ using only exact field arithmetic on the coefficients of $p_T$, deciding complex diagonalizability without approximating a single eigenvalue.
>2. **Certification from Approximate Roots:** Conversely, for the companion-type operator $T \in \mathcal{L}(\mathbb{C}^5)$ defined by $T(z_1, z_2, z_3, z_4, z_5) := (-3z_5, z_1 + 6z_5, z_2, z_3, z_4)$ with minimal polynomial $p_T(z) = z^5 - 6z + 3$, formal differentiation yields $p_T'(z) = 5z^4 - 6$. Any common root $\lambda$ would satisfy $5\lambda^4 = 6$ and hence $\lambda(\frac{6}{5}) - 6\lambda + 3 = -\frac{24}{5}\lambda + 3 = 0$, giving $\lambda = \frac{5}{8}$; since $5(\frac{5}{8})^4 = \frac{3125}{4096} \neq 6$, $p_T$ and $p_T'$ share no zeros, certifying immediately that $T$ is diagonalizable over $\mathbb{C}$ even though its five eigenvalues cannot be expressed in radicals.

### Spectral Projection Decomposition and Null-Range Characterization
Whenever $T \in \mathcal{L}(V)$ ($\dim V \ge 1$) is diagonalizable with distinct eigenvalues $\lambda_1, \dots, \lambda_m \in \mathbb{F}$, evaluating the Lagrange basis polynomials (from [[Proof of Lagrange Polynomial Interpolation|Lagrange Polynomial Interpolation]]) at $T$ constructs the canonical idempotent projections onto each eigenspace $E(\lambda_k, T)$ explicitly as polynomials in $T$, decomposing $I_V$ and every polynomial $q(T)$ into independent eigenspace channels:
$$
\begin{align}
& \textbf{Theorem: Spectral Projection Decomposition via Lagrange Interpolation} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional nonzero vector space over } \mathbb{F} \text{ (}\dim V \ge 1\text{), and let } T \in \mathcal{L}(V) \\[2mm]
& \quad \text{be diagonalizable with distinct eigenvalues } \lambda_1, \dots, \lambda_m \in \mathbb{F} \text{ (}m \ge 1\text{). Define the Lagrange basis} \\[2mm]
& \quad \text{polynomials } L_1, \dots, L_m \in \mathcal{P}(\mathbb{F}) \text{ by } L_1(z) := 1_{\mathbb{F}} \text{ when } m = 1\text{, and when } m \ge 2 \text{ by} \\[3.5mm]
& \qquad \qquad L_k(z) := \prod_{\substack{j=1 \\ j \neq k}}^m \frac{z - \lambda_j}{\lambda_k - \lambda_j} \qquad (k \in \{1, \dots, m\}), \\[3.5mm]
& \quad \text{and set } P_k := L_k(T) \in \mathcal{L}(V). \text{ Then:} \\[2mm]
& \qquad \text{1. Each } P_k \text{ is idempotent (}P_k^2 = P_k\text{) with } \operatorname{range} P_k = E(\lambda_k, T) \text{ and } \operatorname{null} P_k = \bigoplus_{\substack{j=1 \\ j \neq k}}^m E(\lambda_j, T) \\[2mm]
& \qquad \quad \text{(interpreting the empty direct sum as } \{0_V\} \text{ when } m = 1\text{).} \\[2mm]
& \qquad \text{2. } P_j P_k = 0_{\mathcal{L}(V)} \text{ whenever } j \neq k. \\[2mm]
& \qquad \text{3. } P_1 + P_2 + \cdots + P_m = I_V. \\[2mm]
& \qquad \text{4. } T = \sum_{k=1}^m \lambda_k P_k\text{, and for every polynomial } q \in \mathcal{P}(\mathbb{F})\text{, } q(T) = \sum_{k=1}^m q(\lambda_k) P_k\text{.} \\[2mm]
& \qquad \quad \text{In particular, } T^r = \sum_{k=1}^m \lambda_k^r P_k \text{ for every integer } r \ge 0\text{, and if } 0_{\mathbb{F}} \notin \sigma(T)\text{, } T^{-r} = \sum_{k=1}^m \lambda_k^{-r} P_k.
\end{align}
$$
(see [[Proof of Spectral Projection Decomposition via Lagrange Interpolation]])

By [[Proof of Direct-Sum Decomposition Induced by Idempotent Operators|Direct-Sum Decomposition Induced by Idempotent Operators]], every idempotent $P$ splits $V = \operatorname{null} P \oplus \operatorname{range} P$. For general operators $T$ on finite-dimensional spaces, the direct-sum condition $V = \operatorname{null} T \oplus \operatorname{range} T$ is equivalent to $\operatorname{null} T + \operatorname{range} T = V$ and to $\operatorname{null} T \cap \operatorname{range} T = \{0_V\}$. Requiring this null-range splitting at every shift $T - \lambda I_V$ is necessary for diagonalizability over both $\mathbb{R}$ and $\mathbb{C}$, and is *sufficient* over $\mathbb{C}$:
$$
\begin{align}
& \textbf{Theorem: Null-Range Direct-Sum Characterization of Diagonalizability} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional vector space over } \mathbb{F} \text{ and let } T \in \mathcal{L}(V). \text{ Then:} \\[3.5mm]
& \qquad \text{1. \textit{Null-Range Splitting Equivalence:}} \quad \text{The following three conditions are equivalent:} \\[2mm]
& \qquad \quad \text{(a) } V = \operatorname{null} T \oplus \operatorname{range} T. \\[2mm]
& \qquad \quad \text{(b) } V = \operatorname{null} T + \operatorname{range} T. \\[2mm]
& \qquad \quad \text{(c) } \operatorname{null} T \cap \operatorname{range} T = \{0_V\}. \\[3.5mm]
& \qquad \text{2. \textit{Necessity of Shifted Splittings:}} \quad \text{If } T \text{ is diagonalizable, then } V = \operatorname{null}(T - \lambda I_V) \oplus \operatorname{range}(T - \lambda I_V) \\[2mm]
& \qquad \quad \text{for every } \lambda \in \mathbb{F}. \\[3.5mm]
& \qquad \text{3. \textit{Sufficiency Over } } \mathbb{C}\text{:} \quad \text{If } \mathbb{F} = \mathbb{C} \text{ and } V = \operatorname{null}(T - \lambda I_V) \oplus \operatorname{range}(T - \lambda I_V) \text{ for every } \lambda \in \mathbb{C} \\[2mm]
& \qquad \quad \text{(equivalently, } \operatorname{null}(T - \lambda I_V) \cap \operatorname{range}(T - \lambda I_V) = \{0_V\} \text{ for every } \lambda \in \mathbb{C}\text{), then } T \text{ is diagonalizable.}
\end{align}
$$
(see [[Proof of Null-Range Direct-Sum Characterization of Diagonalizability]])

Over $\mathbb{R}$, Part 3 of Null-Range Direct-Sum Characterization of Diagonalizability fails because of real operators without eigenvalues: for the $90^\circ$ rotation $R(x, y) := (-y, x)$ on $\mathbb{R}^2$, $R - \lambda I_{\mathbb{R}^2}$ is invertible for every $\lambda \in \mathbb{R}$, so $\operatorname{null}(R - \lambda I_{\mathbb{R}^2}) = \{0_{\mathbb{R}^2}\}$ and $\operatorname{range}(R - \lambda I_{\mathbb{R}^2}) = \mathbb{R}^2$ yield $\mathbb{R}^2 = \{0_{\mathbb{R}^2}\} \oplus \mathbb{R}^2$ at every $\lambda \in \mathbb{R}$, yet $R$ is not diagonalizable over $\mathbb{R}$.

---
# Invariant Subspaces, Quotients, Duals, and Operator Bases

### Restriction, Invariant Lattice, Quotient, and Dual Diagonalizability
Combining Minimal-Polynomial Characterization of Diagonalizability with the [[Chapter 2 - The Minimal Polynomial|minimal-polynomial divisibility relations]] $p_{T|_U} \mid p_T$, $p_{T/U} \mid p_T$, and $p_{T'} = p_T$ reveals that diagonalizability is preserved by invariant restrictions, invariant quotients, and dual operators—and yields a complete structural classification of every $T$-invariant subspace of a diagonalizable operator:
$$
\begin{align}
& \textbf{Theorem: Restriction, Invariant Lattice, Quotient, and Dual Diagonalizability} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional vector space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\} \text{ and let } T \in \mathcal{L}(V). \text{ Then:} \\[3.5mm]
& \qquad \text{1. \textit{Restriction Diagonalizability:}} \quad \text{If } T \text{ is diagonalizable and } U \text{ is a } T\text{-invariant subspace of } V\text{,} \\[2mm]
& \qquad \quad \text{then } T|_U \in \mathcal{L}(U) \text{ is diagonalizable.} \\[2mm]
& \qquad \text{2. \textit{Invariant Subspace Lattice Decomposition:}} \quad \text{If } T \text{ is diagonalizable with distinct eigenvalues} \\[2mm]
& \qquad \quad \lambda_1, \dots, \lambda_m \in \mathbb{F} \text{ (}\dim V \ge 1\text{), then a subspace } U \text{ of } V \text{ is invariant under } T \text{ if and only if} \\[2mm]
& \qquad \quad \text{there exist subspaces } U_1, \dots, U_m \text{ of } V \text{ such that } U_k \subseteq E(\lambda_k, T) \text{ for each } k \in \{1, \dots, m\} \text{ and} \\[3.5mm]
& \qquad \qquad U = U_1 \oplus U_2 \oplus \cdots \oplus U_m. \\[3.5mm]
& \qquad \quad \text{Moreover, in that case } U_k = U \cap E(\lambda_k, T) = E(\lambda_k, T|_U) \text{ uniquely for every } k \in \{1, \dots, m\}. \\[2mm]
& \qquad \text{3. \textit{Quotient Diagonalizability:}} \quad \text{If } T \text{ is diagonalizable and } U \text{ is a } T\text{-invariant subspace of } V\text{,} \\[2mm]
& \qquad \quad \text{then the quotient operator } T/U \in \mathcal{L}(V/U) \text{ is diagonalizable.} \\[2mm]
& \qquad \text{4. \textit{Duality Equivalence:}} \quad T \text{ is diagonalizable if and only if the dual operator } T' \in \mathcal{L}(V') \text{ is diagonalizable.}
\end{align}
$$
(see [[Proof of Restriction, Invariant Lattice, Quotient, and Dual Diagonalizability]])

>[!warning]+ Warning: Three Structural Obstructions to Diagonalizability
>Unlike upper-triangularizability (which satisfies [[Proof of Inheritance, Quotient Lifting, and Duality of Upper-Triangularizability|Inheritance, Quotient Lifting, and Duality of Upper-Triangularizability]]), diagonalizability fails several natural extension and power-root operations:
>1. **Extension from Subspace and Quotient Fails:** If $U$ is $T$-invariant and *both* $T|_U$ and $T/U$ are diagonalizable, $T$ itself need *not* be diagonalizable. On $\mathbb{F}^2$, define $T(x, y) := (y, 0)$ with standard-basis matrix $\begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ and $T$-invariant subspace $U := \operatorname{span}(e_1)$. Then $T|_U = 0_{\mathcal{L}(U)}$ and $(T/U)(e_2 + U) = e_1 + U = 0_{\mathbb{F}^2/U}$ are zero operators on $1$-dimensional spaces (hence diagonalizable), whereas $T \neq 0_{\mathcal{L}(\mathbb{F}^2)}$ and $T^2 = 0_{\mathcal{L}(\mathbb{F}^2)}$ give $p_T(z) = z^2$, which is not a product of distinct linear factors.
>2. **Diagonalizable Powers Do Not Imply a Diagonalizable Operator:** On $\mathbb{C}^2$, the same operator $T(z_1, z_2) := (z_2, 0)$ satisfies $T^2 = 0_{\mathcal{L}(\mathbb{C}^2)}$ (diagonalizable), yet $T$ is not diagonalizable because $p_T(z) = z^2$. Over $\mathbb{R}$, the $90^\circ$ rotation $R(x, y) := (-y, x)$ is invertible with $R^2 = -I_{\mathbb{R}^2}$ (diagonalizable), yet $R$ is not diagonalizable over $\mathbb{R}$ because $\sigma(R) = \emptyset$. Only when $\mathbb{F} = \mathbb{C}$ and $T$ is invertible does diagonalizability of $T^k$ ($k \ge 1$) imply diagonalizability of $T$: if $p_{T^k}(z) = \prod_{j=1}^r (z - \mu_j)$ with distinct nonzero $\mu_j \in \mathbb{C} \setminus \{0\}$ (as $0 \notin \sigma(T^k)$), then $q(z) := p_{T^k}(z^k) = \prod_{j=1}^r (z^k - \mu_j)$ annihilates $T$ and has formal derivative $q'(z) = k z^{k-1} p_{T^k}'(z^k)$ sharing no zeros with $q$ (because every zero $\lambda$ of $q$ satisfies $\lambda^k = \mu_j \neq 0$, whence $\lambda \neq 0$ and $p_{T^k}'(\mu_j) \neq 0$), forcing every factor in $p_T \mid q$ to be simple.
>3. **Upper-Triangular Operators Need Not Be Diagonalizable:** Define $T \in \mathcal{L}(\mathbb{F}^3)$ by $T(z_1, z_2, z_3) := (6z_1 + 3z_2 + 4z_3,\, 6z_2 + 2z_3,\, 7z_3)$, whose standard-basis matrix $\begin{pmatrix} 6 & 3 & 4 \\ 0 & 6 & 2 \\ 0 & 0 & 7 \end{pmatrix}$ is upper triangular. By [[Proof of Determination of Eigenvalues from an Upper-Triangular Matrix|Determination of Eigenvalues from an Upper-Triangular Matrix]] and [[Proof of Annihilating Polynomial of an Upper-Triangular Operator|Annihilating Polynomial of an Upper-Triangular Operator]], $\sigma(T) = \{6, 7\}$ and $(T - 6I_{\mathbb{F}^3})^2(T - 7I_{\mathbb{F}^3}) = 0_{\mathcal{L}(\mathbb{F}^3)}$. Direct evaluation gives $(T - 6I_{\mathbb{F}^3})(T - 7I_{\mathbb{F}^3})(0, 0, 1) = (T - 6I_{\mathbb{F}^3})(4, 2, 0) = (6, 0, 0) \neq 0_{\mathbb{F}^3}$, forcing $p_T(z) = (z - 6)^2(z - 7)$ and certifying via Minimal-Polynomial Characterization of Diagonalizability that $T$ is non-diagonalizable (*defective*).

### Basis of Diagonalizable Operators for $\mathcal{L}(V)$
Even though non-diagonalizable operators exist whenever $\dim V \ge 2$ (and the set of diagonalizable operators is not closed under addition or multiplication), diagonalizable operators span the entire operator algebra $\mathcal{L}(V)$—in fact, $\mathcal{L}(V)$ always possesses a basis consisting exclusively of diagonalizable operators:
$$
\begin{align}
& \textbf{Proposition: Basis of Diagonalizable Operators for } \mathcal{L}(V) \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional vector space over } \mathbb{F}. \\[3.5mm]
& \quad \text{Then } \mathcal{L}(V) \text{ has a basis consisting entirely of diagonalizable operators.}
\end{align}
$$
(see [[Proof of Basis of Diagonalizable Operators for L(V)]])

---
# Gershgorin Disk Localization and Diagonal Dominance

### Row and Column Gershgorin Disks
Computing exact eigenvalues of high-dimensional operators is generally impossible in closed form (the [[Chapter 2 - The Minimal Polynomial|Abel–Ruffini obstruction to exact algebraic eigenvalue formulas]]). Remarkably, however, the entries of *any* matrix representation $A = \mathcal{M}\big(T, (v_1, \dots, v_n)\big)$ localize every eigenvalue of $T$ inside explicit closed disks (or intervals over $\mathbb{R}$) centered at the main diagonal entries of $A$, with radii given by the off-diagonal row or column absolute-value sums:
$$
\begin{align}
& \textbf{Definition: Row and Column Gershgorin Disks} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional vector space over } \mathbb{F} \text{ with } n := \dim V \ge 1\text{, let } T \in \mathcal{L}(V)\text{,} \\[2mm]
& \quad \text{and let } v_1, \dots, v_n \text{ be a basis of } V \text{ with } A := \mathcal{M}\big(T, (v_1, \dots, v_n)\big) \in \mathbb{F}^{n, n}. \\[3.5mm]
& \qquad \text{1. For each } j \in \{1, \dots, n\}\text{, the } j\text{th \textit{row Gershgorin disk}} \text{ of } T \text{ with respect to } v_1, \dots, v_n \text{ is:} \\[3.5mm]
& \qquad \qquad D_j^{\mathrm{row}}(A) := \left\{z \in \mathbb{F} : |z - A_{j, j}| \le \sum_{\substack{k=1 \\ k \neq j}}^n |A_{j, k}|\right\}. \\[3.5mm]
& \qquad \text{2. For each } k \in \{1, \dots, n\}\text{, the } k\text{th \textit{column Gershgorin disk}} \text{ of } T \text{ with respect to } v_1, \dots, v_n \text{ is:} \\[3.5mm]
& \qquad \qquad D_k^{\mathrm{col}}(A) := \left\{z \in \mathbb{F} : |z - A_{k, k}| \le \sum_{\substack{j=1 \\ j \neq k}}^n |A_{j, k}|\right\}.
\end{align}
$$

When $n = 1$, the empty off-diagonal sum equals $0$, reducing both $D_1^{\mathrm{row}}(A)$ and $D_1^{\mathrm{col}}(A)$ to the singleton $\{A_{1, 1}\}$. When $\mathbb{F} = \mathbb{C}$, each Gershgorin disk is a closed circular disk in the complex plane centered at $A_{j, j}$; when $\mathbb{F} = \mathbb{R}$, each disk is a closed interval $[A_{j, j} - R_j,\, A_{j, j} + R_j] \subseteq \mathbb{R}$. When $A$ is a diagonal matrix, every radius equals $0$, so the Gershgorin disks collapse to the diagonal entries $\{A_{1, 1}\}, \dots, \{A_{n, n}\}$.

### Gershgorin Disk Theorem and Levy–Desplanques Criterion
Evaluating the eigenvector equation $Tw = \lambda w$ at the coordinate index $j$ where the eigenvector coefficients attain their maximum modulus forces $\lambda$ inside $D_j^{\mathrm{row}}(A)$, and dualizing to $T'$ with matrix $A^{\mathrm{t}}$ yields the corresponding column localization:
$$
\begin{align}
& \textbf{Theorem: Gershgorin Disk Theorem (Row and Column Forms)} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional vector space over } \mathbb{F} \text{ with } n := \dim V \ge 1\text{, let } T \in \mathcal{L}(V)\text{,} \\[2mm]
& \quad \text{and let } v_1, \dots, v_n \text{ be a basis of } V \text{ with } A := \mathcal{M}\big(T, (v_1, \dots, v_n)\big) \in \mathbb{F}^{n, n}. \text{ Then:} \\[3.5mm]
& \qquad \text{1. \textit{Row Form:}} \quad \sigma(T) \subseteq \bigcup_{j=1}^n D_j^{\mathrm{row}}(A)\text{; that is, for every eigenvalue } \lambda \in \sigma(T)\text{, there exists} \\[2mm]
& \qquad \quad j \in \{1, \dots, n\} \text{ such that } |\lambda - A_{j, j}| \le \sum_{\substack{k=1 \\ k \neq j}}^n |A_{j, k}|. \\[3.5mm]
& \qquad \text{2. \textit{Column Form:}} \quad \sigma(T) \subseteq \bigcup_{k=1}^n D_k^{\mathrm{col}}(A)\text{; that is, for every eigenvalue } \lambda \in \sigma(T)\text{, there exists} \\[2mm]
& \qquad \quad k \in \{1, \dots, n\} \text{ such that } |\lambda - A_{k, k}| \le \sum_{\substack{j=1 \\ j \neq k}}^n |A_{j, k}|.
\end{align}
$$
(see [[Proof of Gershgorin Disk Theorem (Row and Column Forms)]])

Because every eigenvalue lies simultaneously in the union of row disks and in the union of column disks, $\sigma(T) \subseteq \big(\bigcup_{j=1}^n D_j^{\mathrm{row}}(A)\big) \cap \big(\bigcup_{k=1}^n D_k^{\mathrm{col}}(A)\big)$. Whenever every diagonal entry strictly exceeds the sum of moduli of the off-diagonal entries in its row (or in its column), $0_{\mathbb{F}}$ cannot belong to any Gershgorin disk, ruling out $0_{\mathbb{F}} \in \sigma(T)$ and guaranteeing invertibility of $T$:
$$
\begin{align}
& \textbf{Corollary: Levy–Desplanques Strict Diagonal Dominance Invertibility Criterion} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional vector space over } \mathbb{F} \text{ with } n := \dim V \ge 1\text{, let } T \in \mathcal{L}(V)\text{,} \\[2mm]
& \quad \text{and let } A := \mathcal{M}\big(T, (v_1, \dots, v_n)\big) \in \mathbb{F}^{n, n} \text{ with respect to some basis } v_1, \dots, v_n \text{ of } V. \\[3.5mm]
& \quad \text{If } A \text{ is strictly diagonally dominant by rows—meaning} \\[3.5mm]
& \qquad \qquad |A_{j, j}| > \sum_{\substack{k=1 \\ k \neq j}}^n |A_{j, k}| \qquad \text{for every } j \in \{1, \dots, n\} \\[3.5mm]
& \quad \text{—or strictly diagonally dominant by columns—meaning} \\[3.5mm]
& \qquad \qquad |A_{k, k}| > \sum_{\substack{j=1 \\ j \neq k}}^n |A_{j, k}| \qquad \text{for every } k \in \{1, \dots, n\}\text{—} \\[3.5mm]
& \quad \text{then } T \text{ is invertible (equivalently, } 0_{\mathbb{F}} \notin \sigma(T)\text{).}
\end{align}
$$
(see [[Proof of Levy-Desplanques Strict Diagonal Dominance Invertibility Criterion]])

```easy-tikz
title $\text{Disks in } \mathbb{C} \text{ Enclosing } \sigma(T) \text{ and Bounded Away from } 0$
xlabel $\operatorname{Re}(z)$
ylabel $\operatorname{Im}(z)$
show x from -0.955 to 8.245 and y from -3.452 to 3.648
axes in the middle
equal scale
size 12 x 8
plot d1t(x) = 1.5 + sqrt(max(0.0, 1.44 - (x - 2.5)^2)), from x = 1.3 to 3.7, in teal, very thick
plot d1b(x) = 1.5 - sqrt(max(0.0, 1.44 - (x - 2.5)^2)), from x = 1.3 to 3.7, in teal, very thick
plot d2t(x) = 1.0 + sqrt(max(0.0, 2.25 - (x - 5.8)^2)), from x = 4.3 to 7.3, in orange, very thick
plot d2b(x) = 1.0 - sqrt(max(0.0, 2.25 - (x - 5.8)^2)), from x = 4.3 to 7.3, in orange, very thick
plot d3t(x) = -1.6 + sqrt(max(0.0, 1.21 - (x - 4.2)^2)), from x = 3.1 to 5.3, in purple, very thick
plot d3b(x) = -1.6 - sqrt(max(0.0, 1.21 - (x - 4.2)^2)), from x = 3.1 to 5.3, in purple, very thick
draw a segment from (2.5, 1.5) to (3.7, 1.5) in teal, dashed
draw a segment from (5.8, 1.0) to (7.3, 1.0) in orange, dashed
draw a segment from (4.2, -1.6) to (5.3, -1.6) in purple, dashed
mark (0.0, 0.0), in red, large
mark (2.5, 1.5), in teal, large
mark (5.8, 1.0), in orange, large
mark (4.2, -1.6), in purple, large
mark (2.1, 1.9), in green, large
mark (6.1, 0.4), in green, large
mark (4.5, -1.2), in green, large
write "$0 \\notin \\bigcup D_j$" at (0.1, -0.75) in red, right
write "$A_{1,1}$" at (2.45, 1.2) in teal, below
write "$D_1$" at (2.5, 2.95) in teal, above
write "$A_{2,2}$" at (5.9, 1.9) in orange, below
write "$D_2$" at (5.8, 2.75) in orange, above
write "$A_{3,3}$" at (4.15, -1.9) in purple, below
write "$D_3$" at (4.2, -2.75) in purple, below
write "$\\lambda_1$" at (2.55, 2.2) in green, left
write "$\\lambda_2$" at (5.35, 0.5) in green, right
write "$\\lambda_3$" at (4.2, -0.9) in green, right
```

---
# Applications of Diagonalizable Operators

>[!example]- Example: Optical Polarization Cavity Evolution via Oblique Eigenbasis Diagonalization (Physics — Optics)
>In polarization optics, passing a monochromatic electric-field vector $(E_x, E_y) \in \mathbb{R}^2$ through a tilted partial polarizer–retarder stack inside a ring cavity transforms the field once per round trip via the linear Jones operator $T \in \mathcal{L}(\mathbb{R}^2)$ given by:
>$$
>\begin{gather}
>T(E_x, E_y) := \left(\frac{7}{10} E_x + \frac{3}{10} E_y,\; \frac{1}{10} E_x + \frac{9}{10} E_y\right). \tag{2}
>\end{gather}
>$$
>Diagonalize $T$ in an explicit eigenbasis of $\mathbb{R}^2$ via Equivalent Geometric Characterizations of Diagonalizability, verify Direct Sum of Eigenspaces and Geometric Multiplicity Bound, and derive the exact $N$-pass output $T^N(1, 0)$ for an initially horizontally polarized beam.
>
>**Step 1 (Determine Eigenvalues and Oblique Eigenvectors):**
>With respect to the standard polarization basis $(e_1, e_2)$, step 2 has dense matrix $A := \begin{pmatrix} \frac{7}{10} & \frac{3}{10} \\ \frac{1}{10} & \frac{9}{10} \end{pmatrix}$. By [[Proof of Equivalent Conditions for Eigenvalues on Finite-Dimensional Spaces|Equivalent Conditions for Eigenvalues on Finite-Dimensional Spaces]], $\lambda \in \mathbb{R}$ is an eigenvalue of $T$ if and only if $(7 - 10\lambda)E_x + 3E_y = 0$ and $E_x + (9 - 10\lambda)E_y = 0$ admits a nonzero solution. Substituting $E_x = (10\lambda - 9)E_y$ into the first equation yields:
>$$
>\begin{gather}
>\big((7 - 10\lambda)(10\lambda - 9) + 3\big)E_y = \big(-100\lambda^2 + 160\lambda - 60\big)E_y = -100(\lambda - 1)\left(\lambda - \frac{3}{5}\right)E_y = 0. \tag{3}
>\end{gather}
>$$
>Setting $E_y = 0$ would force $E_x = 0$, so step 3 yields the two distinct eigenvalues $\lambda_1 = 1$ and $\lambda_2 = \frac{3}{5}$:
>- For $\lambda_1 = 1$: $E_x = (10 - 9)E_y = E_y$, giving the lossless eigenmode $v_1 := (1, 1)$ with $T v_1 = (1, 1) = 1\cdot v_1$ and $E(1, T) = \operatorname{span}(v_1)$.
>- For $\lambda_2 = \frac{3}{5}$: $E_x = (6 - 9)E_y = -3E_y$, giving the attenuated eigenmode $v_2 := (3, -1)$ with $T v_2 = (\frac{18}{10}, -\frac{6}{10}) = \frac{3}{5}v_2$ and $E(\frac{3}{5}, T) = \operatorname{span}(v_2)$.
>
>**Step 2 (Diagonalize $T$ in the Eigenbasis $(v_1, v_2)$):**
>Because $T$ has $2 = \dim \mathbb{R}^2$ distinct eigenvalues, Distinct-Eigenvalue Sufficiency for Diagonalizability guarantees that $(v_1, v_2)$ is a basis of $\mathbb{R}^2$, verifying $\mathbb{R}^2 = E(1, T) \oplus E(\frac{3}{5}, T)$ (Direct Sum of Eigenspaces and Geometric Multiplicity Bound and Equivalent Geometric Characterizations of Diagonalizability). With respect to the oblique eigenbasis $(v_1, v_2)$:
>$$
>\begin{gather}
>\mathcal{M}\big(T, (v_1, v_2)\big) = \begin{pmatrix} 1 & 0 \\ 0 & \frac{3}{5} \end{pmatrix}. \tag{4}
>\end{gather}
>$$
>Notice that $1$ and $\frac{3}{5}$ each appear once on the diagonal of step 4, matching $\dim E(1, T) = \dim E(\frac{3}{5}, T) = 1$.
>
>**Step 3 (Compute Exact $N$-Pass Evolution $T^N(1, 0)$):**
>Decomposing the initial horizontal polarization $(1, 0) = a v_1 + b v_2 = (a + 3b, a - b)$ forces $a = b$ and $4a = 1$, so $(1, 0) = \frac{1}{4}v_1 + \frac{1}{4}v_2$. Applying $T^N$ linearly for any integer $N \ge 0$ gives:
>$$
>\begin{gather}
>T^N(1, 0) = \frac{1}{4} T^N v_1 + \frac{1}{4} T^N v_2 = \frac{1}{4}\cdot 1^N (1, 1) + \frac{1}{4}\left(\frac{3}{5}\right)^N (3, -1) = \left(\frac{1}{4} + \frac{3}{4}\left(\frac{3}{5}\right)^N,\; \frac{1}{4} - \frac{1}{4}\left(\frac{3}{5}\right)^N\right). \tag{5}
>\end{gather}
>$$
>In step 5, as $N$ grows, the attenuated mode $(\frac{3}{5})^N$ decays exponentially while the lossless mode stabilizes at $\frac{1}{4}(1, 1)$.

>[!example]- Example: Three-Compartment Epidemiological Progression via Lagrange Spectral Projections (Biology)
>In a linearized deterministic compartmental epidemic model tracking daily deviations $(S_n, E_n, I_n)^{\mathrm{t}} \in \mathbb{R}^{3, 1}$ across susceptible, exposed, and infectious cohorts, one daily step acts by $T x := A x$, where $T \in \mathcal{L}(\mathbb{R}^{3, 1})$ has lower-triangular matrix in the standard basis $(e_1, e_2, e_3)$:
>$$
>\begin{gather}
>A := \begin{pmatrix} \frac{4}{5} & 0 & 0 \\ \frac{1}{5} & \frac{1}{2} & 0 \\ 0 & \frac{1}{4} & \frac{1}{5} \end{pmatrix}. \tag{6}
>\end{gather}
>$$
>Compute the spectral projections $P_1, P_2, P_3$ explicitly as polynomials in $T$ using Spectral Projection Decomposition via Lagrange Interpolation, verify all projection identities, and obtain the closed-form $n$-day infectious count $I_n$ starting from $(S_0, 0, 0)^{\mathrm{t}}$.
>
>**Step 1 (Extract Eigenvalues and Minimal Polynomial):**
>Because $A$ in step 6 is lower triangular, [[Chapter 3 - Upper-Triangular Matrices|basis-reversal duality between upper and lower triangularity]] and [[Proof of Determination of Eigenvalues from an Upper-Triangular Matrix|Determination of Eigenvalues from an Upper-Triangular Matrix]] identify the eigenvalues directly as $\lambda_1 = \frac{4}{5}$, $\lambda_2 = \frac{1}{2}$, and $\lambda_3 = \frac{1}{5}$. Because $T$ has $3 = \dim \mathbb{R}^{3, 1}$ distinct eigenvalues, Distinct-Eigenvalue Sufficiency for Diagonalizability guarantees $T$ is diagonalizable, and Minimal-Polynomial Characterization of Diagonalizability gives $p_T(z) = (z - \frac{4}{5})(z - \frac{1}{2})(z - \frac{1}{5})$.
>
>**Step 2 (Construct the Lagrange Basis Polynomials and Evaluate $P_k = L_k(T)$):**
>The three Lagrange basis polynomials for the nodes $\frac{4}{5}, \frac{1}{2}, \frac{1}{5}$ are:
>$$
>\begin{align}
>L_1(z) &= \frac{\left(z - \frac{1}{2}\right)\left(z - \frac{1}{5}\right)}{\left(\frac{4}{5} - \frac{1}{2}\right)\left(\frac{4}{5} - \frac{1}{5}\right)} = \frac{50}{9}\left(z - \frac{1}{2}\right)\left(z - \frac{1}{5}\right), \tag{7} \\[2mm]
>L_2(z) &= \frac{\left(z - \frac{4}{5}\right)\left(z - \frac{1}{5}\right)}{\left(\frac{1}{2} - \frac{4}{5}\right)\left(\frac{1}{2} - \frac{1}{5}\right)} = -\frac{100}{9}\left(z - \frac{4}{5}\right)\left(z - \frac{1}{5}\right), \tag{8} \\[2mm]
>L_3(z) &= \frac{\left(z - \frac{4}{5}\right)\left(z - \frac{1}{2}\right)}{\left(\frac{1}{5} - \frac{4}{5}\right)\left(\frac{1}{5} - \frac{1}{2}\right)} = \frac{50}{9}\left(z - \frac{4}{5}\right)\left(z - \frac{1}{2}\right). \tag{9}
>\end{align}
>$$
>Evaluating steps 7 through 9 on $A$ from step 6 produces the three spectral projection matrices:
>$$
>\begin{gather}
>P_1 = \begin{pmatrix} 1 & 0 & 0 \\ \frac{2}{3} & 0 & 0 \\ \frac{5}{18} & 0 & 0 \end{pmatrix}, \qquad P_2 = \begin{pmatrix} 0 & 0 & 0 \\ -\frac{2}{3} & 1 & 0 \\ -\frac{5}{9} & \frac{5}{6} & 0 \end{pmatrix}, \qquad P_3 = \begin{pmatrix} 0 & 0 & 0 \\ 0 & 0 & 0 \\ \frac{5}{18} & -\frac{5}{6} & 1 \end{pmatrix}. \tag{10}
>\end{gather}
>$$
>Direct multiplication on step 10 confirms $P_k^2 = P_k$, $P_j P_k = 0$ for $j \neq k$, $P_1 + P_2 + P_3 = I_3$, and $\frac{4}{5}P_1 + \frac{1}{2}P_2 + \frac{1}{5}P_3 = A$, with $\operatorname{range} P_1 = \operatorname{span}((1, \frac{2}{3}, \frac{5}{18})^{\mathrm{t}}) = E(\frac{4}{5}, T)$, $\operatorname{range} P_2 = \operatorname{span}((0, 1, \frac{5}{6})^{\mathrm{t}}) = E(\frac{1}{2}, T)$, and $\operatorname{range} P_3 = \operatorname{span}((0, 0, 1)^{\mathrm{t}}) = E(\frac{1}{5}, T)$.
>
>**Step 3 (Extract the Closed-Form $n$-Day Infectious Trajectory):**
>Applying item 4 of Spectral Projection Decomposition via Lagrange Interpolation to $x_0 = (S_0, 0, 0)^{\mathrm{t}}$ yields:
>$$
>\begin{gather}
>T^n(S_0, 0, 0)^{\mathrm{t}} = \left(\frac{4}{5}\right)^n P_1 x_0 + \left(\frac{1}{2}\right)^n P_2 x_0 + \left(\frac{1}{5}\right)^n P_3 x_0 = S_0 \begin{pmatrix} \left(\frac{4}{5}\right)^n \\ \frac{2}{3}\left(\frac{4}{5}\right)^n - \frac{2}{3}\left(\frac{1}{2}\right)^n \\ \frac{5}{18}\left(\frac{4}{5}\right)^n - \frac{5}{9}\left(\frac{1}{2}\right)^n + \frac{5}{18}\left(\frac{1}{5}\right)^n \end{pmatrix}. \tag{11}
>\end{gather}
>$$
>Reading the third component of step 11 gives the exact $n$-day infectious count $I_n = \frac{5 S_0}{18}\big((4/5)^n - 2(1/2)^n + (1/5)^n\big)$ for every integer $n \ge 0$ (checking $I_0 = 0$, $I_1 = 0$, and $I_2 = \frac{1}{20}S_0 = \frac{1}{4}\cdot\frac{1}{5}S_0$).

>[!example]- Example: Closed-Form Fibonacci Sequence Formula via Diagonalization (Discrete Mathematics / Computing)
>The Fibonacci sequence $F_0, F_1, F_2, \dots$ is defined recursively by $F_0 := 0$, $F_1 := 1$, and $F_n := F_{n-2} + F_{n-1}$ for every integer $n \ge 2$. Define the shift-addition operator $T \in \mathcal{L}(\mathbb{R}^2)$ by:
>$$
>\begin{gather}
>T(x, y) := (y, x + y). \tag{12}
>\end{gather}
>$$
>Prove by induction that $T^n(0, 1) = (F_n, F_{n+1})$ for all $n \ge 0$, diagonalize $T$ over $\mathbb{R}$ to derive Binet's exact closed-form formula for $F_n$, and prove that $F_n$ is the unique integer closest to $\frac{1}{\sqrt{5}}\left(\frac{1 + \sqrt{5}}{2}\right)^n$.
>
>**Step 1 (Relate $T^n$ to $(F_n, F_{n+1})$ by Induction):**
>For $n = 0$, $T^0(0, 1) = (0, 1) = (F_0, F_1)$. Assuming $T^n(0, 1) = (F_n, F_{n+1})$ for some $n \ge 0$, applying step 12 gives:
>$$
>\begin{gather}
>T^{n+1}(0, 1) = T(F_n, F_{n+1}) = (F_{n+1}, F_n + F_{n+1}) = (F_{n+1}, F_{n+2}), \tag{13}
>\end{gather}
>$$
>completing the induction.
>
>**Step 2 (Find the Eigenvalues and Eigenbasis of $T$):**
>Solving $T(x, y) = \lambda(x, y)$ yields $y = \lambda x$ and $x + y = \lambda y$. Because $(x, y) \neq (0, 0)$ forces $x \neq 0$, substituting $y = \lambda x$ into $x + y = \lambda y$ and dividing by $x$ gives $\lambda^2 - \lambda - 1 = 0$, whose two distinct real roots are the golden ratio $\varphi_+ := \frac{1 + \sqrt{5}}{2}$ and its conjugate $\varphi_- := \frac{1 - \sqrt{5}}{2}$. Choosing $x = 1$ yields the eigenvectors $v_+ := (1, \varphi_+)$ ($T v_+ = \varphi_+ v_+$) and $v_- := (1, \varphi_-)$ ($T v_- = \varphi_- v_-$). By Distinct-Eigenvalue Sufficiency for Diagonalizability, $(v_+, v_-)$ is a basis of $\mathbb{R}^2$ in which $\mathcal{M}(T) = \begin{pmatrix} \varphi_+ & 0 \\ 0 & \varphi_- \end{pmatrix}$.
>
>**Step 3 (Derive Binet's Formula and the Nearest-Integer Bound):**
>Expanding $(0, 1) = c_+ (1, \varphi_+) + c_- (1, \varphi_-)$ gives $c_+ + c_- = 0$ and $c_+ \varphi_+ + c_- \varphi_- = 1$, whence $c_+(\varphi_+ - \varphi_-) = c_+ \sqrt{5} = 1$, so $c_+ = \frac{1}{\sqrt{5}}$ and $c_- = -\frac{1}{\sqrt{5}}$. Applying $T^n$ and using step 13 yields:
>$$
>\begin{gather}
>(F_n, F_{n+1}) = T^n(0, 1) = \frac{1}{\sqrt{5}}\big(\varphi_+^n (1, \varphi_+) - \varphi_-^n (1, \varphi_-)\big), \tag{14}
>\end{gather}
>$$
>whose first coordinate is Binet's formula:
>$$
>\begin{gather}
>F_n = \frac{1}{\sqrt{5}}\left[\left(\frac{1 + \sqrt{5}}{2}\right)^n - \left(\frac{1 - \sqrt{5}}{2}\right)^n\right] \qquad \text{for every integer } n \ge 0. \tag{15}
>\end{gather}
>$$
>Because $2 < \sqrt{5} < 3$, the conjugate eigenvalue satisfies $|\varphi_-| = \frac{\sqrt{5} - 1}{2} \in (0, 1)$, so $|\varphi_-|^n \le 1$ for every $n \ge 0$. From step 15, the error between $F_n$ and $\frac{\varphi_+^n}{\sqrt{5}}$ satisfies:
>$$
>\begin{gather}
>\left|F_n - \frac{1}{\sqrt{5}}\left(\frac{1 + \sqrt{5}}{2}\right)^n\right| = \frac{|\varphi_-|^n}{\sqrt{5}} \le \frac{1}{\sqrt{5}} < \frac{1}{2}. \tag{16}
>\end{gather}
>$$
>Because $F_n$ is an integer and two distinct integers are separated by at least $1$, step 16 proves that $F_n$ is the unique integer closest to $\frac{1}{\sqrt{5}}\left(\frac{1 + \sqrt{5}}{2}\right)^n$ for every $n \ge 0$.

>[!example]- Example: Nodal Admittance Invertibility and Spectral Passivity Margin via Gershgorin Disks (Electrical Engineering)
>In sinusoidal steady-state AC nodal analysis of a $3$-node active passive-dominated circuit network, node voltages $v \in \mathbb{C}^{3, 1}$ and injected branch currents $j_{\mathrm{src}} \in \mathbb{C}^{3, 1}$ satisfy $Yv = j_{\mathrm{src}}$, where the linear admittance operator $T \in \mathcal{L}(\mathbb{C}^{3, 1})$ ($Tv := Yv$) has standard-basis matrix:
>$$
>\begin{gather}
>Y := \begin{pmatrix} 5 + 2i & -1 + i & 0 \\ -2 & 4 - 3i & -1 \\ -1 & -1 + i & 6 + i \end{pmatrix}. \tag{17}
>\end{gather}
>$$
>Certify unique solvability of the nodal equations via the Levy–Desplanques Strict Diagonal Dominance Invertibility Criterion, and combine the row and column forms of the Gershgorin Disk Theorem (Row and Column Forms) to obtain a tightened lower bound on $\operatorname{Re}(\lambda)$ across $\sigma(T)$.
>
>**Step 1 (Compute Diagonal Moduli and Off-Diagonal Row and Column Radii):**
>The diagonal entries of $Y$ in step 17 have moduli:
>$$
>\begin{gather}
>|Y_{1, 1}| = \sqrt{5^2 + 2^2} = \sqrt{29}, \qquad |Y_{2, 2}| = \sqrt{4^2 + (-3)^2} = 5, \qquad |Y_{3, 3}| = \sqrt{6^2 + 1^2} = \sqrt{37}. \tag{18}
>\end{gather}
>$$
>Computing the row off-diagonal sums gives:
>$$
>\begin{gather}
>r_1^{\mathrm{row}} = |-1 + i| + 0 = \sqrt{2}, \qquad r_2^{\mathrm{row}} = |-2| + |-1| = 3, \qquad r_3^{\mathrm{row}} = |-1| + |-1 + i| = 1 + \sqrt{2}. \tag{19}
>\end{gather}
>$$
>Computing the column off-diagonal sums gives:
>$$
>\begin{gather}
>r_1^{\mathrm{col}} = |-2| + |-1| = 3, \qquad r_2^{\mathrm{col}} = |-1 + i| + |-1 + i| = 2\sqrt{2}, \qquad r_3^{\mathrm{col}} = 0 + |-1| = 1. \tag{20}
>\end{gather}
>$$
>
>**Step 2 (Certify Invertibility via Levy–Desplanques):**
>Comparing step 18 against step 19 shows $\sqrt{29} > \sqrt{2}$, $5 > 3$, and $\sqrt{37} > 1 + \sqrt{2}$ (since $\sqrt{37} > 6 > 1 + \sqrt{2}$), establishing strict row diagonal dominance; likewise, comparing step 18 against step 20 confirms strict column diagonal dominance ($\sqrt{29} > 3$, $5 > 2\sqrt{2}$, $\sqrt{37} > 1$). By the Levy–Desplanques Strict Diagonal Dominance Invertibility Criterion, $0 \notin \sigma(T)$ and $T$ is invertible, guaranteeing a unique nodal voltage vector $v = Y^{-1} j_{\mathrm{src}}$ for every source current $j_{\mathrm{src}} \in \mathbb{C}^{3, 1}$.
>
>**Step 3 (Tighten the Spectral Passivity Bound by Intersecting Row and Column Unions):**
>By the Gershgorin Disk Theorem (Row and Column Forms), every eigenvalue $\lambda \in \sigma(T)$ belongs simultaneously to $\bigcup_{j=1}^3 D_j^{\mathrm{row}}(Y)$ and to $\bigcup_{k=1}^3 D_k^{\mathrm{col}}(Y)$. Because $|\operatorname{Re}(z) - \operatorname{Re}(A_{j, j})| \le |z - A_{j, j}|$ by [[Proof of Algebraic and Modulus Identities for Complex Conjugation|modulus inequalities for complex numbers]], the row disks guarantee:
>$$
>\begin{gather}
>\operatorname{Re}(\lambda) \ge \min\{5 - \sqrt{2},\; 4 - 3,\; 6 - (1 + \sqrt{2})\} = 1, \tag{21}
>\end{gather}
>$$
>whereas the column disks tighten this real-part margin to:
>$$
>\begin{gather}
>\operatorname{Re}(\lambda) \ge \min\{5 - 3,\; 4 - 2\sqrt{2},\; 6 - 1\} = 4 - 2\sqrt{2} \approx 1.1716 > 1, \tag{22}
>\end{gather}
>$$
>demonstrating how combining the row and column forms of the Gershgorin Disk Theorem (Row and Column Forms) sharpens the spectral localization region without computing any eigenvalues directly.

>[!example]- Example: Credit-Rating Migration Powers vs. Defective Cascade Diagnosis (Quantitative Finance)
>Consider two deterministic three-bucket credit-rating migration operators on $\mathbb{C}^{3, 1}$ acting on bucket weight vectors $x = (x_1, x_2, x_3)^{\mathrm{t}}$ (Investment Grade, High Yield, and Default), each satisfying unit column sums ($1 \in \sigma$ by [[Proof of Unit Eigenvalue for Row-Unit-Sum and Column-Unit-Sum Operators|Unit Eigenvalue for Row-Unit-Sum and Column-Unit-Sum Operators]]). First, let $T x := A x$ with:
>$$
>\begin{gather}
>A := \begin{pmatrix} \frac{4}{5} & \frac{1}{10} & 0 \\ \frac{1}{5} & \frac{7}{10} & 0 \\ 0 & \frac{1}{5} & 1 \end{pmatrix}. \tag{23}
>\end{gather}
>$$
>Second, consider a modified unidirectional downgrade operator $S x := B x$ with:
>$$
>\begin{gather}
>B := \begin{pmatrix} \frac{4}{5} & 0 & 0 \\ \frac{1}{5} & \frac{4}{5} & 0 \\ 0 & \frac{1}{5} & 1 \end{pmatrix}. \tag{24}
>\end{gather}
>$$
>Diagonalize $T$ via spectral projections to obtain a closed-form expression for $A^k$, and diagnose non-diagonalizability of $S$ via Derivative and Coprimality Criteria for Complex Diagonalizability.
>
>**Step 1 (Spectral Decomposition of the Diagonalizable Migration Operator $T$):**
>Direct evaluation of step 23 verifies three eigenvectors with distinct eigenvalues:
>$$
>\begin{gather}
>A\begin{pmatrix} 0 \\ 0 \\ 1 \end{pmatrix} = 1\begin{pmatrix} 0 \\ 0 \\ 1 \end{pmatrix}, \qquad A\begin{pmatrix} 1 \\ 1 \\ -2 \end{pmatrix} = \frac{9}{10}\begin{pmatrix} 1 \\ 1 \\ -2 \end{pmatrix}, \qquad A\begin{pmatrix} 1 \\ -2 \\ 1 \end{pmatrix} = \frac{3}{5}\begin{pmatrix} 1 \\ -2 \\ 1 \end{pmatrix}. \tag{25}
>\end{gather}
>$$
>Because $\sigma(T) = \{1, \frac{9}{10}, \frac{3}{5}\}$ has $3 = \dim \mathbb{C}^{3, 1}$ distinct eigenvalues, $T$ is diagonalizable by Distinct-Eigenvalue Sufficiency for Diagonalizability. Evaluating the Lagrange basis polynomials at $A$ (or enforcing $P_k v_j = \delta_{k, j} v_j$ on the eigenbasis $v_1, v_2, v_3$ in step 25) yields the three spectral projections:
>$$
>\begin{gather}
>P_1 = \begin{pmatrix} 0 & 0 & 0 \\ 0 & 0 & 0 \\ 1 & 1 & 1 \end{pmatrix}, \qquad P_2 = \frac{1}{3}\begin{pmatrix} 2 & 1 & 0 \\ 2 & 1 & 0 \\ -4 & -2 & 0 \end{pmatrix}, \qquad P_3 = \frac{1}{3}\begin{pmatrix} 1 & -1 & 0 \\ -2 & 2 & 0 \\ 1 & -1 & 0 \end{pmatrix}. \tag{26}
>\end{gather}
>$$
>Checking $P_1 + P_2 + P_3 = I_3$ and $P_1 + \frac{9}{10}P_2 + \frac{3}{5}P_3 = A$, Spectral Projection Decomposition via Lagrange Interpolation produces the exact $k$-period migration matrix for all $k \ge 0$:
>$$
>\begin{gather}
>A^k = P_1 + \left(\frac{9}{10}\right)^k P_2 + \left(\frac{3}{5}\right)^k P_3. \tag{27}
>\end{gather}
>$$
>
>**Step 2 (Diagnose Non-Diagonalizability of $S$ via $\gcd(p_S, p_S')$):**
>In step 24, $B$ is lower triangular with diagonal entries $\frac{4}{5}, \frac{4}{5}, 1$, so $\sigma(S) = \{\frac{4}{5}, 1\}$ and $(S - \frac{4}{5}I_{\mathbb{C}^{3, 1}})^2(S - I_{\mathbb{C}^{3, 1}}) = 0$ by [[Chapter 3 - Upper-Triangular Matrices|basis-reversal duality between upper and lower triangularity]], [[Proof of Determination of Eigenvalues from an Upper-Triangular Matrix|Determination of Eigenvalues from an Upper-Triangular Matrix]], and [[Proof of Annihilating Polynomial of an Upper-Triangular Operator|Annihilating Polynomial of an Upper-Triangular Operator]]. Applying $(B - \frac{4}{5}I_3)(B - I_3)$ to $e_1 = (1, 0, 0)^{\mathrm{t}}$ yields $(B - \frac{4}{5}I_3)(-\frac{1}{5}, \frac{1}{5}, 0)^{\mathrm{t}} = (0, -\frac{1}{25}, \frac{1}{25})^{\mathrm{t}} \neq 0_{\mathbb{C}^{3, 1}}$, forcing:
>$$
>\begin{gather}
>p_S(z) = \left(z - \frac{4}{5}\right)^2 (z - 1) = z^3 - \frac{13}{5}z^2 + \frac{56}{25}z - \frac{16}{25}. \tag{28}
>\end{gather}
>$$
>Differentiating step 28 formally gives $p_S'(z) = 3z^2 - \frac{26}{5}z + \frac{56}{25}$, which vanishes at $z = \frac{4}{5}$ because:
>$$
>\begin{gather}
>p_S'\left(\frac{4}{5}\right) = 3\left(\frac{16}{25}\right) - \frac{26}{5}\left(\frac{4}{5}\right) + \frac{56}{25} = \frac{48 - 104 + 56}{25} = 0. \tag{29}
>\end{gather}
>$$
>By step 29, $p_S$ and $p_S'$ share the common zero $\frac{4}{5}$ and satisfy $\gcd(p_S, p_S') = z - \frac{4}{5} \neq 1_{\mathbb{C}}$, so Derivative and Coprimality Criteria for Complex Diagonalizability certifies that $S$ is not diagonalizable (corresponding to $\dim E(\frac{4}{5}, S) + \dim E(1, S) = 1 + 1 = 2 < 3$).
