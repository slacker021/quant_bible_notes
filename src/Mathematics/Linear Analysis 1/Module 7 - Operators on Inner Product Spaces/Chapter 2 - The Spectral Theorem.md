---
dg-publish: true
---
# The Spectral Theorem
[[Chapter 1 - Self-Adjoint and Normal Operators|Self-adjoint and normal operators]] were established with the adjoint $T^*$, fundamental subspace duality, and the defining properties $T = T^*$ and $TT^* = T^*T$. Those structural properties—real eigenvalues, orthogonal eigenspaces for distinct eigenvalues, and norm equality $\|Tv\| = \|T^*v\|$—culminate in the *Spectral Theorem*, the central structure theorem for operators on finite-dimensional inner product spaces. Whereas [[Chapter 4 - Diagonalizable Operators|diagonalizability]] characterizes operators admitting *some* basis of eigenvectors, the Spectral Theorem characterizes the much stronger geometric condition that $V$ admits an *orthonormal* basis consisting of eigenvectors of $T$: over $\mathbb{R}$ these are precisely the self-adjoint operators, and over $\mathbb{C}$ these are precisely the normal operators.

Throughout this chapter, $\mathbb{F}$ denotes either $\mathbb{R}$ or $\mathbb{C}$ (as [[Chapter 1 - Formal Vector Fields|scalar fields]]), and $V$ denotes a nonzero finite-dimensional inner product space over $\mathbb{F}$ with [[Chapter 1 - Inner Products and Norms|inner product]] $\langle \cdot, \cdot \rangle$ and induced norm $\|\cdot\|$.

Building upon [[Chapter 1 - Polynomials and Factorization|polynomial factorization]], [[Chapter 1 - Invariant Subspaces|invariant subspaces]], [[Chapter 2 - The Minimal Polynomial|minimal polynomials]], [[Chapter 3 - Upper-Triangular Matrices|upper-triangular matrices]], [[Chapter 4 - Diagonalizable Operators|diagonalizable operators]], [[Chapter 5 - Commuting Operators|commuting operators]], [[Chapter 2 - Orthonormal Bases|orthonormal bases]], [[Chapter 3 - Orthogonal Complements and Minimization Problems|orthogonal projections]], and [[Chapter 1 - Self-Adjoint and Normal Operators|self-adjoint and normal operators]], this chapter develops the real and complex spectral theorems along with orthogonal eigenspace decompositions and spectral resolutions. It then establishes spectral characterizations of normal subclasses, Fuglede's theorem, invariant subspace reduction, simultaneous orthonormal diagonalization of commuting families, Rayleigh quotient bounds and spectral residual localization, and the spectral formula for the Moore–Penrose pseudoinverse.

---
# The Real Spectral Theorem

### Preliminary Factorization Results for Self-Adjoint Operators
On a complex inner product space, every operator has an upper-triangular matrix with respect to some orthonormal basis by [[Chapter 3 - Upper-Triangular Matrices|Schur's theorem]]. On a real inner product space, however, an arbitrary operator need not possess any real eigenvalues—for example, a nontrivial rotation on $\mathbb{R}^2$. To establish that every self-adjoint operator on a real inner product space admits an orthonormal basis of eigenvectors, two preliminary results eliminate irreducible quadratic factors from the minimal polynomial of $T$.

For real numbers $b, c \in \mathbb{R}$ with $b^2 < 4c$, completing the square gives $x^2 + bx + c = (x + b/2)^2 + (c - b^2/4) > 0$ for all $x \in \mathbb{R}$, so $x^2 + bx + c$ is never zero. Replacing the real scalar $x$ with a self-adjoint operator $T \in \mathcal{L}(V)$ yields an analogous invertibility result:
$$
\begin{align}
& \textbf{Lemma: Invertibility of Irreducible Real Quadratic Expressions in Self-Adjoint Operators} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional inner product space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}\text{, and let } T \in \mathcal{L}(V) \text{ be self-adjoint.} \\[2mm]
& \quad \text{If } b, c \in \mathbb{R} \text{ satisfy } b^2 < 4c\text{, then the operator} \\[3.5mm]
& \qquad \qquad T^2 + bT + cI \\[3.5mm]
& \quad \text{is invertible on } V.
\end{align}
$$
(see [[Proof of Invertibility of Irreducible Real Quadratic Expressions in Self-Adjoint Operators]])

>[!danger]+ Intuition: Completing the Square for Operators
>Because $T$ is self-adjoint, the quadratic form $\langle (T^2 + bT + cI)v, v \rangle$ simplifies to $\|Tv\|^2 + b\langle Tv, v \rangle + c\|v\|^2$. Applying the [[Chapter 1 - Inner Products and Norms|Cauchy–Schwarz inequality]] bounds this expression below by $(\|Tv\| - |b|\|v\|/2)^2 + (c - b^2/4)\|v\|^2$, which is strictly positive for every $v \neq 0_V$ whenever $b^2 < 4c$. Positivity of the quadratic form forces $T^2 + bT + cI$ to be injective, hence invertible on a finite-dimensional space.

>[!warning]+ Warning: Self-Adjointness Cannot Be Omitted (Axler Exercise 7B.18)
>The hypothesis that $T$ is self-adjoint is indispensable in [[Proof of Invertibility of Irreducible Real Quadratic Expressions in Self-Adjoint Operators|Invertibility of Irreducible Real Quadratic Expressions in Self-Adjoint Operators]], even over $\mathbb{R}$. Consider $V = \mathbb{R}^2$ with the standard inner product, $b = 0$, $c = 1$ (so $b^2 = 0 < 4 = 4c$), and the $90^\circ$ rotation operator $T(x_1, x_2) := (-x_2, x_1)$, which satisfies $T^* = -T \neq T$. Then $T^2 = -I$, so $T^2 + bT + cI = T^2 + I = 0$, which is not invertible.

Every monic polynomial over $\mathbb{R}$ [[Chapter 1 - Polynomials and Factorization|factors uniquely]] into monic linear factors and monic irreducible real quadratic factors $z^2 + bz + c$ with $b^2 < 4c$. Because every irreducible quadratic factor evaluates on a self-adjoint operator $T$ to an invertible operator, no irreducible quadratic factor can appear in the [[Chapter 2 - The Minimal Polynomial|minimal polynomial]] of $T$:
$$
\begin{align}
& \textbf{Theorem: Real Linear Factorization of the Minimal Polynomial of a Self-Adjoint Operator} \\[5mm]
& \quad \text{Let } V \text{ be a nonzero finite-dimensional inner product space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}\text{, and let } T \in \mathcal{L}(V) \text{ be self-adjoint.} \\[2mm]
& \quad \text{Then the minimal polynomial of } T \text{ has the form} \\[3.5mm]
& \qquad \qquad p(z) = (z - \lambda_1)\cdots(z - \lambda_m) \\[3.5mm]
& \quad \text{for some } \lambda_1, \dots, \lambda_m \in \mathbb{R}.
\end{align}
$$
(see [[Proof of Real Linear Factorization of the Minimal Polynomial of a Self-Adjoint Operator]])

>[!danger]+ Intuition: Elimination of Nonreal Roots
>Over $\mathbb{C}$, all eigenvalues of a self-adjoint operator are [[Proof of Reality of Eigenvalues of Self-Adjoint Operators|real]], so the minimal polynomial splits into real linear factors by the fundamental theorem of algebra. Over $\mathbb{R}$, any irreducible quadratic factor $z^2 + b_N z + c_N$ in the minimal polynomial would yield an invertible operator $T^2 + b_N T + c_N I$; cancelling that invertible factor on the right would produce a lower-degree annihilating polynomial, contradicting minimality.

### Statement and Canonical Illustration of the Real Spectral Theorem
Because the minimal polynomial of a self-adjoint operator on a real inner product space splits into linear factors over $\mathbb{R}$, [[Chapter 3 - Upper-Triangular Matrices|Schur's theorem]] guarantees an orthonormal basis of $V$ with respect to which $T$ has an upper-triangular matrix. Self-adjointness forces that upper-triangular matrix to equal its own transpose, annihilating all strictly upper-triangular entries and leaving a diagonal matrix:
$$
\begin{align}
& \textbf{Theorem: The Real Spectral Theorem} \\[5mm]
& \quad \text{Suppose } \mathbb{F} = \mathbb{R} \text{ and } T \in \mathcal{L}(V)\text{, where } V \text{ is a finite-dimensional real inner product space.} \\[2mm]
& \quad \text{Then the following three statements are equivalent:} \\[3.5mm]
& \qquad \text{(a) } T \text{ is self-adjoint.} \\[2mm]
& \qquad \text{(b) } T \text{ has a diagonal matrix with respect to some orthonormal basis of } V. \\[2mm]
& \qquad \text{(c) } V \text{ has an orthonormal basis consisting of eigenvectors of } T.
\end{align}
$$
(see [[Proof of The Real Spectral Theorem]])

>[!danger]+ Intuition: Rigid Rotation to Principal Axes
>Over $\mathbb{R}$, a self-adjoint operator acts as pure stretching (possibly with sign reversal) along a mutually perpendicular set of axes. The [[Proof of The Real Spectral Theorem|Real Spectral Theorem]] asserts that every symmetric real matrix represents pure coordinate-wise scaling once the standard axes are rotated by an orthogonal change of basis to the eigenbasis of $T$.

##### Canonical Illustration (Axler 7.30)
Consider the operator $T \in \mathcal{L}(\mathbb{R}^3)$ whose matrix with respect to the standard basis of $\mathbb{R}^3$ is
$$
\begin{gather}
\mathcal{M}(T) = \begin{pmatrix} 14 & -13 & 8 \\ -13 & 14 & 8 \\ 8 & 8 & -7 \end{pmatrix}. \tag{1}
\end{gather}
$$
This real matrix equals its transpose, so $T$ is [[Chapter 1 - Self-Adjoint and Normal Operators|self-adjoint]]. Direct computation verifies that
$$
\begin{gather}
e_1 = \frac{1}{\sqrt{2}}(1, -1, 0), \qquad e_2 = \frac{1}{\sqrt{3}}(1, 1, 1), \qquad e_3 = \frac{1}{\sqrt{6}}(1, 1, -2) \tag{2}
\end{gather}
$$
form an orthonormal basis of $\mathbb{R}^3$ satisfying $Te_1 = 27 e_1$, $Te_2 = 9 e_2$, and $Te_3 = -15 e_3$. With respect to $(e_1, e_2, e_3)$, the matrix of $T$ is diagonal:
$$
\begin{gather}
\mathcal{M}(T, (e_1, e_2, e_3)) = \begin{pmatrix} 27 & 0 & 0 \\ 0 & 9 & 0 \\ 0 & 0 & -15 \end{pmatrix}. \tag{3}
\end{gather}
$$

---
# The Complex Spectral Theorem

### Statement and Canonical Illustration of the Complex Spectral Theorem
Over $\mathbb{C}$, self-adjoint operators are too restrictive to capture all operators diagonalizable by an orthonormal basis, because diagonal matrices with nonreal entries are normal without being self-adjoint. Applying [[Chapter 3 - Upper-Triangular Matrices|Schur's theorem]] together with the [[Proof of Norm-Equality Characterization of Normal Operators|normal norm-equality criterion]] $\|Te_k\| = \|T^*e_k\|$ forces every off-diagonal entry of the upper-triangular Schur matrix to vanish row by row:
$$
\begin{align}
& \textbf{Theorem: The Complex Spectral Theorem} \\[5mm]
& \quad \text{Suppose } \mathbb{F} = \mathbb{C} \text{ and } T \in \mathcal{L}(V)\text{, where } V \text{ is a finite-dimensional complex inner product space.} \\[2mm]
& \quad \text{Then the following three statements are equivalent:} \\[3.5mm]
& \qquad \text{(a) } T \text{ is normal.} \\[2mm]
& \qquad \text{(b) } T \text{ has a diagonal matrix with respect to some orthonormal basis of } V. \\[2mm]
& \qquad \text{(c) } V \text{ has an orthonormal basis consisting of eigenvectors of } T.
\end{align}
$$
(see [[Proof of The Complex Spectral Theorem]])

>[!danger]+ Intuition: Row-by-Row Norm Cancellation in the Schur Basis
>In an orthonormal Schur basis $(e_1, \dots, e_n)$, the squared norm $\|Te_1\|^2$ equals $|a_{1,1}|^2$ (the first column has zeros below the diagonal), whereas $\|T^*e_1\|^2$ equals $\sum_{j=1}^n |a_{1,j}|^2$ (the squared norm of the first row). Normality enforces $\|Te_1\| = \|T^*e_1\|$, which forces $a_{1,2} = \cdots = a_{1,n} = 0$. Repeating this comparison down the diagonal zeros out every strictly upper-triangular entry.

>[!warning]+ Warning: Diagonalizability Over $\mathbb{C}$ Does Not Imply Normality (Axler Exercise 7B.5)
>An operator $T \in \mathcal{L}(\mathbb{C}^n)$ can be diagonalizable (admitting *some* [[Chapter 4 - Diagonalizable Operators|basis of eigenvectors]]) without being normal. For instance, define $T \in \mathcal{L}(\mathbb{C}^3)$ by the matrix
>$$
>\mathcal{M}(T) = \begin{pmatrix} 1 & 1 & 0 \\ 0 & 2 & 0 \\ 0 & 0 & 3 \end{pmatrix}
>$$
>with respect to the standard orthonormal basis. Because $T$ has three distinct eigenvalues $1, 2, 3$, it is diagonalizable; however, the eigenvectors $(1, 0, 0)$ and $(1, 1, 0)$ corresponding to distinct eigenvalues $1$ and $2$ are not orthogonal, and $TT^* \neq T^*T$, so $T$ is not normal.

##### Canonical Illustration (Axler 7.33)
Consider the operator $T \in \mathcal{L}(\mathbb{C}^2)$ defined by $T(w, z) := (2w - 3z, 3w + 2z)$, whose matrix with respect to the standard orthonormal basis is
$$
\begin{gather}
\mathcal{M}(T) = \begin{pmatrix} 2 & -3 \\ 3 & 2 \end{pmatrix}. \tag{4}
\end{gather}
$$
Direct matrix multiplication shows $TT^* = T^*T = 13I$, so $T$ is normal without being self-adjoint. The vectors
$$
\begin{gather}
e_1 = \frac{1}{\sqrt{2}}(i, 1), \qquad e_2 = \frac{1}{\sqrt{2}}(-i, 1) \tag{5}
\end{gather}
$$
form an orthonormal basis of $\mathbb{C}^2$ under the standard complex inner product, with $Te_1 = (2 + 3i)e_1$ and $Te_2 = (2 - 3i)e_2$. With respect to $(e_1, e_2)$, $T$ has the diagonal matrix
$$
\begin{gather}
\mathcal{M}(T, (e_1, e_2)) = \begin{pmatrix} 2 + 3i & 0 \\ 0 & 2 - 3i \end{pmatrix}. \tag{6}
\end{gather}
$$

---
# Orthogonal Eigenspace Decomposition and Spectral Resolution

### Coordinate-Free Spectral Resolution
Grouping eigenvectors that share a common eigenvalue eliminates the non-uniqueness of choosing an orthonormal basis inside a higher-dimensional eigenspace. Using [[Chapter 3 - Orthogonal Complements and Minimization Problems|orthogonal projections]] $P_{E(\lambda_k, T)}$, the Real and Complex Spectral Theorems assume a canonical, basis-independent form:
$$
\begin{align}
& \textbf{Corollary: Orthogonal Direct-Sum Decomposition into Eigenspaces and Spectral Resolution} \\[5mm]
& \quad \text{Let } V \text{ be a nonzero finite-dimensional inner product space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}\text{, and let } T \in \mathcal{L}(V) \text{ be self-adjoint if } \mathbb{F} = \mathbb{R} \\[2mm]
& \quad \text{or normal if } \mathbb{F} = \mathbb{C}. \text{ Let } \lambda_1, \dots, \lambda_m \text{ be the distinct eigenvalues of } T\text{, and let } P_{E(\lambda_k, T)} \text{ denote the} \\[2mm]
& \quad \text{orthogonal projection of } V \text{ onto } E(\lambda_k, T). \text{ Then:} \\[3.5mm]
& \qquad \text{(a) } E(\lambda_j, T) \perp E(\lambda_k, T) \text{ for all } j \neq k\text{, and } V = E(\lambda_1, T) \oplus \cdots \oplus E(\lambda_m, T). \\[2mm]
& \qquad \text{(b) } I = \sum_{k=1}^m P_{E(\lambda_k, T)}\text{, } \quad T = \sum_{k=1}^m \lambda_k P_{E(\lambda_k, T)}\text{, } \quad \text{and } P_{E(\lambda_j, T)} P_{E(\lambda_k, T)} = 0 \text{ for } j \neq k. \\[2mm]
& \qquad \text{(c) For every polynomial } p \in \mathcal{P}(\mathbb{F})\text{, } \quad p(T) = \sum_{k=1}^m p(\lambda_k) P_{E(\lambda_k, T)}. \\[2mm]
& \qquad \text{(d) Conversely, if } \lambda_1, \dots, \lambda_m \text{ are the distinct eigenvalues of } T \in \mathcal{L}(V) \text{ with pairwise orthogonal} \\[2mm]
& \qquad \quad \text{eigenspaces satisfying } V = E(\lambda_1, T) \oplus \cdots \oplus E(\lambda_m, T)\text{, then } T \text{ is self-adjoint if } \mathbb{F} = \mathbb{R} \text{ and normal if } \mathbb{F} = \mathbb{C}.
\end{align}
$$
(see [[Proof of Orthogonal Direct-Sum Decomposition into Eigenspaces and Spectral Resolution]])

>[!danger]+ Intuition: Decomposition into Independent Eigen-Channels
>The identity $I = \sum_{k=1}^m P_{E(\lambda_k, T)}$ splits every vector $v \in V$ into pairwise orthogonal components $v_k := P_{E(\lambda_k, T)}v \in E(\lambda_k, T)$. The operator $T$ acts on each component $v_k$ solely by scalar multiplication by $\lambda_k$, without mixing distinct eigenspaces. Consequently, polynomial functions $p(T)$ act independently on each channel via $p(\lambda_k)$.

```easy-tikz
title $\text{Spectral Resolution and Operator Action}$
xlabel $x_1$
ylabel $x_2$
show x from -2.8 to 6.8 and y from -1.1 to 4.4
axes in the middle
equal scale
size 12 x 8
draw a line from (-0.5, 0.0) to (6.3, 0.0) in teal, dashed
draw a line from (0.0, -0.5) to (0.0, 4.1) in orange, dashed
draw an arrow from (0.0, 0.0) to (2.0, 0.0) in teal, very thick
draw an arrow from (0.0, 0.0) to (0.0, 2.2) in orange, very thick
draw a segment from (0.25, 0.0) to (0.25, 0.25) in gray, thin
draw a segment from (0.25, 0.25) to (0.0, 0.25) in gray, thin
draw a segment from (2.0, 0.0) to (2.0, 2.2) in gray, dashed
draw a segment from (0.0, 2.2) to (2.0, 2.2) in gray, dashed
draw an arrow from (0.0, 0.0) to (2.0, 2.2) in green, very thick
draw an arrow from (2.0, 0.0) to (5.0, 0.0) in teal, thick
draw an arrow from (0.0, 2.2) to (0.0, 3.3) in orange, thick
draw a segment from (5.0, 0.0) to (5.0, 3.3) in purple, dashed
draw a segment from (0.0, 3.3) to (5.0, 3.3) in purple, dashed
draw an arrow from (0.0, 0.0) to (5.0, 3.3) in purple, very thick
mark (2.0, 2.2), in green, large
mark (5.0, 3.3), in purple, large
write "$E(\\lambda_1, T)$" at (5.9, 0.18) in teal, above
write "$E(\\lambda_2, T)$" at (0.18, 3.95) in orange, right
write "$v_1 = P_{E(\\lambda_1, T)}v$" at (1.15, -0.48) in teal, below
write "$\\lambda_1 v_1$" at (3.7, -0.48) in teal, below
write "$v_2 = P_{E(\\lambda_2, T)}v$" at (-0.45, 1.1) in orange, left
write "$\\lambda_2 v_2$" at (-0.45, 2.75) in orange, left
write "$v = v_1 + v_2$" at (2.0, 2.42) in green, above
write "$Tv = \\lambda_1 v_1 + \\lambda_2 v_2$" at (5.0, 3.5) in purple, above
```

### Spectral Characterizations of Complex Normal Operator Subclasses
Because a normal operator $T \in \mathcal{L}(V)$ over $\mathbb{C}$ is completely determined by its orthogonal eigenspace projections and eigenvalues via $T = \sum_{k=1}^m \lambda_k P_{E(\lambda_k, T)}$ while $T^* = \sum_{k=1}^m \overline{\lambda_k} P_{E(\lambda_k, T)}$, algebraic constraints on $T$ translate directly into constraints on its eigenvalues:
$$
\begin{align}
& \textbf{Proposition: Spectral Characterizations of Complex Normal Operator Subclasses} \\[5mm]
& \quad \text{Let } V \text{ be a nonzero finite-dimensional complex inner product space, and let } T \in \mathcal{L}(V) \text{ be normal.} \\[2mm]
& \quad \text{Then:} \\[3.5mm]
& \qquad \text{(a) } T \text{ is self-adjoint } (T^* = T) \text{ if and only if every eigenvalue of } T \text{ is real.} \\[2mm]
& \qquad \text{(b) } T \text{ is skew-adjoint } (T^* = -T) \text{ if and only if every eigenvalue of } T \text{ is purely imaginary } (\operatorname{Re} \lambda = 0). \\[2mm]
& \qquad \text{(c) } T = P_U \text{ for some subspace } U \subseteq V \text{ if and only if every eigenvalue of } T \text{ belongs to } \{0, 1\}. \\[2mm]
& \qquad \text{(d) } T = \lambda I \text{ for some } \lambda \in \mathbb{C} \text{ if and only if } T \text{ has exactly one eigenvalue.}
\end{align}
$$
(see [[Proof of Spectral Characterizations of Complex Normal Operator Subclasses]])

>[!danger]+ Intuition: Eigenvalues as the Complex Coordinates of Normal Operators
>Under the spectral resolution $T = \sum_{k=1}^m \lambda_k P_{E(\lambda_k, T)}$, taking the adjoint conjugates the eigenvalues ($\lambda_k \mapsto \overline{\lambda_k}$). Thus $T = T^*$ requires $\lambda_k = \overline{\lambda_k}$ (real), $T = -T^*$ requires $\lambda_k = -\overline{\lambda_k}$ (purely imaginary), and $T^2 = T$ requires $\lambda_k^2 = \lambda_k$ (in $\{0, 1\}$), mirroring the exact equations for complex scalars $z \in \mathbb{C}$.

### Polynomial Adjoint Characterization and Fuglede's Theorem
For a complex normal operator $T$ with distinct eigenvalues $\lambda_1, \dots, \lambda_m$, [[Chapter 1 - Polynomials and Factorization|Lagrange polynomial interpolation]] constructs a polynomial $p \in \mathcal{P}(\mathbb{C})$ satisfying $p(\lambda_k) = \overline{\lambda_k}$ for each $k \in \{1, \dots, m\}$, yielding $T^* = p(T)$. This polynomial representation immediately implies that any operator commuting with $T$ also commutes with $T^*$:
$$
\begin{align}
& \textbf{Theorem: Polynomial Adjoint Characterization and Fuglede's Theorem} \\[5mm]
& \quad \text{Let } V \text{ be a nonzero finite-dimensional complex inner product space, and let } T \in \mathcal{L}(V). \\[2mm]
& \quad \text{Then:} \\[3.5mm]
& \qquad \text{(a) } T \text{ is normal if and only if there exists a polynomial } p \in \mathcal{P}(\mathbb{C}) \text{ such that } T^* = p(T) \\[2mm]
& \qquad \quad \text{(equivalently, every eigenvector of } T \text{ is also an eigenvector of } T^*\text{).} \\[2mm]
& \qquad \text{(b) } (\textit{Fuglede's Theorem}) \text{ If } T \text{ is normal and } S \in \mathcal{L}(V) \text{ satisfies } ST = TS\text{, then } ST^* = T^* S.
\end{align}
$$
(see [[Proof of Polynomial Adjoint Characterization and Fuglede's Theorem]])

>[!danger]+ Intuition: Adjoint as a Polynomial Function of a Normal Operator
>In general, $T^*$ has no reason to be a polynomial in $T$. When $T$ is normal over $\mathbb{C}$, however, $T$ and $T^*$ share the exact same orthogonal eigenspace projections, differing only by replacing each eigenvalue $\lambda_k$ with $\overline{\lambda_k}$. Interpolating $\lambda_k \mapsto \overline{\lambda_k}$ by a polynomial $p$ turns $T^*$ into $p(T)$, so any operator $S$ commuting with $T$ automatically commutes with $p(T) = T^*$.

---
# Invariant Subspaces, Simultaneous Diagonalization, and Localization

### Invariant Subspace Reduction
In general, an [[Chapter 1 - Invariant Subspaces|invariant subspace]] $U$ under $T$ need not possess a $T$-invariant complement. For self-adjoint and normal operators, however, the orthogonal complement $U^\perp$ is always $T$-invariant, decomposing $T$ cleanly into two independent operators on $U$ and $U^\perp$:
$$
\begin{align}
& \textbf{Proposition: Invariant Subspace Reduction for Self-Adjoint and Normal Operators} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional inner product space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}\text{, and let } U \subseteq V \text{ be a subspace} \\[2mm]
& \quad \text{invariant under } T \in \mathcal{L}(V). \\[3.5mm]
& \qquad \text{(a) If } T \text{ is self-adjoint, then } U^\perp \text{ is invariant under } T\text{, and both } T|_U \in \mathcal{L}(U) \text{ and } T|_{U^\perp} \in \mathcal{L}(U^\perp) \text{ are self-adjoint.} \\[2mm]
& \qquad \text{(b) If } T \text{ is normal, then } U^\perp \text{ is invariant under } T\text{, } U \text{ is invariant under } T^*\text{, } (T|_U)^* = (T^*)|_U\text{,} \\[2mm]
& \qquad \quad \text{and both } T|_U \in \mathcal{L}(U) \text{ and } T|_{U^\perp} \in \mathcal{L}(U^\perp) \text{ are normal.}
\end{align}
$$
(see [[Proof of Invariant Subspace Reduction for Self-Adjoint and Normal Operators]])

>[!danger]+ Intuition: Orthogonal Splitting of Invariant Subspaces
>When $T$ is self-adjoint, $T$-invariance of $U$ immediately implies $T$-invariance of $U^\perp$ by [[Chapter 1 - Self-Adjoint and Normal Operators|self-adjointness]]. When $T$ is normal over $\mathbb{C}$, $U$ need not be spanned by a subset of the eigenvectors of $T$ when repeated eigenvalues are present; instead, writing $T^* = p(T)$ via [[Proof of Polynomial Adjoint Characterization and Fuglede's Theorem|Polynomial Adjoint Characterization and Fuglede's Theorem]] shows that $U$ is $T^*$-invariant whenever $U$ is $T$-invariant, which in turn forces $U^\perp$ to be $T$-invariant.

### Simultaneous Orthonormal Diagonalization
A family of [[Chapter 5 - Commuting Operators|commuting]] diagonalizable operators admits a common basis of eigenvectors. Combining invariant subspace reduction with the Real and Complex Spectral Theorems extends that result to *orthonormal* bases for arbitrary commuting families of self-adjoint (over $\mathbb{R}$) or normal (over $\mathbb{C}$) operators:
$$
\begin{align}
& \textbf{Theorem: Simultaneous Orthonormal Diagonalization of Commuting Families} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional inner product space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}\text{, and let } \mathcal{E} \subseteq \mathcal{L}(V) \text{ be a collection of operators on } V. \\[3.5mm]
& \qquad \text{(a) Suppose } \mathbb{F} = \mathbb{R}. \text{ There exists an orthonormal basis of } V \text{ with respect to which every } T \in \mathcal{E} \text{ has a diagonal} \\[2mm]
& \qquad \quad \text{matrix if and only if every } T \in \mathcal{E} \text{ is self-adjoint and } ST = TS \text{ for all } S, T \in \mathcal{E}. \\[2mm]
& \qquad \text{(b) Suppose } \mathbb{F} = \mathbb{C}. \text{ There exists an orthonormal basis of } V \text{ with respect to which every } T \in \mathcal{E} \text{ has a diagonal} \\[2mm]
& \qquad \quad \text{matrix if and only if every } T \in \mathcal{E} \text{ is normal and } ST = TS \text{ for all } S, T \in \mathcal{E}.
\end{align}
$$
(see [[Proof of Simultaneous Orthonormal Diagonalization of Commuting Families]])

>[!danger]+ Intuition: Recursive Refinement of Eigenspaces
>Given a commuting family $\mathcal{E}$, each eigenspace $E(\lambda, T_0)$ of a chosen operator $T_0 \in \mathcal{E}$ is invariant under every other $S \in \mathcal{E}$ because $ST_0 = T_0 S$ (by [[Chapter 5 - Commuting Operators|commutativity]]). By [[Proof of Invariant Subspace Reduction for Self-Adjoint and Normal Operators|Invariant Subspace Reduction for Self-Adjoint and Normal Operators]], the restrictions $S|_{E(\lambda, T_0)}$ remain self-adjoint (or normal) and commuting, allowing recursive orthonormal diagonalization within each eigenspace until all operators in $\mathcal{E}$ are diagonalized simultaneously.

### Rayleigh Quotients and Spectral Residual Localization
For any operator $T \in \mathcal{L}(V)$ and any nonzero vector $v \in V \setminus \{0_V\}$, the *Rayleigh quotient* of $T$ at $v$ is the scalar
$$
\begin{gather}
R_T(v) := \frac{\langle Tv, v \rangle}{\|v\|^2}. \tag{7}
\end{gather}
$$
If $v$ is an eigenvector of $T$ with eigenvalue $\lambda$, then $R_T(v) = \lambda$. For self-adjoint operators, the Rayleigh quotient is bounded strictly between the extreme eigenvalues; moreover, for any normal operator, a small residual $\|Tv - \lambda v\|$ at a unit vector $v$ guarantees that $\lambda$ lies close to a true eigenvalue of $T$:
$$
\begin{align}
& \textbf{Theorem: Rayleigh Quotient Bounds and Spectral Residual Localization} \\[5mm]
& \quad \text{Let } V \text{ be a nonzero finite-dimensional inner product space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}. \\[3.5mm]
& \qquad \text{(a) } (\textit{Rayleigh Quotient Bounds}) \text{ Suppose } T \in \mathcal{L}(V) \text{ is self-adjoint with minimum eigenvalue } \lambda_{\min} \\[2mm]
& \qquad \quad \text{and maximum eigenvalue } \lambda_{\max}. \text{ Then for every } v \in V \setminus \{0_V\}\text{,} \\[3.5mm]
& \qquad \qquad \qquad \lambda_{\min} \le R_T(v) \le \lambda_{\max}, \\[3.5mm]
& \qquad \quad \text{with } R_T(v) = \lambda_{\min} \text{ if and only if } v \in E(\lambda_{\min}, T) \setminus \{0_V\}\text{, and } R_T(v) = \lambda_{\max} \text{ if and only if } v \in E(\lambda_{\max}, T) \setminus \{0_V\}. \\[2mm]
& \qquad \text{(b) } (\textit{Spectral Residual Localization}) \text{ Suppose } T \in \mathcal{L}(V) \text{ is normal (in particular, self-adjoint over } \mathbb{R} \text{ or } \mathbb{C}\text{),} \\[2mm]
& \qquad \quad \lambda \in \mathbb{F}\text{, } \epsilon > 0\text{, and } v \in V \text{ satisfies } \|v\| = 1 \text{ and } \|Tv - \lambda v\| < \epsilon. \\[2mm]
& \qquad \quad \text{Then } T \text{ has an eigenvalue } \lambda' \text{ satisfying } |\lambda - \lambda'| < \epsilon.
\end{align}
$$
(see [[Proof of Rayleigh Quotient Bounds and Spectral Residual Localization]])

>[!danger]+ Intuition: Weighted Averages of Eigenvalues
>Expanding a unit vector $v = \sum_{k=1}^n c_k e_k$ in an orthonormal eigenbasis $(e_1, \dots, e_n)$ of $T$ gives $\sum_{k=1}^n |c_k|^2 = 1$. Then $R_T(v) = \sum_{k=1}^n \lambda_k |c_k|^2$ is a convex combination of the eigenvalues, trapping it between $\lambda_{\min}$ and $\lambda_{\max}$. Similarly, $\|Tv - \lambda v\|^2 = \sum_{k=1}^n |\lambda_k - \lambda|^2 |c_k|^2 \ge (\min_k |\lambda_k - \lambda|)^2$, so a small residual forces at least one eigenvalue $\lambda'$ to lie inside the open disk of radius $\epsilon$ centered at $\lambda$.

```easy-tikz
title $\text{Spectral Residual Localization Disk}$
xlabel $\operatorname{Re} z$
ylabel $\operatorname{Im} z$
show x from -0.6 to 6.2 and y from -1.8 to 2.4
axes in the middle
equal scale
size 12 x 8
plot disk(t) = (2.6 + 1.55*cos(t), 0.4 + 1.55*sin(t)), from t = 0 to 6.283185, in orange, dashed
draw a double arrow from (2.6, 0.4) to (3.94, 1.18) in brown, thick
draw a segment from (2.6, 0.4) to (3.3, -0.15) in teal, dashed
mark (2.6, 0.4), in orange, large
mark (3.3, -0.15), in teal, large
mark (5.1, 1.1), in purple, large
mark (0.7, -1.1), in purple, large
write "$\\lambda$" at (2.48, 0.35) in orange, left
write "$\\epsilon = \\|Tv - \\lambda v\\|$" at (2.45, 1.32) in brown
write "$\\lambda' \\in \\sigma(T)$" at (2.78, -0.62) in teal
write "$\\lambda_2 \\in \\sigma(T)$" at (5.1, 1.22) in purple, above
write "$\\lambda_3 \\in \\sigma(T)$" at (0.8, -1.12) in purple, below
```

>[!warning]+ Warning: Failure of Residual Localization for Non-Normal Operators
>For non-normal operators, $\|Tv - \lambda v\|$ can be arbitrarily small even when $\lambda$ is far from every eigenvalue of $T$. For example, on $\mathbb{C}^n$ with the standard basis, the nilpotent shift operator $N(x_1, \dots, x_n) := (x_2, \dots, x_n, 0)$ has $0$ as its only eigenvalue; yet for any $|\lambda| < 1$, the normalized vector $v = c(1, \lambda, \dots, \lambda^{n-1})$ satisfies $\|Nv - \lambda v\| = c|\lambda|^n$, which decays exponentially in $n$ even when $|\lambda| = 1/2$ is bounded away from $0$.

### Spectral Formula for the Moore–Penrose Pseudoinverse
The [[Chapter 3 - Orthogonal Complements and Minimization Problems|Moore–Penrose pseudoinverse]] $T^\dagger \in \mathcal{L}(V)$ of an operator $T \in \mathcal{L}(V)$ is defined via the orthogonal restriction $(T|_{(\operatorname{null} T)^\perp})^{-1}$ on $\operatorname{range} T$ and $0$ on $(\operatorname{range} T)^\perp$. When $T$ admits an orthonormal basis of eigenvectors, $T^\dagger$ is given explicitly by inverting the nonzero eigenvalues on each eigenspace and annihilating $\operatorname{null} T = E(0, T)$:
$$
\begin{align}
& \textbf{Proposition: Spectral Formula for the Moore–Penrose Pseudoinverse of Orthonormally Diagonalizable Operators} \\[5mm]
& \quad \text{Let } V \text{ be a nonzero finite-dimensional inner product space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}\text{, and let } T \in \mathcal{L}(V) \\[2mm]
& \quad \text{possess an orthonormal basis } (e_1, \dots, e_n) \text{ of eigenvectors with corresponding eigenvalues } \lambda_1, \dots, \lambda_n \in \mathbb{F}. \\[2mm]
& \quad \text{Then the Moore–Penrose pseudoinverse } T^\dagger \in \mathcal{L}(V) \text{ satisfies} \\[3.5mm]
& \qquad \qquad T^\dagger e_k = \begin{cases} \lambda_k^{-1} e_k & \text{if } \lambda_k \neq 0, \\ 0_V & \text{if } \lambda_k = 0 \end{cases} \\[3.5mm]
& \quad \text{for every } k \in \{1, \dots, n\}\text{, and in projection form } T^\dagger = \sum_{\lambda \neq 0} \lambda^{-1} P_{E(\lambda, T)}.
\end{align}
$$
(see [[Proof of Spectral Formula for the Moore-Penrose Pseudoinverse of Orthonormally Diagonalizable Operators]])

>[!danger]+ Intuition: Channel-Wise Inversion
>Because an orthonormally diagonalizable operator scales each eigen-channel $E(\lambda, T)$ by $\lambda$, its pseudoinverse simply rescales every active channel ($\lambda \neq 0$) by $\lambda^{-1}$ while leaving the null channel $E(0, T)$ mapped to $0_V$.

---
# Applications of the Spectral Theorem

>[!question]+ Application: Spectral Structure Across the Sciences
>The Real and Complex Spectral Theorems provide the mathematical backbone for principal-axis transformations in rigid-body mechanics, simultaneous observable measurement in quantum mechanics, normal-mode decoupling in molecular vibrations, spectral clustering on graphs, and principal component factor decomposition in quantitative finance.

>[!example]- Example: Classical Mechanics — Principal Axes of a Rigid-Body Inertia Tensor on $\mathbb{R}^3$
>A rigid body rotating about a fixed point has an inertia operator $J \in \mathcal{L}(\mathbb{R}^3)$ whose matrix with respect to the standard orthonormal basis of $\mathbb{R}^3$ (in units of $\mathrm{kg\cdot m^2}$) is
>$$
>J = \begin{pmatrix} 10 & -2 & 1 \\ -2 & 10 & 1 \\ 1 & 1 & 7 \end{pmatrix}.
>$$
>Determine the principal moments of inertia (eigenvalues), an orthonormal basis of principal axes (eigenvectors), the spectral resolution of $J$, and the rotational kinetic energy $K(\omega) = \frac{1}{2}\langle J\omega, \omega \rangle$ for the angular velocity vector $\omega = (2, 0, 1)\,\mathrm{rad/s}$.
>
>**Step 1: Verify self-adjointness.**
>Because $J$ has real entries and equals its own transpose, $J$ is self-adjoint on $\mathbb{R}^3$. By the [[Proof of The Real Spectral Theorem|Real Spectral Theorem]], $\mathbb{R}^3$ admits an orthonormal basis of eigenvectors of $J$.
>
>**Step 2: Compute eigenvalues and orthonormal eigenvectors.**
>Inspecting the symmetry of the first two rows and the row sums:
>- For $v_1 = (1, -1, 0)$, $Jv_1 = (10 + 2, -2 - 10, 1 - 1) = (12, -12, 0) = 12 v_1$. Normalizing gives $e_1 = \frac{1}{\sqrt{2}}(1, -1, 0)$ with principal moment $\lambda_1 = 12\,\mathrm{kg\cdot m^2}$.
>- For $v_2 = (1, 1, 1)$, $Jv_2 = (10 - 2 + 1, -2 + 10 + 1, 1 + 1 + 7) = (9, 9, 9) = 9 v_2$. Normalizing gives $e_2 = \frac{1}{\sqrt{3}}(1, 1, 1)$ with principal moment $\lambda_2 = 9\,\mathrm{kg\cdot m^2}$.
>- For $v_3 = (1, 1, -2)$, $Jv_3 = (10 - 2 - 2, -2 + 10 - 2, 1 + 1 - 14) = (6, 6, -12) = 6 v_3$. Normalizing gives $e_3 = \frac{1}{\sqrt{6}}(1, 1, -2)$ with principal moment $\lambda_3 = 6\,\mathrm{kg\cdot m^2}$.
>
>Because $\lambda_1, \lambda_2, \lambda_3$ are distinct, $e_1, e_2, e_3$ are automatically mutually orthogonal; indeed, $\langle e_1, e_2 \rangle = 0$, $\langle e_1, e_3 \rangle = 0$, and $\langle e_2, e_3 \rangle = 0$.
>
>**Step 3: Formulate the spectral resolution and evaluate $K(\omega)$.**
>By [[Proof of Orthogonal Direct-Sum Decomposition into Eigenspaces and Spectral Resolution|Orthogonal Direct-Sum Decomposition into Eigenspaces and Spectral Resolution]],
>$$
>J = 12 P_{E(12, J)} + 9 P_{E(9, J)} + 6 P_{E(6, J)},
>$$
>where $P_{E(\lambda_k, J)} v = \langle v, e_k \rangle e_k$. Expanding $\omega = (2, 0, 1)$ in the principal-axis basis $(e_1, e_2, e_3)$ yields
>$$
>\langle \omega, e_1 \rangle = \frac{2}{\sqrt{2}} = \sqrt{2}, \qquad \langle \omega, e_2 \rangle = \frac{3}{\sqrt{3}} = \sqrt{3}, \qquad \langle \omega, e_3 \rangle = \frac{2 + 0 - 2}{\sqrt{6}} = 0.
>$$
>Applying the spectral resolution gives
>$$
>K(\omega) = \frac{1}{2}\langle J\omega, \omega \rangle = \frac{1}{2}\left(12|\langle \omega, e_1 \rangle|^2 + 9|\langle \omega, e_2 \rangle|^2 + 6|\langle \omega, e_3 \rangle|^2\right) = \frac{1}{2}\left(12(2) + 9(3) + 6(0)\right) = \frac{51}{2} = 25.5\,\mathrm{J}.
>$$
>**Conclusion:** The principal moments of inertia are $12, 9, 6\,\mathrm{kg\cdot m^2}$ along the orthonormal principal axes $e_1, e_2, e_3$, and the rotational kinetic energy at $\omega = (2, 0, 1)\,\mathrm{rad/s}$ is $25.5\,\mathrm{J}$.

>[!example]- Example: Quantum Mechanics — Simultaneous Measurement of Commuting Observables on $\mathbb{C}^3$
>On the complex state space $\mathbb{C}^3$ equipped with the standard inner product $\langle u, v \rangle = \sum_{j=1}^3 u_j \overline{v_j}$, consider two quantum observables represented by the operators $A, B \in \mathcal{L}(\mathbb{C}^3)$ with matrices
>$$
>A = \begin{pmatrix} 1/2 & -3i/2 & 0 \\ 3i/2 & 1/2 & 0 \\ 0 & 0 & 2 \end{pmatrix}, \qquad B = \begin{pmatrix} 1 & 0 & 0 \\ 0 & 1 & 0 \\ 0 & 0 & -3 \end{pmatrix}.
>$$
>Verify that $A$ and $B$ are commuting self-adjoint operators, construct a simultaneous orthonormal eigenbasis $(e_1, e_2, e_3)$, and compute the joint measurement outcome probabilities and expectation values for the normalized state $\psi = \frac{1}{\sqrt{6}}(2, 0, 1 + i)$.
>
>**Step 1: Verify self-adjointness and commutation.**
>Each matrix equals its conjugate transpose ($A^* = A$ and $B^* = B$), so both $A$ and $B$ are self-adjoint (hence normal). Direct block-diagonal multiplication gives
>$$
>AB = \begin{pmatrix} 1/2 & -3i/2 & 0 \\ 3i/2 & 1/2 & 0 \\ 0 & 0 & -6 \end{pmatrix} = BA,
>$$
>so $A$ and $B$ commute. By [[Proof of Simultaneous Orthonormal Diagonalization of Commuting Families|Simultaneous Orthonormal Diagonalization of Commuting Families]], $\mathbb{C}^3$ admits an orthonormal basis of joint eigenvectors of $A$ and $B$.
>
>**Step 2: Reduce via eigenspaces of $B$ to find the simultaneous orthonormal eigenbasis.**
>The eigenvalues of $B$ are $1$ and $-3$, with orthogonal eigenspaces $E(1, B) = \operatorname{span}((1, 0, 0), (0, 1, 0))$ and $E(-3, B) = \operatorname{span}((0, 0, 1))$. By [[Proof of Invariant Subspace Reduction for Self-Adjoint and Normal Operators|Invariant Subspace Reduction for Self-Adjoint and Normal Operators]] (and commutation $AB = BA$), $E(1, B)$ and $E(-3, B)$ are invariant under $A$.
>- On $E(1, B)$, $A|_{E(1, B)}$ has matrix $\frac{1}{2}\begin{pmatrix} 1 & -3i \\ 3i & 1 \end{pmatrix}$. Testing $e_1 = \frac{1}{\sqrt{2}}(1, i, 0)$ and $e_2 = \frac{1}{\sqrt{2}}(1, -i, 0)$:
>  $$
>  Ae_1 = \frac{1}{2\sqrt{2}}(1 - 3i^2, 3i + i, 0) = \frac{1}{\sqrt{2}}(2, 2i, 0) = 2e_1, \qquad Ae_2 = \frac{1}{2\sqrt{2}}(1 + 3i^2, 3i - i, 0) = \frac{1}{\sqrt{2}}(-1, i, 0) = -1 e_2.
>  $$
>- On $E(-3, B)$, $e_3 = (0, 0, 1)$ satisfies $Ae_3 = 2e_3$ and $Be_3 = -3e_3$.
>
>Checking orthonormality: $\langle e_1, e_2 \rangle = \frac{1}{2}(1 + i\overline{(-i)}) = \frac{1}{2}(1 - 1) = 0$, and $e_3$ is orthogonal to both $e_1$ and $e_2$. Thus $(e_1, e_2, e_3)$ is a simultaneous orthonormal eigenbasis with joint eigenvalue pairs $(\alpha_1, \beta_1) = (2, 1)$, $(\alpha_2, \beta_2) = (-1, 1)$, and $(\alpha_3, \beta_3) = (2, -3)$.
>
>**Step 3: Compute Born-rule probabilities and expectation values.**
>For $\psi = \frac{1}{\sqrt{6}}(2, 0, 1 + i)$, $\|\psi\|^2 = \frac{1}{6}(4 + 0 + |1+i|^2) = \frac{6}{6} = 1$. The projections onto the joint eigenstates are:
>- $\langle \psi, e_1 \rangle = \frac{1}{\sqrt{12}}(2\cdot 1 + 0) = \frac{1}{\sqrt{3}}$, giving probability $p_1 = |\langle \psi, e_1 \rangle|^2 = \frac{1}{3}$ for outcome $(2, 1)$.
>- $\langle \psi, e_2 \rangle = \frac{1}{\sqrt{12}}(2\cdot 1 + 0) = \frac{1}{\sqrt{3}}$, giving probability $p_2 = |\langle \psi, e_2 \rangle|^2 = \frac{1}{3}$ for outcome $(-1, 1)$.
>- $\langle \psi, e_3 \rangle = \frac{1}{\sqrt{6}}(1 + i)$, giving probability $p_3 = |\langle \psi, e_3 \rangle|^2 = \frac{2}{6} = \frac{1}{3}$ for outcome $(2, -3)$.
>
>The expectation values are $\langle A\psi, \psi \rangle = 2\left(\frac{1}{3}\right) + (-1)\left(\frac{1}{3}\right) + 2\left(\frac{1}{3}\right) = 1$ and $\langle B\psi, \psi \rangle = 1\left(\frac{1}{3}\right) + 1\left(\frac{1}{3}\right) + (-3)\left(\frac{1}{3}\right) = -\frac{1}{3}$.
>
>**Conclusion:** Although $A$ has a degenerate eigenvalue $2$, the commuting observable $B$ resolves the degeneracy, yielding the joint eigenbasis $(e_1, e_2, e_3)$ in which $\psi$ produces each joint outcome $(2, 1)$, $(-1, 1)$, and $(2, -3)$ with equal probability $1/3$.

>[!example]- Example: Chemical Physics — Normal Modes of a Coupled Triatomic Spring-Mass System on $\mathbb{R}^3$
>A linear triatomic molecule with equal unit masses ($m = 1$) and nearest-neighbor spring constant $k = 1$ has longitudinal displacement vector $x(t) = (x_1(t), x_2(t), x_3(t)) \in \mathbb{R}^3$ governed by the coupled equations of motion $\ddot{x}(t) = -Kx(t)$, where the stiffness operator $K \in \mathcal{L}(\mathbb{R}^3)$ is
>$$
>K = \begin{pmatrix} 1 & -1 & 0 \\ -1 & 2 & -1 \\ 0 & -1 & 1 \end{pmatrix}.
>$$
>Diagonalize $K$ orthonormally to decouple the vibrational modes, and use the [[Proof of Spectral Formula for the Moore-Penrose Pseudoinverse of Orthonormally Diagonalizable Operators|spectral formula for the Moore–Penrose pseudoinverse of orthonormally diagonalizable operators]] to find the minimum-norm static displacement $x_{\mathrm{eq}}$ balancing an external self-equilibrated force $f = (1, 0, -1)$ via $Kx_{\mathrm{eq}} = f$.
>
>**Step 1: Verify self-adjointness and compute the normal modes.**
>Because $K$ is real symmetric, $K$ is self-adjoint on $\mathbb{R}^3$. Testing the symmetry-adapted orthogonal vectors:
>- $v_1 = (1, 1, 1)$ gives $Kv_1 = (0, 0, 0) = 0 v_1$, so $\lambda_1 = 0$ and $e_1 = \frac{1}{\sqrt{3}}(1, 1, 1)$ (rigid-body translation mode).
>- $v_2 = (1, 0, -1)$ gives $Kv_2 = (1, 0, -1) = 1 v_2$, so $\lambda_2 = 1$ and $e_2 = \frac{1}{\sqrt{2}}(1, 0, -1)$ (symmetric stretch mode).
>- $v_3 = (1, -2, 1)$ gives $Kv_3 = (3, -6, 3) = 3 v_3$, so $\lambda_3 = 3$ and $e_3 = \frac{1}{\sqrt{6}}(1, -2, 1)$ (antisymmetric stretch mode).
>
>Verification of orthonormality: $\langle e_1, e_2 \rangle = 0$, $\langle e_1, e_3 \rangle = 0$, $\langle e_2, e_3 \rangle = 0$, and $\|e_k\| = 1$ for $k \in \{1, 2, 3\}$.
>
>**Step 2: Decouple the equations of motion.**
>Writing $x(t) = \sum_{k=1}^3 c_k(t) e_k$ with normal coordinates $c_k(t) := \langle x(t), e_k \rangle$, [[Proof of Orthogonal Direct-Sum Decomposition into Eigenspaces and Spectral Resolution|Orthogonal Direct-Sum Decomposition into Eigenspaces and Spectral Resolution]] yields
>$$
>\ddot{c}_1(t) = 0, \qquad \ddot{c}_2(t) = -c_2(t), \qquad \ddot{c}_3(t) = -3c_3(t).
>$$
>The two vibrational angular frequencies are $\omega_2 = \sqrt{\lambda_2} = 1\,\mathrm{rad/s}$ and $\omega_3 = \sqrt{\lambda_3} = \sqrt{3}\,\mathrm{rad/s}$, while $\lambda_1 = 0$ corresponds to uniform center-of-mass translation.
>
>**Step 3: Compute $K^\dagger f$ for the static force-balance problem.**
>Because $f = (1, 0, -1) = \sqrt{2}\,e_2$ lies in $(\operatorname{null} K)^\perp = E(1, K) \oplus E(3, K)$, the [[Proof of Spectral Formula for the Moore-Penrose Pseudoinverse of Orthonormally Diagonalizable Operators|spectral formula for the Moore–Penrose pseudoinverse of orthonormally diagonalizable operators]] gives
>$$
>K^\dagger = 1^{-1} P_{E(1, K)} + 3^{-1} P_{E(3, K)}.
>$$
>Therefore,
>$$
>x_{\mathrm{eq}} = K^\dagger f = 1^{-1} \langle f, e_2 \rangle e_2 + 3^{-1} \langle f, e_3 \rangle e_3 = 1 \cdot \sqrt{2} e_2 + 0 = (1, 0, -1).
>$$
>Direct check: $K(1, 0, -1) = (1, 0, -1) = f$, and $\langle x_{\mathrm{eq}}, e_1 \rangle = 0$ confirms zero net center-of-mass drift.
>
>**Conclusion:** Orthonormal diagonalization decouples the triatomic system into a zero-frequency translation mode and two oscillatory modes with frequency ratio $\omega_3 / \omega_2 = \sqrt{3}$, and the pseudoinverse $K^\dagger$ recovers the unique zero-drift static equilibrium displacement $(1, 0, -1)$.

>[!example]- Example: Graph Theory — Spectral Clustering via the Normalized Graph Laplacian on $\mathbb{R}^4$
>Consider an undirected 4-vertex network with weighted adjacency matrix $W$ (strong intra-cluster edges $\{1, 2\}$ and $\{3, 4\}$ of weight $3$, and weak inter-cluster edges $\{2, 3\}$ and $\{1, 4\}$ of weight $1$), so every vertex has weighted degree $d = 4$. The normalized graph Laplacian $L_{\mathrm{sym}} := I - D^{-1/2} W D^{-1/2} = I - \frac{1}{4} W \in \mathcal{L}(\mathbb{R}^4)$ is
>$$
>L_{\mathrm{sym}} = \frac{1}{4} \begin{pmatrix} 4 & -3 & 0 & -1 \\ -3 & 4 & -1 & 0 \\ 0 & -1 & 4 & -3 \\ -1 & 0 & -3 & 4 \end{pmatrix}.
>$$
>Find the orthonormal eigenbasis of $L_{\mathrm{sym}}$, identify the Fiedler vector partitioning the network into two clusters, and illustrate [[Proof of Rayleigh Quotient Bounds and Spectral Residual Localization|Rayleigh Quotient Bounds and Spectral Residual Localization]] on $E(0, L_{\mathrm{sym}})^\perp$.
>
>**Step 1: Compute the orthonormal eigenbasis of $L_{\mathrm{sym}}$.**
>Because $L_{\mathrm{sym}}$ is real symmetric, the [[Proof of The Real Spectral Theorem|Real Spectral Theorem]] guarantees an orthonormal basis of eigenvectors. Testing the four parity vectors on $\mathbb{R}^4$:
>- $e_1 = \frac{1}{2}(1, 1, 1, 1)$: $L_{\mathrm{sym}} e_1 = \frac{1}{8}(4 - 3 - 1, -3 + 4 - 1, -1 + 4 - 3, -1 - 3 + 4) = 0_V$, so $\lambda_1 = 0$.
>- $e_2 = \frac{1}{2}(1, 1, -1, -1)$: $L_{\mathrm{sym}} e_2 = \frac{1}{8}(4 - 3 + 1, -3 + 4 + 1, -1 - 4 + 3, -1 - 3 - 4) = \frac{1}{8}(2, 2, -2, -2) = \frac{1}{2} e_2$, so $\lambda_2 = \frac{1}{2}$.
>- $e_3 = \frac{1}{2}(1, -1, -1, 1)$: $L_{\mathrm{sym}} e_3 = \frac{1}{8}(4 + 3 - 1, -3 - 4 + 1, 1 - 4 - 3, -1 + 3 + 4) = \frac{1}{8}(6, -6, -6, 6) = \frac{3}{2} e_3$, so $\lambda_3 = \frac{3}{2}$.
>- $e_4 = \frac{1}{2}(1, -1, 1, -1)$: $L_{\mathrm{sym}} e_4 = \frac{1}{8}(4 + 3 + 1, -3 - 4 - 1, 1 + 4 + 3, -1 + 3 - 4) = \frac{1}{8}(8, -8, 8, -8) = 2 e_4$, so $\lambda_4 = 2$.
>
>Direct inner products confirm $\langle e_j, e_k \rangle = \delta_{j,k}$, so $(e_1, e_2, e_3, e_4)$ is an orthonormal eigenbasis with eigenvalues $0 < \frac{1}{2} < \frac{3}{2} < 2$.
>
>**Step 2: Identify the Fiedler vector and cluster partition.**
>The smallest nonzero eigenvalue is $\lambda_2 = \frac{1}{2}$, with Fiedler eigenvector $e_2 = \frac{1}{2}(1, 1, -1, -1)$. Partitioning the vertices by the sign of the components of $e_2$ separates $\{1, 2\}$ (positive entries) from $\{3, 4\}$ (negative entries), recovering the two strongly coupled clusters.
>
>**Step 3: Apply Rayleigh quotient bounds on $U := E(0, L_{\mathrm{sym}})^\perp$.**
>By [[Proof of Invariant Subspace Reduction for Self-Adjoint and Normal Operators|Invariant Subspace Reduction for Self-Adjoint and Normal Operators]], $U = \operatorname{span}(e_2, e_3, e_4)$ is invariant under $L_{\mathrm{sym}}$, and $L_{\mathrm{sym}}|_U$ is self-adjoint with minimum eigenvalue $\lambda_2 = \frac{1}{2}$ and maximum eigenvalue $\lambda_4 = 2$. By [[Proof of Rayleigh Quotient Bounds and Spectral Residual Localization|Rayleigh Quotient Bounds and Spectral Residual Localization]], every nonzero $u \in U$ satisfies $\frac{1}{2} \le R_{L_{\mathrm{sym}}}(u) \le 2$. For the trial vector $u = (1, 1, -2, 0) \in U$ (since $\langle u, e_1 \rangle = 0$), expanding $u = 2e_2 + e_3 - e_4$ gives $\|u\|^2 = 4 + 1 + 1 = 6$ and
>$$
>R_{L_{\mathrm{sym}}}(u) = \frac{\frac{1}{2}(4) + \frac{3}{2}(1) + 2(1)}{6} = \frac{2 + 1.5 + 2}{6} = \frac{11}{12} \in \left[\frac{1}{2}, 2\right].
>$$
>**Conclusion:** The normalized Laplacian $L_{\mathrm{sym}}$ has spectrum $\{0, 1/2, 3/2, 2\}$, its Fiedler vector $e_2$ isolates the cluster partition $\{1, 2\} \sqcup \{3, 4\}$, and the Rayleigh quotient on $E(0, L_{\mathrm{sym}})^\perp$ is bounded below by the algebraic connectivity $\lambda_2 = 1/2$.

>[!example]- Example: Quantitative Finance — Principal Component Factor Decomposition of an Asset Covariance Operator on $\mathbb{R}^3$
>Three financial assets have return covariance operator $\Sigma \in \mathcal{L}(\mathbb{R}^3)$ (in units of $(\%)^2$) given in the standard basis by
>$$
>\Sigma = \begin{pmatrix} 11 & 4 & 3 \\ 4 & 10 & 4 \\ 3 & 4 & 11 \end{pmatrix}.
>$$
>Decompose $\Sigma$ into orthogonal principal-component factors, compute the variance explained by each factor, and determine the minimum and maximum variance across all unit-norm portfolio weight vectors $\|w\| = 1$.
>
>**Step 1: Verify self-adjointness and compute the principal factors.**
>Because $\Sigma$ is real symmetric, $\Sigma$ is self-adjoint on $\mathbb{R}^3$. Testing the orthogonal basis vectors:
>- $e_1 = \frac{1}{\sqrt{3}}(1, 1, 1)$: $\Sigma e_1 = \frac{1}{\sqrt{3}}(18, 18, 18) = 18 e_1$, so $\lambda_1 = 18\,(\%)^2$ (parallel market factor).
>- $e_2 = \frac{1}{\sqrt{2}}(1, 0, -1)$: $\Sigma e_2 = \frac{1}{\sqrt{2}}(8, 0, -8) = 8 e_2$, so $\lambda_2 = 8\,(\%)^2$ (relative-value spread factor).
>- $e_3 = \frac{1}{\sqrt{6}}(1, -2, 1)$: $\Sigma e_3 = \frac{1}{\sqrt{6}}(6, -12, 6) = 6 e_3$, so $\lambda_3 = 6\,(\%)^2$ (curvature factor).
>
>Thus $(e_1, e_2, e_3)$ is an orthonormal eigenbasis of $\Sigma$, and by [[Proof of Orthogonal Direct-Sum Decomposition into Eigenspaces and Spectral Resolution|Orthogonal Direct-Sum Decomposition into Eigenspaces and Spectral Resolution]],
>$$
>\Sigma = 18 P_{E(18, \Sigma)} + 8 P_{E(8, \Sigma)} + 6 P_{E(6, \Sigma)}.
>$$
>
>**Step 2: Evaluate explained variance ratios and portfolio variances.**
>The total factor variance across all three orthogonal components is $\lambda_1 + \lambda_2 + \lambda_3 = 18 + 8 + 6 = 32\,(\%)^2$. Consequently, the first principal component $e_1$ explains $\frac{18}{32} = \frac{9}{16} = 56.25\%$ of total variance, $e_2$ explains $\frac{8}{32} = 25.00\%$, and $e_3$ explains $\frac{6}{32} = 18.75\%$. For any portfolio $w \in \mathbb{R}^3$, the return variance is $\sigma_p^2(w) = \langle \Sigma w, w \rangle = 18\langle w, e_1 \rangle^2 + 8\langle w, e_2 \rangle^2 + 6\langle w, e_3 \rangle^2$.
>- For the equal-weight portfolio $w_{\mathrm{eq}} = \left(\frac{1}{3}, \frac{1}{3}, \frac{1}{3}\right) = \frac{1}{\sqrt{3}} e_1$, $\sigma_p^2(w_{\mathrm{eq}}) = 18 \cdot \frac{1}{3} = 6\,(\%)^2$ (volatility $\sqrt{6}\% \approx 2.45\%$).
>- For the dollar-neutral spread portfolio $w_{\mathrm{sp}} = \left(\frac{1}{2}, 0, -\frac{1}{2}\right) = \frac{1}{\sqrt{2}} e_2$, $\sigma_p^2(w_{\mathrm{sp}}) = 8 \cdot \frac{1}{2} = 4\,(\%)^2$ (volatility $2\%$).
>
>**Step 3: Extremize variance over unit-norm portfolios.**
>For any unit-norm portfolio $\|w\| = 1$, the variance equals the Rayleigh quotient $R_\Sigma(w) = \langle \Sigma w, w \rangle$. By [[Proof of Rayleigh Quotient Bounds and Spectral Residual Localization|Rayleigh Quotient Bounds and Spectral Residual Localization]],
>$$
>6 \le \sigma_p^2(w) \le 18 \qquad \text{for all } w \in \mathbb{R}^3 \text{ with } \|w\| = 1,
>$$
>with minimum variance $6\,(\%)^2$ attained uniquely (up to sign) at $w = \pm e_3$ and maximum variance $18\,(\%)^2$ attained uniquely (up to sign) at $w = \pm e_1$.
>
>**Conclusion:** The covariance operator decomposes into three uncorrelated principal factors with variances $18, 8, 6\,(\%)^2$; the market factor captures $56.25\%$ of total variance, and unit-norm portfolio variance is bounded strictly between $6\,(\%)^2$ and $18\,(\%)^2$.
