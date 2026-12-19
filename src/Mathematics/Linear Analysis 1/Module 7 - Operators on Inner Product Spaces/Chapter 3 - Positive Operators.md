---
dg-publish: true
---
# Positive Operators
[[Chapter 1 - Self-Adjoint and Normal Operators|Self-adjoint operators]] serve as the operator-theoretic analogue of real numbers, and [[Chapter 2 - The Spectral Theorem|the Spectral Theorem]] establishes that every self-adjoint operator on a finite-dimensional inner product space admits an orthonormal basis of eigenvectors with real eigenvalues. Within the real vector space of self-adjoint operators, *positive operators* form the distinguished subclass analogous to the nonnegative real numbers $\mathbb{R}_{\ge 0}$. Just as nonnegative numbers govern lengths, variances, probabilities, and energies in scalar mathematics, positive operators govern quadratic energy forms, covariance structures, quantum density states, and metric geometry on inner product spaces.

Throughout this chapter, $\mathbb{F}$ denotes either $\mathbb{R}$ or $\mathbb{C}$ as a [[Chapter 1 - Formal Vector Fields|field]], and $V$ denotes a nonzero finite-dimensional [[Chapter 1 - Inner Products and Norms|inner product space]] over $\mathbb{F}$ with inner product $\langle \cdot, \cdot \rangle$ and induced norm $\|\cdot\|$. Building upon [[Chapter 1 - Polynomials and Factorization|polynomial factorization]], [[Chapter 1 - Invariant Subspaces|invariant subspaces]], [[Chapter 2 - Orthonormal Bases|orthonormal bases]], [[Chapter 3 - Orthogonal Complements and Minimization Problems|orthogonal complements]], [[Chapter 1 - Self-Adjoint and Normal Operators|self-adjoint operators]], and [[Chapter 2 - The Spectral Theorem|the Spectral Theorem]], this chapter develops the definition and equivalent characterizations of positive operators, the existence and uniqueness of the positive square root $\sqrt{T}$, the quadratic-form nullity criterion, the convex cone structure and Loewner partial order, commutativity of positive products, the orthogonal Jordan positive-part decomposition of self-adjoint operators, the Gram-matrix characterization, the classification of all inner products on $V$ via positive invertible operators, and positivity preservation under Moore–Penrose pseudoinversion.

---
# Definition and Equivalent Characterizations

### Positive Operators and Basic Examples
A [[Chapter 1 - Self-Adjoint and Normal Operators|self-adjoint operator]] $T \in \mathcal{L}(V)$ has real quadratic form $\langle Tv, v \rangle \in \mathbb{R}$ for every $v \in V$. Requiring this quadratic form to take only nonnegative values defines the class of positive operators:
$$
\begin{align}
& \textbf{Definition: Positive (Positive Semidefinite) Operator} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional inner product space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}. \\[2mm]
& \quad \text{An operator } T \in \mathcal{L}(V) \text{ is called \textit{positive} (or \textit{positive semidefinite}) if } T \text{ is self-adjoint and} \\[3.5mm]
& \qquad \qquad \langle Tv, v \rangle \ge 0 \\[3.5mm]
& \quad \text{for all } v \in V. \text{ The set of all positive operators on } V \text{ is denoted } \mathcal{S}_+(V).
\end{align}
$$

>[!danger]+ Intuition: Nonnegative Directional Curvature
>For any vector $v \in V$, the scalar $\langle Tv, v \rangle$ measures the component of $Tv$ along $v$. Positivity requires two conditions: $T$ must be symmetric with respect to the inner product ($T = T^*$), and $T$ must never reverse the direction of a vector into the opposite half-space ($\langle Tv, v \rangle \ge 0$). Geometrically, the quadratic form $v \mapsto \langle Tv, v \rangle$ curves upward or remains flat along every direction in $V$.

>[!info]+ Remark: Redundancy of Self-Adjointness Over $\mathbb{C}$
>When $\mathbb{F} = \mathbb{C}$, the condition $\langle Tv, v \rangle \ge 0$ for all $v \in V$ implies in particular that $\langle Tv, v \rangle \in \mathbb{R}$ for all $v \in V$, which automatically forces $T$ to be [[Chapter 1 - Self-Adjoint and Normal Operators|self-adjoint]]. When $\mathbb{F} = \mathbb{R}$, however, self-adjointness cannot be omitted from the definition: the $90^\circ$ rotation $R(x_1, x_2) := (-x_2, x_1)$ on $\mathbb{R}^2$ satisfies $\langle Rv, v \rangle = 0 \ge 0$ for every $v \in \mathbb{R}^2$, yet $R^* = -R \neq R$.

>[!warning]+ Warning: Terminology — "Positive" versus "Positive Semidefinite"
>Because positive operators correspond to nonnegative real numbers ($x \ge 0$) rather than strictly positive numbers ($x > 0$), a more literal name would be *nonnegative operators*. Operator theorists nevertheless consistently call these operators *positive operators*, and this chapter follows that convention. Many authors in matrix analysis and statistics instead use *positive semidefinite* for $\langle Tv, v \rangle \ge 0$ and reserve *positive definite* for the invertible case ($\langle Tv, v \rangle > 0$ for all $v \neq 0_V$).

##### Canonical Illustrations (Axler 7.35)
Three fundamental families illustrate positivity directly from the definition:
1. **Symmetric Matrix on $\mathbb{F}^2$:** Let $T \in \mathcal{L}(\mathbb{F}^2)$ have matrix $\mathcal{M}(T) = \begin{pmatrix} 2 & -1 \\ -1 & 1 \end{pmatrix}$ with respect to the standard orthonormal basis. Since $\mathcal{M}(T)^* = \mathcal{M}(T)$, $T$ is self-adjoint. For every $(w, z) \in \mathbb{F}^2$, completing the square yields
$$
\begin{gather}
\langle T(w, z), (w, z) \rangle = 2|w|^2 - 2\operatorname{Re}(w\overline{z}) + |z|^2 = |w - z|^2 + |w|^2 \ge 0, \tag{1}
\end{gather}
$$
so $T$ is a positive operator.
2. **Orthogonal Projections:** If $U \subseteq V$ is any subspace, the [[Chapter 3 - Orthogonal Complements and Minimization Problems|orthogonal projection]] $P_U \in \mathcal{L}(V)$ is self-adjoint and satisfies
$$
\begin{gather}
\langle P_U v, v \rangle = \langle P_U^2 v, v \rangle = \langle P_U v, P_U^* v \rangle = \|P_U v\|^2 \ge 0 \tag{2}
\end{gather}
$$
for all $v \in V$. Hence every orthogonal projection is positive.
3. **Irreducible Real Quadratic Expressions in a Self-Adjoint Operator:** If $T \in \mathcal{L}(V)$ is self-adjoint and $b, c \in \mathbb{R}$ satisfy $b^2 < 4c$, then $T^2 + bT + cI$ is self-adjoint and, by the [[Chapter 2 - The Spectral Theorem|completing-the-square bound]], satisfies
$$
\begin{gather}
\langle (T^2 + bT + cI)v, v \rangle \ge \left(\|Tv\| - \frac{|b|\|v\|}{2}\right)^2 + \left(c - \frac{b^2}{4}\right)\|v\|^2 \ge 0 \tag{3}
\end{gather}
$$
for all $v \in V$. Thus $T^2 + bT + cI$ is a positive operator (in fact, invertible).

>[!warning]+ Warning: Positive Matrix Entries Do Not Imply Positivity of the Operator (Axler Exercise 7C.4)
>Entrywise positivity of a symmetric matrix does not imply positivity of the corresponding operator. For any integer $n > 1$, there exists an $n \times n$ self-adjoint matrix $A = A^*$ whose entries are all strictly positive real numbers, yet the operator $T \in \mathcal{L}(\mathbb{F}^n)$ with matrix $A$ is not positive. For example, on $\mathbb{R}^2$, the symmetric matrix
>$$
>A = \begin{pmatrix} 1 & 2 \\ 2 & 1 \end{pmatrix}
>$$
>has strictly positive entries, but at $v = (1, -1)$ the quadratic form evaluates to $\langle Tv, v \rangle = 1 - 4 + 1 = -2 < 0$ (reflecting the negative eigenvalue $-1$).

### Square Roots and Equivalent Characterizations
Before stating the spectral and algebraic characterizations of positive operators, the notion of an operator square root is defined in full generality:
$$
\begin{align}
& \textbf{Definition: Square Root of a Linear Operator} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional inner product space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}\text{, and let } T \in \mathcal{L}(V). \\[2mm]
& \quad \text{An operator } R \in \mathcal{L}(V) \text{ is called a \textit{square root} of } T \text{ if} \\[3.5mm]
& \qquad \qquad R^2 = T.
\end{align}
$$

>[!danger]+ Intuition: Half-Step Composition
>A square root $R$ of $T$ is an operator whose twofold application reproduces $T$. Unlike the positive square root studied below, a general square root need not be self-adjoint or unique, and even non-self-adjoint nilpotent operators can possess square roots.

##### Canonical Illustration (Axler 7.37)
Define $T \in \mathcal{L}(\mathbb{F}^3)$ by $T(z_1, z_2, z_3) := (z_3, 0, 0)$. The shift operator $R \in \mathcal{L}(\mathbb{F}^3)$ defined by $R(z_1, z_2, z_3) := (z_2, z_3, 0)$ satisfies
$$
\begin{gather}
R^2(z_1, z_2, z_3) = R(z_2, z_3, 0) = (z_3, 0, 0) = T(z_1, z_2, z_3), \tag{4}
\end{gather}
$$
so $R$ is a square root of $T$ even though neither $T$ nor $R$ is self-adjoint.

Nonnegative numbers $z \in \mathbb{C}$ admit three classical characterizations: $z$ is real and $z \ge 0$; $z$ has a real square root; and $z = \overline{w}w$ for some $w \in \mathbb{C}$. Combined with the [[Proof of The Real Spectral Theorem|Real Spectral Theorem]] and the [[Proof of The Complex Spectral Theorem|Complex Spectral Theorem]], these scalar characterizations lift verbatim to operators on $V$:
$$
\begin{align}
& \textbf{Theorem: Equivalent Characterizations of Positive Operators} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional inner product space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}\text{, and let } T \in \mathcal{L}(V). \\[2mm]
& \quad \text{Then the following six statements are equivalent:} \\[3.5mm]
& \qquad \text{(a) } T \text{ is a positive operator.} \\[2mm]
& \qquad \text{(b) } T \text{ is self-adjoint and all eigenvalues of } T \text{ are nonnegative.} \\[2mm]
& \qquad \text{(c) With respect to some orthonormal basis of } V\text{, the matrix of } T \text{ is a diagonal matrix with only} \\[2mm]
& \qquad \quad \text{nonnegative numbers on the diagonal.} \\[2mm]
& \qquad \text{(d) } T \text{ has a positive square root.} \\[2mm]
& \qquad \text{(e) } T \text{ has a self-adjoint square root.} \\[2mm]
& \qquad \text{(f) } T = R^* R \text{ for some } R \in \mathcal{L}(V).
\end{align}
$$
(see [[Proof of Equivalent Characterizations of Positive Operators]])

>[!danger]+ Intuition: Spectral Nonnegativity and Cholesky Factorization
>In an orthonormal eigenbasis $(e_1, \dots, e_n)$ guaranteed by the [[Chapter 2 - The Spectral Theorem|Spectral Theorem]], $T$ acts as pure scaling by $\lambda_k$ along each coordinate $e_k$, so $\langle Tv, v \rangle = \sum_{k=1}^n \lambda_k |\langle v, e_k \rangle|^2$. This weighted sum is nonnegative for every $v \in V$ if and only if every eigenvalue $\lambda_k \ge 0$. Once every $\lambda_k \ge 0$, taking $\sqrt{\lambda_k}$ on each eigen-channel produces a positive square root $R$, while $T = R^* R$ expresses positivity as a sum-of-squares identity $\langle Tv, v \rangle = \|Rv\|^2 \ge 0$.

>[!info]+ Remark: Diagonal Entries Across All Orthonormal Bases (Axler Exercise 7C.5)
>Condition (c) asserts the existence of *some* orthonormal basis in which $\mathcal{M}(T)$ is diagonal with nonnegative diagonal entries. If $T \in \mathcal{L}(V)$ is already known to be self-adjoint, then $T$ is positive if and only if for *every* orthonormal basis $(e_1, \dots, e_n)$ of $V$, all diagonal entries $\langle Te_k, e_k \rangle$ of $\mathcal{M}(T, (e_1, \dots, e_n))$ are nonnegative.

---
# The Positive Square Root and Quadratic-Form Nullity

### Uniqueness and Properties of $\sqrt{T}$
Every nonnegative real number possesses a unique nonnegative square root, even though it has two real square roots when nonzero. The same uniqueness holds for positive operators:
$$
\begin{align}
& \textbf{Theorem: Uniqueness of the Positive Square Root} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional inner product space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}. \\[2mm]
& \quad \text{Every positive operator } T \in \mathcal{L}(V) \text{ has a unique positive square root, denoted } \sqrt{T}.
\end{align}
$$
(see [[Proof of Uniqueness of the Positive Square Root]])

>[!danger]+ Intuition: Eigenvalue Extraction on Each Eigenspace
>If $R$ is any positive square root of $T$, then every eigenvector $e_k$ of $R$ with eigenvalue $\mu_k \ge 0$ satisfies $Te_k = R^2 e_k = \mu_k^2 e_k$. Consequently, $R$ must act on every $\lambda$-eigenvector of $T$ as multiplication by the unique nonnegative scalar $\sqrt{\lambda}$. Because $V$ has a basis of eigenvectors of $T$ by the [[Chapter 2 - The Spectral Theorem|Spectral Theorem]], the action of $R$ on all of $V$ is uniquely fixed.

>[!warning]+ Warning: Non-Uniqueness of General and Self-Adjoint Square Roots (Axler Exercise 7C.19)
>Uniqueness holds exclusively for the *positive* square root $\sqrt{T}$. When $\dim V > 1$, a positive operator can admit infinitely many square roots and even infinitely many *self-adjoint* square roots. For example, on $\mathbb{F}^2$ with the standard orthonormal basis, the identity operator $I$ has $\sqrt{I} = I$ as its unique positive square root; yet for every $\theta \in \mathbb{R}$, the reflection operator $R_\theta \in \mathcal{L}(\mathbb{F}^2)$ with matrix
>$$
>\mathcal{M}(R_\theta) = \begin{pmatrix} \cos\theta & \sin\theta \\ \sin\theta & -\cos\theta \end{pmatrix}
>$$
>is self-adjoint and satisfies $R_\theta^2 = I$ (with eigenvalues $1$ and $-1$).

##### Canonical Illustration (Axler 7.41)
Define $S, T \in \mathcal{L}(\mathbb{R}^2)$ by $S(x, y) := (x, 2y)$ and $T(x, y) := (x + y, x + y)$, so that with respect to the standard orthonormal basis of $\mathbb{R}^2$,
$$
\begin{gather}
\mathcal{M}(S) = \begin{pmatrix} 1 & 0 \\ 0 & 2 \end{pmatrix}, \qquad \mathcal{M}(T) = \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}. \tag{5}
\end{gather}
$$
Both matrices are real symmetric, with $\langle S(x, y), (x, y) \rangle = x^2 + 2y^2 \ge 0$ and $\langle T(x, y), (x, y) \rangle = (x + y)^2 \ge 0$, so $S$ and $T$ are positive operators. The standard basis is already an orthonormal eigenbasis for $S$ with eigenvalues $1, 2$, whereas $\frac{1}{\sqrt{2}}(1, 1)$ and $\frac{1}{\sqrt{2}}(1, -1)$ form an orthonormal eigenbasis for $T$ with eigenvalues $2$ and $0$. Taking nonnegative square roots of the eigenvalues on the respective eigenbases yields
$$
\begin{gather}
\mathcal{M}(\sqrt{S}) = \begin{pmatrix} 1 & 0 \\ 0 & \sqrt{2} \end{pmatrix}, \qquad \mathcal{M}(\sqrt{T}) = \begin{pmatrix} 1/\sqrt{2} & 1/\sqrt{2} \\ 1/\sqrt{2} & 1/\sqrt{2} \end{pmatrix}. \tag{6}
\end{gather}
$$

Using [[Chapter 1 - Polynomials and Factorization|Lagrange polynomial interpolation]] on the distinct eigenvalues $\lambda_1, \dots, \lambda_m$ of $T$ together with the [[Chapter 2 - The Spectral Theorem|spectral resolution]] $T = \sum_{k=1}^m \lambda_k P_{E(\lambda_k, T)}$, $\sqrt{T}$ inherits a polynomial representation and preserves kernels, ranges, and invariant subspaces:
$$
\begin{align}
& \textbf{Corollary: Polynomial Representation and Kernel–Range Invariance of the Positive Square Root} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional inner product space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}\text{, and let } T \in \mathcal{L}(V) \text{ be a positive operator.} \\[2mm]
& \quad \text{Then:} \\[3.5mm]
& \qquad \text{(a) There exists a polynomial } p \in \mathcal{P}(\mathbb{R}) \text{ with real coefficients such that } \sqrt{T} = p(T). \\[2mm]
& \qquad \text{(b) } \operatorname{null} \sqrt{T} = \operatorname{null} T \text{ and } \operatorname{range} \sqrt{T} = \operatorname{range} T. \\[2mm]
& \qquad \text{(c) If } U \subseteq V \text{ is a subspace invariant under } T\text{, then } T|_U \in \mathcal{L}(U) \text{ is a positive operator on } U \\[2mm]
& \qquad \quad \text{and } \sqrt{T|_U} = (\sqrt{T})|_U.
\end{align}
$$
(see [[Proof of Polynomial Representation and Kernel-Range Invariance of the Positive Square Root]])

>[!danger]+ Intuition: Functional Calculus and Commutation Inheritance
>Because $\sqrt{T} = \sum_{k=1}^m \sqrt{\lambda_k} P_{E(\lambda_k, T)}$ shares the exact same eigenspace projections as $T$, interpolating $\lambda_k \mapsto \sqrt{\lambda_k}$ by a real polynomial $p$ turns $\sqrt{T}$ into $p(T)$. Consequently, any operator commuting with $T$ automatically commutes with $\sqrt{T}$, and every $T$-invariant subspace $U$ is automatically $\sqrt{T}$-invariant. Moreover, $\sqrt{\lambda_k} = 0$ if and only if $\lambda_k = 0$, so $T$ and $\sqrt{T}$ share the same zero-eigenspace ($\operatorname{null} T$) and active range ($(\operatorname{null} T)^\perp = \operatorname{range} T$).

### Quadratic-Form Nullity Criterion
For an arbitrary self-adjoint operator (such as $\begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$), the quadratic form $\langle Tv, v \rangle$ can vanish at nonzero vectors $v$ that are not in $\operatorname{null} T$ (for example, $v = (1, 1)$). For a *positive* operator, however, vanishing of $\langle Tv, v \rangle$ forces $Tv = 0_V$:
$$
\begin{align}
& \textbf{Proposition: Quadratic-Form Nullity Criterion for Positive Operators} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional inner product space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}. \\[3.5mm]
& \qquad \text{(a) If } T \in \mathcal{L}(V) \text{ is a positive operator and } v \in V \text{ satisfies } \langle Tv, v \rangle = 0\text{, then } Tv = 0_V. \\[2mm]
& \qquad \text{(b) If } S, T \in \mathcal{L}(V) \text{ are positive operators, then } \operatorname{null}(S + T) = \operatorname{null} S \cap \operatorname{null} T. \\[2mm]
& \qquad \text{(c) If both } T \in \mathcal{L}(V) \text{ and } -T \text{ are positive operators, then } T = 0.
\end{align}
$$
(see [[Proof of Quadratic-Form Nullity Criterion for Positive Operators]])

>[!danger]+ Intuition: Energy Norm Vanishing Forces Zero Action
>Writing $T = (\sqrt{T})^2$ transforms $\langle Tv, v \rangle = 0$ into $\|\sqrt{T}v\|^2 = 0$, which forces $\sqrt{T}v = 0_V$ and hence $Tv = \sqrt{T}(\sqrt{T}v) = 0_V$. Similarly, if $(S + T)v = 0_V$, then $\langle Sv, v \rangle + \langle Tv, v \rangle = 0$ forces both nonnegative terms to vanish individually, placing $v$ in both $\operatorname{null} S$ and $\operatorname{null} T$.

---
# Cone Geometry, Loewner Order, and Algebraic Structure

### Convex Cone Structure, Loewner Partial Order, and Spectral Bounds
Because positivity is defined by linear self-adjointness and nonnegativity of the quadratic forms $\langle Tv, v \rangle \ge 0$, the set $\mathcal{S}_+(V)$ of positive operators is closed under addition and nonnegative scalar multiplication, forming a *convex cone* inside the real vector space of self-adjoint operators on $V$. This cone induces a natural partial order on self-adjoint operators, known as the **Loewner partial order**: for self-adjoint operators $S, T \in \mathcal{L}(V)$, write
$$
\begin{gather}
S \preceq T \quad (\text{equivalently, } T \succeq S) \qquad \iff \qquad T - S \text{ is a positive operator.} \tag{7}
\end{gather}
$$
In particular, $T \succeq 0$ means $T \in \mathcal{S}_+(V)$. The cone $\mathcal{S}_+(V)$ is also preserved under congruence transformations $T \mapsto A^* T A$ and characterizes spectral bounds in terms of scalar multiples of the identity:
$$
\begin{align}
& \textbf{Proposition: Convex Cone Structure, Congruence Invariance, and Spectral Ordering of Positive Operators} \\[5mm]
& \quad \text{Let } V \text{ and } W \text{ be finite-dimensional inner product spaces over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}. \\[3.5mm]
& \qquad \text{(a) } (\textit{Convex Cone and Invertibility Preservation}) \text{ If } S, T \in \mathcal{S}_+(V) \text{ and } a, b \in [0, \infty)\text{, then } aS + bT \in \mathcal{S}_+(V). \\[2mm]
& \qquad \quad \text{Moreover, if } S \in \mathcal{S}_+(V) \text{ is invertible and } T \in \mathcal{S}_+(V)\text{, then } S + T \text{ is invertible and positive.} \\[2mm]
& \qquad \text{(b) } (\textit{Loewner Partial Order}) \text{ The relation } \preceq \text{ is a partial order on the set of self-adjoint operators in } \mathcal{L}(V)\text{:} \\[2mm]
& \qquad \quad \text{it is reflexive } (T \preceq T)\text{, antisymmetric } (S \preceq T \text{ and } T \preceq S \implies S = T)\text{, and transitive } (R \preceq S \text{ and } S \preceq T \implies R \preceq T). \\[2mm]
& \qquad \text{(c) } (\textit{Congruence Invariance}) \text{ If } T \in \mathcal{S}_+(V) \text{ and } A \in \mathcal{L}(W, V)\text{, then } A^* T A \in \mathcal{S}_+(W). \\[2mm]
& \qquad \quad \text{In particular, for self-adjoint } S, T \in \mathcal{L}(V)\text{, } S \preceq T \text{ implies } A^* S A \preceq A^* T A. \\[2mm]
& \qquad \text{(d) } (\textit{Spectral Ordering}) \text{ If } T \in \mathcal{L}(V) \text{ is self-adjoint and } \alpha \in \mathbb{R}\text{, then } \alpha I \preceq T \text{ if and only if } \alpha \le \lambda \\[2mm]
& \qquad \quad \text{for every eigenvalue } \lambda \text{ of } T\text{, and } T \preceq \alpha I \text{ if and only if } \lambda \le \alpha \text{ for every eigenvalue } \lambda \text{ of } T.
\end{align}
$$
(see [[Proof of Convex Cone Structure, Congruence Invariance, and Spectral Ordering of Positive Operators]])

>[!danger]+ Intuition: Pointed Convex Cone and Monotone Quadratic Forms
>In the space of self-adjoint operators, $\mathcal{S}_+(V)$ behaves like the nonnegative orthant $[0, \infty)^n$: it is closed under positive scaling and addition, and it contains no entire line because $T \in \mathcal{S}_+(V)$ and $-T \in \mathcal{S}_+(V)$ force $T = 0$ (antisymmetry of the Loewner order). Congruence $T \mapsto A^* T A$ preserves positivity because $\langle A^* T A w, w \rangle = \langle T(Aw), Aw \rangle \ge 0$, pulling back the quadratic form of $T$ along $A$. Finally, $S \preceq T$ means $\langle Sv, v \rangle \le \langle Tv, v \rangle$ for all $v \in V$, which compares the [[Chapter 2 - The Spectral Theorem|Rayleigh quotients]] of $S$ and $T$ across every direction.

```easy-tikz
title $\text{Cone of Positive Operators and Loewner Order } (\mathcal{S}_+(V))$
show x from -0.2 to 7.2 and y from 0.0 to 4.8
no axes
equal scale
size 12 x 8
draw a segment from (0.8, 0.8) to (6.2, 3.8) in teal, very thick
draw a segment from (0.8, 0.8) to (5.4, 0.3) in teal, very thick
draw a segment from (2.6, 1.45) to (6.1, 3.4) in orange, dashed
draw a segment from (2.6, 1.45) to (5.6, 1.12) in orange, dashed
draw an arrow from (2.6, 1.45) to (4.35, 2.03) in purple, very thick
mark (0.8, 0.8), in black, large
mark (2.6, 1.45), in orange, large
mark (4.4, 2.05), in purple, large
write "$0$" at (0.65, 0.65) in black, left
write "$\\mathcal{S}_+(V)$" at (5.8, 2.1) in teal, right
write "$S \\succ 0$" at (2.55, 1.25) in orange, below
write "$S + \\mathcal{S}_+(V)$" at (5.6, 0.9) in orange, right
write "$T$" at (4.6, 1.95) in purple
write "$T - S \\succeq 0$" at (4.25, 1.8) in purple, below
write "$S \\preceq T \\iff T - S \\in \\mathcal{S}_+(V)$" at (3.5, 4.2) in teal
```

### Commutativity of Positive Products and Powers
Unlike the sum $S + T$ of two positive operators, the product $ST$ of two positive operators need not even be self-adjoint, because $(ST)^* = T^* S^* = TS$. Consequently, positivity of $ST$ is equivalent to commutativity:
$$
\begin{align}
& \textbf{Proposition: Commutativity Criterion for Positive Products and Positive Powers} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional inner product space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}\text{, and let } S, T \in \mathcal{S}_+(V). \\[3.5mm]
& \qquad \text{(a) The product } ST \text{ is a positive operator if and only if } ST = TS. \\[2mm]
& \qquad \text{(b) For every positive integer } k \in \mathbb{Z}_{>0}\text{, } T^k \text{ is a positive operator.}
\end{align}
$$
(see [[Proof of Commutativity Criterion for Positive Products and Positive Powers]])

>[!danger]+ Intuition: Simultaneous Diagonalization of Commuting Positive Operators
>If $ST$ is positive, it is self-adjoint, so $ST = (ST)^* = T^* S^* = TS$. Conversely, when $ST = TS$, [[Proof of Simultaneous Orthonormal Diagonalization of Commuting Families|simultaneous orthonormal diagonalization of commuting families]] yields a single orthonormal basis of joint eigenvectors of $S$ and $T$; in that basis, $\mathcal{M}(ST)$ is diagonal with products of nonnegative eigenvalues on the diagonal, so $ST$ is positive by the [[Proof of Equivalent Characterizations of Positive Operators|equivalent characterizations of positive operators]].

### Orthogonal Positive-Part Splitting of Self-Adjoint Operators
Every real number $x \in \mathbb{R}$ decomposes uniquely into its positive and negative parts $x = x_+ - x_-$ with $x_+ = \max(x, 0) \ge 0$, $x_- = \max(-x, 0) \ge 0$, $x_+ x_- = 0$, and $|x| = x_+ + x_-$. Applying this scalar splitting eigenvalue by eigenvalue via the [[Chapter 2 - The Spectral Theorem|spectral resolution]] decomposes every self-adjoint operator into two orthogonal positive operators:
$$
\begin{align}
& \textbf{Proposition: Orthogonal Decomposition of a Self-Adjoint Operator into Positive Parts} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional inner product space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}\text{, and let } T \in \mathcal{L}(V) \text{ be self-adjoint.} \\[2mm]
& \quad \text{Then there exist unique positive operators } A, B \in \mathcal{S}_+(V) \text{ such that} \\[3.5mm]
& \qquad \qquad T = A - B, \qquad \sqrt{T^* T} = A + B, \qquad \text{and} \qquad AB = BA = 0.
\end{align}
$$
(see [[Proof of Orthogonal Decomposition of a Self-Adjoint Operator into Positive Parts]])

>[!danger]+ Intuition: Jordan Splitting Across Spectral Half-Lines
>Grouping the nonnegative eigenvalues of $T$ into $A := \sum_{\lambda > 0} \lambda P_{E(\lambda, T)}$ and the magnitudes of the negative eigenvalues into $B := \sum_{\lambda < 0} |\lambda| P_{E(\lambda, T)}$ isolates the upward-curving and downward-curving subspaces of $T$ onto mutually orthogonal ranges. Because $\operatorname{range} A \perp \operatorname{range} B$, their compositions $AB$ and $BA$ vanish identically, while their sum $A + B = \sum_{\lambda \neq 0} |\lambda| P_{E(\lambda, T)}$ equals the operator modulus $\sqrt{T^*T} = \sqrt{T^2}$.

```easy-tikz
title $\text{Jordan Splitting of a Self-Adjoint Operator}$
show x from -1.8 to 7.0 and y from -2.7 to 3.8
no axes
equal scale
size 12 x 8
draw a line from (-1.2, 0.0) to (5.6, 0.0) in teal, dashed
draw a line from (0.0, -2.5) to (0.0, 2.9) in orange, dashed
draw a segment from (0.28, 0.0) to (0.28, 0.28) in gray, thin
draw a segment from (0.28, 0.28) to (0.0, 0.28) in gray, thin
draw a segment from (1.6, 0.0) to (1.6, 1.5) in gray, dashed
draw a segment from (0.0, 1.5) to (1.6, 1.5) in gray, dashed
draw a segment from (3.8, 0.0) to (3.8, -2.0) in purple, dashed
draw a segment from (0.0, -2.0) to (3.8, -2.0) in purple, dashed
draw a segment from (3.8, 0.0) to (3.8, 2.0) in brown, dashed
draw a segment from (0.0, 2.0) to (3.8, 2.0) in brown, dashed
draw an arrow from (0.0, 0.0) to (1.6, 1.5) in green, very thick
draw an arrow from (0.0, 0.0) to (3.8, 0.0) in teal, very thick
draw an arrow from (0.0, 0.0) to (0.0, 2.0) in orange, very thick
draw an arrow from (0.0, 0.0) to (0.0, -2.0) in red, very thick
draw an arrow from (0.0, 0.0) to (3.8, -2.0) in purple, very thick
draw an arrow from (0.0, 0.0) to (3.8, 2.0) in brown, very thick
mark (1.6, 1.5), in green, large
mark (3.8, 0.0), in teal, large
mark (0.0, 2.0), in orange, large
mark (0.0, -2.0), in red, large
mark (3.8, -2.0), in purple, large
mark (3.8, 2.0), in brown, large
write "$V_+ = \\bigoplus_{\\lambda > 0} E(\\lambda, T)$" at (4.05, 0.35) in teal, right, small
write "$V_- = \\bigoplus_{\\lambda < 0} E(\\lambda, T)$" at (0.0, 3.1) in orange, above
write "$v$" at (1.6, 1.6) in green, above
write "$Av$" at (2.7, -0.15) in teal, below
write "$Bv$" at (-0.18, 1.85) in orange, left
write "$-Bv$" at (-0.18, -1.85) in red, left
write "$Tv = Av - Bv$" at (4.0, -2.0) in purple, right
write "$\\sqrt{T^*T}v = Av + Bv$" at (3.8, 2.25) in brown, above
```

---
# Gram Matrices, Induced Inner Products, and Pseudoinverses

### Gram-Matrix Characterization of Positive Operators
With respect to an orthonormal basis $(e_1, \dots, e_n)$ of $V$, the $(j, k)$-entry of the matrix $\mathcal{M}(T, (e_1, \dots, e_n))$ is given by [[Chapter 1 - Self-Adjoint and Normal Operators|the inner product]] $\langle Te_k, e_j \rangle$. A matrix of pairwise inner products $(\langle v_k, v_j \rangle)_{j,k=1}^n$ of a list of vectors $(v_1, \dots, v_n)$ in $V$ is called a *Gram matrix*. Positive operators are characterized precisely by the property that their matrix in an orthonormal basis is a Gram matrix:
$$
\begin{align}
& \textbf{Theorem: Gram-Matrix Characterization of Positive Operators} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional inner product space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}\text{, let } T \in \mathcal{L}(V)\text{, and let } (e_1, \dots, e_n) \\[2mm]
& \quad \text{be an orthonormal basis of } V. \text{ Then } T \text{ is a positive operator if and only if there exist vectors} \\[2mm]
& \quad v_1, \dots, v_n \in V \text{ such that} \\[3.5mm]
& \qquad \qquad \langle T e_k, e_j \rangle = \langle v_k, v_j \rangle \qquad \text{for all } j, k \in \{1, \dots, n\}.
\end{align}
$$
(see [[Proof of Gram-Matrix Characterization of Positive Operators]])

>[!danger]+ Intuition: Feature-Vector Realization of Matrix Entries
>When $T$ is positive, setting $v_k := \sqrt{T} e_k$ gives $\langle v_k, v_j \rangle = \langle \sqrt{T} e_k, \sqrt{T} e_j \rangle = \langle T e_k, e_j \rangle$. Conversely, given any vectors $v_1, \dots, v_n \in V$ realizing the matrix entries of $T$, defining $R \in \mathcal{L}(V)$ by $Re_k := v_k$ yields $\langle R^* R e_k, e_j \rangle = \langle v_k, v_j \rangle = \langle Te_k, e_j \rangle$, so $T = R^* R$ is positive by the [[Proof of Equivalent Characterizations of Positive Operators|equivalent characterizations of positive operators]].

### Characterization of Inner Products via Positive Invertible Operators
Any invertible positive operator $T \in \mathcal{L}(V)$ bends the ambient inner product $\langle \cdot, \cdot \rangle$ into a new inner product $\langle u, v \rangle_T := \langle Tu, v \rangle$. Conversely, every possible inner product on $V$ arises in this exact way from a unique invertible positive operator:
$$
\begin{align}
& \textbf{Theorem: Characterization of Inner Products via Positive Invertible Operators} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional inner product space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\} \text{ with inner product } \langle \cdot, \cdot \rangle. \\[3.5mm]
& \qquad \text{(a) For } T \in \mathcal{L}(V)\text{, define } \langle u, v \rangle_T := \langle Tu, v \rangle \text{ for all } u, v \in V. \text{ Then } \langle \cdot, \cdot \rangle_T \text{ is an inner product} \\[2mm]
& \qquad \quad \text{on } V \text{ if and only if } T \text{ is an invertible positive operator (with respect to } \langle \cdot, \cdot \rangle\text{).} \\[2mm]
& \qquad \text{(b) Every inner product } \langle \cdot, \cdot \rangle' \text{ on } V \text{ is of the form } \langle \cdot, \cdot \rangle' = \langle \cdot, \cdot \rangle_T \text{ for a unique invertible} \\[2mm]
& \qquad \quad \text{positive operator } T \in \mathcal{L}(V).
\end{align}
$$
(see [[Proof of Characterization of Inner Products via Positive Invertible Operators]])

>[!danger]+ Intuition: Metric Tensor Representation
>In $\langle u, v \rangle_T = \langle Tu, v \rangle$, self-adjointness of $T$ supplies conjugate symmetry, nonnegativity $\langle Tu, u \rangle \ge 0$ supplies positive semidefiniteness, and invertibility of $T$ (combined with the [[Proof of Quadratic-Form Nullity Criterion for Positive Operators|Quadratic-Form Nullity Criterion for Positive Operators]]) ensures definiteness ($\langle Tu, u \rangle = 0 \implies Tu = 0_V \implies u = 0_V$). Conversely, by the [[Chapter 1 - Self-Adjoint and Normal Operators|Riesz representation theorem]], any inner product $\langle \cdot, \cdot \rangle'$ on $V$ pairs linearly in the first slot against the ambient inner product via a unique operator $T$, which is forced to be positive and invertible.

### Positivity Preservation under Pseudoinversion
Recall that the [[Chapter 3 - Orthogonal Complements and Minimization Problems|Moore–Penrose pseudoinverse]] $T^\dagger \in \mathcal{L}(V)$ of a self-adjoint operator $T$ [[Chapter 2 - The Spectral Theorem|inverts every nonzero eigenvalue]] $\lambda \mapsto \lambda^{-1}$ on $E(\lambda, T)$ while vanishing on $\operatorname{null} T = E(0, T)$. Because inverting a positive number preserves positivity, positivity is preserved in both directions under pseudoinversion:
$$
\begin{align}
& \textbf{Proposition: Positivity Preservation under Pseudoinversion} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional inner product space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}\text{, and let } T \in \mathcal{L}(V). \\[2mm]
& \quad \text{Then } T \text{ is a positive operator if and only if its Moore–Penrose pseudoinverse } T^\dagger \text{ is a positive operator.}
\end{align}
$$
(see [[Proof of Positivity Preservation under Pseudoinversion]])

>[!danger]+ Intuition: Reciprocal Eigenvalues on Active Channels
>Under the [[Chapter 2 - The Spectral Theorem|spectral formula]] $T^\dagger = \sum_{\lambda \neq 0} \lambda^{-1} P_{E(\lambda, T)}$, $T^\dagger$ shares the exact same orthogonal eigenspace projections as $T$ when $T$ is self-adjoint, replacing each nonzero eigenvalue $\lambda$ with $\lambda^{-1}$ and keeping $0$ fixed. Because $\lambda > 0 \iff \lambda^{-1} > 0$, all eigenvalues of $T^\dagger$ are nonnegative if and only if all eigenvalues of $T$ are nonnegative.

---
# Applications of Positive Operators

>[!question]+ Application: Positive Operators Across Physics, Statistics, Control, and Finance
>Positive operators form the structural core of quadratic energy functionals in continuum mechanics, quantum density matrices and fidelity metrics in quantum information science, covariance kernels and Mahalanobis metrics in geostatistics, Lyapunov stability certificates in control theory, and positive-semidefinite covariance repair in quantitative finance.

>[!example]- Example: Continuum Mechanics — Elastic Strain-Energy Stiffness Tensor on $\mathbb{R}^3$
>An anisotropic elastic solid in principal-strain space $\mathbb{R}^3$ has stiffness operator $C \in \mathcal{L}(\mathbb{R}^3)$ whose matrix with respect to the standard orthonormal basis is
>$$
>C = \begin{pmatrix} 10 & -6 & 0 \\ -6 & 10 & 0 \\ 0 & 0 & 9 \end{pmatrix}.
>$$
>Verify that $C$ is a positive invertible operator, establish its Loewner spectral bounds, compute its unique positive square root $\sqrt{C}$, and verify the identity $\langle C\varepsilon, \varepsilon \rangle = \|\sqrt{C}\varepsilon\|^2$ for the strain vector $\varepsilon = (2, 0, 1)$.
>
>**Step 1: Verify self-adjointness and compute eigenvalues and orthonormal eigenvectors.**
>Because $C$ is real symmetric, $C$ is self-adjoint on $\mathbb{R}^3$. Evaluating $C$ on the orthogonal vectors $v_1 = (1, 1, 0)$, $v_2 = (1, -1, 0)$, and $v_3 = (0, 0, 1)$ gives:
>- $Cv_1 = (10 - 6, -6 + 10, 0) = (4, 4, 0) = 4v_1$, yielding $\lambda_1 = 4$ and $e_1 = \frac{1}{\sqrt{2}}(1, 1, 0)$.
>- $Cv_2 = (10 + 6, -6 - 10, 0) = (16, -16, 0) = 16v_2$, yielding $\lambda_2 = 16$ and $e_2 = \frac{1}{\sqrt{2}}(1, -1, 0)$.
>- $Cv_3 = (0, 0, 9) = 9v_3$, yielding $\lambda_3 = 9$ and $e_3 = (0, 0, 1)$.
>
>All three eigenvalues $4, 9, 16$ are strictly positive. By the [[Proof of Equivalent Characterizations of Positive Operators|equivalent characterizations of positive operators]], $C$ is a positive operator, and because $0$ is not an eigenvalue, $C$ is invertible.
>
>**Step 2: Establish Loewner spectral bounds.**
>Since every eigenvalue $\lambda$ of $C$ satisfies $4 \le \lambda \le 16$, [[Proof of Convex Cone Structure, Congruence Invariance, and Spectral Ordering of Positive Operators|Convex Cone Structure, Congruence Invariance, and Spectral Ordering of Positive Operators]] (part (d)) gives the Loewner bounds
>$$
>4I \preceq C \preceq 16I,
>$$
>meaning the elastic strain energy $W(\varepsilon) = \frac{1}{2}\langle C\varepsilon, \varepsilon \rangle$ satisfies $2\|\varepsilon\|^2 \le W(\varepsilon) \le 8\|\varepsilon\|^2$ for every strain vector $\varepsilon \in \mathbb{R}^3$.
>
>**Step 3: Compute $\sqrt{C}$ and evaluate strain energy at $\varepsilon = (2, 0, 1)$.**
>By [[Proof of Uniqueness of the Positive Square Root|Uniqueness of the Positive Square Root]], $\sqrt{C}$ shares the orthonormal eigenbasis $(e_1, e_2, e_3)$ with eigenvalues $\sqrt{4} = 2$, $\sqrt{16} = 4$, and $\sqrt{9} = 3$. Expanding $\sqrt{C} = 2P_{E(4, C)} + 4P_{E(16, C)} + 3P_{E(9, C)}$ in the standard basis (noting $P_{E(4, C)} = \frac{1}{2}\begin{pmatrix} 1 & 1 & 0 \\ 1 & 1 & 0 \\ 0 & 0 & 0 \end{pmatrix}$ and $P_{E(16, C)} = \frac{1}{2}\begin{pmatrix} 1 & -1 & 0 \\ -1 & 1 & 0 \\ 0 & 0 & 0 \end{pmatrix}$) yields
>$$
>\sqrt{C} = \begin{pmatrix} 3 & -1 & 0 \\ -1 & 3 & 0 \\ 0 & 0 & 3 \end{pmatrix}.
>$$
>Direct multiplication confirms $(\sqrt{C})^2 = C$, and $\sqrt{C}$ is positive since its eigenvalues $2, 3, 4$ are positive. At $\varepsilon = (2, 0, 1)$:
>- $C\varepsilon = (20, -12, 9)$, so $\langle C\varepsilon, \varepsilon \rangle = 20(2) + (-12)(0) + 9(1) = 49$.
>- $\sqrt{C}\varepsilon = (6, -2, 3)$, so $\|\sqrt{C}\varepsilon\|^2 = 6^2 + (-2)^2 + 3^2 = 36 + 4 + 9 = 49$.
>
>**Conclusion:** The stiffness operator $C$ is positive and invertible with $4I \preceq C \preceq 16I$, its unique positive square root is $\sqrt{C} = \begin{pmatrix} 3 & -1 & 0 \\ -1 & 3 & 0 \\ 0 & 0 & 3 \end{pmatrix}$, and the strain energy at $\varepsilon = (2, 0, 1)$ is $W(\varepsilon) = \frac{49}{2} = 24.5$.

>[!example]- Example: Quantum Information Science — Density Operator and Fidelity Square Root on $\mathbb{C}^2$
>In quantum information theory, a mixed qubit state is represented by a positive operator $\rho \in \mathcal{L}(\mathbb{C}^2)$ whose eigenvalues sum to $1$. Consider two qubit density operators on $\mathbb{C}^2$ (with the standard complex inner product) given by
>$$
>\rho = \frac{1}{50}\begin{pmatrix} 25 & -7i \\ 7i & 25 \end{pmatrix}, \qquad \sigma = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}.
>$$
>Verify that $\rho$ and $\sigma$ are positive, compute $\sqrt{\rho}$, check whether $\rho \sigma$ is positive, and compute the quantum fidelity operator $M := \sqrt{\rho}\,\sigma\,\sqrt{\rho}$ and its positive square root $\sqrt{M}$.
>
>**Step 1: Verify positivity of $\rho$ and $\sigma$, and compute $\sqrt{\rho}$.**
>Both $\rho$ and $\sigma$ equal their conjugate transposes ($\rho^* = \rho$, $\sigma^* = \sigma$), so both are self-adjoint. For $\sigma$, the standard basis vectors $(1, 0)$ and $(0, 1)$ are eigenvectors with eigenvalues $1$ and $0$, so $\sigma$ is positive. For $\rho$, test the orthonormal vectors $e_1 = \frac{1}{\sqrt{2}}(1, i)$ and $e_2 = \frac{1}{\sqrt{2}}(1, -i)$:
>- $\rho e_1 = \frac{1}{50\sqrt{2}}(25 - 7i^2, 7i + 25i) = \frac{1}{50\sqrt{2}}(32, 32i) = \frac{16}{25} e_1$.
>- $\rho e_2 = \frac{1}{50\sqrt{2}}(25 + 7i^2, 7i - 25i) = \frac{1}{50\sqrt{2}}(18, -18i) = \frac{9}{25} e_2$.
>
>Because the eigenvalues $\frac{16}{25}$ and $\frac{9}{25}$ are nonnegative (and sum to $1$), $\rho$ is a valid density operator by the [[Proof of Equivalent Characterizations of Positive Operators|equivalent characterizations of positive operators]]. By [[Proof of Uniqueness of the Positive Square Root|Uniqueness of the Positive Square Root]], $\sqrt{\rho}$ has eigenvalues $\sqrt{16/25} = \frac{4}{5}$ on $e_1$ and $\sqrt{9/25} = \frac{3}{5}$ on $e_2$. Using the projections $P_{\operatorname{span}(e_1)} = \frac{1}{2}\begin{pmatrix} 1 & -i \\ i & 1 \end{pmatrix}$ and $P_{\operatorname{span}(e_2)} = \frac{1}{2}\begin{pmatrix} 1 & i \\ -i & 1 \end{pmatrix}$,
>$$
>\sqrt{\rho} = \frac{4}{5} P_{\operatorname{span}(e_1)} + \frac{3}{5} P_{\operatorname{span}(e_2)} = \frac{1}{10}\begin{pmatrix} 7 & -i \\ i & 7 \end{pmatrix}.
>$$
>Direct multiplication verifies $(\sqrt{\rho})^2 = \frac{1}{100}\begin{pmatrix} 50 & -14i \\ 14i & 50 \end{pmatrix} = \rho$.
>
>**Step 2: Test positivity of the product $\rho\sigma$.**
>Direct matrix multiplication yields
>$$
>\rho\sigma = \frac{1}{50}\begin{pmatrix} 25 & 0 \\ 7i & 0 \end{pmatrix} \neq \frac{1}{50}\begin{pmatrix} 25 & -7i \\ 0 & 0 \end{pmatrix} = \sigma\rho.
>$$
>Because $\rho$ and $\sigma$ do not commute, the [[Proof of Commutativity Criterion for Positive Products and Positive Powers|Commutativity Criterion for Positive Products and Positive Powers]] implies that $\rho\sigma$ is not a positive operator (indeed, it is not even self-adjoint).
>
>**Step 3: Construct $M = \sqrt{\rho}\,\sigma\,\sqrt{\rho}$ and $\sqrt{M}$.**
>By [[Proof of Convex Cone Structure, Congruence Invariance, and Spectral Ordering of Positive Operators|Convex Cone Structure, Congruence Invariance, and Spectral Ordering of Positive Operators]] (part (c)), $M = (\sqrt{\rho})^*\sigma\sqrt{\rho} = \sqrt{\rho}\,\sigma\,\sqrt{\rho}$ is guaranteed to be positive. Computing $M$ explicitly:
>$$
>M = \frac{1}{100}\begin{pmatrix} 7 & -i \\ i & 7 \end{pmatrix}\begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}\begin{pmatrix} 7 & -i \\ i & 7 \end{pmatrix} = \frac{1}{100}\begin{pmatrix} 49 & -7i \\ 7i & 1 \end{pmatrix}.
>$$
>Setting the unit vector $u := \frac{1}{\sqrt{50}}(7, i)$, one verifies $M = \frac{1}{2} P_{\operatorname{span}(u)}$: indeed, $Mu = \frac{1}{2}u$ and $M(-i, 7) = (0, 0)$. Hence the eigenvalues of $M$ are $\frac{1}{2}$ and $0$, and its unique positive square root is
>$$
>\sqrt{M} = \frac{1}{\sqrt{2}} P_{\operatorname{span}(u)} = \frac{1}{50\sqrt{2}}\begin{pmatrix} 49 & -7i \\ 7i & 1 \end{pmatrix}.
>$$
>The sum of the eigenvalues of $\sqrt{M}$ is $\frac{1}{\sqrt{2}} + 0 = \frac{1}{\sqrt{2}}$, yielding the quantum fidelity $F(\rho, \sigma) = \left(\frac{1}{\sqrt{2}}\right)^2 = \frac{1}{2}$.
>
>**Conclusion:** Although $\rho\sigma$ fails to be positive due to non-commutativity, congruence invariance guarantees that $M = \sqrt{\rho}\,\sigma\,\sqrt{\rho}$ is positive with eigenvalues $\{1/2, 0\}$, giving $\sqrt{M} = \frac{1}{\sqrt{2}}P_{\operatorname{span}(u)}$ and quantum fidelity $F(\rho, \sigma) = \frac{1}{2}$.

>[!example]- Example: Statistics / Geostatistics — Gram-Matrix Realization of a Spatial Covariance Kernel on $\mathbb{R}^3$
>In geostatistics, three monitoring stations at coordinates $x_1 = 0, x_2 = 1, x_3 = 2$ along a linear transect are modeled with an exponential spatial covariance kernel $K(x_j, x_k) = (1/2)^{|j-k|}$. The resulting covariance operator $C \in \mathcal{L}(\mathbb{R}^3)$ has matrix
>$$
>C = \begin{pmatrix} 1 & 1/2 & 1/4 \\ 1/2 & 1 & 1/2 \\ 1/4 & 1/2 & 1 \end{pmatrix}
>$$
>with respect to the standard orthonormal basis $(e_1, e_2, e_3)$ of $\mathbb{R}^3$. Prove that $C$ is a positive invertible operator by constructing an explicit Gram-matrix realization, and evaluate the variance of the spatial contrast $a = (1, -2, 1)$.
>
>**Step 1: Construct vectors $v_1, v_2, v_3 \in \mathbb{R}^3$ satisfying $\langle v_k, v_j \rangle = \langle C e_k, e_j \rangle$.**
>Seek upper-triangular feature vectors $v_1 = (a_{11}, 0, 0)$, $v_2 = (a_{12}, a_{22}, 0)$, and $v_3 = (a_{13}, a_{23}, a_{33})$ in $\mathbb{R}^3$:
>- From $\langle v_1, v_1 \rangle = 1$, choose $v_1 = (1, 0, 0)$.
>- From $\langle v_2, v_1 \rangle = \frac{1}{2}$ and $\langle v_2, v_2 \rangle = 1$, set $a_{12} = \frac{1}{2}$ and $a_{22} = \sqrt{1 - \frac{1}{4}} = \frac{\sqrt{3}}{2}$, giving $v_2 = \left(\frac{1}{2}, \frac{\sqrt{3}}{2}, 0\right)$.
>- From $\langle v_3, v_1 \rangle = \frac{1}{4}$, set $a_{13} = \frac{1}{4}$. From $\langle v_3, v_2 \rangle = \frac{1}{8} + \frac{\sqrt{3}}{2}a_{23} = \frac{1}{2}$, solve $a_{23} = \frac{3}{4\sqrt{3}} = \frac{\sqrt{3}}{4}$. From $\langle v_3, v_3 \rangle = \frac{1}{16} + \frac{3}{16} + a_{33}^2 = 1$, solve $a_{33} = \frac{\sqrt{3}}{2}$, giving $v_3 = \left(\frac{1}{4}, \frac{\sqrt{3}}{4}, \frac{\sqrt{3}}{2}\right)$.
>
>Every entry of $C$ satisfies $C_{j, k} = \langle C e_k, e_j \rangle = \langle v_k, v_j \rangle$. By the [[Proof of Gram-Matrix Characterization of Positive Operators|Gram-Matrix Characterization of Positive Operators]], $C$ is a positive operator on $\mathbb{R}^3$.
>
>**Step 2: Verify invertibility and induced Mahalanobis inner product.**
>Because the three vectors $v_1, v_2, v_3$ have nonzero pivots $1, \frac{\sqrt{3}}{2}, \frac{\sqrt{3}}{2}$ in successive coordinates, they are linearly independent in $\mathbb{R}^3$. For any $u = (u_1, u_2, u_3) \in \mathbb{R}^3$,
>$$
>\langle Cu, u \rangle = \sum_{j=1}^3 \sum_{k=1}^3 u_k u_j \langle v_k, v_j \rangle = \|u_1 v_1 + u_2 v_2 + u_3 v_3\|^2.
>$$
>If $Cu = 0_{\mathbb{R}^3}$, then $\|u_1 v_1 + u_2 v_2 + u_3 v_3\|^2 = 0$, so linear independence of $(v_1, v_2, v_3)$ forces $u_1 = u_2 = u_3 = 0$. Hence $\operatorname{null} C = \{0_{\mathbb{R}^3}\}$, and $C$ is invertible. By the [[Proof of Characterization of Inner Products via Positive Invertible Operators|Characterization of Inner Products via Positive Invertible Operators]], $\langle u, w \rangle_C := \langle Cu, w \rangle$ defines a valid inner product (the spatial Mahalanobis metric) on $\mathbb{R}^3$.
>
>**Step 3: Compute the variance of the spatial contrast $a = (1, -2, 1)$.**
>Using the Gram realization directly:
>$$
>v_1 - 2v_2 + v_3 = (1, 0, 0) - (1, \sqrt{3}, 0) + \left(\frac{1}{4}, \frac{\sqrt{3}}{4}, \frac{\sqrt{3}}{2}\right) = \left(\frac{1}{4}, -\frac{3\sqrt{3}}{4}, \frac{\sqrt{3}}{2}\right).
>$$
>Therefore,
>$$
>\langle Ca, a \rangle = \|v_1 - 2v_2 + v_3\|^2 = \frac{1}{16} + \frac{27}{16} + \frac{12}{16} = \frac{40}{16} = \frac{5}{2} > 0.
>$$
>
>**Conclusion:** The spatial covariance operator $C$ admits the explicit Gram realization $(v_1, v_2, v_3)$, proving that $C$ is positive and invertible, and the variance of the contrast $a = (1, -2, 1)$ is $2.5$.

>[!example]- Example: Control Theory / Dynamical Systems — Weighted Energy Inner Product Induced by a Lyapunov Operator and Loewner Order on $\mathbb{R}^2$
>Consider the linear continuous-time dynamical system $\dot{x}(t) = A x(t)$ on $\mathbb{R}^2$ with system matrix $A = \begin{pmatrix} -1 & 1 \\ 0 & -2 \end{pmatrix}$, together with the candidate Lyapunov operator
>$$
>P = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix} \in \mathcal{L}(\mathbb{R}^2).
>$$
>Verify that $P$ induces a weighted energy inner product $\langle \cdot, \cdot \rangle_P$ on $\mathbb{R}^2$, compute the Lyapunov dissipation operator $Q := -(PA + A^*P)$, and use the Loewner partial order to prove exponential stability of the system.
>
>**Step 1: Verify that $P$ is positive and invertible.**
>Because $P$ is real symmetric, it is self-adjoint. On the orthonormal basis $e_1 = \frac{1}{\sqrt{2}}(1, 1)$ and $e_2 = \frac{1}{\sqrt{2}}(1, -1)$, direct computation gives $Pe_1 = 3e_1$ and $Pe_2 = 1 e_2$. Since the eigenvalues $3$ and $1$ are strictly positive, $P$ is positive and invertible. By the [[Proof of Characterization of Inner Products via Positive Invertible Operators|Characterization of Inner Products via Positive Invertible Operators]], $\langle u, v \rangle_P := \langle Pu, v \rangle$ is an inner product on $\mathbb{R}^2$, with induced squared energy norm
>$$
>\|x\|_P^2 = \langle Px, x \rangle = 2x_1^2 + 2x_1 x_2 + 2x_2^2.
>$$
>Moreover, by [[Proof of Convex Cone Structure, Congruence Invariance, and Spectral Ordering of Positive Operators|Convex Cone Structure, Congruence Invariance, and Spectral Ordering of Positive Operators]] (part (d)), $I \preceq P \preceq 3I$, so $\|x\|^2 \le \|x\|_P^2 \le 3\|x\|^2$ for all $x \in \mathbb{R}^2$.
>
>**Step 2: Compute the dissipation operator $Q = -(PA + A^*P)$ and verify positivity.**
>Multiplying $P$ and $A$ yields
>$$
>PA = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}\begin{pmatrix} -1 & 1 \\ 0 & -2 \end{pmatrix} = \begin{pmatrix} -2 & 0 \\ -1 & -3 \end{pmatrix}, \qquad A^*P = (PA)^* = \begin{pmatrix} -2 & -1 \\ 0 & -3 \end{pmatrix}.
>$$
>Thus
>$$
>Q = -(PA + A^*P) = \begin{pmatrix} 4 & 1 \\ 1 & 6 \end{pmatrix}.
>$$
>For any $x = (x_1, x_2) \in \mathbb{R}^2$, completing the square gives
>$$
>\langle Qx, x \rangle = 4x_1^2 + 2x_1 x_2 + 6x_2^2 = \left(2x_1 + \frac{1}{2}x_2\right)^2 + \frac{23}{4}x_2^2 \ge 0,
>$$
>so $Q$ is a positive operator.
>
>**Step 3: Establish a Loewner comparison between $P$ and $Q$ for exponential decay.**
>Compute $Q - 3I = \begin{pmatrix} 1 & 1 \\ 1 & 3 \end{pmatrix}$. Its quadratic form is $\langle (Q - 3I)x, x \rangle = (x_1 + x_2)^2 + 2x_2^2 \ge 0$ for all $x \in \mathbb{R}^2$, which establishes $3I \preceq Q$. Combining $P \preceq 3I$ and $3I \preceq Q$ by transitivity of the Loewner partial order ([[Proof of Convex Cone Structure, Congruence Invariance, and Spectral Ordering of Positive Operators|Convex Cone Structure, Congruence Invariance, and Spectral Ordering of Positive Operators]], part (b)) yields
>$$
>P \preceq Q.
>$$
>Along any trajectory $x(t)$ satisfying $\dot{x}(t) = Ax(t)$, differentiating the Lyapunov energy $\|x(t)\|_P^2 = \langle Px(t), x(t) \rangle$ gives
>$$
>\frac{d}{dt}\|x(t)\|_P^2 = \langle P\dot{x}(t), x(t) \rangle + \langle Px(t), \dot{x}(t) \rangle = \langle (PA + A^*P)x(t), x(t) \rangle = -\langle Qx(t), x(t) \rangle \le -\langle Px(t), x(t) \rangle = -\|x(t)\|_P^2,
>$$
>where the inequality follows directly from $P \preceq Q$. Consequently, $\|x(t)\|_P \le e^{-t/2}\|x(0)\|_P$ for all $t \ge 0$.
>
>**Conclusion:** The positive invertible operator $P$ defines a valid Lyapunov inner product $\langle \cdot, \cdot \rangle_P$, and the Loewner chain $P \preceq 3I \preceq Q$ certifies exponential decay of every system trajectory at rate at least $e^{-t/2}$.

>[!example]- Example: Quantitative Finance — Positive-Part Decomposition of a Symmetric Factor Shock Matrix on $\mathbb{R}^3$
>An empirical sample covariance estimate $\widehat{\Sigma} \in \mathcal{L}(\mathbb{R}^3)$ for three financial assets has been corrupted by asynchronous data noise into the real symmetric matrix
>$$
>\widehat{\Sigma} = \begin{pmatrix} 3 & -2 & 0 \\ -2 & 3 & 0 \\ 0 & 0 & -4 \end{pmatrix}.
>$$
>Show that $\widehat{\Sigma}$ fails positivity, compute its orthogonal Jordan positive-part decomposition $\widehat{\Sigma} = A - B$ via the [[Proof of Orthogonal Decomposition of a Self-Adjoint Operator into Positive Parts|Orthogonal Decomposition of a Self-Adjoint Operator into Positive Parts]], and evaluate the repaired portfolio variance $\langle Aw, w \rangle$ for $w = (1, 0, 1)$.
>
>**Step 1: Compute the eigendecomposition of $\widehat{\Sigma}$ and diagnose indefiniteness.**
>Because $\widehat{\Sigma}$ is real symmetric, it is self-adjoint. Testing the orthonormal basis $e_1 = \frac{1}{\sqrt{2}}(1, -1, 0)$, $e_2 = \frac{1}{\sqrt{2}}(1, 1, 0)$, and $e_3 = (0, 0, 1)$ gives:
>- $\widehat{\Sigma} e_1 = 5 e_1$ ($\lambda_1 = 5 > 0$),
>- $\widehat{\Sigma} e_2 = 1 e_2$ ($\lambda_2 = 1 > 0$),
>- $\widehat{\Sigma} e_3 = -4 e_3$ ($\lambda_3 = -4 < 0$).
>
>Because $\langle \widehat{\Sigma} e_3, e_3 \rangle = -4 < 0$, $\widehat{\Sigma}$ is not a positive operator and cannot serve as a valid covariance operator.
>
>**Step 2: Compute the positive and negative parts $A$ and $B$.**
>By the [[Proof of Orthogonal Decomposition of a Self-Adjoint Operator into Positive Parts|Orthogonal Decomposition of a Self-Adjoint Operator into Positive Parts]], the unique positive operators $A, B \in \mathcal{S}_+(V)$ satisfying $\widehat{\Sigma} = A - B$, $\sqrt{\widehat{\Sigma}^*\widehat{\Sigma}} = A + B$, and $AB = BA = 0$ are obtained by splitting the spectral resolution along positive and negative eigenvalues:
>$$
>A = 5 P_{E(5, \widehat{\Sigma})} + 1 P_{E(1, \widehat{\Sigma})} = \begin{pmatrix} 3 & -2 & 0 \\ -2 & 3 & 0 \\ 0 & 0 & 0 \end{pmatrix}, \qquad B = 4 P_{E(-4, \widehat{\Sigma})} = \begin{pmatrix} 0 & 0 & 0 \\ 0 & 0 & 0 \\ 0 & 0 & 4 \end{pmatrix}.
>$$
>Direct checks confirm:
>1. $A$ has eigenvalues $\{5, 1, 0\}$ and $B$ has eigenvalues $\{0, 0, 4\}$, so both $A$ and $B$ are positive.
>2. $A - B = \widehat{\Sigma}$.
>3. $AB = BA = 0$.
>4. $A + B = \begin{pmatrix} 3 & -2 & 0 \\ -2 & 3 & 0 \\ 0 & 0 & 4 \end{pmatrix}$, whose square is $\begin{pmatrix} 13 & -12 & 0 \\ -12 & 13 & 0 \\ 0 & 0 & 16 \end{pmatrix} = \widehat{\Sigma}^*\widehat{\Sigma}$, so $A + B = \sqrt{\widehat{\Sigma}^*\widehat{\Sigma}}$.
>
>**Step 3: Compare raw and repaired variance at $w = (1, 0, 1)$.**
>For the portfolio weight vector $w = (1, 0, 1)$:
>- Under the unadjusted matrix $\widehat{\Sigma}$, $\langle \widehat{\Sigma}w, w \rangle = 3(1) - 4(1) = -1 < 0$ (an unphysical negative variance).
>- Under the positive-part projection $A$, $\langle Aw, w \rangle = 3(1)^2 + 0 = 3 \ge 0$.
>
>**Conclusion:** The Jordan positive-part decomposition isolates the spurious negative-variance mode into $B$ while preserving the two positive risk factors in $A$, restoring nonnegative portfolio variance ($\langle Aw, w \rangle = 3$) for $w = (1, 0, 1)$.
