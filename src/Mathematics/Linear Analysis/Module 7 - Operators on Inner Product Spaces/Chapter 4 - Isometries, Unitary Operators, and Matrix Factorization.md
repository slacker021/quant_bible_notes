---
dg-publish: true
---
# Isometries, Unitary Operators, and Matrix Factorization
The [[Chapter 1 - Self-Adjoint and Normal Operators|self-adjoint and normal operator]] framework established the fundamental analogy between $\mathcal{L}(V)$ and the complex field $\mathbb{C}$, identifying self-adjoint operators with the real line $\mathbb{R}$, while [[Chapter 3 - Positive Operators|positive operators]] developed the operator analogue of the nonnegative half-line $\mathbb{R}_{\ge 0}$. The third distinguished subset of $\mathbb{C}$ is the unit circle $S^1 = \{z \in \mathbb{C} : |z| = 1\} = \{z \in \mathbb{C} : \overline{z}z = 1\}$. The corresponding operators are the *isometries* and *unitary operators*, which preserve norms, inner products, and orthonormal geometry, and whose matrix counterparts—unitary and orthogonal matrices—power the QR and Cholesky factorizations at the foundation of numerical linear algebra.

Throughout this chapter, $\mathbb{F}$ denotes either $\mathbb{R}$ or $\mathbb{C}$ (as a [[Chapter 1 - Formal Vector Fields|scalar field]]), and $V, W$ denote nonzero finite-dimensional [[Chapter 1 - Inner Products and Norms|inner product spaces]] over $\mathbb{F}$ with inner products $\langle \cdot, \cdot \rangle$ and induced norms $\|\cdot\|$. Building upon [[Chapter 3 - Matrices|matrix representations]], [[Chapter 4 - Invertibility and Isomorphisms|invertibility]], [[Chapter 2 - Orthonormal Bases|orthonormal bases]], [[Chapter 3 - Orthogonal Complements and Minimization Problems|orthogonal complements]], [[Chapter 1 - Self-Adjoint and Normal Operators|self-adjoint and normal operators]], [[Chapter 2 - The Spectral Theorem|the spectral theorem]], and [[Chapter 3 - Positive Operators|positive operators]], this chapter develops the theory of isometries between inner product spaces, unitary operators and their spectral and Cayley-transform characterizations, unitary matrices, the QR and RQ factorizations, and the Cholesky factorization of positive definite matrices.

---
# Isometries

### Norm-Preserving Linear Maps
A linear map between inner product spaces that preserves vector lengths is called an isometry (from the Greek *isos*, meaning equal, and *metron*, meaning measure):
$$
\begin{align}
& \textbf{Definition: Isometry} \\[5mm]
& \quad \text{Let } V \text{ and } W \text{ be finite-dimensional inner product spaces over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}. \\[2mm]
& \quad \text{A linear map } S \in \mathcal{L}(V, W) \text{ is called an \textit{isometry} if} \\[3.5mm]
& \qquad \qquad \|Sv\| = \|v\| \\[3.5mm]
& \quad \text{for every } v \in V.
\end{align}
$$

>[!danger]+ Intuition: Rigid Linear Embeddings
>An isometry embeds the geometry of $V$ into $W$ without stretching, compressing, or collapsing any vector. If $Sv = 0_W$, then $\|v\| = \|Sv\| = 0$, so $v = 0_V$; consequently, every isometry is automatically injective and embeds $V$ as an isometric copy inside $W$, even when $\dim W > \dim V$.

##### Canonical Illustration: Mapping an Orthonormal Basis to an Orthonormal List (Axler 7.45)
Let $(e_1, \dots, e_n)$ be an [[Chapter 2 - Orthonormal Bases|orthonormal basis]] of $V$, and let $(g_1, \dots, g_n)$ be any orthonormal list in $W$. Define $S \in \mathcal{L}(V, W)$ as the unique linear map satisfying $Se_k = g_k$ for each $k \in \{1, \dots, n\}$. For any $v \in V$, orthonormal expansion in $V$ gives
$$
\begin{gather}
v = \sum_{k=1}^n \langle v, e_k \rangle e_k, \qquad \|v\|^2 = \sum_{k=1}^n |\langle v, e_k \rangle|^2. \tag{1}
\end{gather}
$$
Applying $S$ by linearity yields $Sv = \sum_{k=1}^n \langle v, e_k \rangle g_k$, and since $(g_1, \dots, g_n)$ is orthonormal in $W$, Parseval's identity gives
$$
\begin{gather}
\|Sv\|^2 = \sum_{k=1}^n |\langle v, e_k \rangle|^2 = \|v\|^2. \tag{2}
\end{gather}
$$
Hence $\|Sv\| = \|v\|$ for all $v \in V$, so $S$ is an isometry.

### Equivalent Characterizations and Orthogonality Preservation
Because norm preservation interacts directly with the [[Chapter 1 - Self-Adjoint and Normal Operators|adjoint]] $S^* \in \mathcal{L}(W, V)$ and orthonormal expansions, isometries admit five equivalent operator, inner-product, basis, and matrix characterizations:
$$
\begin{align}
& \textbf{Theorem: Equivalent Characterizations of Isometries} \\[5mm]
& \quad \text{Let } V \text{ and } W \text{ be finite-dimensional inner product spaces over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}, \text{ and let } S \in \mathcal{L}(V, W). \\[2mm]
& \quad \text{Suppose } (e_1, \dots, e_n) \text{ is an orthonormal basis of } V \text{ and } (f_1, \dots, f_m) \text{ is an orthonormal basis of } W. \\[2mm]
& \quad \text{Then the following five statements are equivalent:} \\[3.5mm]
& \qquad \text{(a) } S \text{ is an isometry.} \\[2mm]
& \qquad \text{(b) } S^* S = I_V. \\[2mm]
& \qquad \text{(c) } \langle Su, Sv \rangle = \langle u, v \rangle \text{ for all } u, v \in V. \\[2mm]
& \qquad \text{(d) } (Se_1, \dots, Se_n) \text{ is an orthonormal list in } W. \\[2mm]
& \qquad \text{(e) The columns of } \mathcal{M}(S, (e_1, \dots, e_n), (f_1, \dots, f_m)) \text{ form an orthonormal list in } \mathbb{F}^m \\[2mm]
& \qquad \quad \text{with respect to the Euclidean inner product.}
\end{align}
$$
(see [[Proof of Equivalent Characterizations of Isometries]])

>[!danger]+ Intuition: Conservation of Lengths, Angles, and Columns
>Preserving all lengths (a) is equivalent to preserving all inner products (c) because inner products are recovered from norms via polarization, and equivalently $S^*S = I_V$ (b) expresses that $S^*$ acts as a left inverse to $S$. In coordinates relative to orthonormal bases, the $k$-th column of $\mathcal{M}(S)$ records the coordinates of $Se_k$, so the list $(Se_1, \dots, Se_n)$ is orthonormal in $W$ if and only if the columns of $\mathcal{M}(S)$ are orthonormal in $\mathbb{F}^m$.

A linear map that preserves orthogonality without necessarily preserving lengths is always a scalar multiple of an isometry:
$$
\begin{align}
& \textbf{Proposition: Orthogonality-Preserving Linear Maps as Scaled Isometries} \\[5mm]
& \quad \text{Let } V \text{ and } W \text{ be finite-dimensional inner product spaces over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}, \text{ and let } T \in \mathcal{L}(V, W). \\[2mm]
& \quad \text{Then } T \text{ preserves orthogonality (meaning } \langle Tu, Tv \rangle = 0 \text{ whenever } \langle u, v \rangle = 0 \text{ for } u, v \in V\text{)} \\[2mm]
& \quad \text{if and only if there exist } c \ge 0 \text{ and an isometry } S \in \mathcal{L}(V, W) \text{ such that } T = cS.
\end{align}
$$
(see [[Proof of Orthogonality-Preserving Linear Maps as Scaled Isometries]])

>[!danger]+ Intuition: Uniform Scaling of Orthogonal Frames
>If $T$ preserves orthogonality, then for any two orthonormal vectors $e_1, e_2 \in V$, the sum $e_1 + e_2$ and difference $e_1 - e_2$ are orthogonal, forcing $\|Te_1\|^2 - \|Te_2\|^2 = \langle T(e_1 + e_2), T(e_1 - e_2) \rangle = 0$. All unit vectors are therefore scaled by the same nonnegative constant $c$, so $T$ is a conformal linear map $cS$.

---
# Unitary Operators

### Definition and Equivalent Characterizations
Restricting attention to operators in $\mathcal{L}(V)$ leads to the class of unitary operators:
$$
\begin{align}
& \textbf{Definition: Unitary Operator} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional inner product space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}. \\[2mm]
& \quad \text{An operator } S \in \mathcal{L}(V) \text{ is called \textit{unitary} if } S \text{ is an invertible isometry.}
\end{align}
$$

>[!info]+ Remark: Isometries versus Unitary Operators in Finite and Infinite Dimensions
>On a finite-dimensional inner product space $V$, every isometry $S \in \mathcal{L}(V)$ is injective and therefore automatically [[Chapter 4 - Invertibility and Isomorphisms|invertible]]. Hence, for operators on finite-dimensional spaces, the terms *isometry* and *unitary operator* coincide. The word *invertible* is retained in the definition for consistency with infinite-dimensional Hilbert spaces, where an isometry need not be surjective: for instance, the unilateral right shift $(z_1, z_2, \dots) \mapsto (0, z_1, z_2, \dots)$ on $\ell^2$ is an isometry that is not surjective and therefore not unitary.

```easy-tikz
title $\text{Isometry vs. Unitary Action on Orthonormal Frames}$
show x from -0.2 to 12.2 and y from 0.0 to 5.4
no axes
equal scale
size 12 x 7
draw a segment from (0.0, 2.9) to (2.8, 2.9) in teal, thick
draw a segment from (2.8, 2.9) to (2.8, 5.1) in teal, thick
draw a segment from (2.8, 5.1) to (0.0, 5.1) in teal, thick
draw a segment from (0.0, 5.1) to (0.0, 2.9) in teal, thick
write "$V \\; (\\dim V = 2)$" at (1.4, 4.55) in teal, above
draw an arrow from (0.85, 3.25) to (1.95, 3.25) in teal, very thick
draw an arrow from (0.85, 3.25) to (0.85, 4.25) in teal, very thick
write "$e_1$" at (2.0, 3.25) in teal, right
write "$e_2$" at (0.8, 4.1) in teal, left
draw an arrow from (3.4, 4.0) to (6.2, 4.0) in orange, very thick
write "$S \\in \\mathcal{L}(V, W)$" at (4.8, 4.1) in orange, above
write "$\\text{Isometry } (S^*S = I_V)$" at (4.8, 3.9) in orange, below
draw a segment from (6.8, 2.9) to (12.0, 2.9) in orange, thick
draw a segment from (12.0, 2.9) to (12.0, 5.1) in orange, thick
draw a segment from (12.0, 5.1) to (6.8, 5.1) in orange, thick
draw a segment from (6.8, 5.1) to (6.8, 2.9) in orange, thick
write "$W \\; (\\dim W = 3)$" at (9.4, 4.55) in orange, above
draw an arrow from (8.7, 3.25) to (9.8, 3.25) in orange, very thick
draw an arrow from (8.7, 3.25) to (8.7, 4.2) in orange, very thick
write "$Se_1$" at (9.85, 3.25) in orange, right
write "$Se_2$" at (8.75, 4.1) in orange, right
draw an arrow from (8.7, 3.25) to (7.9, 3.8) in purple, thick, dashed
write "$(\\operatorname{range} S)^\\perp$" at (7.7, 3.85) in purple, above
write "$\\text{Orthonormal list}$" at (10.75, 3.95) in purple, below
draw a segment from (0.0, 0.2) to (2.8, 0.2) in teal, thick
draw a segment from (2.8, 0.2) to (2.8, 2.4) in teal, thick
draw a segment from (2.8, 2.4) to (0.0, 2.4) in teal, thick
draw a segment from (0.0, 2.4) to (0.0, 0.2) in teal, thick
write "$V \\; (\\dim V = 2)$" at (1.4, 1.85) in teal, above
draw an arrow from (0.85, 0.55) to (1.95, 0.55) in teal, very thick
draw an arrow from (0.85, 0.55) to (0.85, 1.55) in teal, very thick
write "$e_1$" at (2.0, 0.55) in teal, right
write "$e_2$" at (0.8, 1.4) in teal, left
draw an arrow from (3.4, 1.3) to (6.2, 1.3) in green, very thick
write "$U \\in \\mathcal{L}(V)$" at (4.8, 1.4) in green, above
write "$\\text{Unitary } (U^*U = UU^* = I)$" at (4.8, 1.2) in green, below
draw a segment from (6.8, 0.2) to (12.0, 0.2) in green, thick
draw a segment from (12.0, 0.2) to (12.0, 2.4) in green, thick
draw a segment from (12.0, 2.4) to (6.8, 2.4) in green, thick
draw a segment from (6.8, 2.4) to (6.8, 0.2) in green, thick
write "$V \\; (\\dim V = 2)$" at (9.4, 1.85) in green, above
draw an arrow from (8.4, 0.5) to (9.3, 1.2) in green, very thick
draw an arrow from (8.4, 0.5) to (7.7, 1.4) in green, very thick
write "$Ue_1$" at (9.35, 1.25) in green, right
write "$Ue_2$" at (7.65, 1.4) in green, left
write "$\\text{Orthonormal basis}$" at (10.65, 0.55) in green, above
```

##### Canonical Illustration: Planar Rotation on $\mathbb{F}^2$ (Axler 7.52)
For any $\theta \in \mathbb{R}$, let $S \in \mathcal{L}(\mathbb{F}^2)$ be the operator whose matrix with respect to the standard orthonormal basis of $\mathbb{F}^2$ is
$$
\begin{gather}
\mathcal{M}(S) = \begin{pmatrix} \cos\theta & -\sin\theta \\ \sin\theta & \cos\theta \end{pmatrix}. \tag{3}
\end{gather}
$$
The two columns $(\cos\theta, \sin\theta)$ and $(-\sin\theta, \cos\theta)$ satisfy $\cos^2\theta + \sin^2\theta = 1$ and $-\cos\theta\sin\theta + \sin\theta\cos\theta = 0$, so they form an orthonormal list in $\mathbb{F}^2$. By the [[Proof of Equivalent Characterizations of Isometries|equivalent characterizations of isometries]], $S$ is an isometry on $\mathbb{F}^2$, and hence a unitary operator. When $\mathbb{F} = \mathbb{R}$, $S$ is counterclockwise rotation by $\theta$ radians about the origin of $\mathbb{R}^2$.

Because unitary operators map $V$ bijectively onto itself, the characterizations of isometries tighten into symmetric two-sided conditions:
$$
\begin{align}
& \textbf{Theorem: Equivalent Characterizations of Unitary Operators} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional inner product space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}, \text{ and let } S \in \mathcal{L}(V). \\[2mm]
& \quad \text{Suppose } (e_1, \dots, e_n) \text{ is an orthonormal basis of } V. \text{ Then the following six statements are equivalent:} \\[3.5mm]
& \qquad \text{(a) } S \text{ is a unitary operator.} \\[2mm]
& \qquad \text{(b) } S^* S = S S^* = I. \\[2mm]
& \qquad \text{(c) } S \text{ is invertible and } S^{-1} = S^*. \\[2mm]
& \qquad \text{(d) } (Se_1, \dots, Se_n) \text{ is an orthonormal basis of } V. \\[2mm]
& \qquad \text{(e) The rows of } \mathcal{M}(S, (e_1, \dots, e_n)) \text{ form an orthonormal basis of } \mathbb{F}^n \\[2mm]
& \qquad \quad \text{with respect to the Euclidean inner product.} \\[2mm]
& \qquad \text{(f) } S^* \text{ is a unitary operator.}
\end{align}
$$
(see [[Proof of Equivalent Characterizations of Unitary Operators]])

>[!danger]+ Intuition: Two-Sided Symmetry and Normal Structure
>Condition (b) shows that every unitary operator commutes with its adjoint ($S^*S = SS^* = I$), placing all unitary operators inside the class of [[Chapter 1 - Self-Adjoint and Normal Operators|normal operators]]. Moreover, $S^{-1} = S^*$ means that undoing a unitary transformation requires only taking its adjoint—an operation that replaces matrix inversion by conjugate transposition.

The set of all unitary operators on $V$, denoted $\mathcal{U}(V)$, is closed under composition and inversion:
$$
\begin{align}
& \textbf{Proposition: Group Structure of the Unitary Group} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional inner product space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}. \\[2mm]
& \quad \text{The set } \mathcal{U}(V) \text{ of unitary operators on } V \text{ forms a group under operator composition:} \\[3.5mm]
& \qquad \text{(a) } I \in \mathcal{U}(V). \\[2mm]
& \qquad \text{(b) If } S, T \in \mathcal{U}(V)\text{, then } ST \in \mathcal{U}(V). \\[2mm]
& \qquad \text{(c) If } S \in \mathcal{U}(V)\text{, then } S^{-1} \in \mathcal{U}(V).
\end{align}
$$
(see [[Proof of Group Structure of the Unitary Group]])

### Spectral Properties, Orthogonal Reflections, and the Cayley Transform
Under the analogy between $\mathcal{L}(V)$ and $\mathbb{C}$, the unit circle $\{z \in \mathbb{C} : |z| = 1\}$ corresponds to $\mathcal{U}(V)$. This correspondence manifests directly in the spectrum of every unitary operator:
$$
\begin{align}
& \textbf{Proposition: Unit-Modulus Eigenvalues of Unitary Operators} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional inner product space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}. \\[2mm]
& \quad \text{If } S \in \mathcal{L}(V) \text{ is a unitary operator and } \lambda \in \mathbb{F} \text{ is an eigenvalue of } S\text{, then} \\[3.5mm]
& \qquad \qquad |\lambda| = 1.
\end{align}
$$
(see [[Proof of Unit-Modulus Eigenvalues of Unitary Operators]])

When $\mathbb{F} = \mathbb{C}$, combining the [[Chapter 2 - The Spectral Theorem|Complex Spectral Theorem]] with the normality condition $S^*S = SS^* = I$ yields a complete spectral characterization of complex unitary operators:
$$
\begin{align}
& \textbf{Theorem: Spectral Characterization of Complex Unitary Operators} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional complex inner product space } (\mathbb{F} = \mathbb{C}), \text{ and let } S \in \mathcal{L}(V). \\[2mm]
& \quad \text{Then the following two statements are equivalent:} \\[3.5mm]
& \qquad \text{(a) } S \text{ is a unitary operator.} \\[2mm]
& \qquad \text{(b) There exists an orthonormal basis of } V \text{ consisting of eigenvectors of } S \text{ whose} \\[2mm]
& \qquad \quad \text{corresponding eigenvalues all have absolute value } 1.
\end{align}
$$
(see [[Proof of Spectral Characterization of Complex Unitary Operators]])

>[!danger]+ Intuition: Unit-Circle Phase Shifts Along Eigen-Directions
>Over $\mathbb{C}$, every unitary operator decomposes $V$ into mutually orthogonal one-dimensional eigenspaces and acts on each eigenspace by pure phase rotation $v \mapsto e^{i\theta_k} v$ with $|\lambda_k| = |e^{i\theta_k}| = 1$. Over $\mathbb{R}$, by contrast, a planar rotation by $\theta \notin \pi\mathbb{Z}$ is unitary without possessing any real eigenvalues.

The intersection of the real-number analogue (self-adjoint operators, $S = S^*$) and the unit-circle analogue (unitary operators, $S^*S = I$) corresponds to $\mathbb{R} \cap S^1 = \{-1, 1\}$. On $V$, these operators are precisely the orthogonal reflections:
$$
\begin{align}
& \textbf{Proposition: Self-Adjoint Unitary Operators as Orthogonal Reflections} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional inner product space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}, \text{ and let } S \in \mathcal{L}(V). \\[2mm]
& \quad \text{Then the following three statements are equivalent:} \\[3.5mm]
& \qquad \text{(a) } S \text{ is both self-adjoint and unitary.} \\[2mm]
& \qquad \text{(b) } S = 2P_U - I \text{ for some orthogonal projection } P_U \text{ onto a subspace } U \subseteq V. \\[2mm]
& \qquad \text{(c) There exists a subspace } U \subseteq V \text{ such that } Su = u \text{ for all } u \in U \text{ and } Sw = -w \text{ for all } w \in U^\perp.
\end{align}
$$
(see [[Proof of Self-Adjoint Unitary Operators as Orthogonal Reflections]])

>[!example]- Example: 3D Attitude Rotation and Orthogonal Reflection Decomposition on $\mathbb{R}^3$
>In spacecraft attitude control and robotics, rigid orientations in $\mathbb{R}^3$ are represented by real unitary operators, which can be synthesized from orthogonal reflections across planes.
>
>1. **Orthogonal Reflection Across a Plane:** Let $u_1 = (1, 0, 0) \in \mathbb{R}^3$ and $u_2 = \frac{1}{3}(2, 2, 1) \in \mathbb{R}^3$, both unit vectors ($\|u_1\| = 1$ and $\|u_2\|^2 = \frac{4+4+1}{9} = 1$). Define $U_1 = \operatorname{span}(u_1)^\perp$ and $U_2 = \operatorname{span}(u_2)^\perp$. By the [[Proof of Self-Adjoint Unitary Operators as Orthogonal Reflections|characterization of self-adjoint unitary operators as orthogonal reflections]], the orthogonal reflections $H_1 = 2P_{U_1} - I$ and $H_2 = 2P_{U_2} - I$ fix $U_1$ and $U_2$ respectively while negating $u_1$ and $u_2$. In the standard orthonormal basis of $\mathbb{R}^3$, their matrices are $H_1 = I - 2u_1 u_1^{\mathsf{T}}$ and $H_2 = I - 2u_2 u_2^{\mathsf{T}}$:
>$$
>\begin{gather}
>H_1 = \begin{pmatrix} -1 & 0 & 0 \\ 0 & 1 & 0 \\ 0 & 0 & 1 \end{pmatrix}, \qquad H_2 = I - \frac{2}{9}\begin{pmatrix} 4 & 4 & 2 \\ 4 & 4 & 2 \\ 2 & 2 & 1 \end{pmatrix} = \frac{1}{9}\begin{pmatrix} 1 & -8 & -4 \\ -8 & 1 & -4 \\ -4 & -4 & 7 \end{pmatrix}.
>\end{gather}
>$$
>2. **Verification of Self-Adjoint Unitary Structure:** Both $H_1$ and $H_2$ are symmetric ($H_1^{\mathsf{T}} = H_1$, $H_2^{\mathsf{T}} = H_2$). Direct multiplication confirms
>$$
>\begin{gather}
>H_2^{\mathsf{T}} H_2 = \frac{1}{81}\begin{pmatrix} 1+64+16 & -8-8+16 & -4+32-28 \\ -8-8+16 & 64+1+16 & 32-4-28 \\ -4+32-28 & 32-4-28 & 16+16+49 \end{pmatrix} = \frac{1}{81}\begin{pmatrix} 81 & 0 & 0 \\ 0 & 81 & 0 \\ 0 & 0 & 81 \end{pmatrix} = I,
>\end{gather}
>$$
>so $H_1$ and $H_2$ are self-adjoint unitary operators on $\mathbb{R}^3$.
>
>3. **Composite 3D Attitude Rotation:** By the [[Proof of Group Structure of the Unitary Group|group structure of the unitary group]], the composition $Q = H_2 H_1$ is unitary:
>$$
>\begin{gather}
>Q = H_2 H_1 = \frac{1}{9}\begin{pmatrix} -1 & -8 & -4 \\ 8 & 1 & -4 \\ 4 & -4 & 7 \end{pmatrix}.
>\end{gather}
>$$
>The vector $a = (0, 1, -2) \in U_1 \cap U_2$ satisfies $\langle a, u_1 \rangle = 0$ and $\langle a, u_2 \rangle = \frac{0+2-2}{3} = 0$, so $H_1 a = a$ and $H_2 a = a$, giving
>$$
>\begin{gather}
>Qa = \frac{1}{9}\begin{pmatrix} 0 - 8 + 8 \\ 0 + 1 + 8 \\ 0 - 4 - 14 \end{pmatrix} = \begin{pmatrix} 0 \\ 1 \\ -2 \end{pmatrix} = a.
>\end{gather}
>$$
>Thus $Q$ fixes the rotation axis $\operatorname{span}(a)$ (eigenvalue $1$) and acts on the orthogonal plane $\operatorname{span}(u_1, u_2) = a^\perp$ as a rotation by twice the angle $\phi$ between $u_1$ and $u_2$, where $\cos\phi = \langle u_1, u_2 \rangle = \frac{2}{3}$ and $\cos(2\phi) = 2\cos^2\phi - 1 = -\frac{1}{9}$.

Just as stereographic projection maps the imaginary axis $i\mathbb{R}$ bijectively onto the punctured unit circle $S^1 \setminus \{1\}$ via $z \mapsto (z + 1)(z - 1)^{-1}$, the *Cayley transform* establishes an operator-theoretic bijection between skew-adjoint operators ($K^* = -K$) and unitary operators $U$ for which $U - I$ is invertible:
$$
\begin{align}
& \textbf{Proposition: The Cayley Transform Between Skew-Adjoint and Unitary Operators} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional inner product space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}. \\[2mm]
& \quad \text{(a) If } K \in \mathcal{L}(V) \text{ is skew-adjoint } (K^* = -K)\text{, then } K - I \text{ is invertible and the operator} \\[3.5mm]
& \qquad \qquad U = (K + I)(K - I)^{-1} \\[3.5mm]
& \quad \quad \text{is unitary with } U - I \text{ invertible.} \\[2mm]
& \quad \text{(b) Conversely, if } U \in \mathcal{L}(V) \text{ is unitary and } U - I \text{ is invertible, then} \\[3.5mm]
& \qquad \qquad K = (U + I)(U - I)^{-1} \\[3.5mm]
& \quad \quad \text{is skew-adjoint, and } U = (K + I)(K - I)^{-1}. \\[2mm]
& \quad \text{(c) When } \mathbb{F} = \mathbb{C}\text{, an operator } K \text{ is skew-adjoint if and only if } T = -iK \text{ is self-adjoint,} \\[2mm]
& \quad \quad \text{yielding } U = (T - iI)(T + iI)^{-1}.
\end{align}
$$
(see [[Proof of The Cayley Transform Between Skew-Adjoint and Unitary Operators]])

>[!danger]+ Intuition: Stereographic Correspondence Between $i\mathbb{R}$ and $S^1 \setminus \{1\}$
>The scalar fractional linear map $\phi(z) = (z + 1)(z - 1)^{-1}$ satisfies $\phi(\phi(z)) = z$ and sends pure imaginary numbers $z = i\omega$ ($\omega \in \mathbb{R}$) to points on $S^1 \setminus \{1\}$ because $|i\omega + 1| = |i\omega - 1| = \sqrt{\omega^2 + 1}$. Lifting $\phi$ to operators converts the linear subspace of skew-adjoint generators into the curved group of unitary operators without requiring exponential series.

```easy-tikz
title $\text{Cayley Transform Correspondence } (i\mathbb{R} \to S^1 \setminus \{1\})$
show x from -0.2 to 11.5 and y from -0.2 to 4.9
no axes
equal scale
size 12 x 7
draw an arrow from (0.3, 2.1) to (3.1, 2.1) in gray, thin
write "$\\operatorname{Re} z$" at (2.55, 1.96) in gray, below
draw an arrow from (1.8, 0.2) to (1.8, 4.1) in teal, very thick
write "$i\\mathbb{R} \\; (\\text{Skew-Adjoint})$" at (1.8, 4.2) in teal, above
mark (1.8, 2.1), in teal, large
mark (1.8, 3.1), in purple, large
mark (1.8, 1.1), in brown, large
mark (1.8, 3.65), in green, large
write "$0$" at (1.68, 1.95) in teal, left
write "$i$" at (1.68, 3.1) in purple, left
write "$-i$" at (1.68, 1.1) in brown, left
write "$i\\omega$" at (1.68, 3.65) in green, left
draw an arrow from (6.0, 2.1) to (10.0, 2.1) in gray, thin
write "$\\operatorname{Re} w$" at (10.05, 2.1) in gray, right
draw an arrow from (8.0, 0.2) to (8.0, 4.1) in gray, thin
write "$\\operatorname{Im} w$" at (8.0, 4.15) in gray, above
plot unitcircle(t) = (8.0 + 1.4*cos(t), 2.1 + 1.4*sin(t)), from t = 0 to 6.283185, in orange, very thick
write "$S^1 \\setminus \\{1\\} \\; (\\text{Unitary})$" at (10.1, 3.4) in orange, center
mark (9.4, 2.1), in red, large
write "$1 \\; (\\text{excluded})$" at (10.35, 1.72) in red, center
mark (6.6, 2.1), in teal, large
write "$-1$" at (6.95, 2.34) in teal, center
mark (8.0, 0.7), in purple, large
write "$-i$" at (7.85, 0.55) in purple, left
mark (8.0, 3.5), in brown, large
write "$i$" at (7.85, 3.65) in brown, left
mark (8.577, 0.824), in green, large
write "$\\frac{i\\omega + 1}{i\\omega - 1}$" at (8.75, 0.75) in green, right
draw an arrow from (1.95, 2.1) to (6.45, 2.1) in teal, thick, dashed
write "$0 \\mapsto -1$" at (2.75, 2.18) in teal, above
draw an arrow from (1.95, 3.05) to (7.85, 0.75) in purple, thick, dashed
write "$i \\mapsto -i$" at (5.75, 1.22) in purple, below
draw an arrow from (1.95, 1.15) to (7.85, 3.45) in brown, thick, dashed
write "$-i \\mapsto i$" at (5.75, 2.98) in brown, above
```

>[!example]- Example: Unitary 4-Point Discrete Fourier Transform ($\mathcal{F}_4$) on $\mathbb{C}^4$
>In digital signal processing and wireless communications (such as OFDM modulation), the $n$-point discrete Fourier transform $\mathcal{F}_n \in \mathcal{L}(\mathbb{C}^n)$ maps a time-domain signal $z = (z_0, z_1, \dots, z_{n-1}) \in \mathbb{C}^n$ to its frequency-domain representation $\mathcal{F}_n z = (\omega_0(z), \dots, \omega_{n-1}(z))$, where
>$$
>\begin{gather}
>\omega_j(z) = \frac{1}{\sqrt{n}} \sum_{m=0}^{n-1} z_m e^{-2\pi i j m / n}, \qquad j \in \{0, 1, \dots, n-1\}.
>\end{gather}
>$$
>1. **Matrix Representation for $n = 4$:** Since $e^{-2\pi i / 4} = -i$, the matrix $F_4 = \mathcal{M}(\mathcal{F}_4)$ with respect to the standard orthonormal basis of $\mathbb{C}^4$ has $(j, m)$-entry $\frac{1}{2}(-i)^{jm}$ for $j, m \in \{0, 1, 2, 3\}$:
>$$
>\begin{gather}
>F_4 = \frac{1}{2}\begin{pmatrix} 1 & 1 & 1 & 1 \\ 1 & -i & -1 & i \\ 1 & -1 & 1 & -1 \\ 1 & i & -1 & -i \end{pmatrix}.
>\end{gather}
>$$
>2. **Verification of Unitarity:** Taking the conjugate transpose gives
>$$
>\begin{gather}
>F_4^* = \frac{1}{2}\begin{pmatrix} 1 & 1 & 1 & 1 \\ 1 & i & -1 & -i \\ 1 & -1 & 1 & -1 \\ 1 & -i & -1 & i \end{pmatrix}.
>\end{gather}
>$$
>Computing $F_4^* F_4$ entrywise yields
>$$
>\begin{gather}
>(F_4^* F_4)_{r, s} = \frac{1}{4}\sum_{j=0}^3 i^{rj}(-i)^{js} = \frac{1}{4}\sum_{j=0}^3 (-i)^{j(s-r)} = \begin{cases} 1 & \text{if } r = s, \\ 0 & \text{if } r \neq s, \end{cases}
>\end{gather}
>$$
>since $1 + (-i)^k + (-i)^{2k} + (-i)^{3k} = 0$ for $k \in \{1, 2, 3\}$. Thus $F_4^* F_4 = F_4 F_4^* = I_4$, so $\mathcal{F}_4$ is unitary by the [[Proof of Equivalent Characterizations of Unitary Operators|equivalent characterizations of unitary operators]].
>
>3. **Energy Conservation (Parseval's Identity) and Periodicity:** For the discrete signal $z = (2, 0, -2, 0)^{\mathsf{T}} \in \mathbb{C}^4$,
>$$
>\begin{gather}
>\mathcal{F}_4 z = \frac{1}{2}\begin{pmatrix} 2 + 0 - 2 + 0 \\ 2 + 0 + 2 + 0 \\ 2 + 0 - 2 + 0 \\ 2 + 0 + 2 + 0 \end{pmatrix} = \begin{pmatrix} 0 \\ 2 \\ 0 \\ 2 \end{pmatrix}.
>\end{gather}
>$$
>The Euclidean norms agree exactly: $\|\mathcal{F}_4 z\|^2 = 0^2 + 2^2 + 0^2 + 2^2 = 8 = 2^2 + (-2)^2 = \|z\|^2$. Moreover, squaring $F_4$ gives the index-reversal permutation
>$$
>\begin{gather}
>F_4^2 = \begin{pmatrix} 1 & 0 & 0 & 0 \\ 0 & 0 & 0 & 1 \\ 0 & 0 & 1 & 0 \\ 0 & 1 & 0 & 0 \end{pmatrix},
>\end{gather}
>$$
>so $\mathcal{F}_4^4 = I$. Every eigenvalue $\lambda$ of $\mathcal{F}_4$ satisfies $\lambda^4 = 1$, confirming that all eigenvalues lie in $\{1, -1, i, -i\} \subset S^1$ in accordance with the [[Proof of Unit-Modulus Eigenvalues of Unitary Operators|unit-modulus eigenvalue property of unitary operators]].

>[!example]- Example: Cayley Transform from a Skew-Adjoint Generator to a Unitary Quantum Gate on $\mathbb{C}^2$
>In quantum computing, single-qubit logic gates are unitary operators on $\mathbb{C}^2$, often constructed from skew-adjoint (or Hermitian) Hamiltonian generators via the Cayley transform.
>
>1. **Skew-Adjoint Generator:** Consider the operator $K \in \mathcal{L}(\mathbb{C}^2)$ with standard matrix
>$$
>\begin{gather}
>K = \begin{pmatrix} 0 & i \\ i & 0 \end{pmatrix}.
>\end{gather}
>$$
>Its conjugate transpose is $K^* = \begin{pmatrix} 0 & -i \\ -i & 0 \end{pmatrix} = -K$, so $K$ is skew-adjoint. (Equivalently, $T = -iK = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ is the self-adjoint Pauli-$X$ operator.)
>
>2. **Computing the Cayley Transform:** Form $K + I$ and $K - I$:
>$$
>\begin{gather}
>K + I = \begin{pmatrix} 1 & i \\ i & 1 \end{pmatrix}, \qquad K - I = \begin{pmatrix} -1 & i \\ i & -1 \end{pmatrix}.
>\end{gather}
>$$
>Since $(K - I)\begin{pmatrix} -1 & -i \\ -i & -1 \end{pmatrix} = \begin{pmatrix} 1 - i^2 & i - i \\ -i + i & -i^2 + 1 \end{pmatrix} = 2I$, the inverse is
>$$
>\begin{gather}
>(K - I)^{-1} = \frac{1}{2}\begin{pmatrix} -1 & -i \\ -i & -1 \end{pmatrix}.
>\end{gather}
>$$
>Multiplying by $K + I$ gives the Cayley-transformed gate $U = (K + I)(K - I)^{-1}$:
>$$
>\begin{gather}
>U = \frac{1}{2}\begin{pmatrix} 1 & i \\ i & 1 \end{pmatrix}\begin{pmatrix} -1 & -i \\ -i & -1 \end{pmatrix} = \frac{1}{2}\begin{pmatrix} -1 - i^2 & -i - i \\ -i - i & -i^2 - 1 \end{pmatrix} = \begin{pmatrix} 0 & -i \\ -i & 0 \end{pmatrix}.
>\end{gather}
>$$
>3. **Verification of Unitarity and Inverse Transform:** Direct multiplication yields
>$$
>\begin{gather}
>U^* U = \begin{pmatrix} 0 & i \\ i & 0 \end{pmatrix}\begin{pmatrix} 0 & -i \\ -i & 0 \end{pmatrix} = \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix} = I,
>\end{gather}
>$$
>so $U$ is a unitary quantum gate (the Pauli-$X$ gate up to the global phase $-i$). Its eigenvalues are $\pm i \in S^1 \setminus \{1\}$, matching the image of the eigenvalues $\pm i$ of $K$ under $z \mapsto \frac{z+1}{z-1}$, since $\frac{i+1}{i-1} = -i$ and $\frac{-i+1}{-i-1} = i$. Finally, $U - I = \begin{pmatrix} -1 & -i \\ -i & -1 \end{pmatrix}$ is invertible with inverse $(U - I)^{-1} = \frac{1}{2}\begin{pmatrix} -1 & i \\ i & -1 \end{pmatrix}$, and $(U + I)(U - I)^{-1} = \frac{1}{2}\begin{pmatrix} 1 & -i \\ -i & 1 \end{pmatrix}\begin{pmatrix} -1 & i \\ i & -1 \end{pmatrix} = \begin{pmatrix} 0 & i \\ i & 0 \end{pmatrix} = K$, recovering the skew-adjoint generator.

---
# Unitary Matrices and QR Factorization

### Unitary Matrices
When working directly with square [[Chapter 3 - Matrices|matrices]] in $\mathbb{F}^{n, n}$ (identifying $\mathbb{F}^n$ with $n \times 1$ column vectors under the standard Euclidean inner product), the notion of a unitary operator translates directly to matrices:
$$
\begin{align}
& \textbf{Definition: Unitary Matrix} \\[5mm]
& \quad \text{An } n \times n \text{ matrix } Q \in \mathbb{F}^{n, n} \text{ is called \textit{unitary} if its columns form an orthonormal list in } \mathbb{F}^n \\
& \quad \text{with respect to the Euclidean inner product.}
\end{align}
$$

>[!info]+ Remark: Real Unitary Matrices as Orthogonal Matrices $O(n)$
>When $\mathbb{F} = \mathbb{R}$, the conjugate transpose $Q^*$ reduces to the transpose $Q^{\mathsf{T}}$. Real unitary matrices are universally called *orthogonal matrices*, and the group of all $n \times n$ real orthogonal matrices is denoted $O(n)$ (satisfying $Q^{\mathsf{T}} Q = Q Q^{\mathsf{T}} = I$). Over $\mathbb{C}$, the corresponding group of $n \times n$ complex unitary matrices is denoted $U(n)$.

Translating the [[Proof of Equivalent Characterizations of Unitary Operators|equivalent characterizations of unitary operators]] into matrix notation gives:
$$
\begin{align}
& \textbf{Theorem: Equivalent Characterizations of Unitary Matrices} \\[5mm]
& \quad \text{Let } Q \in \mathbb{F}^{n, n} \text{ be an } n \times n \text{ matrix.} \\[2mm]
& \quad \text{Then the following four statements are equivalent:} \\[3.5mm]
& \qquad \text{(a) } Q \text{ is a unitary matrix.} \\[2mm]
& \qquad \text{(b) The rows of } Q \text{ form an orthonormal list in } \mathbb{F}^n. \\[2mm]
& \qquad \text{(c) } \|Qv\| = \|v\| \text{ for every } v \in \mathbb{F}^n. \\[2mm]
& \qquad \text{(d) } Q^* Q = Q Q^* = I.
\end{align}
$$
(see [[Proof of Equivalent Characterizations of Unitary Matrices]])

### QR and RQ Factorizations
Every square matrix with linearly independent columns can be factored uniquely into the product of a unitary matrix and an upper-triangular matrix with positive diagonal entries:
$$
\begin{align}
& \textbf{Theorem: QR Factorization} \\[5mm]
& \quad \text{Let } A \in \mathbb{F}^{n, n} \text{ be a square matrix with linearly independent columns.} \\[2mm]
& \quad \text{Then there exist unique matrices } Q, R \in \mathbb{F}^{n, n} \text{ such that } Q \text{ is unitary, } R \text{ is upper triangular} \\[2mm]
& \quad \text{with only positive numbers on its diagonal, and} \\[3.5mm]
& \qquad \qquad A = QR.
\end{align}
$$
(see [[Proof of QR Factorization]])

>[!danger]+ Intuition: Matrix Encoding of the Gram–Schmidt Procedure
>Applying the [[Chapter 2 - Orthonormal Bases|Gram–Schmidt procedure]] to the columns $v_1, \dots, v_n$ of $A$ produces an orthonormal basis $(e_1, \dots, e_n)$ of $\mathbb{F}^n$ such that $\operatorname{span}(v_1, \dots, v_k) = \operatorname{span}(e_1, \dots, e_k)$ for each $k$. Placing $e_1, \dots, e_n$ as the columns of $Q$ and setting $R_{j, k} = \langle v_k, e_j \rangle$ records the change-of-basis coefficients from $(e_1, \dots, e_n)$ back to $(v_1, \dots, v_n)$. Orthogonality forces $R_{j, k} = 0$ for $j > k$ (upper triangularity), and the normalization step in Gram–Schmidt forces $R_{k, k} = \langle v_k, e_k \rangle > 0$.

##### Canonical Illustration: QR Factorization of a $3 \times 3$ Matrix (Axler 7.60)
Consider the matrix
$$
\begin{gather}
A = \begin{pmatrix} 1 & 2 & 1 \\ 0 & 1 & -4 \\ 0 & 3 & 2 \end{pmatrix}, \tag{4}
\end{gather}
$$
with columns $v_1 = (1, 0, 0)$, $v_2 = (2, 1, 3)$, and $v_3 = (1, -4, 2)$. Applying the Gram–Schmidt procedure to $(v_1, v_2, v_3)$ produces the orthonormal basis
$$
\begin{gather}
e_1 = (1, 0, 0), \qquad e_2 = \left(0, \frac{1}{\sqrt{10}}, \frac{3}{\sqrt{10}}\right), \qquad e_3 = \left(0, -\frac{3}{\sqrt{10}}, \frac{1}{\sqrt{10}}\right). \tag{5}
\end{gather}
$$
Assembling $Q = \begin{pmatrix} e_1 & e_2 & e_3 \end{pmatrix}$ and computing $R_{j, k} = \langle v_k, e_j \rangle$ yields
$$
\begin{gather}
Q = \begin{pmatrix} 1 & 0 & 0 \\ 0 & \frac{1}{\sqrt{10}} & -\frac{3}{\sqrt{10}} \\ 0 & \frac{3}{\sqrt{10}} & \frac{1}{\sqrt{10}} \end{pmatrix}, \qquad R = \begin{pmatrix} 1 & 2 & 1 \\ 0 & \sqrt{10} & \frac{\sqrt{10}}{5} \\ 0 & 0 & \frac{7\sqrt{10}}{5} \end{pmatrix}. \tag{6}
\end{gather}
$$
Direct multiplication confirms $QR = A$, with $Q$ unitary and $R$ upper triangular with positive diagonal entries $1, \sqrt{10}, \frac{7\sqrt{10}}{5}$.

##### Solving Linear Systems $Ax = b$ via QR Factorization
When a QR factorization $A = QR$ is available for a square matrix $A \in \mathbb{F}^{n, n}$ with linearly independent columns, the linear system $Ax = b$ ($b \in \mathbb{F}^n$) can be solved without Gaussian elimination. Substituting $A = QR$ gives $QRx = b$; multiplying both sides on the left by $Q^*$ and using $Q^* Q = I$ (by the [[Proof of Equivalent Characterizations of Unitary Matrices|equivalent characterizations of unitary matrices]]) yields
$$
\begin{gather}
Rx = Q^* b. \tag{7}
\end{gather}
$$
Because $R$ is upper triangular with strictly positive diagonal entries, the system $Rx = Q^* b$ is solved directly by back-substitution: first solving for $x_n$ from row $n$, then for $x_{n-1}$ from row $n - 1$, and continuing upward to $x_1$.

>[!info]+ Remark: Numerical Stability of Householder Reflections versus Classical Gram–Schmidt
>Although the constructive proof of [[Proof of QR Factorization|QR factorization]] uses the Gram–Schmidt procedure, finite-precision floating-point arithmetic can cause classical Gram–Schmidt to lose orthogonality among the computed columns of $Q$ when the columns of $A$ are nearly linearly dependent. In numerical linear algebra, QR factorizations are instead computed using sequences of *Householder reflections* (self-adjoint unitary matrices of the form $H = I - 2uu^*$) or *Givens rotations*. Because every unitary transformation preserves the Euclidean norm, multiplying by Householder reflections avoids amplifying rounding errors and achieves backward numerical stability.

Applying QR factorization to $A^*$ (after verifying invertibility) yields a dual *RQ factorization* with a lower-triangular factor on the left:
$$
\begin{align}
& \textbf{Corollary: RQ Factorization of Full-Column-Rank Square Matrices} \\[5mm]
& \quad \text{Let } A \in \mathbb{F}^{n, n} \text{ be a square matrix with linearly independent columns.} \\[2mm]
& \quad \text{Then there exist unique matrices } R, Q \in \mathbb{F}^{n, n} \text{ such that } R \text{ is lower triangular} \\[2mm]
& \quad \text{with only positive numbers on its diagonal, } Q \text{ is unitary, and} \\[3.5mm]
& \qquad \qquad A = RQ.
\end{align}
$$
(see [[Proof of RQ Factorization of Full-Column-Rank Square Matrices]])

>[!example]- Example: QR Factorization of an Overdetermined Triangulation Design Matrix and Back-Substitution on $\mathbb{R}^3$
>In geodetic surveying, four baseline range-difference measurements in $\mathbb{R}^3$ yield an overdetermined linear system $Mx = y$ for the unknown station correction $x = (x_1, x_2, x_3)^{\mathsf{T}} \in \mathbb{R}^3$, where the $4 \times 3$ design matrix and observation vector are
>$$
>\begin{gather}
>M = \begin{pmatrix} 1 & 1 & 0 \\ 1 & 1 & 0 \\ 0 & 1 & 2 \\ 0 & 0 & 1 \end{pmatrix}, \qquad y = \begin{pmatrix} 1 \\ -1 \\ 1 \\ 1 \end{pmatrix}.
>\end{gather}
>$$
>1. **[[Chapter 3 - Orthogonal Complements and Minimization Problems|Normal Equations]]:** Because the columns of $M$ are linearly independent, the least-squares solution minimizes $\|Mx - y\|$ and satisfies the $3 \times 3$ normal equations $Ax = b$, where $A = M^{\mathsf{T}} M$ and $b = M^{\mathsf{T}} y$:
>$$
>\begin{gather}
>A = M^{\mathsf{T}} M = \begin{pmatrix} 2 & 2 & 0 \\ 2 & 3 & 2 \\ 0 & 2 & 5 \end{pmatrix}, \qquad b = M^{\mathsf{T}} y = \begin{pmatrix} 0 \\ 1 \\ 3 \end{pmatrix}.
>\end{gather}
>$$
>2. **Gram–Schmidt Orthogonalization of the Columns of $A$:** Denote the columns of $A$ by $v_1 = (2, 2, 0)$, $v_2 = (2, 3, 2)$, and $v_3 = (0, 2, 5)$.
>- First column: $\|v_1\| = \sqrt{4 + 4 + 0} = 2\sqrt{2}$, so
>$$
>\begin{gather}
>e_1 = \frac{v_1}{\|v_1\|} = \frac{1}{\sqrt{2}}(1, 1, 0).
>\end{gather}
>$$
>- Second column: $\langle v_2, e_1 \rangle = \frac{2 + 3 + 0}{\sqrt{2}} = \frac{5}{\sqrt{2}}$, so
>$$
>\begin{gather}
>w_2 = v_2 - \langle v_2, e_1 \rangle e_1 = (2, 3, 2) - \frac{5}{2}(1, 1, 0) = \left(-\frac{1}{2}, \frac{1}{2}, 2\right).
>\end{gather}
>$$
>Since $\|w_2\| = \sqrt{\frac{1}{4} + \frac{1}{4} + 4} = \frac{3}{\sqrt{2}}$, normalizing gives
>$$
>\begin{gather}
>e_2 = \frac{w_2}{\|w_2\|} = \frac{1}{3\sqrt{2}}(-1, 1, 4).
>\end{gather}
>$$
>- Third column: $\langle v_3, e_1 \rangle = \frac{0 + 2 + 0}{\sqrt{2}} = \sqrt{2}$ and $\langle v_3, e_2 \rangle = \frac{0 + 2 + 20}{3\sqrt{2}} = \frac{22}{3\sqrt{2}}$, so
>$$
>\begin{gather}
>w_3 = v_3 - \langle v_3, e_1 \rangle e_1 - \langle v_3, e_2 \rangle e_2 = (0, 2, 5) - (1, 1, 0) - \frac{11}{9}(-1, 1, 4) = \frac{1}{9}(2, -2, 1).
>\end{gather}
>$$
>Since $\|w_3\| = \frac{\sqrt{4 + 4 + 1}}{9} = \frac{1}{3}$, normalizing gives
>$$
>\begin{gather}
>e_3 = \frac{w_3}{\|w_3\|} = \frac{1}{3}(2, -2, 1).
>\end{gather}
>$$
>3. **Assembling $Q$ and $R$:** Placing $e_1, e_2, e_3$ as columns of $Q$ and $R_{j, k} = \langle v_k, e_j \rangle$ gives
>$$
>\begin{gather}
>Q = \begin{pmatrix} \frac{1}{\sqrt{2}} & -\frac{1}{3\sqrt{2}} & \frac{2}{3} \\ \frac{1}{\sqrt{2}} & \frac{1}{3\sqrt{2}} & -\frac{2}{3} \\ 0 & \frac{4}{3\sqrt{2}} & \frac{1}{3} \end{pmatrix}, \qquad R = \begin{pmatrix} 2\sqrt{2} & \frac{5}{\sqrt{2}} & \sqrt{2} \\ 0 & \frac{3}{\sqrt{2}} & \frac{22}{3\sqrt{2}} \\ 0 & 0 & \frac{1}{3} \end{pmatrix}.
>\end{gather}
>$$
>4. **Back-Substitution on $Rx = Q^{\mathsf{T}} b$:** First compute $Q^{\mathsf{T}} b = (\langle b, e_1 \rangle, \langle b, e_2 \rangle, \langle b, e_3 \rangle)^{\mathsf{T}}$:
>$$
>\begin{gather}
>Q^{\mathsf{T}} b = \begin{pmatrix} \frac{1}{\sqrt{2}} \\ \frac{13}{3\sqrt{2}} \\ \frac{1}{3} \end{pmatrix}.
>\end{gather}
>$$
>Solving $Rx = Q^{\mathsf{T}} b$ from the bottom row upward gives:
>- Row 3: $\frac{1}{3}x_3 = \frac{1}{3} \implies x_3 = 1$.
>- Row 2: $\frac{3}{\sqrt{2}}x_2 + \frac{22}{3\sqrt{2}}(1) = \frac{13}{3\sqrt{2}} \implies \frac{3}{\sqrt{2}}x_2 = -\frac{3}{\sqrt{2}} \implies x_2 = -1$.
>- Row 1: $2\sqrt{2}x_1 + \frac{5}{\sqrt{2}}(-1) + \sqrt{2}(1) = \frac{1}{\sqrt{2}} \implies 2\sqrt{2}x_1 = 2\sqrt{2} \implies x_1 = 1$.
>
>The unique least-squares station correction is therefore $x = (1, -1, 1)^{\mathsf{T}}$.

---
# Positive Definite Matrices and Cholesky Factorization

### Strict Positivity and Positive Definite Matrices
A self-adjoint operator $T \in \mathcal{L}(V)$ is [[Chapter 3 - Positive Operators|positive]] if $\langle Tv, v \rangle \ge 0$ for all $v \in V$. Requiring strict inequality on all nonzero vectors characterizes the positive invertible operators:
$$
\begin{align}
& \textbf{Theorem: Strict Quadratic-Form Characterization of Positive Invertible Operators} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional inner product space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}. \\[2mm]
& \quad \text{A self-adjoint operator } T \in \mathcal{L}(V) \text{ is a positive invertible operator if and only if} \\[3.5mm]
& \qquad \qquad \langle Tv, v \rangle > 0 \\[3.5mm]
& \quad \text{for every nonzero } v \in V.
\end{align}
$$
(see [[Proof of Strict Quadratic-Form Characterization of Positive Invertible Operators]])

Transferring this strict quadratic-form criterion to square matrices in $\mathbb{F}^{n, n}$ defines positive definite matrices:
$$
\begin{align}
& \textbf{Definition: Positive Definite Matrix} \\[5mm]
& \quad \text{A matrix } B \in \mathbb{F}^{n, n} \text{ is called \textit{positive definite} if } B^* = B \text{ and} \\[3.5mm]
& \qquad \qquad \langle Bx, x \rangle > 0 \\[3.5mm]
& \quad \text{for every nonzero } x \in \mathbb{F}^n \text{ (with respect to the Euclidean inner product).}
\end{align}
$$

>[!warning]+ Warning: Positive Definite versus Positive Semidefinite Terminology
>In [[Chapter 3 - Positive Operators|operator theory]], *positive* means $\langle Tv, v \rangle \ge 0$, whereas matrix analysis and statistics distinguish *positive semidefinite* ($\langle Bx, x \rangle \ge 0$ for all $x \in \mathbb{F}^n$) from *positive definite* ($\langle Bx, x \rangle > 0$ for all nonzero $x \in \mathbb{F}^n$). Every positive definite matrix is invertible and has strictly positive eigenvalues, whereas a positive semidefinite matrix may be singular with zero eigenvalues.

### Cholesky Factorization
Because a matrix $R$ is upper triangular if and only if its conjugate transpose $R^*$ is lower triangular (all entries above the diagonal equal $0$), combining the [[Chapter 3 - Positive Operators|equivalent characterizations of positive operators]] with [[Proof of QR Factorization|QR factorization]] yields the Cholesky factorization of every positive definite matrix:
$$
\begin{align}
& \textbf{Theorem: Cholesky Factorization} \\[5mm]
& \quad \text{Let } B \in \mathbb{F}^{n, n} \text{ be a positive definite matrix.} \\[2mm]
& \quad \text{Then there exists a unique upper-triangular matrix } R \in \mathbb{F}^{n, n} \text{ with only positive numbers on its diagonal such that} \\[3.5mm]
& \qquad \qquad B = R^* R.
\end{align}
$$
(see [[Proof of Cholesky Factorization]])

>[!danger]+ Intuition: Triangular Square Root of a Positive Definite Matrix
>Unlike the self-adjoint [[Chapter 3 - Positive Operators|positive square root]] $\sqrt{B}$, the Cholesky factor $R$ is upper triangular rather than self-adjoint, making $B = R^* R$ an exact lower-times-upper triangular factorization. For any nonzero $x \in \mathbb{F}^n$, $B = R^* R$ immediately exhibits the quadratic form as a sum of squares $\langle Bx, x \rangle = \|Rx\|^2 > 0$. Moreover, solving $Bx = b$ reduces to two triangular solves ($R^* y = b$ by forward substitution, followed by $Rx = y$ by back-substitution) at roughly half the computational cost of general Gaussian elimination.

>[!example]- Example: Cholesky Factorization of a 3-Asset Correlation Matrix for Correlated Factor Generation on $\mathbb{R}^3$
>In Monte Carlo portfolio simulation, correlated asset shocks $y = (y_1, y_2, y_3)^{\mathsf{T}}$ with target correlation matrix $B \in \mathbb{R}^{3, 3}$ are generated from independent standard normal draws $z = (z_1, z_2, z_3)^{\mathsf{T}}$ via the Cholesky factor $R$. Consider the 3-asset correlation matrix
>$$
>\begin{gather}
>B = \begin{pmatrix} 1 & 0.6 & 0 \\ 0.6 & 1 & 0.48 \\ 0 & 0.48 & 1 \end{pmatrix}.
>\end{gather}
>$$
>1. **Solving $B = R^{\mathsf{T}} R$ Entrywise:** Write the upper-triangular factor $R$ with positive diagonal entries as
>$$
>\begin{gather}
>R = \begin{pmatrix} r_{11} & r_{12} & r_{13} \\ 0 & r_{22} & r_{23} \\ 0 & 0 & r_{33} \end{pmatrix}, \qquad r_{11}, r_{22}, r_{33} > 0.
>\end{gather}
>$$
>Equating $R^{\mathsf{T}} R = B$ row by row yields:
>- Row 1 of $B$: $r_{11}^2 = 1 \implies r_{11} = 1$; then $r_{11} r_{12} = 0.6 \implies r_{12} = 0.6$, and $r_{11} r_{13} = 0 \implies r_{13} = 0$.
>- Row 2 of $B$: $r_{12}^2 + r_{22}^2 = 1 \implies 0.36 + r_{22}^2 = 1 \implies r_{22} = \sqrt{0.64} = 0.8$; then $r_{12} r_{13} + r_{22} r_{23} = 0.48 \implies 0.8\, r_{23} = 0.48 \implies r_{23} = 0.6$.
>- Row 3 of $B$: $r_{13}^2 + r_{23}^2 + r_{33}^2 = 1 \implies 0 + 0.36 + r_{33}^2 = 1 \implies r_{33} = \sqrt{0.64} = 0.8$.
>
>Hence the unique upper-triangular Cholesky factor is
>$$
>\begin{gather}
>R = \begin{pmatrix} 1 & 0.6 & 0 \\ 0 & 0.8 & 0.6 \\ 0 & 0 & 0.8 \end{pmatrix}.
>\end{gather}
>$$
>2. **Verification of Positive Definiteness:** Because $B = R^{\mathsf{T}} R$ with $R$ upper triangular and having strictly positive diagonal entries $1, 0.8, 0.8$, every nonzero $x = (x_1, x_2, x_3)^{\mathsf{T}} \in \mathbb{R}^3$ satisfies
>$$
>\begin{gather}
>\langle Bx, x \rangle = \|Rx\|^2 = (x_1 + 0.6x_2)^2 + (0.8x_2 + 0.6x_3)^2 + (0.8x_3)^2 > 0,
>\end{gather}
>$$
>confirming that $B$ is positive definite.
>
>3. **Correlated Factor Generation:** Given an independent standard normal vector $z = (z_1, z_2, z_3)^{\mathsf{T}}$ with $\mathbb{E}[zz^{\mathsf{T}}] = I_3$, setting $y = R^{\mathsf{T}} z$ produces the correlated shock vector
>$$
>\begin{gather}
>y = \begin{pmatrix} 1 & 0 & 0 \\ 0.6 & 0.8 & 0 \\ 0 & 0.6 & 0.8 \end{pmatrix}\begin{pmatrix} z_1 \\ z_2 \\ z_3 \end{pmatrix} = \begin{pmatrix} z_1 \\ 0.6 z_1 + 0.8 z_2 \\ 0.6 z_2 + 0.8 z_3 \end{pmatrix},
>\end{gather}
>$$
>which has covariance matrix $\mathbb{E}[yy^{\mathsf{T}}] = R^{\mathsf{T}} \mathbb{E}[zz^{\mathsf{T}}] R = R^{\mathsf{T}} R = B$. For the sample draw $z = (1, -0.5, 1.25)^{\mathsf{T}}$, the generated correlated asset shocks are $y = (1, 0.2, 0.7)^{\mathsf{T}}$.
