---
dg-publish: true
---
# Invariant Subspaces
Modules 1 through 4 established the axiomatic structure of vector spaces over $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$, the invariants of dimension, the theory of linear maps, matrices, isomorphisms, quotients, and duality, and the factorization architecture of polynomials in $\mathcal{P}(\mathbb{F})$. Whereas [[Chapter 1 - Vector Space of Linear Maps]] and [[Chapter 2 - Null Spaces and Ranges]] studied general linear maps $T \in \mathcal{L}(V, W)$ between potentially distinct vector spaces, the deepest structural theory arises when the domain and codomain coincide—that is, when $T \in \mathcal{L}(V)$ is a *linear operator* on $V$. Because a linear operator maps $V$ back into $V$, it can be iterated to form powers $T^m$, combined into operator polynomials $p(T)$, and restricted to subspaces that $T$ preserves.

Throughout this chapter, $\mathbb{F}$ denotes either $\mathbb{R}$ or $\mathbb{C}$ in the sense of [[Chapter 1 - Scalar Fields and Coordinate Spaces]], $V$ denotes a vector space over $\mathbb{F}$ (not necessarily finite-dimensional unless explicitly stated), and $\mathcal{L}(V) := \mathcal{L}(V, V)$ and $I_V \in \mathcal{L}(V)$ denote the space of linear operators and the identity operator introduced in [[Chapter 1 - Vector Space of Linear Maps]]. Building upon [[Chapter 3 - Subspaces, Sums, and Direct Sums]], [[Chapter 1 - Span and Linear Independence]], [[Chapter 3 - Dimension]], [[Chapter 4 - Invertibility and Isomorphisms]], [[Chapter 5 - Products and Quotients of Vector Spaces]], [[Chapter 6 - Duality]], and [[Chapter 1 - Polynomials and Factorization]], this chapter develops invariant subspaces, eigenvalues and eigenvectors, finite-dimensional spectral bounds, quotient operators, similarity and duality invariance, complexification symmetry, operator polynomials, and the breakdown of finite-dimensional spectral equivalences in infinite dimensions.

---
# Invariant Subspaces and One-Dimensional Geometry

### Invariant Subspaces, Operator Restrictions, and Canonical Examples
To analyze a complicated operator $T \in \mathcal{L}(V)$ by decomposing $V = V_1 \oplus \cdots \oplus V_m$ into smaller subspaces (in the sense of [[Chapter 3 - Subspaces, Sums, and Direct Sums]]), the restriction of $T$ to each summand $V_k$ can be iterated as an operator on $V_k$ only if $T$ sends every vector of $V_k$ back into $V_k$. This self-containment requirement defines an *invariant subspace*:
$$
\begin{align}
& \textbf{Definition: Invariant Subspace and Operator Restriction} \\[5mm]
& \quad \text{Let } V \text{ be a vector space over } \mathbb{F}\text{, let } T \in \mathcal{L}(V) \text{ be a linear operator on } V\text{, and let } U \text{ be a subspace of } V. \\[3.5mm]
& \qquad \text{1. } U \text{ is called \textit{invariant under } } T \text{ (or } T\text{-\textit{invariant})} \text{ if } Tu \in U \text{ for every } u \in U. \\[2mm]
& \qquad \text{2. Whenever } U \text{ is invariant under } T\text{, the \textit{restriction operator} } T|_U : U \to U \text{ is defined by} \\[3.5mm]
& \qquad \qquad (T|_U)(u) := Tu \qquad \text{for every } u \in U.
\end{align}
$$

>[!danger]+ Intuition: Self-Contained Subsystems Under Repeated Evolution
>Viewing $v \mapsto Tv$ as one discrete step of a linear dynamical law on $V$, an invariant subspace $U$ is a closed sub-regime: any state starting inside $U$ remains inside $U$ after one step $Tu \in U$, after two steps $T^2 u \in U$, and after any number of steps. Restricting $T$ to $U$ therefore yields a genuine self-contained operator $T|_U \in \mathcal{L}(U)$ on a smaller vector space.

Every linear operator $T \in \mathcal{L}(V)$ admits four canonical invariant subspaces—some of which may coincide, for instance when $T$ is invertible so that $\operatorname{null} T = \{0_V\}$ and $\operatorname{range} T = V$—alongside two sufficient inclusion conditions expressed in terms of $\operatorname{null} T$ and $\operatorname{range} T$ from [[Chapter 2 - Null Spaces and Ranges]]:
$$
\begin{align}
& \textbf{Proposition: Canonical Invariant Subspaces of a Linear Operator} \\[5mm]
& \quad \text{Let } V \text{ be a vector space over } \mathbb{F} \text{ and let } T \in \mathcal{L}(V). \text{ Then:} \\[3.5mm]
& \qquad \text{1. For every } T\text{-invariant subspace } U \text{ of } V\text{, the restriction } T|_U \text{ belongs to } \mathcal{L}(U). \\[2mm]
& \qquad \text{2. Each of the four subspaces } \{0_V\}\text{, } V\text{, } \operatorname{null} T\text{, and } \operatorname{range} T \text{ is invariant under } T. \\[2mm]
& \qquad \text{3. If } U \text{ is a subspace of } V \text{ satisfying either } U \subseteq \operatorname{null} T \text{ or } \operatorname{range} T \subseteq U\text{, then } U \text{ is invariant under } T.
\end{align}
$$
(see [[Proof of Canonical Invariant Subspaces of a Linear Operator]])

Furthermore, the collection of all $T$-invariant subspaces of $V$ is closed under finite sums and arbitrary intersections (in the sense of [[Chapter 3 - Subspaces, Sums, and Direct Sums]]), forming a complete sublattice of the lattice of subspaces of $V$:
$$
\begin{align}
& \textbf{Proposition: Lattice Closure of Invariant Subspaces under Sums and Arbitrary Intersections} \\[5mm]
& \quad \text{Let } V \text{ be a vector space over } \mathbb{F} \text{ and let } T \in \mathcal{L}(V). \text{ Then:} \\[3.5mm]
& \qquad \text{1. If } V_1, \dots, V_m \text{ are subspaces of } V \text{ invariant under } T\text{, then } V_1 + \cdots + V_m \text{ is invariant under } T. \\[2mm]
& \qquad \text{2. If } \{U_\alpha\}_{\alpha \in A} \text{ is any nonempty collection of subspaces of } V \text{ invariant under } T\text{, then } \bigcap_{\alpha \in A} U_\alpha \text{ is invariant under } T.
\end{align}
$$
(see [[Proof of Lattice Closure of Invariant Subspaces under Sums and Arbitrary Intersections]])

### Eigenvalues, Eigenvectors, and One-Dimensional Invariant Subspaces
In contrast to the minimal and maximal invariant subspaces $\{0_V\}$ and $V$, the simplest nontrivial invariant subspaces have dimension $1$. Because every one-dimensional subspace of $V$ has the form $U = \operatorname{span}(v) = \{\lambda v : \lambda \in \mathbb{F}\}$ for some nonzero vector $v \in V \setminus \{0_V\}$ ([[Chapter 1 - Span and Linear Independence]]), invariance of $U$ under $T$ requires $Tv \in \operatorname{span}(v)$—meaning $Tv = \lambda v$ for a scalar $\lambda \in \mathbb{F}$. This geometric condition isolates the *eigenvalues* and *eigenvectors* of $T$:
$$
\begin{align}
& \textbf{Definition: Eigenvalue and Eigenvector of a Linear Operator} \\[5mm]
& \quad \text{Let } V \text{ be a vector space over } \mathbb{F} \text{ and let } T \in \mathcal{L}(V). \\[3.5mm]
& \qquad \text{1. A scalar } \lambda \in \mathbb{F} \text{ is called an \textit{eigenvalue} of } T \text{ if there exists } v \in V \text{ such that } v \neq 0_V \text{ and } Tv = \lambda v. \\[2mm]
& \qquad \text{2. If } \lambda \in \mathbb{F} \text{ is an eigenvalue of } T\text{, a vector } v \in V \text{ is called an \textit{eigenvector} of } T \text{ corresponding to } \lambda \\[2mm]
& \qquad \quad \text{if } v \neq 0_V \text{ and } Tv = \lambda v \text{ (equivalently, } v \in \operatorname{null}(T - \lambda I_V) \setminus \{0_V\}\text{).} \\[2mm]
& \qquad \text{3. The set of all eigenvalues of } T \text{ in } \mathbb{F} \text{ is denoted by } \sigma(T) := \{\lambda \in \mathbb{F} : \lambda \text{ is an eigenvalue of } T\}.
\end{align}
$$

>[!info]+ Remark: Terminology for $\sigma(T)$ in Finite and Infinite Dimensions
>In finite dimensions, $\sigma(T)$ coincides with the full spectrum of $T$, namely the set of all scalars $\lambda \in \mathbb{F}$ for which $T - \lambda I_V$ fails to be invertible. On infinite-dimensional spaces, $\sigma(T)$ as defined above denotes the *eigenvalue set* (or *point spectrum*) of $T$, which can be strictly smaller than the set of scalars $\lambda$ for which $T - \lambda I_V$ is not invertible.

>[!warning]+ Warning: Exclusion of the Zero Vector and Real-Field Rotations
>Two structural restrictions in *Definition: Eigenvalue and Eigenvector of a Linear Operator* require careful attention:
>1. **Zero Vector Never an Eigenvector:** By item 1 of *Proposition: Preservation of Additive Identity, Inverses, and Finite Linear Combinations* in [[Chapter 1 - Vector Space of Linear Maps]], $T(0_V) = 0_V = \lambda 0_V$ for every scalar $\lambda \in \mathbb{F}$. Permitting $v = 0_V$ would make every scalar in $\mathbb{F}$ an eigenvalue of every operator. Accordingly, eigenvectors are strictly nonzero vectors, whereas $\lambda = 0_{\mathbb{F}}$ is a valid eigenvalue whenever $\operatorname{null} T \neq \{0_V\}$.
>2. **Real Operators Need Not Possess Eigenvalues:** Consider the counterclockwise $90^\circ$ rotation $R \in \mathcal{L}(\mathbb{R}^2)$ defined by $R(x, y) := (-y, x)$. For any $(x, y) \in \mathbb{R}^2$ and $\lambda \in \mathbb{R}$, the equation $R(x, y) = \lambda(x, y)$ forces $-y = \lambda x$ and $x = \lambda y$, whence $-y = \lambda^2 y$, i.e., $(1 + \lambda^2)y = 0$. Since $1 + \lambda^2 \ge 1 > 0$ for all $\lambda \in \mathbb{R}$, this forces $y = 0$ and hence $x = 0$. Thus $\sigma(R) = \emptyset$ over $\mathbb{R}$ (and $R$ admits no one-dimensional invariant subspaces in $\mathbb{R}^2$). Passing to $\mathbb{C}^2$ via $T(w, z) := (-z, w)$ yields $\lambda^2 = -1$, producing eigenvalues $\lambda = i$ and $\lambda = -i$ with eigenvectors $(w, -iw)$ and $(w, iw)$ ($w \in \mathbb{C} \setminus \{0\}$).

The geometric equivalence between one-dimensional invariant subspaces and eigenvectors holds over arbitrary vector spaces without dimensional hypotheses:
$$
\begin{align}
& \textbf{Proposition: One-Dimensional Invariant Subspace Correspondence} \\[5mm]
& \quad \text{Let } V \text{ be a vector space over } \mathbb{F}\text{, let } T \in \mathcal{L}(V)\text{, and let } v \in V \setminus \{0_V\}. \text{ Then:} \\[3.5mm]
& \qquad \text{1. The one-dimensional subspace } \operatorname{span}(v) \text{ is invariant under } T \text{ if and only if } v \text{ is an eigenvector of } T. \\[2mm]
& \qquad \text{2. } T \text{ has an eigenvalue in } \mathbb{F} \text{ if and only if } V \text{ contains a one-dimensional subspace invariant under } T.
\end{align}
$$
(see [[Proof of One-Dimensional Invariant Subspace Correspondence]])

```easy-tikz
title $\text{One-Dimensional Invariant Eigenline vs. } 90^\circ \text{ Rotation in } \mathbb{R}^2$
xlabel $x_1$
ylabel $x_2$
show x from -3.5 to 3.5 and y from -3.0 to 3.2
axes in the middle
equal scale
size 12 x 8
draw a line from (-3.0, -1.5) to (3.0, 1.5) in teal, dashed
draw an arrow from (0.0, 0.0) to (1.4, 0.7) in teal, very thick
draw an arrow from (0.0, 0.0) to (2.6, 1.3) in green, thick
draw an arrow from (0.0, 0.0) to (-1.2, 2.0) in orange, very thick
draw an arrow from (0.0, 0.0) to (-2.0, -1.2) in red, very thick
mark (1.4, 0.7), in teal, large
mark (2.6, 1.3), in green, large
mark (-1.2, 2.0), in orange, large
mark (-2.0, -1.2), in red, large
write "$v$" at (1.35, 0.45) in teal, below
write "$Tv = \\lambda v \\in \\operatorname{span}(v)$" at (2.45, 1.55) in green, above
write "$w$" at (-1.3, 2.15) in orange, left
write "$Rw = (-w_2, w_1) \\notin \\operatorname{span}(w)$" at (-1.85, -1.45) in red, below
```

### Equivalent Conditions and Spectral Upper Bounds in Finite Dimensions
Because $Tv = \lambda v$ is equivalent to $(T - \lambda I_V)v = 0_V$, the existence of an eigenvector for $\lambda$ is equivalent to non-injectivity of $T - \lambda I_V$ ([[Chapter 2 - Null Spaces and Ranges]]). When $V$ is finite-dimensional, *Theorem: Equivalence of Invertibility, Injectivity, and Surjectivity on Equidimensional Spaces* in [[Chapter 4 - Invertibility and Isomorphisms]] equates non-injectivity of $T - \lambda I_V$ with non-surjectivity and non-invertibility:
$$
\begin{align}
& \textbf{Theorem: Equivalent Conditions for Eigenvalues on Finite-Dimensional Spaces} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional vector space over } \mathbb{F}\text{, let } T \in \mathcal{L}(V)\text{, and let } \lambda \in \mathbb{F}. \\[3.5mm]
& \quad \text{Then the following four conditions are equivalent:} \\[2mm]
& \qquad \text{(a) } \lambda \text{ is an eigenvalue of } T. \\[2mm]
& \qquad \text{(b) } T - \lambda I_V \text{ is not injective.} \\[2mm]
& \qquad \text{(c) } T - \lambda I_V \text{ is not surjective.} \\[2mm]
& \qquad \text{(d) } T - \lambda I_V \text{ is not invertible.}
\end{align}
$$
(see [[Proof of Equivalent Conditions for Eigenvalues on Finite-Dimensional Spaces]])

Eigenvectors belonging to distinct eigenvalues cannot satisfy any nontrivial linear relation; applying $(T - \lambda_m I_V)$ to a minimal counterexample annihilates the last vector while rescaling all preceding vectors by nonzero factors $\lambda_k - \lambda_m$:
$$
\begin{align}
& \textbf{Theorem: Linear Independence of Eigenvectors for Distinct Eigenvalues} \\[5mm]
& \quad \text{Let } V \text{ be a vector space over } \mathbb{F} \text{ and let } T \in \mathcal{L}(V). \\[3.5mm]
& \quad \text{Suppose } \lambda_1, \dots, \lambda_m \in \mathbb{F} \text{ are distinct eigenvalues of } T \text{ and } v_1, \dots, v_m \in V \text{ are corresponding eigenvectors.} \\[2mm]
& \quad \text{Then the list } v_1, \dots, v_m \text{ is linearly independent in } V.
\end{align}
$$
(see [[Proof of Linear Independence of Eigenvectors for Distinct Eigenvalues]])

Combining *Theorem: Linear Independence of Eigenvectors for Distinct Eigenvalues* with the dimension bound in *Theorem: Length of a Linearly Independent List Bounds the Length of a Spanning List* ([[Chapter 1 - Span and Linear Independence]]) immediately caps the number of distinct eigenvalues of any operator on a finite-dimensional space by $\dim V$:
$$
\begin{align}
& \textbf{Corollary: Finite-Dimensional Upper Bound on Distinct Eigenvalues} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional vector space over } \mathbb{F} \text{ and let } T \in \mathcal{L}(V). \\[3.5mm]
& \quad \text{Then } T \text{ has at most } \dim V \text{ distinct eigenvalues.}
\end{align}
$$
(see [[Proof of Finite-Dimensional Upper Bound on Distinct Eigenvalues]])

For operators of low rank, an even sharper bound holds: every eigenvector corresponding to a nonzero eigenvalue $\lambda \neq 0_{\mathbb{F}}$ satisfies $v = \lambda^{-1}Tv \in \operatorname{range} T$, confining all nonzero eigenvalues to $\operatorname{range} T$ and leaving at most one additional eigenvalue at $0_{\mathbb{F}}$:
$$
\begin{align}
& \textbf{Proposition: Rank-Tight Upper Bound on Distinct Eigenvalues} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional vector space over } \mathbb{F} \text{ and let } T \in \mathcal{L}(V). \\[3.5mm]
& \quad \text{Then } T \text{ has at most } 1 + \dim\operatorname{range} T \text{ distinct eigenvalues.}
\end{align}
$$
(see [[Proof of Rank-Tight Upper Bound on Distinct Eigenvalues]])

>[!example]- Example: Normal-Mode Invariant Lines in a Coupled Two-Mass Harmonic Oscillator (Classical Mechanics)
>Two equal unit masses oscillate along a frictionless track, anchored to rigid walls by springs of stiffness $k_1 = 2$ and joined by a coupling spring of stiffness $k_{12} = 3$. By Hooke's law, the restoring-force stiffness operator $K \in \mathcal{L}(\mathbb{R}^2)$ acting on displacement vectors $(x_1, x_2) \in \mathbb{R}^2$ is given by:
>$$
>\begin{gather}
>K(x_1, x_2) := (5x_1 - 3x_2,\; -3x_1 + 5x_2). \tag{1}
>\end{gather}
>$$
>Determine all eigenvalues and eigenvectors of $K$, verify *Theorem: Linear Independence of Eigenvectors for Distinct Eigenvalues* and *Corollary: Finite-Dimensional Upper Bound on Distinct Eigenvalues*, and exhibit the resulting one-dimensional invariant subspaces of $\mathbb{R}^2$.
>
>**Step 1 (Set Up the Eigenvalue System via Non-Injectivity):**
>By *Theorem: Equivalent Conditions for Eigenvalues on Finite-Dimensional Spaces*, $\lambda \in \mathbb{R}$ is an eigenvalue of $K$ if and only if $(K - \lambda I_{\mathbb{R}^2})(x_1, x_2) = (0, 0)$ admits a nonzero solution $(x_1, x_2) \neq (0, 0)$. Using step 1, this homogeneous system reads:
>$$
>\begin{gather}
>(5 - \lambda)x_1 - 3x_2 = 0, \qquad -3x_1 + (5 - \lambda)x_2 = 0. \tag{2}
>\end{gather}
>$$
>
>**Step 2 (Solve for the Eigenvalues and Normal-Mode Eigenvectors):**
>From the first equation of step 2, $3x_2 = (5 - \lambda)x_1$. Multiplying the second equation of step 2 by $3$ and substituting $3x_2 = (5 - \lambda)x_1$ gives:
>$$
>\begin{gather}
>\big((5 - \lambda)^2 - 9\big)x_1 = (2 - \lambda)(8 - \lambda)x_1 = 0. \tag{3}
>\end{gather}
>$$
>If $x_1 = 0$, the first equation of step 2 forces $3x_2 = 0$, hence $(x_1, x_2) = (0, 0)$, which is excluded for eigenvectors. Therefore $x_1 \neq 0$, so step 3 forces $\lambda = 2$ or $\lambda = 8$:
>- For $\lambda_1 = 2$: step 2 yields $3x_1 - 3x_2 = 0$, so $x_2 = x_1$. Selecting $v_1 := (1, 1)$ gives $K(1, 1) = (2, 2) = 2(1, 1)$, representing the symmetric in-phase normal mode in which both masses move together without stretching the coupling spring.
>- For $\lambda_2 = 8$: step 2 yields $-3x_1 - 3x_2 = 0$, so $x_2 = -x_1$. Selecting $v_2 := (1, -1)$ gives $K(1, -1) = (8, -8) = 8(1, -1)$, representing the antisymmetric out-of-phase normal mode in which the masses move in opposite directions.
>
>**Step 3 (Verify Linear Independence, Spectral Bound, and Invariant Line Decomposition):**
>The operator $K$ has $2 = \dim \mathbb{R}^2$ distinct eigenvalues $\sigma(K) = \{2, 8\}$, saturating *Corollary: Finite-Dimensional Upper Bound on Distinct Eigenvalues*. Because $2 \neq 8$, *Theorem: Linear Independence of Eigenvectors for Distinct Eigenvalues* guarantees that $v_1, v_2$ is linearly independent in $\mathbb{R}^2$ (and forms a basis by [[Chapter 3 - Dimension]]). By *Proposition: One-Dimensional Invariant Subspace Correspondence*, $U_1 := \operatorname{span}(v_1)$ and $U_2 := \operatorname{span}(v_2)$ are $K$-invariant one-dimensional subspaces yielding $\mathbb{R}^2 = U_1 \oplus U_2$, decoupling the two-mass dynamics into two independent one-dimensional harmonic equations.

---
# Quotient Operators, Similarity, Duality, Products, and Complexification

### Quotient Operators on Invariant Subspaces
In [[Chapter 5 - Products and Quotients of Vector Spaces]], quotienting $V$ by a subspace $U$ collapses every translate $v + U$ to a single coset in $V/U$ via the canonical quotient map $\pi(v) := v + U$. When $U$ is invariant under $T \in \mathcal{L}(V)$, two vectors in the same coset differ by $u \in U$, so their images under $T$ differ by $Tu \in U$ and therefore lie in the same coset. Consequently, $T$ induces a well-defined linear operator on $V/U$:
$$
\begin{align}
& \textbf{Definition: Quotient Operator on an Invariant Subspace} \\[5mm]
& \quad \text{Let } V \text{ be a vector space over } \mathbb{F}\text{, let } T \in \mathcal{L}(V)\text{, and let } U \text{ be a subspace of } V \text{ invariant under } T. \\[3.5mm]
& \quad \text{The \textit{quotient operator} } T/U \in \mathcal{L}(V/U) \text{ on the quotient space } V/U \text{ is defined for every } v \in V \text{ by:} \\[3.5mm]
& \qquad \qquad (T/U)(v + U) := Tv + U.
\end{align}
$$

When $V$ is finite-dimensional, every eigenvalue of the quotient operator $T/U$ must also be an eigenvalue of $T$—a critical reduction mechanism for inductive operator decompositions:
$$
\begin{align}
& \textbf{Proposition: Well-Definedness, Linearity, and Spectral Inclusion of Quotient Operators} \\[5mm]
& \quad \text{Let } V \text{ be a vector space over } \mathbb{F}\text{, let } T \in \mathcal{L}(V)\text{, and let } U \text{ be a subspace of } V \text{ invariant under } T. \text{ Then:} \\[3.5mm]
& \qquad \text{1. \textit{Well-Definedness:}} \quad \text{If } v_1 + U = v_2 + U \text{ in } V/U\text{, then } Tv_1 + U = Tv_2 + U\text{, so } T/U \text{ is a well-defined function.} \\[2mm]
& \qquad \text{2. \textit{Linearity and Intertwining:}} \quad T/U \in \mathcal{L}(V/U)\text{, and } (T/U) \circ \pi = \pi \circ T\text{, where } \pi : V \to V/U \text{ is } \pi(v) := v + U. \\[2mm]
& \qquad \text{3. \textit{Spectral Inclusion in Finite Dimensions:}} \quad \text{If } V \text{ is finite-dimensional, then } \sigma(T/U) \subseteq \sigma(T).
\end{align}
$$
(see [[Proof of Well-Definedness, Linearity, and Spectral Inclusion of Quotient Operators]])

```easy-tikz
title $\text{Commutative Diagram of the Quotient Operator } T/U \text{ via } (T/U) \circ \pi = \pi \circ T$
xlabel $x_1$
ylabel $x_2$
show x from 0.0 to 12.0 and y from 0.0 to 6.8
axes on the edges
equal scale
size 12 x 8
draw an arrow from (3.0, 5.2) to (9.0, 5.2) in teal, very thick
draw an arrow from (2.2, 4.4) to (2.2, 1.8) in orange, very thick
draw an arrow from (9.8, 4.4) to (9.8, 1.8) in orange, very thick
draw an arrow from (3.2, 1.2) to (8.8, 1.2) in green, very thick
draw a segment from (4.2, 3.2) to (7.8, 3.2) in purple, dashed
mark (2.2, 5.2), in teal, large
mark (9.8, 5.2), in teal, large
mark (2.2, 1.2), in green, large
mark (9.8, 1.2), in green, large
write "$V$" at (1.7, 5.2) in teal, left
write "$V$" at (10.3, 5.2) in teal, right
write "$V/U$" at (1.7, 1.2) in green, left
write "$V/U$" at (10.3, 1.2) in green, right
write "$v$" at (2.2, 5.7) in black, above
write "$Tv$" at (9.8, 5.7) in black, above
write "$v + U$" at (2.2, 0.7) in black, below
write "$Tv + U$" at (9.8, 0.7) in black, below
write "$T$" at (6.0, 5.5) in teal, above
write "$\\pi$" at (1.75, 3.1) in orange, left
write "$\\pi$" at (10.25, 3.1) in orange, right
write "$T/U$" at (6.0, 0.85) in green, below
write "$(T/U) \\circ \\pi = \\pi \\circ T$" at (6.0, 3.45) in purple, above
```

>[!warning]+ Warning: Finite-Dimensionality Is Required for $\sigma(T/U) \subseteq \sigma(T)$
>In item 3 of *Proposition: Well-Definedness, Linearity, and Spectral Inclusion of Quotient Operators*, dropping the finite-dimensionality hypothesis on $V$ invalidates the inclusion $\sigma(T/U) \subseteq \sigma(T)$. On $\mathbb{F}^\infty$, the forward shift $R(z_1, z_2, \dots) := (0_{\mathbb{F}}, z_1, z_2, \dots)$ has $\sigma(R) = \emptyset$ (as proved below in *Proposition: Spectral Divergence of Shift Operators in Infinite Dimensions*), yet $U := \operatorname{range} R = \{(0_{\mathbb{F}}, w_1, w_2, \dots)\}$ is $R$-invariant and satisfies $(R/U)(e_1 + U) = R e_1 + U = U = 0_{\mathbb{F}^\infty / U}$ with $e_1 + U \neq 0_{\mathbb{F}^\infty / U}$, making $0_{\mathbb{F}} \in \sigma(R/U) \setminus \sigma(R)$.

### Similarity, Operator Products, and Dual Operators
Conjugating an operator $T \in \mathcal{L}(V)$ by an invertible operator $S \in \mathcal{L}(V)$ changes the coordinate representation of $T$ without altering its intrinsic spectral geometry:
$$
\begin{align}
& \textbf{Proposition: Eigenvalue and Eigenvector Invariance under Similarity} \\[5mm]
& \quad \text{Let } V \text{ be a vector space over } \mathbb{F}\text{, let } T \in \mathcal{L}(V)\text{, and let } S \in \mathcal{L}(V) \text{ be invertible.} \\[3.5mm]
& \qquad \text{1. } \sigma(S^{-1}TS) = \sigma(T) \text{ (that is, } T \text{ and } S^{-1}TS \text{ have the exact same eigenvalues).} \\[2mm]
& \qquad \text{2. For each } \lambda \in \mathbb{F}\text{, a vector } v \in V \text{ is an eigenvector of } T \text{ corresponding to } \lambda \text{ if and only if} \\[2mm]
& \qquad \quad S^{-1}v \text{ is an eigenvector of } S^{-1}TS \text{ corresponding to } \lambda \text{ (equivalently, } w \in V \text{ is an eigenvector of } S^{-1}TS \\[2mm]
& \qquad \quad \text{corresponding to } \lambda \text{ if and only if } Sw \text{ is an eigenvector of } T \text{ corresponding to } \lambda\text{).}
\end{align}
$$
(see [[Proof of Eigenvalue and Eigenvector Invariance under Similarity]])

Although linear operators on spaces of dimension at least two do not commute in general ([[Chapter 1 - Vector Space of Linear Maps]]), reversing the order of two operators $S, T \in \mathcal{L}(V)$ on a finite-dimensional space leaves the eigenvalue set unchanged. Likewise, passing from $T \in \mathcal{L}(V)$ to its dual operator $T' \in \mathcal{L}(V')$ (in the sense of [[Chapter 6 - Duality]]) preserves all eigenvalues:
$$
\begin{align}
& \textbf{Proposition: Spectral Invariance of Operator Products and Dual Operators} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional vector space over } \mathbb{F} \text{ and let } S, T \in \mathcal{L}(V). \text{ Then:} \\[3.5mm]
& \qquad \text{1. \textit{Product Commutation Invariance:}} \quad \sigma(ST) = \sigma(TS). \\[2mm]
& \qquad \text{2. \textit{Duality Invariance:}} \quad \sigma(T') = \sigma(T)\text{, where } T' \in \mathcal{L}(V') \text{ is the dual operator of } T.
\end{align}
$$
(see [[Proof of Spectral Invariance of Operator Products and Dual Operators]])

### Complexification and Unit-Sum Matrix Operators
In [[Chapter 2 - Null Spaces and Ranges]], every real linear operator $T \in \mathcal{L}(V)$ on a real vector space $V$ lifts to its complexification $T_{\mathbb{C}} \in \mathcal{L}(V_{\mathbb{C}})$ via $T_{\mathbb{C}}(u + iv) := Tu + iTv$ ($u, v \in V$). Complexification faithfully preserves all real eigenvalues of $T$ while forcing any nonreal eigenvalues of $T_{\mathbb{C}}$ to appear in complex-conjugate pairs:
$$
\begin{align}
& \textbf{Proposition: Eigenvalue Correspondence under Complexification and Conjugate Symmetry} \\[5mm]
& \quad \text{Let } V \text{ be a real vector space (over } \mathbb{R}\text{) and let } T \in \mathcal{L}(V) \text{ with complexification } T_{\mathbb{C}} \in \mathcal{L}(V_{\mathbb{C}}). \text{ Then:} \\[3.5mm]
& \qquad \text{1. A real scalar } \lambda \in \mathbb{R} \text{ is an eigenvalue of } T \text{ if and only if } \lambda \text{ is an eigenvalue of } T_{\mathbb{C}}. \\[2mm]
& \qquad \text{2. A complex scalar } \lambda \in \mathbb{C} \text{ is an eigenvalue of } T_{\mathbb{C}} \text{ if and only if } \overline{\lambda} \text{ is an eigenvalue of } T_{\mathbb{C}}\text{;} \\[2mm]
& \qquad \quad \text{more specifically, } u + iv \in V_{\mathbb{C}} \text{ (} u, v \in V \text{) is an eigenvector of } T_{\mathbb{C}} \text{ corresponding to } \lambda \text{ if and only if} \\[2mm]
& \qquad \quad u - iv \text{ is an eigenvector of } T_{\mathbb{C}} \text{ corresponding to } \overline{\lambda}.
\end{align}
$$
(see [[Proof of Eigenvalue Correspondence under Complexification and Conjugate Symmetry]])

When an operator $T \in \mathcal{L}(\mathbb{F}^{n, 1})$ acts on column vectors by $Tx := Ax$ for a square matrix $A \in \mathbb{F}^{n, n}$ ([[Chapter 3 - Matrices]], [[Chapter 4 - Invertibility and Isomorphisms]]), unit row sums produce an explicit eigenvector of $T$ at $\lambda = 1_{\mathbb{F}}$, while unit column sums produce an explicit eigenvector of $T'$ at $\lambda = 1_{\mathbb{F}}$ and hence guarantee $1_{\mathbb{F}} \in \sigma(T)$ by duality invariance:
$$
\begin{align}
& \textbf{Proposition: Unit Eigenvalue for Row-Unit-Sum and Column-Unit-Sum Operators} \\[5mm]
& \quad \text{Let } n \text{ be a positive integer, let } A \in \mathbb{F}^{n, n}\text{, and define } T \in \mathcal{L}(\mathbb{F}^{n, 1}) \text{ by } Tx := Ax \text{ for all } x \in \mathbb{F}^{n, 1}. \\[3.5mm]
& \qquad \text{1. If } \sum_{k=1}^n A_{j, k} = 1_{\mathbb{F}} \text{ for every } j \in \{1, \dots, n\} \text{ (each row sums to } 1_{\mathbb{F}}\text{), then } 1_{\mathbb{F}} \in \sigma(T) \text{ with eigenvector } (1_{\mathbb{F}}, \dots, 1_{\mathbb{F}})^{\mathrm{t}}. \\[2mm]
& \qquad \text{2. If } \sum_{j=1}^n A_{j, k} = 1_{\mathbb{F}} \text{ for every } k \in \{1, \dots, n\} \text{ (each column sums to } 1_{\mathbb{F}}\text{), then } 1_{\mathbb{F}} \in \sigma(T).
\end{align}
$$
(see [[Proof of Unit Eigenvalue for Row-Unit-Sum and Column-Unit-Sum Operators]])

>[!example]- Example: Age-Structured Leslie Population Operator and Complexified Oscillatory Modes (Biology)
>In population ecology, an age-structured organism with juveniles ($x_1$), subadults ($x_2$), and reproductive adults ($x_3$) evolves annually according to the linear operator $L \in \mathcal{L}(\mathbb{R}^{3, 1})$ defined by $Lx := Ax$, where:
>$$
>\begin{gather}
>A := \begin{pmatrix} 0 & 4 & 16 \\ \frac{1}{2} & 0 & 0 \\ 0 & \frac{1}{2} & 0 \end{pmatrix}. \tag{4}
>\end{gather}
>$$
>Find all real eigenvalues and eigenvectors of $L$, pass to the complexification $L_{\mathbb{C}} \in \mathcal{L}((\mathbb{R}^{3, 1})_{\mathbb{C}})$ to determine all complex eigenvalues and conjugate eigenvector pairs guaranteed by *Proposition: Eigenvalue Correspondence under Complexification and Conjugate Symmetry*, and verify *Theorem: Linear Independence of Eigenvectors for Distinct Eigenvalues*.
>
>**Step 1 (Solve $Lx = \lambda x$ over $\mathbb{R}$):**
>For $x = (x_1, x_2, x_3)^{\mathrm{t}} \in \mathbb{R}^{3, 1}$ and $\lambda \in \mathbb{R}$, step 4 writes $Lx = \lambda x$ as the coupled system:
>$$
>\begin{gather}
>4x_2 + 16x_3 = \lambda x_1, \qquad \frac{1}{2}x_1 = \lambda x_2, \qquad \frac{1}{2}x_2 = \lambda x_3. \tag{5}
>\end{gather}
>$$
>If $\lambda = 0$, the second and third equations of step 5 force $x_1 = 0$ and $x_2 = 0$, and the first equation then forces $16x_3 = 0$, giving $x = 0_{\mathbb{R}^{3, 1}}$. Hence $0 \notin \sigma(L)$. For $\lambda \neq 0$, the second and third equations of step 5 express $x_2 = \frac{1}{2\lambda}x_1$ and $x_3 = \frac{1}{4\lambda^2}x_1$. Because $x \neq 0_{\mathbb{R}^{3, 1}}$ requires $x_1 \neq 0$, substituting into the first equation of step 5 and dividing by $x_1$ yields:
>$$
>\begin{gather}
>\frac{2}{\lambda} + \frac{4}{\lambda^2} = \lambda \iff \lambda^3 - 2\lambda - 4 = (\lambda - 2)(\lambda^2 + 2\lambda + 2) = 0. \tag{6}
>\end{gather}
>$$
>Completing the square gives $\lambda^2 + 2\lambda + 2 = (\lambda + 1)^2 + 1 \ge 1 > 0$ for all $\lambda \in \mathbb{R}$, so $\lambda_1 = 2$ is the sole real eigenvalue of $L$. Setting $x_3 = 1$ gives $x_2 = 2\lambda_1 x_3 = 4$ and $x_1 = 2\lambda_1 x_2 = 16$, so the stable age-distribution eigenvector is $v_1 := (16, 4, 1)^{\mathrm{t}}$ ($L v_1 = (32, 8, 2)^{\mathrm{t}} = 2v_1$).
>
>**Step 2 (Pass to the Complexification $L_{\mathbb{C}}$):**
>By *Proposition: Eigenvalue Correspondence under Complexification and Conjugate Symmetry*, $\lambda_1 = 2$ remains an eigenvalue of $L_{\mathbb{C}}$ with eigenvector $v_1 + i0_{\mathbb{R}^{3, 1}}$. Solving $\lambda^2 + 2\lambda + 2 = 0$ over $\mathbb{C}$ yields the nonreal conjugate pair $\lambda_2 := -1 + i$ and $\lambda_3 := \overline{\lambda_2} = -1 - i$. Evaluating $x_2 = 2\lambda x_3$ and $x_1 = 4\lambda^2 x_3$ at $x_3 = 1$ and $\lambda_2 = -1 + i$ (with $\lambda_2^2 = -2i$) produces:
>$$
>\begin{gather}
>w := (-8i,\; -2 + 2i,\; 1)^{\mathrm{t}} = (0, -2, 1)^{\mathrm{t}} + i(-8, 2, 0)^{\mathrm{t}} =: u + iv \in (\mathbb{R}^{3, 1})_{\mathbb{C}}. \tag{7}
>\end{gather}
>$$
>Direct computation verifies $L_{\mathbb{C}} w = (8 + 8i, -4i, -1 + i)^{\mathrm{t}} = (-1 + i)w$. By item 2 of *Proposition: Eigenvalue Correspondence under Complexification and Conjugate Symmetry*, the conjugate vector $\overline{w} := u - iv = (8i, -2 - 2i, 1)^{\mathrm{t}}$ satisfies $L_{\mathbb{C}}\overline{w} = (-1 - i)\overline{w}$.
>
>**Step 3 (Verify Linear Independence Across the Three Distinct Complex Eigenvalues):**
>Because $2$, $-1 + i$, and $-1 - i$ are distinct eigenvalues of $L_{\mathbb{C}}$ in $\mathbb{C}$, *Theorem: Linear Independence of Eigenvectors for Distinct Eigenvalues* guarantees that $(16, 4, 1)^{\mathrm{t}}$, $(-8i, -2 + 2i, 1)^{\mathrm{t}}$, and $(8i, -2 - 2i, 1)^{\mathrm{t}}$ are linearly independent in $(\mathbb{R}^{3, 1})_{\mathbb{C}}$, accounting for all $3 = \dim_{\mathbb{C}}(\mathbb{R}^{3, 1})_{\mathbb{C}}$ eigenvalues permitted by *Corollary: Finite-Dimensional Upper Bound on Distinct Eigenvalues*. Over $\mathbb{R}$, the real and imaginary parts $u = (0, -2, 1)^{\mathrm{t}}$ and $v = (-8, 2, 0)^{\mathrm{t}}$ span a two-dimensional $L$-invariant subspace supporting damped age-cohort oscillations.

>[!example]- Example: Conservation Mass-Balance Duality and Rank-Tight Spectrum in Chemical Kinetics (Chemistry)
>Consider a closed three-species reversible first-order isomerization network $A \rightleftharpoons B \rightleftharpoons C$ whose concentration deviations $x = (x_1, x_2, x_3)^{\mathrm{t}} \in \mathbb{R}^{3, 1}$ evolve under the kinetic rate operator $K \in \mathcal{L}(\mathbb{R}^{3, 1})$ defined by $Kx := Rx$, where:
>$$
>\begin{gather}
>R := \begin{pmatrix} -2 & 1 & 0 \\ 2 & -3 & 2 \\ 0 & 2 & -2 \end{pmatrix}. \tag{8}
>\end{gather}
>$$
>Exploit the dual operator $K'$ to prove $0 \in \sigma(K)$, identify the $K$-invariant zero-net-mass hyperplane $U = \operatorname{range} K$, compute all remaining eigenvalues and eigenvectors of $K$, and verify *Proposition: Rank-Tight Upper Bound on Distinct Eigenvalues*.
>
>**Step 1 (Extract the Conservation Law via $K'$ and *Proposition: Spectral Invariance of Operator Products and Dual Operators*):**
>Every column of $R$ in step 8 sums to $0$. Define the total-mass linear functional $\psi \in (\mathbb{R}^{3, 1})'$ by $\psi(x_1, x_2, x_3) := x_1 + x_2 + x_3$, which is nonzero since $\psi(1, 0, 0) = 1$. For every $x \in \mathbb{R}^{3, 1}$:
>$$
>\begin{gather}
>(K'\psi)(x) = \psi(Rx) = (-2x_1 + x_2) + (2x_1 - 3x_2 + 2x_3) + (2x_2 - 2x_3) = 0 = 0\cdot \psi(x). \tag{9}
>\end{gather}
>$$
>Thus $K'\psi = 0\psi$, so $0 \in \sigma(K')$. By item 2 of *Proposition: Spectral Invariance of Operator Products and Dual Operators*, $0 \in \sigma(K)$ as well. Solving $Rx = 0_{\mathbb{R}^{3, 1}}$ gives $x_2 = 2x_1$ and $x_3 = x_2 = 2x_1$, yielding the steady-state equilibrium eigenvector $v_1 := (1, 2, 2)^{\mathrm{t}}$ ($K v_1 = 0_{\mathbb{R}^{3, 1}}$).
>
>**Step 2 (Restrict to the $K$-Invariant Subspace $U = \operatorname{range} K$):**
>By step 9, $\operatorname{range} K \subseteq \operatorname{null} \psi = \{x \in \mathbb{R}^{3, 1} : x_1 + x_2 + x_3 = 0\}$. Because $\operatorname{null} K = \operatorname{span}(v_1)$ has dimension $1$, *Theorem: The Fundamental Theorem of Linear Maps* in [[Chapter 2 - Null Spaces and Ranges]] gives $\dim \operatorname{range} K = 3 - 1 = 2 = \dim \operatorname{null} \psi$, forcing $\operatorname{range} K = \operatorname{null} \psi$ by *Corollary: Subspace of Full Dimension Equals the Ambient Space* in [[Chapter 3 - Dimension]]. By item 2 of *Proposition: Canonical Invariant Subspaces of a Linear Operator*, $U := \operatorname{range} K$ is $K$-invariant. Solving $Rx = \lambda x$ for $\lambda \neq 0$ gives $x_2 = (\lambda + 2)x_1$ and $(\lambda + 2)x_3 = 2(\lambda + 2)x_1$:
>- If $\lambda = -2$: $x_2 = 0$ and the second row gives $2x_1 + 2x_3 = 0 \implies x_3 = -x_1$, yielding $v_2 := (1, 0, -1)^{\mathrm{t}} \in U$ with $K v_2 = (-2, 0, 2)^{\mathrm{t}} = -2v_2$.
>- If $\lambda \neq -2$: $x_3 = 2x_1$, and substituting into the second row yields $2x_1 - 3(\lambda + 2)x_1 + 4x_1 = \lambda(\lambda + 2)x_1$, so $(\lambda^2 + 5\lambda)x_1 = 0$. Since $\lambda \neq 0$ and $x_1 \neq 0$, this forces $\lambda = -5$, giving $x_2 = -3x_1$ and $x_3 = 2x_1$, i.e., $v_3 := (1, -3, 2)^{\mathrm{t}} \in U$ with $K v_3 = (-5, 15, -10)^{\mathrm{t}} = -5v_3$.
>
>**Step 3 (Verify the Rank-Tight Spectral Bound):**
>The eigenvalues of $K$ are $\sigma(K) = \{0, -2, -5\}$, comprising $3$ distinct scalars. Because $\dim \operatorname{range} K = 2$, *Proposition: Rank-Tight Upper Bound on Distinct Eigenvalues* asserts that $K$ can have at most $1 + \dim \operatorname{range} K = 3$ distinct eigenvalues, demonstrating that the rank-tight bound is achieved with exact equality.

>[!example]- Example: Three-Regime Volatility Transition Weights and Unit-Eigenvalue Duality (Quantitative Finance)
>Consider a discrete three-regime volatility model whose transition-weight matrix $P \in \mathbb{R}^{3, 3}$ maps current regime weight vectors $x = (x_1, x_2, x_3)^{\mathrm{t}} \in \mathbb{R}^{3, 1}$ (low, medium, and high volatility weights) to next-period weights via $Tx := Px$, where:
>$$
>\begin{gather}
>P := \begin{pmatrix} \frac{1}{2} & \frac{1}{4} & 0 \\ \frac{1}{2} & \frac{1}{2} & \frac{1}{2} \\ 0 & \frac{1}{4} & \frac{1}{2} \end{pmatrix}. \tag{10}
>\end{gather}
>$$
>Apply *Proposition: Unit Eigenvalue for Row-Unit-Sum and Column-Unit-Sum Operators* to both $T$ and the transposed operator $T^{\mathrm{t}} x := P^{\mathrm{t}} x$, determine all eigenvalues and eigenvectors of $T$, and exhibit the invariant quotient action $T/\operatorname{span}(v_1)$.
>
>**Step 1 (Apply the Unit-Sum Criterion):**
>The row sums of $P$ in step 10 equal $\frac{3}{4}$, $\frac{3}{2}$, and $\frac{3}{4}$, so $(1, 1, 1)^{\mathrm{t}}$ is not an eigenvector of $T$. However, every column of $P$ sums to $1$: $\frac{1}{2} + \frac{1}{2} + 0 = 1$, $\frac{1}{4} + \frac{1}{2} + \frac{1}{4} = 1$, and $0 + \frac{1}{2} + \frac{1}{2} = 1$. By item 2 of *Proposition: Unit Eigenvalue for Row-Unit-Sum and Column-Unit-Sum Operators*, $1 \in \sigma(T)$. Correspondingly, every row of $P^{\mathrm{t}}$ sums to $1$, so item 1 guarantees $P^{\mathrm{t}}(1, 1, 1)^{\mathrm{t}} = (1, 1, 1)^{\mathrm{t}}$.
>
>**Step 2 (Compute the Stationary and Transient Eigenvectors of $T$):**
>Solving $Px = 1\cdot x$ from step 10 gives $\frac{1}{2}x_1 + \frac{1}{4}x_2 = x_1 \implies x_2 = 2x_1$ and $\frac{1}{4}x_2 + \frac{1}{2}x_3 = x_3 \implies x_3 = \frac{1}{2}x_2 = x_1$, yielding the stationary regime vector $v_1 := (1, 2, 1)^{\mathrm{t}}$ (with unit-sum normalization $\frac{1}{4}(1, 2, 1)^{\mathrm{t}}$). Solving $Px = \lambda x$ for the remaining modes reveals two additional eigenvectors:
>- For $v_2 := (1, 0, -1)^{\mathrm{t}}$: $P v_2 = (\frac{1}{2}, 0, -\frac{1}{2})^{\mathrm{t}} = \frac{1}{2} v_2$, so $\lambda_2 = \frac{1}{2}$.
>- For $v_3 := (1, -2, 1)^{\mathrm{t}}$: $P v_3 = (0, 0, 0)^{\mathrm{t}} = 0 \cdot v_3$, so $\lambda_3 = 0$.
>
>Thus $\sigma(T) = \{1, \frac{1}{2}, 0\}$, saturating *Corollary: Finite-Dimensional Upper Bound on Distinct Eigenvalues* since $\dim \mathbb{R}^{3, 1} = 3$, while $\operatorname{null} T = \operatorname{span}(v_3)$ and $\dim \operatorname{range} T = 2$ saturate *Proposition: Rank-Tight Upper Bound on Distinct Eigenvalues* ($1 + 2 = 3$).
>
>**Step 3 (Verify Quotient Spectral Inclusion on $V/U$):**
>Set $U := \operatorname{span}(v_1)$, which is $T$-invariant by *Proposition: One-Dimensional Invariant Subspace Correspondence*. The quotient space $\mathbb{R}^{3, 1}/U$ has dimension $3 - 1 = 2$ ([[Chapter 5 - Products and Quotients of Vector Spaces]]) with basis $v_2 + U, v_3 + U$. Under *Definition: Quotient Operator on an Invariant Subspace*:
>$$
>\begin{gather}
>(T/U)(v_2 + U) = Tv_2 + U = \frac{1}{2}(v_2 + U), \qquad (T/U)(v_3 + U) = Tv_3 + U = 0(v_3 + U). \tag{11}
>\end{gather}
>$$
>Step 11 shows that $T/U$ has eigenvalues $\sigma(T/U) = \{\frac{1}{2}, 0\} \subseteq \{1, \frac{1}{2}, 0\} = \sigma(T)$, illustrating item 3 of *Proposition: Well-Definedness, Linearity, and Spectral Inclusion of Quotient Operators* while isolating the transient decay rates away from the stationary equilibrium $U$.

---
# Polynomials Applied to Operators and Infinite-Dimensional Divergence

### Integer Powers and Operator Polynomials
Unlike general linear maps between distinct spaces, an operator $T \in \mathcal{L}(V)$ can be composed with itself repeatedly, generating a commutative subalgebra of powers and polynomial expressions inside $\mathcal{L}(V)$:
$$
\begin{align}
& \textbf{Definition: Integer Powers of a Linear Operator} \\[5mm]
& \quad \text{Let } V \text{ be a vector space over } \mathbb{F} \text{ and let } T \in \mathcal{L}(V). \\[3.5mm]
& \qquad \text{1. For each positive integer } m \ge 1\text{, the } m\text{th power } T^m \in \mathcal{L}(V) \text{ is defined recursively by } T^1 := T \text{ and } T^m := T T^{m-1}. \\[2mm]
& \qquad \text{2. The zeroth power is defined to be the identity operator: } T^0 := I_V. \\[2mm]
& \qquad \text{3. If } T \text{ is invertible with inverse } T^{-1} \in \mathcal{L}(V)\text{, then for each positive integer } m \ge 1\text{, } T^{-m} \in \mathcal{L}(V) \text{ is defined by } T^{-m} := (T^{-1})^m.
\end{align}
$$

Operator powers satisfy the familiar exponent laws across all nonnegative integers—and across all integers whenever $T$ is invertible:
$$
\begin{align}
& \textbf{Proposition: Exponent Laws for Linear Operators} \\[5mm]
& \quad \text{Let } V \text{ be a vector space over } \mathbb{F} \text{ and let } T \in \mathcal{L}(V). \text{ Then:} \\[3.5mm]
& \qquad \text{1. For all nonnegative integers } m, n \ge 0\text{, } T^m T^n = T^{m+n} \text{ and } (T^m)^n = T^{mn}. \\[2mm]
& \qquad \text{2. If } T \text{ is invertible, then for all integers } m, n \in \mathbb{Z}\text{, } T^m T^n = T^{m+n}\text{, } (T^m)^n = T^{mn}\text{, and } (T^m)^{-1} = T^{-m}.
\end{align}
$$
(see [[Proof of Exponent Laws for Linear Operators]])

Using nonnegative powers of $T$, every polynomial $p \in \mathcal{P}(\mathbb{F})$ (in the sense of [[Chapter 1 - Span and Linear Independence]] and [[Chapter 1 - Polynomials and Factorization]]) can be evaluated at $T$ to produce an operator $p(T) \in \mathcal{L}(V)$:
$$
\begin{align}
& \textbf{Definition: Polynomial Evaluation at a Linear Operator} \\[5mm]
& \quad \text{Let } V \text{ be a vector space over } \mathbb{F}\text{, let } T \in \mathcal{L}(V)\text{, and let } p \in \mathcal{P}(\mathbb{F}) \text{ be given by} \\[3.5mm]
& \qquad \qquad p(z) = a_0 + a_1 z + a_2 z^2 + \cdots + a_m z^m \qquad \text{for all } z \in \mathbb{F}, \\[3.5mm]
& \quad \text{where } m \ge 0 \text{ and } a_0, a_1, \dots, a_m \in \mathbb{F}. \text{ The operator } p(T) \in \mathcal{L}(V) \text{ is defined by:} \\[3.5mm]
& \qquad \qquad p(T) := a_0 I_V + a_1 T + a_2 T^2 + \cdots + a_m T^m = \sum_{k=0}^m a_k T^k.
\end{align}
$$

>[!danger]+ Intuition: Polynomial Calculus Commutes Inside $\mathcal{L}(V)$
>Because addition of scalars in $\mathbb{F}$ corresponds to pointwise addition in $\mathcal{L}(V)$ and multiplication of $z^j$ by $z^k$ corresponds to composition $T^j T^k = T^{j+k}$, replacing the indeterminate $z$ by $T$ (with $z^0 = 1_{\mathbb{F}}$ replaced by $T^0 = I_V$) transports the entire commutative polynomial algebra $\mathcal{P}(\mathbb{F})$ into $\mathcal{L}(V)$. Even though two distinct operators $S$ and $T$ rarely commute, any two polynomials $p(T)$ and $q(T)$ in the *same* operator $T$ always commute.

Evaluating polynomials at a fixed operator $T$ is linear, preserves polynomial multiplication (defined pointwise in [[Chapter 1 - Polynomials and Factorization]]), makes all operators of the form $p(T)$ commute pairwise, and interacts cleanly with similarity conjugation:
$$
\begin{align}
& \textbf{Theorem: Linearity, Multiplicativity, and Similarity Equivariance of Operator Polynomial Evaluation} \\[5mm]
& \quad \text{Let } V \text{ be a vector space over } \mathbb{F}\text{, let } T \in \mathcal{L}(V)\text{, and define } \Phi_T : \mathcal{P}(\mathbb{F}) \to \mathcal{L}(V) \text{ by } \Phi_T(p) := p(T). \text{ Then:} \\[3.5mm]
& \qquad \text{1. \textit{Linearity:}} \quad \Phi_T \in \mathcal{L}\big(\mathcal{P}(\mathbb{F}), \mathcal{L}(V)\big)\text{; that is, } (p + q)(T) = p(T) + q(T) \text{ and } (\lambda p)(T) = \lambda p(T) \\[2mm]
& \qquad \quad \text{for all } p, q \in \mathcal{P}(\mathbb{F}) \text{ and } \lambda \in \mathbb{F}. \\[2mm]
& \qquad \text{2. \textit{Multiplicativity and Commutativity:}} \quad (pq)(T) = p(T)q(T) = q(T)p(T) \text{ for all } p, q \in \mathcal{P}(\mathbb{F}). \\[2mm]
& \qquad \text{3. \textit{Similarity Equivariance:}} \quad \text{If } S \in \mathcal{L}(V) \text{ is invertible, then } p(STS^{-1}) = S p(T) S^{-1} \text{ for every } p \in \mathcal{P}(\mathbb{F}).
\end{align}
$$
(see [[Proof of Algebraic Properties of Operator Polynomial Evaluation]])

Because $T$ commutes with $p(T)$ for every polynomial $p \in \mathcal{P}(\mathbb{F})$, both $\operatorname{null} p(T)$ and $\operatorname{range} p(T)$ inherit invariance under $T$, every $T$-invariant subspace remains invariant under $p(T)$, and eigenvectors of $T$ become eigenvectors of $p(T)$ with eigenvalues transformed by $p$:
$$
\begin{align}
& \textbf{Proposition: Invariance of Null Spaces, Ranges, and Subspaces under Operator Polynomials} \\[5mm]
& \quad \text{Let } V \text{ be a vector space over } \mathbb{F}\text{, let } T \in \mathcal{L}(V)\text{, and let } p \in \mathcal{P}(\mathbb{F}). \text{ Then:} \\[3.5mm]
& \qquad \text{1. Both } \operatorname{null} p(T) \text{ and } \operatorname{range} p(T) \text{ are invariant under } T \text{ (and under } q(T) \text{ for every } q \in \mathcal{P}(\mathbb{F})\text{).} \\[2mm]
& \qquad \text{2. If } U \text{ is a subspace of } V \text{ invariant under } T\text{, then } U \text{ is invariant under } p(T). \\[2mm]
& \qquad \text{3. If } v \in V \setminus \{0_V\} \text{ is an eigenvector of } T \text{ corresponding to } \lambda \in \mathbb{F}\text{, then } p(T)v = p(\lambda)v\text{;} \\[2mm]
& \qquad \quad \text{in particular, } p(\lambda) \in \sigma\big(p(T)\big)\text{, and whenever } p(T) = 0_{\mathcal{L}(V)}\text{, every } \lambda \in \sigma(T) \text{ satisfies } p(\lambda) = 0_{\mathbb{F}}.
\end{align}
$$
(see [[Proof of Invariance of Null Spaces, Ranges, and Subspaces under Operator Polynomials]])

>[!example]- Example: Ring-Buffer Delay Operator and Polynomial Filter Subspaces (Signal Processing)
>In discrete-time signal processing, a $4$-sample periodic ring buffer on $\mathbb{R}^4$ advances signals cyclically via the unit-delay shift operator $S \in \mathcal{L}(\mathbb{R}^4)$ defined by:
>$$
>\begin{gather}
>S(x_1, x_2, x_3, x_4) := (x_4, x_1, x_2, x_3). \tag{12}
>\end{gather}
>$$
>Apply the finite-impulse-response filter polynomial $p(z) := z^2 - 3z + 2 = (z - 1)(z - 2) \in \mathcal{P}(\mathbb{R})$ to obtain $p(S) \in \mathcal{L}(\mathbb{R}^4)$, verify the factorization $(S - I_{\mathbb{R}^4})(S - 2I_{\mathbb{R}^4}) = p(S)$ via *Theorem: Linearity, Multiplicativity, and Similarity Equivariance of Operator Polynomial Evaluation*, and analyze the $S$-invariant subspaces $\operatorname{null} p(S)$ and $\operatorname{range} p(S)$ guaranteed by *Proposition: Invariance of Null Spaces, Ranges, and Subspaces under Operator Polynomials*.
>
>**Step 1 (Evaluate $p(S)$ and Factor via Operator Polynomial Multiplicativity):**
>By *Definition: Integer Powers of a Linear Operator*, $S^2(x_1, x_2, x_3, x_4) = (x_3, x_4, x_1, x_2)$ and $S^4 = I_{\mathbb{R}^4}$. Using *Definition: Polynomial Evaluation at a Linear Operator*:
>$$
>\begin{gather}
>p(S)(x_1, x_2, x_3, x_4) = (S^2 - 3S + 2I_{\mathbb{R}^4})(x_1, x_2, x_3, x_4) = (x_3 - 3x_4 + 2x_1,\; x_4 - 3x_1 + 2x_2,\; x_1 - 3x_2 + 2x_3,\; x_2 - 3x_3 + 2x_4). \tag{13}
>\end{gather}
>$$
>Because $p(z) = (z - 1)(z - 2)$, item 2 of *Theorem: Linearity, Multiplicativity, and Similarity Equivariance of Operator Polynomial Evaluation* certifies $p(S) = (S - I_{\mathbb{R}^4})(S - 2I_{\mathbb{R}^4}) = (S - 2I_{\mathbb{R}^4})(S - I_{\mathbb{R}^4})$.
>
>**Step 2 (Analyze Real Eigenvalues and an Oscillatory Invariant Subspace of $S$):**
>By direct inspection of step 12:
>- $v_+ := (1, 1, 1, 1)$ satisfies $Sv_+ = 1 \cdot v_+$, so $\lambda_1 = 1 \in \sigma(S)$.
>- $v_- := (1, -1, 1, -1)$ satisfies $Sv_- = -1 \cdot v_-$, so $\lambda_2 = -1 \in \sigma(S)$.
>- Set $w_1 := (1, 0, -1, 0)$ and $w_2 := (0, 1, 0, -1)$, spanning the two-dimensional subspace $U := \operatorname{span}(w_1, w_2)$. Because $Sw_1 = w_2$ and $Sw_2 = -w_1$, $U$ is $S$-invariant and $S|_U$ acts as a $90^\circ$ rotation on the coordinates $(a, b)$ of $aw_1 + bw_2$, possessing no real eigenvalues (since $a^2 + b^2 = 0$ would force $a = b = 0$).
>
>**Step 3 (Verify Subspace Invariance and Spectral Action of $p(S)$):**
>By item 3 of *Proposition: Invariance of Null Spaces, Ranges, and Subspaces under Operator Polynomials*, $p(S)v_+ = p(1)v_+ = 0_{\mathbb{R}^4}$ and $p(S)v_- = p(-1)v_- = 6v_-$. Moreover, because $S^2|_U = -I_U$, item 2 of the same proposition ensures that $U$ is $p(S)$-invariant with $p(S)|_U = (S^2 - 3S + 2I_{\mathbb{R}^4})|_U = I_U - 3S|_U$. On $U$, $(I_U - 3S|_U)(aw_1 + bw_2) = (a + 3b)w_1 + (b - 3a)w_2 = 0_{\mathbb{R}^4}$ forces $a = -3b$ and $b = 3a$, hence $10a = 0$, so $p(S)|_U$ is injective (hence invertible on $U$). Because $\mathbb{R}^4 = \operatorname{span}(v_+) \oplus \operatorname{span}(v_-) \oplus U$, this forces $\operatorname{null} p(S) = \operatorname{span}(v_+)$ and $\operatorname{range} p(S) = \operatorname{span}(v_-) \oplus U$—both explicitly invariant under $S$ in agreement with item 1 of *Proposition: Invariance of Null Spaces, Ranges, and Subspaces under Operator Polynomials*.

### Infinite-Dimensional Divergence: Shift Operators on $\mathbb{F}^\infty$
In finite dimensions, *Theorem: Equivalent Conditions for Eigenvalues on Finite-Dimensional Spaces* locks together non-injectivity, non-surjectivity, and non-invertibility of $T - \lambda I_V$, while *Corollary: Finite-Dimensional Upper Bound on Distinct Eigenvalues* keeps the eigenvalue set finite. On the infinite-dimensional sequence space $\mathbb{F}^\infty$ ([[Chapter 2 - Axiomatic Vector Spaces and Elementary Properties]], [[Chapter 1 - Span and Linear Independence]]), both pillars collapse completely, as demonstrated by the forward and backward shift operators:
$$
\begin{align}
& \textbf{Proposition: Spectral Divergence of Shift Operators in Infinite Dimensions} \\[5mm]
& \quad \text{Let } \mathbb{F}^\infty \text{ be the vector space of all sequences in } \mathbb{F}\text{, and define the \textit{forward shift} } R \in \mathcal{L}(\mathbb{F}^\infty) \text{ and \textit{backward shift} } L \in \mathcal{L}(\mathbb{F}^\infty) \text{ by:} \\[3.5mm]
& \qquad \qquad R(z_1, z_2, z_3, \dots) := (0_{\mathbb{F}}, z_1, z_2, \dots), \qquad L(z_1, z_2, z_3, \dots) := (z_2, z_3, z_4, \dots). \\[3.5mm]
& \quad \text{Then:} \\[2mm]
& \qquad \text{1. } R \text{ is injective, is not surjective, and has no eigenvalues: } \sigma(R) = \emptyset. \\[2mm]
& \qquad \text{2. } L \text{ is surjective, is not injective, and has every scalar as an eigenvalue: } \sigma(L) = \mathbb{F}\text{,} \\[2mm]
& \qquad \quad \text{with the eigenvectors corresponding to } \lambda \in \mathbb{F} \text{ given precisely by } \{c(1_{\mathbb{F}}, \lambda, \lambda^2, \lambda^3, \dots) : c \in \mathbb{F} \setminus \{0_{\mathbb{F}}\}\}.
\end{align}
$$
(see [[Proof of Spectral Divergence of Shift Operators in Infinite Dimensions]])

Notice the stark contrast between *Proposition: Spectral Divergence of Shift Operators in Infinite Dimensions* and the finite-dimensional theory: for $\lambda = 0_{\mathbb{F}}$, $R - 0_{\mathbb{F}} I_{\mathbb{F}^\infty} = R$ fails to be surjective and fails to be invertible yet is injective, so $0_{\mathbb{F}}$ is not an eigenvalue of $R$; meanwhile, $L$ possesses an uncountable continuum $\mathbb{F}$ of distinct eigenvalues and a corresponding uncountable family of geometric sequence eigenvectors $\{(1_{\mathbb{F}}, \lambda, \lambda^2, \dots) : \lambda \in \mathbb{F}\}$, every finite sublist of which is linearly independent by *Theorem: Linear Independence of Eigenvectors for Distinct Eigenvalues*.
