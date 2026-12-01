---
dg-publish: true
---
# Dimension
In [[Chapter 1 - Span and Linear Independence]], capacity bounds established that inside a finite-dimensional vector space $V$ over $\mathbb{F}$, no linearly independent list can ever outnumber a spanning list. Building on that bound, [[Chapter 2 - Bases]] introduced *bases*—lists that simultaneously span $V$ and remain linearly independent—and proved that every finite-dimensional space admits at least one basis, that every spanning list reduces to a basis, and that every linearly independent list extends to a basis.

Yet a foundational question remained open: when two distinct coordinate frames are constructed for the same finite-dimensional space $V$, must they contain the same number of vectors? Resolving that invariance locks down the concept of *dimension*—a single nonnegative integer measuring the exact degrees of freedom of $V$ independent of coordinate choice. Throughout this chapter, $\mathbb{F}$ denotes either $\mathbb{R}$ or $\mathbb{C}$, and $V$ denotes a vector space over $\mathbb{F}$.

---
# Dimension of Finite-Dimensional Vector Spaces

### Invariance of Basis Length and the Definition of Dimension
Because every basis is simultaneously linearly independent and spanning, pitting any two bases against one another through *Theorem: Length of a Linearly Independent List Bounds the Length of a Spanning List* in [[Chapter 1 - Span and Linear Independence]] forces their lengths to agree identically:
$$
\begin{gather}
\textbf{Theorem: Invariance of Basis Length} \\[5mm]
\text{Any two bases of a finite-dimensional vector space have the same length.}
\end{gather}
$$
(see [[Proof of Invariance of Basis Length]])

*Theorem: Invariance of Basis Length* guarantees that the length of a basis is an intrinsic invariant of the vector space $V$ itself rather than an artifact of which basis was chosen, making the following definition unambiguous:
$$
\begin{align}
& \textbf{Definition: Dimension of a Finite-Dimensional Vector Space} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional vector space over } \mathbb{F}. \\[3.5mm]
& \qquad \text{1. The \textit{dimension} of } V\text{, denoted } \dim V \text{ (or } \dim_{\mathbb{F}} V \text{ when clarifying the underlying scalar field } \mathbb{F}\text{),} \\[2mm]
& \qquad \quad \text{is the length of any basis of } V. \\[2mm]
& \qquad \text{2. In particular, because the empty list } () \text{ of length } 0 \text{ is the unique basis of the zero vector space } \{0_V\}\text{,} \\[2mm]
& \qquad \quad \dim \{0_V\} = 0.
\end{align}
$$

>[!danger]+ Intuition: Intrinsic Degrees of Freedom Independent of Coordinate Choice
>Imagine describing the position of an aircraft inside an airspace using standard Cartesian coordinates versus a rotated or skewed navigational grid. Switching between coordinate grids changes the scalar coordinate tuples assigned to every location, just as switching bases changes the coordinate weights in [[Chapter 2 - Bases]]. *Theorem: Invariance of Basis Length* certifies that no coordinate transformation can alter the underlying number of independent axes: a three-dimensional room never becomes two-dimensional or four-dimensional merely by tilting the reference axes. The integer $\dim V$ counts the immutable degrees of freedom intrinsic to $V$.

>[!warning]+ Warning: Scalar-Field Ambiguity in Dimension Notation
>Although $\dim V$ suppresses the field $\mathbb{F}$ when the scalar field is fixed by context, the numerical value of $\dim_{\mathbb{F}} V$ depends fundamentally on whether scalars are drawn from $\mathbb{R}$ or $\mathbb{C}$. Viewed as a vector space over $\mathbb{C}$, the complex plane $\mathbb{C}$ is spanned by the single nonzero vector $1$, giving $\dim_{\mathbb{C}} \mathbb{C} = 1$. Viewed as a vector space over $\mathbb{R}$, every element $x + iy \in \mathbb{C}$ ($x, y \in \mathbb{R}$) expands uniquely in the real basis $1, i$, giving $\dim_{\mathbb{R}} \mathbb{C} = 2$—matching $\dim_{\mathbb{R}} \mathbb{R}^2 = 2$. Whenever a set supports vector space structures over both $\mathbb{R}$ and $\mathbb{C}$, omitting the subscript in $\dim V$ creates ambiguity.

>[!info]+ Remark: Scalar-Field Dependence of Dimension, Realification, and Complexification
>Comparing real and complex scalar actions reveals two exact dimensional laws connecting $\mathbb{R}$ and $\mathbb{C}$:
>1. **Realification ($\dim_{\mathbb{R}} V = 2\dim_{\mathbb{C}} V$):** Let $V$ be a finite-dimensional complex vector space with complex basis $v_1, \dots, v_n$, so $\dim_{\mathbb{C}} V = n$. Restricting scalar multiplication to $\mathbb{R} \subseteq \mathbb{C}$ produces the *realification* of $V$—a real vector space on the same underlying set. Every $v \in V$ decomposes uniquely as $\sum_{k=1}^n (a_k + i b_k) v_k = \sum_{k=1}^n a_k v_k + \sum_{k=1}^n b_k (iv_k)$ with $a_k, b_k \in \mathbb{R}$, so $v_1, \dots, v_n, i v_1, \dots, i v_n$ is a real basis of $V$ of length $2n$. In particular, taking $V = \mathbb{C}$ recovers $\dim_{\mathbb{C}} \mathbb{C} = 1$ and $\dim_{\mathbb{R}} \mathbb{C} = 2$.
>2. **Complexification ($\dim_{\mathbb{C}} V_{\mathbb{C}} = \dim_{\mathbb{R}} V$):** Conversely, if $V$ is a finite-dimensional real vector space with real basis $v_1, \dots, v_n$, *Proposition: Basis Preservation under Complexification* in [[Chapter 2 - Bases]] proves that the embedded list $v_1 + i0_V, \dots, v_n + i0_V$ is a complex basis of the complexification $V_{\mathbb{C}}$. Consequently, complexification preserves the numerical dimension across the field transition: $\dim_{\mathbb{C}} V_{\mathbb{C}} = \dim_{\mathbb{R}} V$.

>[!example]- Example: Dimensions of Canonical Coordinate, Polynomial, and Constraint Subspaces
>Applying *Definition: Dimension of a Finite-Dimensional Vector Space* to the standard bases established in [[Chapter 2 - Bases]] yields four foundational dimensions:
>1. **Coordinate Spaces:** For every positive integer $n$, the standard basis $e_1, \dots, e_n$ of $\mathbb{F}^n$ has length $n$, so $\dim \mathbb{F}^n = n$.
>2. **Polynomial Spaces:** For every nonnegative integer $m$, the standard monomial basis $1, z, \dots, z^m$ of $\mathcal{P}_m(\mathbb{F})$ has length $m + 1$, so $\dim \mathcal{P}_m(\mathbb{F}) = m + 1$.
>3. **Coordinate-Coupled Subspace of $\mathbb{F}^3$:** Let $U_1 := \{(x, x, y) \in \mathbb{F}^3 : x, y \in \mathbb{F}\}$. In [[Chapter 2 - Bases]], the length-$2$ list $(1, 1, 0), (0, 0, 1)$ was verified to be a basis of $U_1$, so $\dim U_1 = 2$.
>4. **Zero-Sum Plane in $\mathbb{F}^3$:** Let $U_2 := \{(x, y, z) \in \mathbb{F}^3 : x + y + z = 0\}$. In [[Chapter 2 - Bases]], the length-$2$ list $(1, -1, 0), (1, 0, -1)$ was proved to be a basis of $U_2$, so $\dim U_2 = 2$.

### Subspace Dimension Monotonicity and One-Sided Basis Criteria
By *Theorem: Subspaces of Finite-Dimensional Vector Spaces are Finite-Dimensional* in [[Chapter 1 - Span and Linear Independence]], every subspace $U$ of a finite-dimensional vector space $V$ is finite-dimensional and therefore possesses a well-defined dimension $\dim U$. Because a basis of $U$ is linearly independent in $V$, capacity bounds immediately order $\dim U$ relative to $\dim V$:
$$
\begin{gather}
\textbf{Proposition: Monotonicity of Subspace Dimension} \\[5mm]
\text{If } V \text{ is finite-dimensional and } U \text{ is a subspace of } V\text{, then } \dim U \le \dim V.
\end{gather}
$$
(see [[Proof of Monotonicity of Subspace Dimension]])

*Definition: Basis of a Vector Space* in [[Chapter 2 - Bases]] requires verifying two independent conditions: linear independence and spanning. Once $\dim V$ is known, matching the length of a candidate list to $\dim V$ eliminates half of that work. First, any linearly independent list whose length reaches $\dim V$ leaves no room for adjoining further vectors under *Theorem: Extension of a Linearly Independent List to a Basis* in [[Chapter 2 - Bases]], forcing it to be a basis already:
$$
\begin{gather}
\textbf{Theorem: Linearly Independent List of Full Dimension Is a Basis} \\[5mm]
\text{Suppose } V \text{ is finite-dimensional. Then every linearly independent list} \\[2mm]
\text{of vectors in } V \text{ of length } \dim V \text{ is a basis of } V.
\end{gather}
$$
(see [[Proof that a Linearly Independent List of Full Dimension is a Basis]])

Applying *Theorem: Linearly Independent List of Full Dimension Is a Basis* to a basis of a subspace $U \subseteq V$ reveals that dimension equality between a subspace and its ambient space collapses the inclusion $U \subseteq V$ into equality:
$$
\begin{gather}
\textbf{Corollary: Subspace of Full Dimension Equals the Ambient Space} \\[5mm]
\text{Suppose } V \text{ is finite-dimensional and } U \text{ is a subspace of } V \text{ such that } \dim U = \dim V. \\[2mm]
\text{Then } U = V.
\end{gather}
$$
(see [[Proof that a Subspace of Full Dimension Equals the Ambient Space]])

Dually, any spanning list whose length equals $\dim V$ cannot harbor a single redundant vector under *Theorem: Spanning-List Reduction to a Basis* in [[Chapter 2 - Bases]], forcing it to be a basis without checking linear independence separately:
$$
\begin{gather}
\textbf{Theorem: Spanning List of Full Dimension Is a Basis} \\[5mm]
\text{Suppose } V \text{ is finite-dimensional. Then every spanning list} \\[2mm]
\text{of vectors in } V \text{ of length } \dim V \text{ is a basis of } V.
\end{gather}
$$
(see [[Proof that a Spanning List of Full Dimension is a Basis]])

>[!danger]+ Intuition: Half-Price Basis Verification via Dimension Counting
>When $\dim V = n$ is known in advance, $n$ acts as an exact saturation threshold. A linearly independent list of length $n$ has already filled all $n$ available independent slots, so no direction in $V$ can remain outside its span—otherwise adding that missing vector would yield $n + 1$ independent vectors, violating *Theorem: Length of a Linearly Independent List Bounds the Length of a Spanning List*. Symmetrically, a spanning list of length $n$ operates on the bare minimum generator budget: deleting even one redundant vector would drop the budget below $n$, making it impossible to span an $n$-dimensional space.

>[!question]+ Application: Parameter-Count Shortcuts in Constraint Verification and Modeling
>In engineering modeling, control design, and polynomial parameterization, checking spanning explicitly across an infinite continuum of target states can be algebraically tedious. Whenever $\dim V = n$ is established, *Theorem: Linearly Independent List of Full Dimension Is a Basis* reduces global reachability verification to checking non-redundancy of $n$ candidate modes, while *Corollary: Subspace of Full Dimension Equals the Ambient Space* proves that a constrained subspace $U \subseteq V$ encompasses all of $V$ the moment $n$ linearly independent elements of $U$ are exhibited.

>[!example]- Example: One-Sided Basis Verification in $\mathbb{F}^2$ and Derivative-Constrained Polynomials
>The one-sided criteria dispense with half the calculations required by *Definition: Basis of a Vector Space*:
>1. **Linearly Independent Pair in $\mathbb{F}^2$:** Consider $(5, 7), (4, 3)$ in $\mathbb{F}^2$. Neither vector is a scalar multiple of the other, so the list is linearly independent by item 2 of *Proposition: Unique Representation and Elementary Characterizations of Linear Independence* in [[Chapter 1 - Span and Linear Independence]]. Because $\dim \mathbb{F}^2 = 2$, *Theorem: Linearly Independent List of Full Dimension Is a Basis* guarantees immediately that $(5, 7), (4, 3)$ is a basis of $\mathbb{F}^2$, without solving any spanning equation.
>2. **Derivative-Constrained Cubic Polynomials in $\mathcal{P}_3(\mathbb{R})$:** Define the subset:
>$$
>\begin{gather}
>U := \{p \in \mathcal{P}_3(\mathbb{R}) : p'(5) = 0\} \tag{1}
>\end{gather}
>$$
>By [[Proof of The Linearity of Differentiation]] and *Theorem: Subspace Criterion* in [[Chapter 3 - Subspaces, Sums, and Direct Sums]], $U$ is a subspace of $\mathcal{P}_3(\mathbb{R})$. Consider the three polynomials $1$, $(x - 5)^2$, and $(x - 5)^3$ in $\mathcal{P}_3(\mathbb{R})$: their derivatives are $0$, $2(x - 5)$, and $3(x - 5)^2$, all of which vanish at $x = 5$, placing all three polynomials in $U$ by step 1. Suppose scalars $a, b, c \in \mathbb{R}$ satisfy:
>$$
>\begin{gather}
>a + b(x - 5)^2 + c(x - 5)^3 = 0 \tag{2}
>\end{gather}
>$$
>for all $x \in \mathbb{R}$. Without expanding step 2 completely, the coefficient of $x^3$ on the left side is $c$, while the right side has no $x^3$ term; coefficient uniqueness (*Proposition: Vector Space Structure, Coefficient Uniqueness, and Dimensionality of Polynomial Spaces* in [[Chapter 1 - Span and Linear Independence]]) forces $c = 0$. With $c = 0$, the coefficient of $x^2$ on the left side is $b$, forcing $b = 0$, which in turn forces $a = 0$. Hence $1, (x - 5)^2, (x - 5)^3$ is linearly independent in $U$, giving $\dim U \ge 3$. Combining this lower bound with *Proposition: Monotonicity of Subspace Dimension* yields:
>$$
>\begin{gather}
>3 \le \dim U \le \dim \mathcal{P}_3(\mathbb{R}) = 4 \tag{3}
>\end{gather}
>$$
>Because the polynomial $q(x) := x$ satisfies $q'(5) = 1 \neq 0$, $x \notin U$, so $U \neq \mathcal{P}_3(\mathbb{R})$. By the contrapositive of *Corollary: Subspace of Full Dimension Equals the Ambient Space*, $\dim U \neq 4$, so step 3 forces $\dim U = 3$. Because $1, (x - 5)^2, (x - 5)^3$ is a linearly independent list in $U$ of length $3 = \dim U$, *Theorem: Linearly Independent List of Full Dimension Is a Basis* certifies it as a basis of $U$.

---
# Geometric Classification and Specialized Polynomial Bases

### Complete Classification of Subspaces of $\mathbb{R}^2$ and $\mathbb{R}^3$
In [[Chapter 3 - Subspaces, Sums, and Direct Sums]], geometric intuition identified the zero vector, lines through the origin, planes through the origin, and the full ambient space as subspaces of $\mathbb{R}^2$ and $\mathbb{R}^3$, while deferring the proof that no exotic intermediate subspaces can exist until dimension theory was available. Combining *Proposition: Monotonicity of Subspace Dimension* with *Corollary: Subspace of Full Dimension Equals the Ambient Space* now closes that deferred classification completely:
$$
\begin{align}
& \textbf{Proposition: Geometric Classification of Subspaces of } \mathbb{R}^2 \textbf{ and } \mathbb{R}^3 \\[5mm]
& \quad \text{1. The subspaces of } \mathbb{R}^2 \text{ are precisely } \{0_{\mathbb{R}^2}\} \text{ (dimension } 0\text{), all lines in } \mathbb{R}^2 \text{ passing through the origin} \\[2mm]
& \qquad \text{(dimension } 1\text{), and } \mathbb{R}^2 \text{ itself (dimension } 2\text{).} \\[3.5mm]
& \quad \text{2. The subspaces of } \mathbb{R}^3 \text{ are precisely } \{0_{\mathbb{R}^3}\} \text{ (dimension } 0\text{), all lines in } \mathbb{R}^3 \text{ passing through the origin} \\[2mm]
& \qquad \text{(dimension } 1\text{), all planes in } \mathbb{R}^3 \text{ passing through the origin (dimension } 2\text{), and } \mathbb{R}^3 \text{ itself (dimension } 3\text{).}
\end{align}
$$
(see [[Proof of Geometric Classification of Subspaces of R2 and R3]])

This classification fulfills the proof explicitly deferred in [[Chapter 3 - Subspaces, Sums, and Direct Sums]]: every subspace $U \subseteq \mathbb{R}^3$, for example, must have $\dim U \in \{0, 1, 2, 3\}$, and each integer corresponds bijectively to one of the four geometric classes above.

### Graded-Degree and Bernstein Bases of $\mathcal{P}_m(\mathbb{F})$
In [[Chapter 2 - Bases]], *Warning: The Missing-Degree Polynomial Fallacy* demonstrated that a basis of $\mathcal{P}_m(\mathbb{F})$ need not contain one polynomial of every degree $0, 1, \dots, m$. Conversely, whenever a list of polynomials in $\mathcal{P}(\mathbb{F})$ *does* hit every degree $0, 1, \dots, m$ exactly once, the list has length $m + 1 = \dim \mathcal{P}_m(\mathbb{F})$ and is automatically linearly independent, yielding a basis of $\mathcal{P}_m(\mathbb{F})$ by *Theorem: Linearly Independent List of Full Dimension Is a Basis*:
$$
\begin{gather}
\textbf{Proposition: Graded-Degree Basis Criterion for } \mathcal{P}_m(\mathbb{F}) \\[5mm]
\text{Let } m \text{ be a nonnegative integer, and suppose } p_0, p_1, \dots, p_m \in \mathcal{P}(\mathbb{F}) \text{ are polynomials} \\[2mm]
\text{such that } \deg p_k = k \text{ for every } k \in \{0, 1, \dots, m\}. \\[2mm]
\text{Then } p_0, p_1, \dots, p_m \text{ is a basis of } \mathcal{P}_m(\mathbb{F}).
\end{gather}
$$
(see [[Proof of Graded-Degree Basis Criterion for Polynomial Spaces]])

A second fundamental family of polynomial bases arises by blending powers of $x$ and $1 - x$. Unlike a graded-degree list, every *Bernstein polynomial* of order $m$ shares the exact same degree $m$, making *Proposition: Graded-Degree Basis Criterion for $\mathcal{P}_m(\mathbb{F})$* inapplicable. Nevertheless, algebraic substitution and *Theorem: Spanning List of Full Dimension Is a Basis* certify that both the unnormalized and normalized *Bernstein bases* span $\mathcal{P}_m(\mathbb{F})$ uniquely:
$$
\begin{align}
& \textbf{Proposition: Bernstein Basis of } \mathcal{P}_m(\mathbb{F}) \\[5mm]
& \quad \text{Let } m \text{ be a positive integer. For each } k \in \{0, 1, \dots, m\}\text{, define the polynomials in } \mathcal{P}_m(\mathbb{F}) \text{ by:} \\[3.5mm]
& \qquad \qquad p_k(x) := x^k (1 - x)^{m - k} \qquad \text{and} \qquad B_{k, m}(x) := \binom{m}{k} x^k (1 - x)^{m - k} \\[3.5mm]
& \quad \text{Then both } p_0, p_1, \dots, p_m \text{ and the normalized Bernstein list } B_{0, m}, B_{1, m}, \dots, B_{m, m} \text{ are bases of } \mathcal{P}_m(\mathbb{F}).
\end{align}
$$
(see [[Proof of the Bernstein Basis of Polynomial Spaces]])

By [[Proof of the Binomial Theorem]], the normalized Bernstein basis satisfies the algebraic partition-of-unity identity $\sum_{k=0}^m B_{k, m}(x) = (x + (1 - x))^m = 1$ for all $x \in \mathbb{F}$, explaining why Bernstein coordinates serve as geometric control weights in parametric Bézier curve design.

In [[Chapter 1 - Span and Linear Independence]], *Proposition: Common-Vector Perturbation Criterion for Linear Dependence* showed that shifting a linearly independent list $v_1, \dots, v_m$ by a common vector $w \in V$ can break linear independence only when $w \in \operatorname{span}(v_1, \dots, v_m)$. Dimension counting quantifies the maximum possible loss of independence under such a uniform shift: even in the worst case, the span of the shifted list drops in dimension by at most $1$:
$$
\begin{gather}
\textbf{Proposition: Dimension Lower Bound under Common-Vector Perturbation} \\[5mm]
\text{Suppose } v_1, \dots, v_m \text{ is a linearly independent list in } V \text{ and } w \in V. \\[2mm]
\text{Then } \dim \operatorname{span}(v_1 + w, \dots, v_m + w) \ge m - 1.
\end{gather}
$$
(see [[Proof of Dimension Lower Bound under Common-Vector Perturbation]])

---
# Dimension of Sums, Intersections, and Direct-Sum Decompositions

### Grassmann's Formula and the Set-Subspace Analogy
In [[Chapter 3 - Subspaces, Sums, and Direct Sums]], the sum $V_1 + V_2$ of two subspaces was identified as the algebraic analog of the set union $S_1 \cup S_2$. Extending a basis of the intersection $V_1 \cap V_2$ separately to bases of $V_1$ and $V_2$ reveals that adding $\dim V_1 + \dim V_2$ counts every basis vector of $V_1 \cap V_2$ twice, yielding *Grassmann's formula* for the dimension of a sum of two subspaces:
$$
\begin{gather}
\textbf{Theorem: Dimension Formula for the Sum of Two Subspaces} \\[5mm]
\text{If } V_1 \text{ and } V_2 \text{ are subspaces of a finite-dimensional vector space } V\text{, then} \\[3.5mm]
\dim(V_1 + V_2) = \dim V_1 + \dim V_2 - \dim(V_1 \cap V_2).
\end{gather}
$$
(see [[Proof of the Dimension Formula for the Sum of Two Subspaces]])

>[!danger]+ Intuition: Double-Counting the Shared Subspace Overlap
>Suppose $v_1, \dots, v_m$ is a basis of the shared intersection $V_1 \cap V_2$, and extend it separately to a basis $v_1, \dots, v_m, u_1, \dots, u_j$ of $V_1$ and a basis $v_1, \dots, v_m, w_1, \dots, w_k$ of $V_2$. Adding $\dim V_1 = m + j$ and $\dim V_2 = m + k$ counts the $m$ shared directions $v_1, \dots, v_m$ twice, while pooling the distinct directions into $v_1, \dots, v_m, u_1, \dots, u_j, w_1, \dots, w_k$ forms a basis of $V_1 + V_2$ of exact length $m + j + k = (m + j) + (m + k) - m$. Subtracting $\dim(V_1 \cap V_2) = m$ removes the double count.

```easy-tikz
title $\text{Grassmann's Formula Visualized in } \mathbb{R}^3$
xlabel $x_1$
ylabel $x_2$
show x from -4.2 to 4.2 and y from -2.6 to 2.8
axes on the edges
equal scale
size 12 x 8
draw a segment from (-3.2, -2.2) to (1.6, -1.0) in teal, thick
draw a segment from (1.6, -1.0) to (3.2, 2.2) in teal, thick
draw a segment from (3.2, 2.2) to (-1.6, 1.0) in teal, thick
draw a segment from (-1.6, 1.0) to (-3.2, -2.2) in teal, thick
draw a segment from (-1.2, -2.0) to (3.6, -0.8) in orange, thick
draw a segment from (3.6, -0.8) to (1.2, 2.0) in orange, thick
draw a segment from (1.2, 2.0) to (-3.6, 0.8) in orange, thick
draw a segment from (-3.6, 0.8) to (-1.2, -2.0) in orange, thick
draw a line from (-2.4, -0.6) to (2.4, 0.6) in purple, very thick
draw an arrow from (0.0, 0.0) to (1.6, 0.4) in purple, very thick
draw an arrow from (0.0, 0.0) to (0.6, 1.2) in teal, very thick
draw an arrow from (0.0, 0.0) to (-0.9, 1.05) in orange, very thick
mark (0.0, 0.0), in black, small
mark (1.6, 0.4), in purple, large
mark (0.6, 1.2), in teal, large
mark (-0.9, 1.05), in orange, large
write "$V_1\\; (\\dim V_1 = 2)$" at (2.8, 2.35) in teal, above
write "$V_2\\; (\\dim V_2 = 2)$" at (-3.1, 1.1) in orange, above
write "$V_1 \\cap V_2\\; (\\dim = 1)$" at (2.4, 0.72) in purple, right
write "$v_1$" at (1.15, 0.1) in purple, below
write "$u_1$" at (0.65, 1.25) in teal, right
write "$w_1$" at (-0.8, 0.9) in orange, left
write "$\\dim(V_1 + V_2) = 2 + 2 - 1 = 3$" at (1.4, -1.9), below
```

Extending from two subspaces to an arbitrary finite collection $V_1, \dots, V_m$ of finite-dimensional subspaces, concatenating bases of $V_1, \dots, V_m$ yields a spanning list of $V_1 + \cdots + V_m$ of length $\dim V_1 + \cdots + \dim V_m$. Combining *Theorem: Spanning List of Full Dimension Is a Basis* with *Proposition: Concatenation of Bases for Direct Sums* in [[Chapter 2 - Bases]] establishes both subadditivity of dimension and an exact dimensional characterization of direct sums:
$$
\begin{align}
& \textbf{Theorem: Subadditivity of Dimension and Direct-Sum Equality Criterion} \\[5mm]
& \quad \text{1. Suppose } V_1, \dots, V_m \text{ are finite-dimensional subspaces of } V. \text{ Then } V_1 + \cdots + V_m \text{ is finite-dimensional and:} \\[3.5mm]
& \qquad \qquad \dim(V_1 + \cdots + V_m) \le \dim V_1 + \cdots + \dim V_m \\[3.5mm]
& \quad \text{2. Equality } \dim(V_1 + \cdots + V_m) = \dim V_1 + \cdots + \dim V_m \text{ holds if and only if } V_1 + \cdots + V_m \text{ is a direct sum} \\[2mm]
& \qquad V_1 \oplus \cdots \oplus V_m. \\[3.5mm]
& \quad \text{3. In particular, for two finite-dimensional subspaces } V_1, V_2 \subseteq V\text{, } \dim(V_1 + V_2) = \dim V_1 + \dim V_2 \text{ if and only if} \\[2mm]
& \qquad V_1 \cap V_2 = \{0_V\}.
\end{align}
$$
(see [[Proof of Subadditivity of Dimension and Direct-Sum Equality Criterion]])

Together, *Theorem: Dimension Formula for the Sum of Two Subspaces* and *Theorem: Subadditivity of Dimension and Direct-Sum Equality Criterion* complete a structural correspondence between counting elements of finite sets and measuring dimensions of finite-dimensional vector spaces (where $\#S$ denotes the number of elements of a finite set $S$):

| Finite Sets | Finite-Dimensional Vector Spaces |
| :--- | :--- |
| $S$ is a finite set | $V$ is a finite-dimensional vector space |
| $\#S$ | $\dim V$ |
| For subsets $S_1, S_2 \subseteq S$, the union $S_1 \cup S_2$ is the smallest subset of $S$ containing $S_1$ and $S_2$ | For subspaces $V_1, V_2 \subseteq V$, the sum $V_1 + V_2$ is the smallest subspace of $V$ containing $V_1$ and $V_2$ |
| $\#(S_1 \cup S_2) = \#S_1 + \#S_2 - \#(S_1 \cap S_2)$ | $\dim(V_1 + V_2) = \dim V_1 + \dim V_2 - \dim(V_1 \cap V_2)$ |
| $\#(S_1 \cup S_2) = \#S_1 + \#S_2 \iff S_1 \cap S_2 = \emptyset$ | $\dim(V_1 + V_2) = \dim V_1 + \dim V_2 \iff V_1 \cap V_2 = \{0_V\}$ |
| $S_1 \cup \cdots \cup S_m$ is a disjoint union $\iff \#(S_1 \cup \cdots \cup S_m) = \#S_1 + \cdots + \#S_m$ | $V_1 + \cdots + V_m$ is a direct sum $\iff \dim(V_1 + \cdots + V_m) = \dim V_1 + \cdots + \dim V_m$ |

A direct-sum analog of singleton decomposition for finite sets follows immediately from choosing any basis $v_1, \dots, v_n$ of a nonzero finite-dimensional space $V$ and forming the one-dimensional coordinate lines $V_k := \operatorname{span}(v_k)$:
$$
\begin{gather}
\textbf{Corollary: One-Dimensional Direct-Sum Decomposition of Finite-Dimensional Spaces} \\[5mm]
\text{Suppose } V \text{ is finite-dimensional with } \dim V = n \ge 1. \\[2mm]
\text{Then there exist one-dimensional subspaces } V_1, \dots, V_n \text{ of } V \text{ such that } V = V_1 \oplus \cdots \oplus V_n.
\end{gather}
$$
(see [[Proof of One-Dimensional Direct-Sum Decomposition]])

### Intersection Guarantees, Hyperplane Representations, and Multi-Subspace Identities
Because $\dim(V_1 + V_2) \le \dim V$ by *Proposition: Monotonicity of Subspace Dimension*, *Theorem: Dimension Formula for the Sum of Two Subspaces* forces any pair—or triple—of sufficiently large subspaces inside $V$ to intersect nontrivially, regardless of their geometric orientation:
$$
\begin{align}
& \textbf{Proposition: Dimension-Surplus Intersection Criterion for Subspaces} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional vector space over } \mathbb{F}. \\[3.5mm]
& \qquad \text{1. \textit{Two-Subspace Surplus Bound:}} \text{ If } U \text{ and } W \text{ are subspaces of } V\text{, then} \\[3.5mm]
& \qquad \qquad \dim(U \cap W) \ge \dim U + \dim W - \dim V \\[3.5mm]
& \qquad \quad \text{In particular, if } \dim U + \dim W > \dim V\text{, then } \dim(U \cap W) \ge 1 \text{ and } U \cap W \neq \{0_V\}. \\[3.5mm]
& \qquad \text{2. \textit{Three-Subspace Surplus Bound:}} \text{ If } V_1, V_2, V_3 \text{ are subspaces of } V\text{, then} \\[3.5mm]
& \qquad \qquad \dim(V_1 \cap V_2 \cap V_3) \ge \dim V_1 + \dim V_2 + \dim V_3 - 2\dim V \\[3.5mm]
& \qquad \quad \text{In particular, if } \dim V_1 + \dim V_2 + \dim V_3 > 2\dim V\text{, then } \dim(V_1 \cap V_2 \cap V_3) \ge 1 \text{ and } V_1 \cap V_2 \cap V_3 \neq \{0_V\}.
\end{align}
$$
(see [[Proof of Dimension-Surplus Intersection Criterion for Subspaces]])

>[!example]- Example: Intersection Guarantees and Direct-Sum Verification via Grassmann's Formula
>1. **Guaranteed Two-Dimensional Overlap in $\mathbb{C}^6$:** Suppose $U$ and $W$ are both four-dimensional subspaces of $\mathbb{C}^6$. By item 1 of *Proposition: Dimension-Surplus Intersection Criterion for Subspaces*,
>$$
>\begin{gather}
>\dim(U \cap W) \ge \dim U + \dim W - \dim \mathbb{C}^6 = 4 + 4 - 6 = 2 \tag{4}
>\end{gather}
>$$
>Step 4 guarantees that any basis of $U \cap W$ contains at least two vectors. Selecting the first two vectors $v_1, v_2$ of a basis of $U \cap W$ yields two vectors in $U \cap W$ that are linearly independent—and therefore neither is a scalar multiple of the other by item 2 of *Proposition: Unique Representation and Elementary Characterizations of Linear Independence* in [[Chapter 1 - Span and Linear Independence]].
>2. **Direct-Sum Verification in $\mathbb{R}^8$:** Suppose $U$ and $W$ are subspaces of $\mathbb{R}^8$ satisfying $\dim U = 3$, $\dim W = 5$, and $U + W = \mathbb{R}^8$. Applying *Theorem: Dimension Formula for the Sum of Two Subspaces* gives:
>$$
>\begin{gather}
>8 = \dim \mathbb{R}^8 = \dim(U + W) = 3 + 5 - \dim(U \cap W) \implies \dim(U \cap W) = 0 \tag{5}
>\end{gather}
>$$
>Since $\{0_{\mathbb{R}^8}\}$ is the unique zero-dimensional subspace of $\mathbb{R}^8$, step 5 forces $U \cap W = \{0_{\mathbb{R}^8}\}$, and *Theorem: Intersection Criterion for Direct Sums of Two Subspaces* in [[Chapter 3 - Subspaces, Sums, and Direct Sums]] concludes $\mathbb{R}^8 = U \oplus W$. (Equivalently, $\dim(U + W) = 8 = \dim U + \dim W$ yields $\mathbb{R}^8 = U \oplus W$ directly via item 2 of *Theorem: Subadditivity of Dimension and Direct-Sum Equality Criterion*.)

>[!question]+ Application: Guaranteed Compatibility Modes in Over-Constrained Physical Systems
>In multi-compartment thermodynamic balances, coupled structural assemblies, and kinematic constraint networks, each physical subsystem or conservation law restricts admissible states to a subspace $V_k \subseteq V$ of known dimension. *Proposition: Dimension-Surplus Intersection Criterion for Subspaces* certifies *a priori*—before solving a single coordinate equation—when multiple constraint regimes share nontrivial compatible states ($\dim(V_1 \cap V_2) \ge 1$ or $\dim(V_1 \cap V_2 \cap V_3) \ge 1$), while *Theorem: Subadditivity of Dimension and Direct-Sum Equality Criterion* certifies when two complementary subspaces split the ambient state space as a direct sum simply by confirming that their dimensions sum to $\dim V$ and their sum spans $V$.

Extending a basis of a proper subspace $U \subsetneq V$ to a basis of $V$ yields a dual representation: every $m$-dimensional subspace of an $n$-dimensional space can be carved out as the intersection of $n - m$ codimension-one subspaces (*hyperplanes* of dimension $n - 1$):
$$
\begin{gather}
\textbf{Proposition: Hyperplane-Intersection Representation of Proper Subspaces} \\[5mm]
\text{Suppose } V \text{ is finite-dimensional with } \dim V = n\text{, and let } U \text{ be a proper subspace of } V \text{ (}U \neq V\text{)} \\[2mm]
\text{with } \dim U = m < n. \text{ Then there exist } n - m \text{ subspaces } H_1, \dots, H_{n - m} \text{ of } V\text{,} \\[2mm]
\text{each of dimension } n - 1\text{, such that } U = H_1 \cap \cdots \cap H_{n - m}.
\end{gather}
$$
(see [[Proof of Hyperplane-Intersection Representation of Proper Subspaces]])

When measuring the dimension of a sum of three subspaces $V_1 + V_2 + V_3$, the analogy with finite set inclusion-exclusion breaks down, because subspace addition does not distribute over intersection. Symmetrizing *Theorem: Dimension Formula for the Sum of Two Subspaces* across all three cyclic groupings yields the exact replacement identity:
$$
\begin{align}
& \textbf{Proposition: Symmetric Three-Subspace Dimension Identity} \\[5mm]
& \quad \text{If } V_1, V_2, \text{ and } V_3 \text{ are subspaces of a finite-dimensional vector space } V\text{, then:} \\[3.5mm]
& \qquad \dim(V_1 + V_2 + V_3) = \dim V_1 + \dim V_2 + \dim V_3 \\[2mm]
& \qquad \qquad - \frac{\dim(V_1 \cap V_2) + \dim(V_1 \cap V_3) + \dim(V_2 \cap V_3)}{3} \\[2mm]
& \qquad \qquad - \frac{\dim((V_1 + V_2) \cap V_3) + \dim((V_1 + V_3) \cap V_2) + \dim((V_2 + V_3) \cap V_1)}{3}
\end{align}
$$
(see [[Proof of Symmetric Three-Subspace Dimension Identity]])

>[!warning]+ Warning: Failure of Naive Three-Subspace Inclusion-Exclusion
>For finite sets $S_1, S_2, S_3$, inclusion-exclusion gives $\#(S_1 \cup S_2 \cup S_3) = \#S_1 + \#S_2 + \#S_3 - \#(S_1 \cap S_2) - \#(S_1 \cap S_3) - \#(S_2 \cap S_3) + \#(S_1 \cap S_2 \cap S_3)$. By analogy with the comparison table above, one might conjecture the identical formula for $\dim(V_1 + V_2 + V_3)$. That conjecture is false.
>
>In $\mathbb{R}^2$, consider the three distinct one-dimensional lines through the origin:
>$$
>\begin{gather}
>V_1 := \operatorname{span}((1, 0)), \qquad V_2 := \operatorname{span}((0, 1)), \qquad V_3 := \operatorname{span}((1, 1)) \tag{6}
>\end{gather}
>$$
>For step 6, $\dim V_1 = \dim V_2 = \dim V_3 = 1$, while every pairwise intersection and the triple intersection equal $\{(0, 0)\}$ and thus have dimension $0$. The naive inclusion-exclusion expression predicts $1 + 1 + 1 - 0 - 0 - 0 + 0 = 3$, which exceeds $\dim \mathbb{R}^2 = 2$. In fact, $V_1 + V_2 + V_3 = \mathbb{R}^2$ has dimension $2$. The set-theoretic proof fails because $(S_1 \cup S_2) \cap S_3 = (S_1 \cap S_3) \cup (S_2 \cap S_3)$ for sets, whereas $(V_1 + V_2) \cap V_3 = \mathbb{R}^2 \cap V_3 = V_3$ has dimension $1$ even though $(V_1 \cap V_3) + (V_2 \cap V_3) = \{0_{\mathbb{R}^2}\}$ has dimension $0$. Substituting into *Proposition: Symmetric Three-Subspace Dimension Identity* correctly produces $3 - \frac{0 + 0 + 0}{3} - \frac{1 + 1 + 1}{3} = 2$.

```easy-tikz
title $\text{Failure of Three-Subspace Inclusion-Exclusion in } \mathbb{R}^2$
xlabel $x_1$
ylabel $x_2$
show x from -3.0 to 3.4 and y from -2.4 to 2.8
axes in the middle
equal scale
size 12 x 8
draw a line from (-2.8, 0.0) to (3.2, 0.0) in teal, very thick
draw a line from (0.0, -2.2) to (0.0, 2.6) in orange, very thick
draw a line from (-2.1, -2.1) to (2.4, 2.4) in purple, very thick
draw an arrow from (0.0, 0.0) to (1.5, 0.0) in teal, very thick
draw an arrow from (0.0, 0.0) to (0.0, 1.5) in orange, very thick
draw an arrow from (0.0, 0.0) to (1.5, 1.5) in purple, very thick
mark (0.0, 0.0), in black, small
mark (1.5, 0.0), in teal, large
mark (0.0, 1.5), in orange, large
mark (1.5, 1.5), in purple, large
write "$V_1 = \\operatorname{span}((1, 0))$" at (2.4, -0.45) in teal, below
write "$V_2 = \\operatorname{span}((0, 1))$" at (-0.25, 2.25) in orange, left
write "$V_3 = \\operatorname{span}((1, 1))$" at (1.3, 2.75) in purple, right
write "$(1, 0)$" at (1.5, 0) in teal
write "$(0, 1)$" at (0, 1.5) in orange, right
write "$(1, 1)$" at (1.65, 1.45) in purple, right
write "$\\dim(V_1 + V_2 + V_3) = 2 \\neq 3$" at (-0.6, 1.1) in red, left
```

---
# High-Level Applied Examples

Dimension invariance, one-sided basis verification, Bernstein polynomial parameterizations, Grassmann's formula, intersection surplus bounds, and hyperplane intersections govern constrained state spaces across chemical engineering, aeronautical engineering, civil engineering, systems biology, and mechatronics.

>[!example]- Example: Thermodynamic Degree-of-Freedom Counting in Multi-Component Reaction Subspaces (Chemical Engineering)
>
>**Premise:**
>In a synthesis-gas water-gas-shift and methanation reactor, track molar changes across the five chemical species arranged in the fixed tuple $(\text{CH}_4, \text{CO}, \text{CO}_2, \text{H}_2\text{O}, \text{H}_2)$ as a state vector $x = (x_1, x_2, x_3, x_4, x_5) \in \mathbb{R}^5$ (in moles). Conservation of carbon atoms ($\text{C}$), carried with multiplicity $1$ by $\text{CH}_4$, $\text{CO}$, and $\text{CO}_2$, defines the homogeneous carbon-balance hyperplane:
>$$
>\begin{gather}
>H_{\text{C}} := \big\{(x_1, x_2, x_3, x_4, x_5) \in \mathbb{R}^5 : x_1 + x_2 + x_3 = 0\big\} \tag{7}
>\end{gather}
>$$
>Consider two operational reaction subspaces inside $\mathbb{R}^5$:
>1. The catalytic reforming-and-shift subspace $V_1 := \operatorname{span}(r_1, r_2, r_3)$ generated by steam methane reforming $r_1 := (-1, 1, 0, -1, 3)$, the water-gas shift $r_2 := (0, -1, 1, -1, 1)$, and dry methane reforming $r_3 := (-1, 2, -1, 0, 2)$.
>2. The equimolar steam-hydrogen exchange and carbon-conserving perturbation subspace:
>$$
>\begin{gather}
>V_2 := \big\{(x_1, x_2, x_3, x_4, x_5) \in \mathbb{R}^5 : x_1 + x_2 + x_3 = 0 \text{ and } x_4 - x_5 = 0\big\} \tag{8}
>\end{gather}
>$$
>In addition, an open-reactor methane feed line spans $W_{\text{feed}} := \operatorname{span}((1, 0, 0, 0, 0))$.
>
>**Problem Statement:**
>1. Determine $\dim H_{\text{C}}$ in step 7, $\dim V_1$, and $\dim V_2$ in step 8 by exhibiting explicit bases for each subspace.
>2. Compute a basis and dimension for the overlap $V_1 \cap V_2$, apply *Theorem: Dimension Formula for the Sum of Two Subspaces* to find $\dim(V_1 + V_2)$, and invoke *Corollary: Subspace of Full Dimension Equals the Ambient Space* to prove that $V_1 + V_2 = H_{\text{C}}$.
>3. Apply *Theorem: Subadditivity of Dimension and Direct-Sum Equality Criterion* and *Corollary: Subspace of Full Dimension Equals the Ambient Space* to prove that $\mathbb{R}^5 = H_{\text{C}} \oplus W_{\text{feed}}$.
>
>**Solution:**
>
>**Step 1: Bases and Dimensions of $H_{\text{C}}$, $V_1$, and $V_2$:**
>Every $x = (x_1, x_2, x_3, x_4, x_5) \in H_{\text{C}}$ in step 7 satisfies $x_1 = -x_2 - x_3$, leaving $x_2, x_3, x_4, x_5 \in \mathbb{R}$ free:
>$$
>\begin{gather}
>x = x_2(-1, 1, 0, 0, 0) + x_3(-1, 0, 1, 0, 0) + x_4(0, 0, 0, 1, 0) + x_5(0, 0, 0, 0, 1) \tag{9}
>\end{gather}
>$$
>Setting a linear combination of the four vectors in step 9 equal to $(0, 0, 0, 0, 0)$ yields $(-x_2 - x_3, x_2, x_3, x_4, x_5) = (0, 0, 0, 0, 0)$, forcing $x_2 = x_3 = x_4 = x_5 = 0$. All four vectors satisfy $x_1 + x_2 + x_3 = 0$, so they form a basis of $H_{\text{C}}$, giving $\dim H_{\text{C}} = 4$.
>
>For $V_1$, direct arithmetic gives $r_3 = (-1, 2, -1, 0, 2) = r_1 - r_2 \in \operatorname{span}(r_1, r_2)$, so *Lemma: The Linear Dependence Lemma* in [[Chapter 1 - Span and Linear Independence]] yields $V_1 = \operatorname{span}(r_1, r_2)$. Because neither $r_1$ nor $r_2$ is a scalar multiple of the other, $r_1, r_2$ is a basis of $V_1$, giving $\dim V_1 = 2$.
>
>For $V_2$ in step 8, substituting $x_1 = -x_2 - x_3$ and $x_5 = x_4$ expresses every $x \in V_2$ as:
>$$
>\begin{gather}
>x = x_2(-1, 1, 0, 0, 0) + x_3(-1, 0, 1, 0, 0) + x_4(0, 0, 0, 1, 1) \tag{10}
>\end{gather}
>$$
>Each of the three vectors in step 10 satisfies both defining equations of $V_2$, and setting $b_1(-1, 1, 0, 0, 0) + b_2(-1, 0, 1, 0, 0) + b_3(0, 0, 0, 1, 1) = (0, 0, 0, 0, 0)$ forces $b_1 = b_2 = b_3 = 0$ from the second, third, and fourth coordinates. Thus $\dim V_2 = 3$.
>
>**Step 2: Overlap Dimension, Grassmann's Formula, and Equality $V_1 + V_2 = H_{\text{C}}$:**
>Every vector $v \in V_1$ has the form $v = a_1 r_1 + a_2 r_2 = (-a_1, a_1 - a_2, a_2, -a_1 - a_2, 3a_1 + a_2)$ for $a_1, a_2 \in \mathbb{R}$. Testing step 8 on $v$:
>- The carbon balance holds identically: $(-a_1) + (a_1 - a_2) + a_2 = 0$.
>- The exchange balance $x_4 - x_5 = 0$ imposes $(-a_1 - a_2) - (3a_1 + a_2) = -4a_1 - 2a_2 = 0$, forcing $a_2 = -2a_1$.
>
>Substituting $a_2 = -2a_1$ yields $v = a_1(r_1 - 2r_2) = a_1(-1, 3, -2, 1, 1)$. Because $(-1, 3, -2, 1, 1) \neq 0_{\mathbb{R}^5}$, $V_1 \cap V_2 = \operatorname{span}((-1, 3, -2, 1, 1))$ and $\dim(V_1 \cap V_2) = 1$. Invoking *Theorem: Dimension Formula for the Sum of Two Subspaces* gives:
>$$
>\begin{gather}
>\dim(V_1 + V_2) = \dim V_1 + \dim V_2 - \dim(V_1 \cap V_2) = 2 + 3 - 1 = 4 \tag{11}
>\end{gather}
>$$
>Because $r_1, r_2 \in H_{\text{C}}$ and $V_2 \subseteq H_{\text{C}}$, *Theorem: Span as the Smallest Containing Subspace* in [[Chapter 1 - Span and Linear Independence]] and closure of $H_{\text{C}}$ under addition give $V_1 + V_2 \subseteq H_{\text{C}}$. By step 11, $\dim(V_1 + V_2) = 4 = \dim H_{\text{C}}$, so *Corollary: Subspace of Full Dimension Equals the Ambient Space* proves $V_1 + V_2 = H_{\text{C}}$: combining the two reaction regimes reproduces every possible carbon-conserving molar shift.
>
>**Step 3: Direct-Sum Completion to $\mathbb{R}^5$:**
>Because $(1, 0, 0, 0, 0) \neq 0_{\mathbb{R}^5}$, $\dim W_{\text{feed}} = 1$. Any $x = (t, 0, 0, 0, 0) \in H_{\text{C}} \cap W_{\text{feed}}$ satisfies $t + 0 + 0 = 0$, forcing $t = 0$ and thus $H_{\text{C}} \cap W_{\text{feed}} = \{0_{\mathbb{R}^5}\}$. By item 3 of *Theorem: Subadditivity of Dimension and Direct-Sum Equality Criterion*, $H_{\text{C}} + W_{\text{feed}} = H_{\text{C}} \oplus W_{\text{feed}}$ has dimension:
>$$
>\begin{gather}
>\dim(H_{\text{C}} \oplus W_{\text{feed}}) = \dim H_{\text{C}} + \dim W_{\text{feed}} = 4 + 1 = 5 = \dim \mathbb{R}^5 \tag{12}
>\end{gather}
>$$
>Applying *Corollary: Subspace of Full Dimension Equals the Ambient Space* to step 12 proves $\mathbb{R}^5 = H_{\text{C}} \oplus W_{\text{feed}}$, decomposing every open-reactor molar shift uniquely into a carbon-conserving internal adjustment plus an external methane feed adjustment.

>[!example]- Example: Cubic Bézier Aerofoil Wing-Section Parameterization (Aeronautical Engineering)
>
>**Premise:**
>In subsonic aerofoil geometry modeling over the normalized chord $x \in [0, 1]$, vertical wing-section profiles are represented in the cubic polynomial space $\mathcal{P}_3(\mathbb{R})$ using the cubic Bernstein polynomials ($m = 3$):
>$$
>\begin{gather}
>B_{0, 3}(x) := (1 - x)^3, \quad B_{1, 3}(x) := 3x(1 - x)^2, \quad B_{2, 3}(x) := 3x^2(1 - x), \quad B_{3, 3}(x) := x^3 \tag{13}
>\end{gather}
>$$
>Sharp leading-edge ($x = 0$) and trailing-edge ($x = 1$) closure constrains admissible camber-thickness distributions to the endpoint-clamped subspace:
>$$
>\begin{gather}
>U := \big\{q \in \mathcal{P}_3(\mathbb{R}) : q(0) = 0 \text{ and } q(1) = 0\big\} \tag{14}
>\end{gather}
>$$
>Define the boundary-displacement subspace $W := \operatorname{span}(B_{0, 3}, B_{3, 3})$. Wind-tunnel laser scanning of a wing section under elastic twist returns the measured cubic profile (in millimeters):
>$$
>\begin{gather}
>p(x) := 2 + 12x - 21x^2 + 12x^3 \tag{15}
>\end{gather}
>$$
>
>**Problem Statement:**
>1. Invoke *Proposition: Bernstein Basis of $\mathcal{P}_m(\mathbb{F})$* ($m = 3$) to certify that $B_{0, 3}, B_{1, 3}, B_{2, 3}, B_{3, 3}$ in step 13 is a basis of $\mathcal{P}_3(\mathbb{R})$, and derive the general formulas expressing $q(0)$ and $q(1)$ in terms of the Bernstein coordinates $(c_0, c_1, c_2, c_3)$ of any $q \in \mathcal{P}_3(\mathbb{R})$.
>2. Prove that $B_{1, 3}, B_{2, 3}$ is a basis of $U$ in step 14 (giving $\dim U = 2$), and apply *Theorem: Subadditivity of Dimension and Direct-Sum Equality Criterion* alongside *Corollary: Subspace of Full Dimension Equals the Ambient Space* to prove $\mathcal{P}_3(\mathbb{R}) = U \oplus W$.
>3. Compute the unique Bernstein-basis coordinates $(c_0, c_1, c_2, c_3)$ of the measured profile $p$ in step 15, and extract its unique direct-sum decomposition $p = p_U + p_W$ with $p_U \in U$ and $p_W \in W$.
>
>**Solution:**
>
>**Step 1: Cubic Bernstein Basis and Endpoint Evaluation:**
>By *Proposition: Bernstein Basis of $\mathcal{P}_m(\mathbb{F})$* with $m = 3$, the four polynomials $B_{0, 3}, B_{1, 3}, B_{2, 3}, B_{3, 3}$ in step 13 form a basis of $\mathcal{P}_3(\mathbb{R})$, consistent with $\dim \mathcal{P}_3(\mathbb{R}) = 4$. Evaluating step 13 at $x = 0$ and $x = 1$ yields:
>$$
>\begin{gather}
>B_{0, 3}(0) = 1, \quad B_{1, 3}(0) = B_{2, 3}(0) = B_{3, 3}(0) = 0; \qquad B_{3, 3}(1) = 1, \quad B_{0, 3}(1) = B_{1, 3}(1) = B_{2, 3}(1) = 0 \tag{16}
>\end{gather}
>$$
>Consequently, for any polynomial $q = c_0 B_{0, 3} + c_1 B_{1, 3} + c_2 B_{2, 3} + c_3 B_{3, 3} \in \mathcal{P}_3(\mathbb{R})$, evaluating step 16 gives $q(0) = c_0$ and $q(1) = c_3$.
>
>**Step 2: Basis of $U$ and Direct-Sum Decomposition $\mathcal{P}_3(\mathbb{R}) = U \oplus W$:**
>By step 16, $q \in U$ in step 14 if and only if $c_0 = 0$ and $c_3 = 0$, which holds if and only if $q = c_1 B_{1, 3} + c_2 B_{2, 3}$. Hence $B_{1, 3}, B_{2, 3}$ spans $U$. Because $B_{1, 3}, B_{2, 3}$ is a sublist of a basis of $\mathcal{P}_3(\mathbb{R})$, item 3 of *Proposition: Unique Representation and Elementary Characterizations of Linear Independence* in [[Chapter 1 - Span and Linear Independence]] guarantees that $B_{1, 3}, B_{2, 3}$ is linearly independent. Thus $B_{1, 3}, B_{2, 3}$ is a basis of $U$ and $\dim U = 2$.
>
>Similarly, $B_{0, 3}, B_{3, 3}$ is linearly independent and spans $W$, giving $\dim W = 2$. Any $q \in U \cap W$ has the form $q = c_0 B_{0, 3} + c_3 B_{3, 3}$ while satisfying $q(0) = c_0 = 0$ and $q(1) = c_3 = 0$, forcing $q = 0_{\mathcal{P}_3(\mathbb{R})}$. Hence $U \cap W = \{0_{\mathcal{P}_3(\mathbb{R})}\}$. By item 3 of *Theorem: Subadditivity of Dimension and Direct-Sum Equality Criterion*, $U + W = U \oplus W$ satisfies:
>$$
>\begin{gather}
>\dim(U \oplus W) = \dim U + \dim W = 2 + 2 = 4 = \dim \mathcal{P}_3(\mathbb{R}) \tag{17}
>\end{gather}
>$$
>Applying *Corollary: Subspace of Full Dimension Equals the Ambient Space* to step 17 proves $\mathcal{P}_3(\mathbb{R}) = U \oplus W$.
>
>**Step 3: Bernstein Coordinates and Direct-Sum Splitting of $p$:**
>Evaluating step 15 at the endpoints gives $c_0 = p(0) = 2$ and $c_3 = p(1) = 2 + 12 - 21 + 12 = 5$. Setting $p_W(x) := 2 B_{0, 3}(x) + 5 B_{3, 3}(x) \in W$ and expanding $2(1 - x)^3 + 5x^3 = 2 - 6x + 6x^2 + 3x^3$ yields the clamped residual:
>$$
>\begin{align}
>p_U(x) &:= p(x) - p_W(x) = (2 + 12x - 21x^2 + 12x^3) - (2 - 6x + 6x^2 + 3x^3) \\[2mm]
>&= 18x - 27x^2 + 9x^3 = 9x(1 - x)(2 - x) = 6\big(3x(1 - x)^2\big) + 3\big(3x^2(1 - x)\big) \tag{18}
>\end{align}
>$$
>From step 18, $p_U = 6 B_{1, 3} + 3 B_{2, 3} \in U$, so the unique Bernstein coordinates of $p$ are $(c_0, c_1, c_2, c_3) = (2, 6, 3, 5)$ and the unique direct-sum splitting across $U \oplus W$ is $p = (6 B_{1, 3} + 3 B_{2, 3}) + (2 B_{0, 3} + 5 B_{3, 3})$.

>[!example]- Example: Hermite-Constrained Beam Deflection Profiles (Civil Engineering)
>
>**Premise:**
>In Euler–Bernoulli structural modeling of a uniform beam of span $L = 4\text{ m}$ ($x \in [0, 4]$), quartic polynomial deflection modes belong to $\mathcal{P}_4(\mathbb{R})$, which has dimension $\dim \mathcal{P}_4(\mathbb{R}) = 5$. A beam clamped at the left abutment ($x = 0$, zero displacement and zero slope) and pinned at the right abutment ($x = 4$, zero displacement) constrains admissible modes to the subspace:
>$$
>\begin{gather}
>U := \big\{q \in \mathcal{P}_4(\mathbb{R}) : q(0) = 0,\; q'(0) = 0,\; q(4) = 0\big\} \tag{19}
>\end{gather}
>$$
>Consider the auxiliary quadratic subspace $W := \operatorname{span}(1, x, x^2) = \mathcal{P}_2(\mathbb{R})$ (so $\dim W = 3$), and the measured structural deflection profile:
>$$
>\begin{gather}
>p(x) := 2x^4 - 11x^3 + 12x^2 \tag{20}
>\end{gather}
>$$
>
>**Problem Statement:**
>1. Prove that $U \cap W = \{0_{\mathcal{P}_4(\mathbb{R})}\}$, and combine *Theorem: Dimension Formula for the Sum of Two Subspaces* with *Proposition: Monotonicity of Subspace Dimension* to establish the upper bound $\dim U \le 2$.
>2. Exhibit two explicit polynomials $p_1, p_2 \in U$ of distinct degrees to prove $\dim U = 2$, deduce via *Theorem: Linearly Independent List of Full Dimension Is a Basis* that $p_1, p_2$ is a basis of $U$, and verify $\mathcal{P}_4(\mathbb{R}) = U \oplus W$.
>3. Verify that $p$ in step 20 belongs to $U$, and decompose $p$ explicitly in the basis $p_1, p_2$.
>
>**Solution:**
>
>**Step 1: Trivial Intersection with $W$ and Upper Bound via Grassmann's Formula:**
>Take any polynomial $q(x) = a_0 + a_1 x + a_2 x^2 \in U \cap W$. Differentiating gives $q'(x) = a_1 + 2a_2 x$. Enforcing the three boundary conditions of step 19 yields:
>$$
>\begin{gather}
>q(0) = a_0 = 0, \qquad q'(0) = a_1 = 0, \qquad q(4) = a_0 + 4a_1 + 16a_2 = 16a_2 = 0 \implies a_2 = 0 \tag{21}
>\end{gather}
>$$
>Thus $q = 0_{\mathcal{P}_4(\mathbb{R})}$, so $U \cap W = \{0_{\mathcal{P}_4(\mathbb{R})}\}$ and $\dim(U \cap W) = 0$. Applying *Theorem: Dimension Formula for the Sum of Two Subspaces* and *Proposition: Monotonicity of Subspace Dimension* to $U + W \subseteq \mathcal{P}_4(\mathbb{R})$ produces:
>$$
>\begin{gather}
>\dim U + 3 - 0 = \dim U + \dim W - \dim(U \cap W) = \dim(U + W) \le \dim \mathcal{P}_4(\mathbb{R}) = 5 \tag{22}
>\end{gather}
>$$
>Rearranging step 22 pins the upper bound $\dim U \le 2$.
>
>**Step 2: Basis of $U$, Exact Dimension $\dim U = 2$, and Direct Sum $\mathcal{P}_4(\mathbb{R}) = U \oplus W$:**
>Define two polynomials in $\mathcal{P}_4(\mathbb{R})$ possessing a double root at $x = 0$ and a simple root at $x = 4$:
>$$
>\begin{gather}
>p_1(x) := x^2(x - 4) = x^3 - 4x^2, \qquad p_2(x) := x^3(x - 4) = x^4 - 4x^3 \tag{23}
>\end{gather}
>$$
>Evaluating step 23 and its derivatives $p_1'(x) = 3x^2 - 8x$ and $p_2'(x) = 4x^3 - 12x^2$ confirms $p_1(0) = p_1'(0) = p_1(4) = 0$ and $p_2(0) = p_2'(0) = p_2(4) = 0$, so $p_1, p_2 \in U$. Because $\deg p_1 = 3 \neq 4 = \deg p_2$, neither polynomial is a scalar multiple of the other, so $p_1, p_2$ is linearly independent in $U$ by item 2 of *Proposition: Unique Representation and Elementary Characterizations of Linear Independence* in [[Chapter 1 - Span and Linear Independence]]. Hence $\dim U \ge 2$. Combining this with step 22 forces $\dim U = 2$. Because $p_1, p_2$ is a linearly independent list in $U$ of length $2 = \dim U$, *Theorem: Linearly Independent List of Full Dimension Is a Basis* proves that $p_1, p_2$ is a basis of $U$. Moreover, equality holds throughout step 22 ($\dim(U + W) = 2 + 3 = 5 = \dim \mathcal{P}_4(\mathbb{R})$), so *Theorem: Subadditivity of Dimension and Direct-Sum Equality Criterion* and *Corollary: Subspace of Full Dimension Equals the Ambient Space* prove $\mathcal{P}_4(\mathbb{R}) = U \oplus W$.
>
>**Step 3: Modal Decomposition of the Measured Deflection $p$:**
>For $p(x) = 2x^4 - 11x^3 + 12x^2$ in step 20, direct evaluation gives $p(0) = 0$, $p'(0) = \big.(8x^3 - 33x^2 + 24x)\big|_{x = 0} = 0$, and $p(4) = 2(256) - 11(64) + 12(16) = 512 - 704 + 192 = 0$, confirming $p \in U$. Using the basis $p_1, p_2$ from step 23, comparing the $x^4$ and $x^2$ coefficients in $p(x) = c_1(x^3 - 4x^2) + c_2(x^4 - 4x^3)$ gives $c_2 = 2$ and $-4c_1 = 12$, so $c_1 = -3$:
>$$
>\begin{gather}
>-3p_1(x) + 2p_2(x) = -3(x^3 - 4x^2) + 2(x^4 - 4x^3) = 2x^4 - 11x^3 + 12x^2 = p(x) \tag{24}
>\end{gather}
>$$
>Step 24 exhibits the unique representation $p = -3p_1 + 2p_2$ in the clamped-pinned modal basis $p_1, p_2$.

>[!example]- Example: Metabolic Flux-Balance Constraints (Systems Biology)
>
>**Premise:**
>In a steady-state metabolic network spanning seven intracellular reactions with flux vector $v = (v_1, v_2, v_3, v_4, v_5, v_6, v_7) \in \mathbb{R}^7$, mass-balance stoichiometry across three coupled metabolic compartments enforces three separate five-dimensional conservation subspaces $V_1, V_2, V_3 \subseteq \mathbb{R}^7$:
>$$
>\begin{align}
>V_1 &:= \big\{v \in \mathbb{R}^7 : v_1 - v_2 - v_3 = 0 \text{ and } v_2 - v_4 = 0\big\} \\[2mm]
>V_2 &:= \big\{v \in \mathbb{R}^7 : v_3 - v_5 - v_6 = 0 \text{ and } v_4 + v_5 - v_7 = 0\big\} \\[2mm]
>V_3 &:= \big\{v \in \mathbb{R}^7 : v_6 - v_7 = 0 \text{ and } v_1 - 2v_4 - v_5 = 0\big\} \tag{25}
>\end{align}
>$$
>A steady-state metabolic cycle compatible with all three compartments simultaneously is a nonzero flux vector $v \in V_1 \cap V_2 \cap V_3$.
>
>**Problem Statement:**
>1. Exhibit explicit bases of $V_1$, $V_2$, and $V_3$ in step 25 to verify $\dim V_1 = \dim V_2 = \dim V_3 = 5$.
>2. Apply *Proposition: Dimension-Surplus Intersection Criterion for Subspaces* before solving the coupled equations to prove that $\dim(V_1 \cap V_2 \cap V_3) \ge 1$ and that a nontrivial steady-state metabolic cycle necessarily exists.
>3. Solve the coupled stoichiometric equations of step 25 explicitly to find a basis of $V_1 \cap V_2 \cap V_3$ and confirm the exact dimension of the steady-state cycle space.
>
>**Solution:**
>
>**Step 1: Basis Verification for $\dim V_1 = \dim V_2 = \dim V_3 = 5$:**
>Using the standard basis $e_1, \dots, e_7$ of $\mathbb{R}^7$, solve each compartment's two equations in step 25 in terms of five free fluxes:
>- *Compartment $V_1$:* Because $v_4 = v_2$ and $v_1 = v_2 + v_3$, every $v \in V_1$ expands as $v_2(1, 1, 0, 1, 0, 0, 0) + v_3(1, 0, 1, 0, 0, 0, 0) + v_5 e_5 + v_6 e_6 + v_7 e_7$. Setting this linear combination to $0_{\mathbb{R}^7}$ forces $v_2 = v_3 = v_5 = v_6 = v_7 = 0$ immediately from coordinates $2, 3, 5, 6, 7$, so $\dim V_1 = 5$.
>- *Compartment $V_2$:* Because $v_3 = v_5 + v_6$ and $v_7 = v_4 + v_5$, every $v \in V_2$ expands as $v_1 e_1 + v_2 e_2 + v_4(0, 0, 0, 1, 0, 0, 1) + v_5(0, 0, 1, 0, 1, 0, 1) + v_6(0, 0, 1, 0, 0, 1, 0)$. Setting this linear combination to $0_{\mathbb{R}^7}$ forces $v_1 = v_2 = v_4 = v_5 = v_6 = 0$ from coordinates $1, 2, 4, 5, 6$, so $\dim V_2 = 5$.
>- *Compartment $V_3$:* Because $v_6 = v_7$ and $v_1 = 2v_4 + v_5$, every $v \in V_3$ expands as $v_2 e_2 + v_3 e_3 + v_4(2, 0, 0, 1, 0, 0, 0) + v_5(1, 0, 0, 0, 1, 0, 0) + v_7(0, 0, 0, 0, 0, 1, 1)$. Setting this linear combination to $0_{\mathbb{R}^7}$ forces $v_2 = v_3 = v_4 = v_5 = v_7 = 0$ from coordinates $2, 3, 4, 5, 7$, so $\dim V_3 = 5$.
>
>**Step 2: A Priori Existence of a Steady-State Cycle via Surplus Criterion:**
>Testing the three-subspace surplus sum against $\dim \mathbb{R}^7 = 7$ yields:
>$$
>\begin{gather}
>\dim V_1 + \dim V_2 + \dim V_3 = 5 + 5 + 5 = 15 > 14 = 2\dim \mathbb{R}^7 \tag{26}
>\end{gather}
>$$
>Applying item 2 of *Proposition: Dimension-Surplus Intersection Criterion for Subspaces* to step 26 guarantees:
>$$
>\begin{gather}
>\dim(V_1 \cap V_2 \cap V_3) \ge 15 - 14 = 1 \tag{27}
>\end{gather}
>$$
>Step 27 certifies that $V_1 \cap V_2 \cap V_3 \neq \{0_{\mathbb{R}^7}\}$ without solving a single equation: at least one nonzero steady-state metabolic cycle exists.
>
>**Step 3: Explicit Steady-State Flux Cycle:**
>Suppose $v \in V_1 \cap V_2 \cap V_3$. From $V_1$ and $V_3$, $v_4 = v_2$, $v_1 = v_2 + v_3$, $v_1 = 2v_4 + v_5 = 2v_2 + v_5$, and $v_6 = v_7$. Equating the two expressions for $v_1$ gives $v_3 = v_2 + v_5$. From $V_2$, $v_7 = v_4 + v_5 = v_2 + v_5$, so $v_6 = v_7 = v_2 + v_5$. Substituting $v_3 = v_2 + v_5$ and $v_6 = v_2 + v_5$ into the remaining $V_2$ condition $v_3 - v_5 - v_6 = 0$ yields:
>$$
>\begin{gather}
>(v_2 + v_5) - v_5 - (v_2 + v_5) = -v_5 = 0 \implies v_5 = 0 \tag{28}
>\end{gather}
>$$
>Setting $v_2 = t \in \mathbb{R}$ and substituting step 28 forces $v_4 = t$, $v_3 = t$, $v_1 = 2t$, $v_7 = t$, and $v_6 = t$, yielding:
>$$
>\begin{gather}
>v = t(2, 1, 1, 1, 0, 1, 1) \tag{29}
>\end{gather}
>$$
>Direct substitution confirms that $v_{\text{cyc}} := (2, 1, 1, 1, 0, 1, 1)$ satisfies all six equations in step 25 ($2 - 1 - 1 = 0$, $1 - 1 = 0$, $1 - 0 - 1 = 0$, $1 + 0 - 1 = 0$, $1 - 1 = 0$, and $2 - 2(1) - 0 = 0$). Hence $v_{\text{cyc}}$ in step 29 forms a basis of $V_1 \cap V_2 \cap V_3$, achieving the exact lower bound $\dim(V_1 \cap V_2 \cap V_3) = 1$ predicted by step 27 while showing that reaction $v_5$ carries zero steady-state flux.

>[!example]- Example: Hyperplane Representation of a Constrained Robotic Workspace (Mechatronics and Robotics)
>
>**Premise:**
>A five-axis robotic manipulator moves with joint velocity vectors $x = (x_1, x_2, x_3, x_4, x_5) \in \mathbb{R}^5$ (in radians per second). Task-space kinematic coupling restricts admissible joint velocities to the two-dimensional subspace $U := \operatorname{span}(u_1, u_2) \subseteq \mathbb{R}^5$ generated by the two actuator modes:
>$$
>\begin{gather}
>u_1 := (1, 0, 1, 2, 0), \qquad u_2 := (0, 1, -1, 1, 3) \tag{30}
>\end{gather}
>$$
>To implement decentralized safety monitors, each individual sensor constraint is required to monitor a single four-dimensional hyperplane ($5 - 1 = 4$) inside $\mathbb{R}^5$. Compare the nominal task velocity $v_{\text{nom}} := (2, -1, 3, 3, -3)$ against a faulty velocity reading $v_{\text{fault}} := (2, -1, 3, 4, -3)$.
>
>**Problem Statement:**
>1. Verify that $u_1, u_2$ in step 30 is a basis of $U$ ($\dim U = 2$), and apply *Theorem: Linearly Independent List of Full Dimension Is a Basis* to show that adjoining $e_3, e_4, e_5$ extends $u_1, u_2$ to a basis of $\mathbb{R}^5$.
>2. Execute the constructive proof of *Proposition: Hyperplane-Intersection Representation of Proper Subspaces* to build three four-dimensional subspaces $H_1, H_2, H_3 \subseteq \mathbb{R}^5$ satisfying $U = H_1 \cap H_2 \cap H_3$.
>3. Express each hyperplane $H_1, H_2, H_3$ as a single homogeneous linear kinematic equation, verify $U = H_1 \cap H_2 \cap H_3$ directly from those equations, and test $v_{\text{nom}}$ and $v_{\text{fault}}$ against each safety hyperplane.
>
>**Solution:**
>
>**Step 1: Basis of $U$ and Full-Dimension Extension to $\mathbb{R}^5$:**
>Suppose $a_1 u_1 + a_2 u_2 = (a_1, a_2, a_1 - a_2, 2a_1 + a_2, 3a_2) = (0, 0, 0, 0, 0)$. The first two coordinates force $a_1 = 0$ and $a_2 = 0$, so $u_1, u_2$ is linearly independent and forms a basis of $U$, giving $\dim U = 2$. Adjoin $e_3 = (0, 0, 1, 0, 0)$, $e_4 = (0, 0, 0, 1, 0)$, and $e_5 = (0, 0, 0, 0, 1)$, and test linear independence of $u_1, u_2, e_3, e_4, e_5$:
>$$
>\begin{gather}
>a_1 u_1 + a_2 u_2 + b_1 e_3 + b_2 e_4 + b_3 e_5 = (a_1, a_2, a_1 - a_2 + b_1, 2a_1 + a_2 + b_2, 3a_2 + b_3) = (0, 0, 0, 0, 0) \tag{31}
>\end{gather}
>$$
>The first two coordinates of step 31 force $a_1 = 0$ and $a_2 = 0$; substituting $a_1 = a_2 = 0$ into the last three coordinates forces $b_1 = b_2 = b_3 = 0$. Because $u_1, u_2, e_3, e_4, e_5$ is a linearly independent list in $\mathbb{R}^5$ of length $5 = \dim \mathbb{R}^5$, *Theorem: Linearly Independent List of Full Dimension Is a Basis* guarantees it is a basis of $\mathbb{R}^5$.
>
>**Step 2: Construction of Three Four-Dimensional Hyperplanes:**
>Because $\dim \mathbb{R}^5 = 5$ and $\dim U = 2$, *Proposition: Hyperplane-Intersection Representation of Proper Subspaces* guarantees $5 - 2 = 3$ subspaces of dimension $4$ intersecting to $U$. Deleting one extension vector at a time from the basis $u_1, u_2, e_3, e_4, e_5$ defines:
>$$
>\begin{align}
>H_1 &:= \operatorname{span}(u_1, u_2, e_4, e_5) \\[2mm]
>H_2 &:= \operatorname{span}(u_1, u_2, e_3, e_5) \\[2mm]
>H_3 &:= \operatorname{span}(u_1, u_2, e_3, e_4) \tag{32}
>\end{align}
>$$
>Each list in step 32 is a sublist of a basis and is therefore linearly independent of length $4$, giving $\dim H_1 = \dim H_2 = \dim H_3 = 4$. Because $u_1, u_2 \in H_k$ for each $k \in \{1, 2, 3\}$, $U \subseteq H_1 \cap H_2 \cap H_3$. Conversely, every $v \in \mathbb{R}^5$ admits a unique expansion $v = a_1 u_1 + a_2 u_2 + b_1 e_3 + b_2 e_4 + b_3 e_5$ by *Theorem: Unique Representation Criterion for a Basis* in [[Chapter 2 - Bases]]. If $v \in H_1 \cap H_2 \cap H_3$, membership in $H_1$ forces $b_1 = 0$, membership in $H_2$ forces $b_2 = 0$, and membership in $H_3$ forces $b_3 = 0$, leaving $v = a_1 u_1 + a_2 u_2 \in U$. Thus $U = H_1 \cap H_2 \cap H_3$.
>
>**Step 3: Homogeneous Safety Equations and Fault Isolation:**
>Any $x = (x_1, x_2, x_3, x_4, x_5) \in \mathbb{R}^5$ expands uniquely in the basis $u_1, u_2, e_3, e_4, e_5$ via step 31 with $a_1 = x_1$, $a_2 = x_2$, $b_1 = x_3 - x_1 + x_2$, $b_2 = x_4 - 2x_1 - x_2$, and $b_3 = x_5 - 3x_2$. Setting $b_k = 0$ characterizes each hyperplane in step 32 by a single kinematic constraint:
>$$
>\begin{align}
>H_1 &= \big\{x \in \mathbb{R}^5 : x_1 - x_2 - x_3 = 0\big\} \\[2mm]
>H_2 &= \big\{x \in \mathbb{R}^5 : 2x_1 + x_2 - x_4 = 0\big\} \\[2mm]
>H_3 &= \big\{x \in \mathbb{R}^5 : 3x_2 - x_5 = 0\big\} \tag{33}
>\end{align}
>$$
>Indeed, solving the three equations of step 33 simultaneously yields $x_3 = x_1 - x_2$, $x_4 = 2x_1 + x_2$, and $x_5 = 3x_2$, forcing $x = x_1 u_1 + x_2 u_2 \in U$. Testing the two velocity vectors against step 33:
>- *Nominal velocity $v_{\text{nom}} = (2, -1, 3, 3, -3)$:* $2 - (-1) - 3 = 0$, $2(2) + (-1) - 3 = 0$, and $3(-1) - (-3) = 0$. All three hyperplane monitors pass, and $v_{\text{nom}} = 2u_1 - u_2 \in U$.
>- *Faulted velocity $v_{\text{fault}} = (2, -1, 3, 4, -3)$:* $H_1$ passes ($2 - (-1) - 3 = 0$) and $H_3$ passes ($3(-1) - (-3) = 0$), whereas $H_2$ fails ($2(2) + (-1) - 4 = -1 \neq 0$), isolating the fault precisely to joint-4 tracking violation of hyperplane $H_2$.

