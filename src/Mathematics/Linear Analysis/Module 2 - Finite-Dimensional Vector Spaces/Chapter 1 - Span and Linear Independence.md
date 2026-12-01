---
dg-publish: true
---
# Span and Linear Independence
The axioms of [[Chapter 2 - Axiomatic Vector Spaces and Elementary Properties]] and the subspace architecture of [[Chapter 3 - Subspaces, Sums, and Direct Sums]] govern vector spaces of arbitrary size, from the coordinate arenas $\mathbb{F}^n$ of [[Chapter 1 - Scalar Fields and Coordinate Spaces]] to the infinite sequence space $\mathbb{F}^\infty$ and the function space $\mathbb{R}^{\mathbb{R}}$. Yet an arbitrary subspace inside a vast ambient space remains unwieldy until it can be generated from a concrete, finite catalog of building blocks without redundancy.

Resolving that structural need marks the transition into finite-dimensional linear analysis. Throughout this chapter, $\mathbb{F}$ denotes either $\mathbb{R}$ or $\mathbb{C}$, and $V$ denotes a vector space over $\mathbb{F}$. Generating a subspace from finitely many vectors leads to *linear combinations* and *span*; stripping away redundant generators leads to *linear independence*; and balancing the size of a non-redundant list against the size of a generating list establishes the fundamental capacity bounds separating finite-dimensional spaces from infinite-dimensional spaces.

---
# Linear Combinations, Span, and Finite-Dimensional Spaces

### Lists of Vectors, Linear Combinations, and Span
In [[Chapter 1 - Scalar Fields and Coordinate Spaces]], elements of $\mathbb{F}^n$ were written as ordered lists of scalars surrounded by parentheses, such as $(2, -7, 8) \in \mathbb{F}^3$. When collecting multiple vectors from $V$—whose entries may themselves be tuples in $\mathbb{F}^n$, polynomials, or functions—surrounding the entire collection with an extra pair of parentheses creates visual clutter. Following standard convention, a *list of vectors* of finite length $m$ is written without outer parentheses, such as $(4, 1, 6), (9, 5, 7)$ for a list of length $2$ in $\mathbb{R}^3$. Combining the vectors in such a list through scalar multiplication and vector addition produces a *linear combination*, and collecting all such combinations yields the *span* of the list:
$$
\begin{align}
& \textbf{Definition: Linear Combination and Span of a List} \\[5mm]
& \quad \text{Let } v_1, \dots, v_m \text{ be a list of vectors in } V \text{ (written without outer parentheses)}. \\[3.5mm]
& \qquad \text{1. A \textit{linear combination} of } v_1, \dots, v_m \text{ is a vector in } V \text{ of the form } a_1 v_1 + \cdots + a_m v_m\text{, where } a_1, \dots, a_m \in \mathbb{F}. \\[2mm]
& \qquad \text{2. The \textit{span} of } v_1, \dots, v_m\text{, denoted } \operatorname{span}(v_1, \dots, v_m)\text{, is the set of all linear combinations of } v_1, \dots, v_m\text{:} \\[3.5mm]
& \qquad \qquad \operatorname{span}(v_1, \dots, v_m) := \{a_1 v_1 + \cdots + a_m v_m : a_1, \dots, a_m \in \mathbb{F}\} \\[3.5mm]
& \qquad \text{3. The span of the empty list } () \text{ (of length } 0\text{) is defined to be } \operatorname{span}(()) := \{0_V\}. \\[2mm]
& \qquad \text{4. If } \operatorname{span}(v_1, \dots, v_m) = V\text{, the list } v_1, \dots, v_m \text{ is said to \textit{span} } V.
\end{align}
$$

>[!danger]+ Intuition: Reachable Configurations from Fixed Generators
>Each vector $v_k$ in a list acts like an independent propulsion thruster or chemical feed stream whose intensity can be dialed continuously by any scalar $a_k \in \mathbb{F}$—including zero, negative reversals, or complex phase shifts when $\mathbb{F} = \mathbb{C}$. A single linear combination $a_1 v_1 + \cdots + a_m v_m$ records the net state produced by firing all thrusters simultaneously at the chosen settings, while $\operatorname{span}(v_1, \dots, v_m)$ maps out the entire reachable territory accessible by varying the scalar dials freely over $\mathbb{F}^m$.

>[!info]+ Remark: Ordered Lists versus Sets and the Empty List
>A *list* of vectors of length $m$ differs from a *set* in two structural respects:
>1. **Order and Repetition:** A set disregards both order and duplicate entries, so $\{(1, 0), (1, 0)\} = \{(1, 0)\}$ contains one element. By contrast, a list records both position and multiplicity: $(1, 0), (1, 0)$ is a list of length $2$, distinct from the length-$1$ list $(1, 0)$, and $(1, 0), (0, 1)$ is distinct from $(0, 1), (1, 0)$. Every list has finite length by definition.
>2. **The Empty List $()$:** Assigning $\operatorname{span}(()) := \{0_V\}$ ensures that even the empty list generates a valid subspace of $V$—namely the zero subspace $\{0_V\}$, which is the smallest subspace of $V$.

>[!example]- Example: Linear Combinations and Span in $\mathbb{R}^3$
>Consider the list $(2, 1, -3), (1, -2, 4)$ of length $2$ in $\mathbb{R}^3$.
>1. **Membership in the Span:** The vector $(17, -4, 2)$ is a linear combination of $(2, 1, -3), (1, -2, 4)$ because direct evaluation gives:
>$$
>\begin{gather}
>6(2, 1, -3) + 5(1, -2, 4) = (12 + 5,\, 6 - 10,\, -18 + 20) = (17, -4, 2) \tag{1}
>\end{gather}
>$$
>Hence $(17, -4, 2) \in \operatorname{span}((2, 1, -3), (1, -2, 4))$ by step 1.
>2. **Exclusion from the Span:** By contrast, $(17, -4, 5)$ does not belong to $\operatorname{span}((2, 1, -3), (1, -2, 4))$. Any scalars $a_1, a_2 \in \mathbb{R}$ satisfying $(17, -4, 5) = a_1(2, 1, -3) + a_2(1, -2, 4)$ must satisfy the coordinate system:
>$$
>\begin{align}
>2a_1 + a_2 &= 17 \\[2mm]
>a_1 - 2a_2 &= -4 \\[2mm]
>-3a_1 + 4a_2 &= 5 \tag{2}
>\end{align}
>$$
>From the first equation of step 2, $a_2 = 17 - 2a_1$. Substituting this into the second equation gives $a_1 - 2(17 - 2a_1) = -4$, which simplifies to $5a_1 = 30$, forcing $a_1 = 6$ and $a_2 = 17 - 12 = 5$. Evaluating the third equation at $(a_1, a_2) = (6, 5)$ yields $-3(6) + 4(5) = 2 \neq 5$. Because the system in step 2 has no solution, $(17, -4, 5) \notin \operatorname{span}((2, 1, -3), (1, -2, 4))$.

In [[Chapter 3 - Subspaces, Sums, and Direct Sums]], the sum $V_1 + \cdots + V_m$ was proved to be the smallest subspace containing the subspaces $V_1, \dots, V_m$. An exact parallel governs lists of vectors: forming all linear combinations of $v_1, \dots, v_m$ constructs the tightest subspace of $V$ housing every vector in the list.
$$
\begin{gather}
\textbf{Theorem: Span as the Smallest Containing Subspace} \\[5mm]
\text{Let } v_1, \dots, v_m \text{ be a list of vectors in } V \text{ (including the empty list } ()\text{)}. \\[2mm]
\text{Then } \operatorname{span}(v_1, \dots, v_m) \text{ is a subspace of } V \text{ and is the \textit{smallest} subspace of } V \\[2mm]
\text{containing all the vectors } v_1, \dots, v_m\text{; that is, } v_k \in \operatorname{span}(v_1, \dots, v_m) \text{ for every} \\[2mm]
k \in \{1, \dots, m\}\text{, and every subspace } W \text{ of } V \text{ satisfying } v_1, \dots, v_m \in W \text{ also} \\[2mm]
\text{satisfies } \operatorname{span}(v_1, \dots, v_m) \subseteq W.
\end{gather}
$$
(see [[Proof that Span is the Smallest Containing Subspace]])

```easy-tikz
title $\text{Span of One versus Two Vectors in } \mathbb{R}^2$
xlabel $x_1$
ylabel $x_2$
show x from -3.2 to 4.2 and y from -2.2 to 3.4
axes in the middle
equal scale
size 12 x 8
draw a line from (-3.0, -1.5) to (4.0, 2.0) in teal, very thick
draw an arrow from (0.0, 0.0) to (2.0, 1.0) in teal, very thick
draw an arrow from (0.0, 0.0) to (-1.0, 1.5) in orange, very thick
draw an arrow from (0.0, 0.0) to (1.0, 2.5) in green, very thick
draw a segment from (2.0, 1.0) to (1.0, 2.5), in gray, dashed
draw a segment from (-1.0, 1.5) to (1.0, 2.5), in gray, dashed
mark (0.0, 0.0), in black, small
mark (2.0, 1.0), in teal, large
mark (-1.0, 1.5), in orange, large
mark (1.0, 2.5), in green, large
write "$v_1$" at (2.1, 0.85) in teal, below
write "$\\operatorname{span}(v_1)$" at (3.2, 1.85) in teal, above
write "$v_2 \\notin \\operatorname{span}(v_1)$" at (-1.15, 1.65) in orange, left
write "$v_1 + v_2$" at (1.15, 2.65) in green, above
write "$\\operatorname{span}(v_1, v_2) = \\mathbb{R}^2$" at (-2.6, -1.6) in green, right
```

>[!question]+ Application: Span and Reachability in Stoichiometric and Actuated Systems
>In chemical reaction engineering, specifying a finite list of elementary reaction vectors $r_1, \dots, r_m \in \mathbb{R}^n$ across $n$ chemical species determines the complete manifold of net compositional shifts $\operatorname{span}(r_1, \dots, r_m)$ attainable by linear combinations of reaction extents. Similarly, in multi-thruster spacecraft attitude control, $\operatorname{span}(v_1, \dots, v_m)$ characterizes the exact subspace of net torques achievable by linearly combining thruster firings. By *Theorem: Span as the Smallest Containing Subspace*, any conservation law or linear invariance satisfied by each individual generator $v_k$ automatically holds across the entire reachable subspace $\operatorname{span}(v_1, \dots, v_m)$.

>[!example]- Example: Standard Spanning List of $\mathbb{F}^n$
>Let $n$ be a positive integer, and consider the list of $n$ standard coordinate vectors in $\mathbb{F}^n$:
>$$
>\begin{gather}
>(1, 0, \dots, 0),\; (0, 1, 0, \dots, 0),\; \dots,\; (0, \dots, 0, 1) \tag{3}
>\end{gather}
>$$
>where the $k$-th vector in step 3 has $1$ in the $k$-th coordinate slot and $0$ in all remaining slots. Given any arbitrary element $(x_1, \dots, x_n) \in \mathbb{F}^n$, coordinatewise addition and scalar multiplication yield:
>$$
>\begin{gather}
>(x_1, \dots, x_n) = x_1(1, 0, \dots, 0) + x_2(0, 1, 0, \dots, 0) + \cdots + x_n(0, \dots, 0, 1) \tag{4}
>\end{gather}
>$$
>Because step 4 writes every tuple in $\mathbb{F}^n$ as a linear combination of the list in step 3, the list $(1, 0, \dots, 0), \dots, (0, \dots, 0, 1)$ spans $\mathbb{F}^n$.

### Finite-Dimensional Vector Spaces and Polynomial Spaces
The standard spanning list of $\mathbb{F}^n$ demonstrates that an entire infinite set of vectors can be synthesized from a finite list of generators. Separating vector spaces that admit such a finite generating list from those that resist finite generation produces the central dichotomy of linear analysis:
$$
\begin{align}
& \textbf{Definition: Finite-Dimensional and Infinite-Dimensional Vector Spaces} \\[5mm]
& \quad \text{Let } V \text{ be a vector space over } \mathbb{F}. \\[3.5mm]
& \qquad \text{1. } V \text{ is called \textit{finite-dimensional} if some list of vectors in } V \text{ spans } V. \\[2mm]
& \qquad \text{2. } V \text{ is called \textit{infinite-dimensional} if } V \text{ is not finite-dimensional (that is, no finite list} \\[2mm]
& \qquad \quad \text{of vectors in } V \text{ spans } V\text{)}.
\end{align}
$$
In particular, the preceding example confirms that $\mathbb{F}^n$ is finite-dimensional for every positive integer $n$, and the zero space $\{0_V\}$ is finite-dimensional because it is spanned by the empty list $()$.

>[!danger]+ Intuition: Finite Generator Budgets versus Unbounded Complexity
>A finite-dimensional vector space resembles a color printer equipped with finitely many primary ink cartridges: although the printer produces infinitely many distinct shades, every shade is governed by a finite list of cartridge weights. An infinite-dimensional vector space behaves like a synthesizer required to reproduce every smooth audio waveform or every polynomial curve without an upper frequency or degree cutoff—any finite bank of oscillators or basis curves leaves higher-frequency or higher-degree states permanently out of reach.

Among concrete function spaces, *polynomials* form the canonical bridge between finite-dimensional coordinate spaces and infinite-dimensional spaces of functions. Viewing a polynomial as a mapping $p : \mathbb{F} \to \mathbb{F}$ embeds polynomial algebra directly inside the function space $\mathbb{F}^{\mathbb{F}}$ introduced in [[Chapter 2 - Axiomatic Vector Spaces and Elementary Properties]]:
$$
\begin{align}
& \textbf{Definition: Polynomial Spaces } \mathcal{P}(\mathbb{F}) \textbf{ and } \mathcal{P}_m(\mathbb{F}) \textbf{ and Polynomial Degree} \\[5mm]
& \quad \text{1. A function } p : \mathbb{F} \to \mathbb{F} \text{ is called a \textit{polynomial} with coefficients in } \mathbb{F} \text{ if there exist} \\[2mm]
& \qquad a_0, a_1, \dots, a_m \in \mathbb{F} \text{ such that } p(z) = a_0 + a_1 z + a_2 z^2 + \cdots + a_m z^m \text{ for all } z \in \mathbb{F}. \\[2mm]
& \qquad \text{The set of all polynomials with coefficients in } \mathbb{F} \text{ is denoted by } \mathcal{P}(\mathbb{F}). \\[3.5mm]
& \quad \text{2. A polynomial } p \in \mathcal{P}(\mathbb{F}) \text{ is said to have \textit{degree} } m \text{ (for a nonnegative integer } m\text{) if} \\[2mm]
& \qquad \text{there exist scalars } a_0, a_1, \dots, a_m \in \mathbb{F} \text{ with } a_m \neq 0_{\mathbb{F}} \text{ such that } p(z) = a_0 + a_1 z + \cdots + a_m z^m \\[2mm]
& \qquad \text{for all } z \in \mathbb{F}. \text{ The identically zero polynomial } 0_{\mathcal{P}(\mathbb{F})} \text{ is assigned degree } -\infty \text{ (under the} \\[2mm]
& \qquad \text{convention } -\infty < m \text{ for every nonnegative integer } m\text{). The degree of } p \text{ is denoted } \deg p. \\[3.5mm]
& \quad \text{3. For any nonnegative integer } m\text{, } \mathcal{P}_m(\mathbb{F}) \text{ denotes the set of all polynomials in } \mathcal{P}(\mathbb{F}) \\[2mm]
& \qquad \text{with degree at most } m\text{:} \\[3.5mm]
& \qquad \qquad \mathcal{P}_m(\mathbb{F}) := \{p \in \mathcal{P}(\mathbb{F}) : \deg p \le m\}
\end{align}
$$
Because $\mathcal{P}(\mathbb{F})$ consists of *functions* on $\mathbb{F}$ rather than formal strings of symbols, two polynomials agree in $\mathcal{P}(\mathbb{F})$ when they take identical values at every $z \in \mathbb{F}$. For the degree $\deg p$ to be well-defined without ambiguity, two distinct coefficient tuples cannot produce the same function on $\mathbb{F}$. The next proposition establishes vector space structure, coefficient uniqueness, and the dimensional split between $\mathcal{P}_m(\mathbb{F})$ and $\mathcal{P}(\mathbb{F})$:
$$
\begin{align}
& \textbf{Proposition: Vector Space Structure, Coefficient Uniqueness, and Dimensionality of Polynomial Spaces} \\[5mm]
& \quad \text{1. Under pointwise addition and scalar multiplication, } \mathcal{P}(\mathbb{F}) \text{ is a subspace of } \mathbb{F}^{\mathbb{F}} \\[2mm]
& \qquad \text{(and hence a vector space over } \mathbb{F}\text{). For every nonnegative integer } m\text{, } \mathcal{P}_m(\mathbb{F}) \text{ is a} \\[2mm]
& \qquad \text{subspace of } \mathcal{P}(\mathbb{F}) \text{ satisfying } \mathcal{P}_m(\mathbb{F}) = \operatorname{span}(1, z, \dots, z^m)\text{, where } z^k \text{ denotes the} \\[2mm]
& \qquad \text{monomial function } z \mapsto z^k \text{ on } \mathbb{F} \text{ (with } z^0 := 1\text{).} \\[3.5mm]
& \quad \text{2. A polynomial } p(z) = a_0 + a_1 z + \cdots + a_m z^m \in \mathcal{P}(\mathbb{F}) \text{ equals the zero function } 0_{\mathcal{P}(\mathbb{F})} \\[2mm]
& \qquad \text{on } \mathbb{F} \text{ if and only if } a_0 = a_1 = \cdots = a_m = 0_{\mathbb{F}}. \text{ Consequently, the coefficients of any} \\[2mm]
& \qquad \text{polynomial—and hence its degree } \deg p\text{—are uniquely determined by } p \text{ as a function on } \mathbb{F}. \\[3.5mm]
& \quad \text{3. For every nonnegative integer } m\text{, } \mathcal{P}_m(\mathbb{F}) \text{ is finite-dimensional, whereas } \mathcal{P}(\mathbb{F}) \text{ is} \\[2mm]
& \qquad \text{infinite-dimensional.}
\end{align}
$$
(see [[Proof of Structure and Dimensionality of Polynomial Spaces]])

>[!example]- Example: Infinite-Dimensionality of $\mathcal{P}(\mathbb{F})$ via Degree Bounds
>To verify directly why no finite list spans $\mathcal{P}(\mathbb{F})$, let $p_1, \dots, p_r$ be any finite list of polynomials in $\mathcal{P}(\mathbb{F})$. Let $m := \max\{\deg p_1, \dots, \deg p_r\}$ denote the maximum degree occurring among the polynomials in the list (taking $m := 0$ if every $p_k$ is identically zero or if the list is empty).
>
>Every linear combination $c_1 p_1 + \cdots + c_r p_r$ has the form $b_0 + b_1 z + \cdots + b_m z^m$ and therefore satisfies $\deg(c_1 p_1 + \cdots + c_r p_r) \le m$, placing $\operatorname{span}(p_1, \dots, p_r) \subseteq \mathcal{P}_m(\mathbb{F})$. Now consider the monomial $q(z) := z^{m + 1} \in \mathcal{P}(\mathbb{F})$. By item 2 of *Proposition: Vector Space Structure, Coefficient Uniqueness, and Dimensionality of Polynomial Spaces*, $\deg q = m + 1 > m$, so $z^{m + 1} \notin \mathcal{P}_m(\mathbb{F})$ and hence:
>$$
>\begin{gather}
>z^{m + 1} \notin \operatorname{span}(p_1, \dots, p_r) \tag{5}
>\end{gather}
>$$
>Because step 5 excludes $z^{m + 1}$ from the span of every finite list in $\mathcal{P}(\mathbb{F})$, no finite list spans $\mathcal{P}(\mathbb{F})$, confirming that $\mathcal{P}(\mathbb{F})$ is infinite-dimensional.

---
# Linear Independence and Linear Dependence

### Definitions and Elementary Characterizations
Suppose $v_1, \dots, v_m \in V$ and $v \in \operatorname{span}(v_1, \dots, v_m)$, so that there exist scalars $a_1, \dots, a_m \in \mathbb{F}$ satisfying:
$$
\begin{gather}
v = a_1 v_1 + \cdots + a_m v_m \tag{6}
\end{gather}
$$
A natural structural question arises: are the scalar weights $a_1, \dots, a_m$ in step 6 uniquely determined by $v$? If a second tuple $c_1, \dots, c_m \in \mathbb{F}$ also satisfies $v = c_1 v_1 + \cdots + c_m v_m$, subtracting the two representations yields:
$$
\begin{gather}
0_V = (a_1 - c_1) v_1 + \cdots + (a_m - c_m) v_m \tag{7}
\end{gather}
$$
Step 7 expresses $0_V$ as a linear combination of $v_1, \dots, v_m$. Whenever the sole way to represent $0_V$ as a linear combination of $v_1, \dots, v_m$ forces all coefficients to be $0_{\mathbb{F}}$, each difference $a_k - c_k$ vanishes, guaranteeing $a_k = c_k$ for all $k \in \{1, \dots, m\}$. This non-redundancy property defines *linear independence*:
$$
\begin{align}
& \textbf{Definition: Linear Independence and Linear Dependence} \\[5mm]
& \quad \text{1. A list } v_1, \dots, v_m \text{ of vectors in } V \text{ is called \textit{linearly independent} if the only choice of} \\[2mm]
& \qquad a_1, \dots, a_m \in \mathbb{F} \text{ that makes } a_1 v_1 + \cdots + a_m v_m = 0_V \text{ is } a_1 = \cdots = a_m = 0_{\mathbb{F}}. \\[2mm]
& \qquad \text{The empty list } () \text{ is also declared to be linearly independent.} \\[3.5mm]
& \quad \text{2. A list of vectors in } V \text{ is called \textit{linearly dependent} if it is not linearly independent;} \\[2mm]
& \qquad \text{equivalently, } v_1, \dots, v_m \text{ is linearly dependent if there exist scalars } a_1, \dots, a_m \in \mathbb{F}\text{,} \\[2mm]
& \qquad \text{not all } 0_{\mathbb{F}}\text{, such that } a_1 v_1 + \cdots + a_m v_m = 0_V.
\end{align}
$$

>[!danger]+ Intuition: Non-Redundancy and Unambiguous Coordinate Encoding
>Linear independence plays for lists of vectors the exact role that a direct sum plays for subspaces in [[Chapter 3 - Subspaces, Sums, and Direct Sums]]. In a direct sum $V_1 \oplus \cdots \oplus V_m$, testing uniqueness of every decomposition collapsed to checking whether $0_V$ admits only the zero sum; for a list $v_1, \dots, v_m$, testing whether every spanned vector admits a unique coordinate signature $(a_1, \dots, a_m)$ collapses to checking whether $0_V$ admits only the all-zero weights. If $v_1, \dots, v_m$ is linearly dependent, internal cancellations exist among the vectors, allowing distinct scalar tuples to masquerade as the same vector in $V$.

The reasoning linking step 6 and step 7, together with low-length, sublist, scaling, and extension properties, crystallizes into five foundational characterizations of linear independence:
$$
\begin{align}
& \textbf{Proposition: Unique Representation and Elementary Characterizations of Linear Independence} \\[5mm]
& \quad \text{Let } v_1, \dots, v_m \text{ be a list of vectors in } V. \\[3.5mm]
& \qquad \text{1. \textit{Unique Representation:} The list } v_1, \dots, v_m \text{ is linearly independent if and only if every vector} \\[2mm]
& \qquad \quad v \in \operatorname{span}(v_1, \dots, v_m) \text{ has one and only one representation as a linear combination } a_1 v_1 + \cdots + a_m v_m \\[2mm]
& \qquad \quad \text{with } a_1, \dots, a_m \in \mathbb{F}. \\[2mm]
& \qquad \text{2. \textit{Length-One and Length-Two Criteria:} A list } v_1 \text{ of length } 1 \text{ is linearly independent if and only if} \\[2mm]
& \qquad \quad v_1 \neq 0_V. \text{ A list } v_1, v_2 \text{ of length } 2 \text{ is linearly independent if and only if neither vector is a scalar} \\[2mm]
& \qquad \quad \text{multiple of the other.} \\[2mm]
& \qquad \text{3. \textit{Sublist Heredity:} Every list obtained by removing zero or more vectors from a linearly independent} \\[2mm]
& \qquad \quad \text{list is linearly independent. In particular, any list containing } 0_V \text{ or a repeated vector is linearly dependent.} \\[2mm]
& \qquad \text{4. \textit{Nonzero Scalar Multiplication Invariance:} For any scalars } \lambda_1, \dots, \lambda_m \in \mathbb{F} \setminus \{0_{\mathbb{F}}\}\text{, the list} \\[2mm]
& \qquad \quad v_1, \dots, v_m \text{ is linearly independent if and only if } \lambda_1 v_1, \dots, \lambda_m v_m \text{ is linearly independent.} \\[2mm]
& \qquad \text{5. \textit{Vector Adjoining Criterion:} If } v_1, \dots, v_m \text{ is linearly independent and } w \in V\text{, then the extended list} \\[2mm]
& \qquad \quad v_1, \dots, v_m, w \text{ is linearly independent if and only if } w \notin \operatorname{span}(v_1, \dots, v_m).
\end{align}
$$
(see [[Proof of Elementary Characterizations of Linear Independence]])

>[!example]- Example: Canonical Linearly Independent Lists in $\mathbb{F}^4$, $\mathcal{P}(\mathbb{F})$, and Low Lengths
>1. **Truncated Standard List in $\mathbb{F}^4$:** Consider $(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0)$ in $\mathbb{F}^4$. If $a_1, a_2, a_3 \in \mathbb{F}$ satisfy:
>$$
>\begin{gather}
>a_1(1, 0, 0, 0) + a_2(0, 1, 0, 0) + a_3(0, 0, 1, 0) = (0, 0, 0, 0) \tag{8}
>\end{gather}
>$$
>then combining coordinates in step 8 yields $(a_1, a_2, a_3, 0) = (0, 0, 0, 0)$, forcing $a_1 = a_2 = a_3 = 0_{\mathbb{F}}$. Thus $(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0)$ is linearly independent in $\mathbb{F}^4$.
>2. **Monomial List in $\mathcal{P}(\mathbb{F})$:** Let $m$ be a nonnegative integer, and suppose $a_0, a_1, \dots, a_m \in \mathbb{F}$ satisfy $a_0 \cdot 1 + a_1 z + \cdots + a_m z^m = 0_{\mathcal{P}(\mathbb{F})}$; that is, $a_0 + a_1 z + \cdots + a_m z^m = 0_{\mathbb{F}}$ for all $z \in \mathbb{F}$. By item 2 of *Proposition: Vector Space Structure, Coefficient Uniqueness, and Dimensionality of Polynomial Spaces*, every coefficient vanishes: $a_0 = a_1 = \cdots = a_m = 0_{\mathbb{F}}$. Hence $1, z, \dots, z^m$ is linearly independent in $\mathcal{P}(\mathbb{F})$ (and in $\mathcal{P}_m(\mathbb{F})$).
>3. **Length-One and Length-Two Verification:** By item 2 of *Proposition: Unique Representation and Elementary Characterizations of Linear Independence*, $(3, -2, 5)$ is linearly independent in $\mathbb{R}^3$ because it is nonzero, and $(1, 2, 3), (6, 5, 4)$ is linearly independent in $\mathbb{R}^3$ because $(6, 5, 4) = c(1, 2, 3)$ would require $c = 6$ in the first slot and $c = \frac{5}{2}$ in the second, while $(1, 2, 3) = c(6, 5, 4)$ would require $c = \frac{1}{6}$ and $c = \frac{2}{5}$.

>[!example]- Example: Parametric Linear Dependence in $\mathbb{F}^3$
>Consider the parametric list $(2, 3, 1), (1, -1, 2), (7, 3, c)$ in $\mathbb{F}^3$ for $c \in \mathbb{F}$. Testing the dependence equation $a_1(2, 3, 1) + a_2(1, -1, 2) + a_3(7, 3, c) = (0, 0, 0)$ produces:
>$$
>\begin{align}
>2a_1 + a_2 + 7a_3 &= 0 \\[2mm]
>3a_1 - a_2 + 3a_3 &= 0 \\[2mm]
>a_1 + 2a_2 + c a_3 &= 0 \tag{9}
>\end{align}
>$$
>Adding the first two equations of step 9 eliminates $a_2$, giving $5a_1 + 10a_3 = 0$, so $a_1 = -2a_3$. Substituting $a_1 = -2a_3$ into the first equation of step 9 yields $-4a_3 + a_2 + 7a_3 = 0$, so $a_2 = -3a_3$. Inserting both relations into the third equation of step 9 gives:
>$$
>\begin{gather}
>-2a_3 + 2(-3a_3) + c a_3 = (c - 8)a_3 = 0 \tag{10}
>\end{gather}
>$$
>If $c \neq 8$, step 10 forces $a_3 = 0_{\mathbb{F}}$, which in turn forces $a_1 = a_2 = 0_{\mathbb{F}}$, making the list linearly independent. If $c = 8$, choosing $a_3 = -1$ produces $a_1 = 2$ and $a_2 = 3$, yielding the nontrivial cancellation:
>$$
>\begin{gather}
>2(2, 3, 1) + 3(1, -1, 2) + (-1)(7, 3, 8) = (0, 0, 0) \tag{11}
>\end{gather}
>$$
>Therefore $(2, 3, 1), (1, -1, 2), (7, 3, c)$ is linearly dependent in $\mathbb{F}^3$ if and only if $c = 8$, with step 11 exhibiting the explicit dependence relation at $c = 8$.

>[!warning]+ Warning: Scalar-Field Dependence of Linear Independence
>Whether a fixed list of vectors is linearly independent depends strictly on the ambient scalar field $\mathbb{F}$ over which linear combinations are formed. Consider the list $1 + i, 1 - i$ inside the complex plane $\mathbb{C}$:
>1. **Over $\mathbb{R}$:** Viewing $\mathbb{C}$ as a real vector space, suppose $a, b \in \mathbb{R}$ satisfy $a(1 + i) + b(1 - i) = 0$. Expanding real and imaginary components gives $(a + b) + (a - b)i = 0$. Because $a + b, a - b \in \mathbb{R}$, both parts must vanish: $a + b = 0$ and $a - b = 0$, forcing $a = b = 0$. Hence $1 + i, 1 - i$ is *linearly independent* over $\mathbb{R}$.
>2. **Over $\mathbb{C}$:** Viewing $\mathbb{C}$ as a complex vector space, scalars from $\mathbb{C}$ are permitted, and direct multiplication gives:
>$$
>\begin{gather}
>i(1 + i) + (1 - i) = (i - 1) + (1 - i) = 0 \tag{12}
>\end{gather}
>$$
>Because $(i, 1) \neq (0, 0)$, step 12 shows that $1 + i, 1 - i$ is *linearly dependent* over $\mathbb{C}$.

>[!warning]+ Warning: Failure of Termwise Sums of Linearly Independent Lists
>Linear independence is *not* preserved under termwise addition of two linearly independent lists. Even if both $v_1, \dots, v_m$ and $w_1, \dots, w_m$ are linearly independent in $V$, the termwise-summed list $v_1 + w_1, \dots, v_m + w_m$ can be linearly dependent.
>
>For any linearly independent list $v_1, \dots, v_m$ with $m \ge 1$, set $w_k := -v_k$ for each $k \in \{1, \dots, m\}$. By item 4 of *Proposition: Unique Representation and Elementary Characterizations of Linear Independence* with $\lambda_1 = \cdots = \lambda_m = -1$, the list $w_1, \dots, w_m$ is also linearly independent. Yet every term of the summed list satisfies $v_k + w_k = 0_V$, yielding the zero list $0_V, \dots, 0_V$, which is linearly dependent by item 3 of the same proposition.

### Transformations Preserving Span and Linear Independence
Certain structured recombinations of a list preserve both its span and its linear independence status. Forming cumulative partial sums $w_k := v_1 + \cdots + v_k$ transforms $v_1, \dots, v_m$ through a triangular chain of substitutions whose invertibility preserves both algebraic invariants identically:
$$
\begin{align}
& \textbf{Proposition: Invariance of Span and Linear Independence under Partial-Sum Transformations} \\[5mm]
& \quad \text{Let } v_1, \dots, v_m \text{ be a list of vectors in } V\text{, and for each } k \in \{1, \dots, m\}\text{, define } w_k := v_1 + \cdots + v_k. \\[3.5mm]
& \qquad \text{1. } \operatorname{span}(v_1, \dots, v_m) = \operatorname{span}(w_1, \dots, w_m). \\[2mm]
& \qquad \text{2. The list } v_1, \dots, v_m \text{ is linearly independent if and only if the list } w_1, \dots, w_m \text{ is linearly independent.}
\end{align}
$$
(see [[Proof of Invariance of Span and Linear Independence under Partial-Sum Transformations]])

Shifting every vector in a linearly independent list by a single common vector $w \in V$ behaves asymmetrically: it need not preserve linear independence, and whenever shifting induces linear dependence, the perturbing vector $w$ is necessarily trapped inside the original span:
$$
\begin{gather}
\textbf{Proposition: Common-Vector Perturbation Criterion for Linear Dependence} \\[5mm]
\text{Suppose } v_1, \dots, v_m \text{ is a linearly independent list in } V \text{ and } w \in V. \\[2mm]
\text{If the shifted list } v_1 + w, \dots, v_m + w \text{ is linearly dependent, then } w \in \operatorname{span}(v_1, \dots, v_m).
\end{gather}
$$
(see [[Proof of Common-Vector Perturbation Criterion for Linear Dependence]])

>[!info]+ Remark: Backward-Difference and Elementary Row-Replacement Invariance
>Invertible triangular operations analogous to *Proposition: Invariance of Span and Linear Independence under Partial-Sum Transformations* preserve both span and linear independence across general lists:
>1. **Backward-Difference Lists:** Given four vectors $v_1, v_2, v_3, v_4 \in V$, consider the backward-difference list $u_1 := v_1 - v_2$, $u_2 := v_2 - v_3$, $u_3 := v_3 - v_4$, and $u_4 := v_4$. Because each original vector recovers algebraically as $v_4 = u_4$, $v_3 = u_3 + u_4$, $v_2 = u_2 + u_3 + u_4$, and $v_1 = u_1 + u_2 + u_3 + u_4$, *Theorem: Span as the Smallest Containing Subspace* guarantees $\operatorname{span}(v_1, v_2, v_3, v_4) = \operatorname{span}(u_1, u_2, u_3, u_4)$; in particular, $u_1, u_2, u_3, u_4$ spans $V$ whenever $v_1, v_2, v_3, v_4$ spans $V$. Moreover, if $v_1, v_2, v_3, v_4$ is linearly independent and $c_1 u_1 + c_2 u_2 + c_3 u_3 + c_4 u_4 = 0_V$, regrouping terms yields $c_1 v_1 + (c_2 - c_1)v_2 + (c_3 - c_2)v_3 + (c_4 - c_3)v_4 = 0_V$, forcing $c_1 = 0$, $c_2 = c_1 = 0$, $c_3 = c_2 = 0$, and $c_4 = c_3 = 0$, so $u_1, u_2, u_3, u_4$ is also linearly independent.
>2. **Elementary Scaling-and-Combination Replacement:** If $v_1, v_2, \dots, v_m$ is linearly independent in $V$, then replacing $v_1$ by $5v_1 - 4v_2$ preserves linear independence. Indeed, $a_1(5v_1 - 4v_2) + a_2 v_2 + \cdots + a_m v_m = 0_V$ rearranges into $5a_1 v_1 + (a_2 - 4a_1)v_2 + a_3 v_3 + \cdots + a_m v_m = 0_V$, forcing $5a_1 = 0$ (so $a_1 = 0$), $a_2 - 4a_1 = 0$ (so $a_2 = 0$), and $a_3 = \cdots = a_m = 0$.

---
# The Linear Dependence Lemma and Capacity Bounds

### The Linear Dependence Lemma
When a list of vectors is linearly dependent, at least one vector is redundant. Scanning the list sequentially from left to right always locates a vector belonging to the span of its predecessors, and deleting that redundant vector leaves the overall span intact:
$$
\begin{align}
& \textbf{Lemma: The Linear Dependence Lemma} \\[5mm]
& \quad \text{Suppose } v_1, \dots, v_m \text{ is a linearly dependent list in } V. \text{ Then there exists } k \in \{1, 2, \dots, m\} \text{ such that:} \\[3.5mm]
& \qquad \qquad v_k \in \operatorname{span}(v_1, \dots, v_{k - 1}) \\[3.5mm]
& \quad \text{(where } \operatorname{span}(v_1, \dots, v_{k - 1}) \text{ denotes } \operatorname{span}(()) = \{0_V\} \text{ when } k = 1\text{). Furthermore, if } k \text{ satisfies this} \\[2mm]
& \quad \text{condition and the } k\text{-th term } v_k \text{ is removed from } v_1, \dots, v_m\text{, then the span of the remaining list} \\[2mm]
& \quad \text{equals } \operatorname{span}(v_1, \dots, v_m).
\end{align}
$$
(see [[Proof of the Linear Dependence Lemma]])

>[!danger]+ Intuition: Sequential Scanning and Pruning the First Redundant Vector
>Imagine constructing a spanning network by inspecting vectors one at a time in order: $v_1$, then $v_2$, up to $v_m$. *Lemma: The Linear Dependence Lemma* guarantees that if the full list contains any redundancy, some vector $v_k$ fails to expand the territory already staked out by $v_1, \dots, v_{k-1}$. Because $v_k$ can already be synthesized out of earlier vectors, discarding $v_k$ costs zero reach—every linear combination that previously invoked $v_k$ simply replaces $v_k$ with its combination of $v_1, \dots, v_{k-1}$.

```easy-tikz
title $\text{Linear Dependence Lemma: Removing } v_3 \in \operatorname{span}(v_1, v_2)$
xlabel $x_1$
ylabel $x_2$
show x from -0.6 to 4.0 and y from -0.6 to 3.4
axes in the middle
equal scale
size 12 x 8
draw an arrow from (0.0, 0.0) to (2.0, 0.5) in teal, very thick
draw an arrow from (0.0, 0.0) to (0.5, 2.0) in orange, very thick
draw an arrow from (0.0, 0.0) to (2.4, 0.6) in teal, thick, dashed
draw an arrow from (0.0, 0.0) to (0.4, 1.6) in orange, thick, dashed
draw a segment from (2.4, 0.6) to (2.8, 2.2), in gray, dashed
draw a segment from (0.4, 1.6) to (2.8, 2.2), in gray, dashed
draw an arrow from (0.0, 0.0) to (2.8, 2.2) in red, very thick
mark (0.0, 0.0), in black, small
mark (2.0, 0.5), in teal, large
mark (0.5, 2.0), in orange, large
mark (2.8, 2.2), in red, large
write "$v_1$" at (2.65, 0.88) in teal, below
write "$1.2 v_1$" at (1.2, 0.7) in teal, right
write "$v_2$" at (0.57, 2) in orange
write "$0.8 v_2$" at (1, 1.3) in orange, left
write "$v_3 = 1.2 v_1 + 0.8 v_2$" at (2.9, 2.25) in red
write "$\\operatorname{span}(v_1, v_2, v_3) = \\operatorname{span}(v_1, v_2)$" at (1.25, 2.95) in gray, right
```

>[!warning]+ Warning: Empty-List and Zero-Vector Edge Cases in Sequential Pruning
>Applying *Lemma: The Linear Dependence Lemma* requires careful attention to the boundary case $k = 1$:
>1. **Interpretation of $k = 1$:** When $k = 1$, the predecessor list $v_1, \dots, v_{k-1}$ is the empty list $()$. Because $\operatorname{span}(()) := \{0_V\}$, the condition $v_1 \in \operatorname{span}(())$ holds if and only if $v_1 = 0_V$. In this situation, deleting $v_1 = 0_V$ reduces $0_V, v_2, \dots, v_m$ to $v_2, \dots, v_m$ without altering the span.
>2. **Why $v_k$ Cannot Simply Be Chosen as the First Zero Vector:** Although any list containing $0_V$ is linearly dependent, a linearly dependent list need not contain $0_V$ at all—such as $(1, 0), (2, 0)$—in which case $k = 1$ fails and the smallest valid index is $k = 2$. Conversely, a vector $v_k$ satisfying $v_k \in \operatorname{span}(v_1, \dots, v_{k-1})$ is not necessarily unique; for example, in $(1, 0), (2, 0), (3, 0)$, both $k = 2$ and $k = 3$ satisfy the condition.

>[!example]- Example: Identifying the Smallest Redundant Index in $\mathbb{R}^3$
>Consider the list of four vectors in $\mathbb{R}^3$:
>$$
>\begin{gather}
>(1, 2, 3),\; (6, 5, 4),\; (15, 16, 17),\; (8, 9, 7) \tag{13}
>\end{gather}
>$$
>To identify the smallest index $k \in \{1, 2, 3, 4\}$ satisfying *Lemma: The Linear Dependence Lemma* for step 13, test each value of $k$ sequentially:
>- **Case $k = 1$:** The condition $v_1 \in \operatorname{span}(()) = \{(0, 0, 0)\}$ requires $v_1 = (0, 0, 0)$. Because $(1, 2, 3) \neq (0, 0, 0)$, $k = 1$ fails.
>- **Case $k = 2$:** The condition $v_2 \in \operatorname{span}(v_1)$ requires a scalar $c \in \mathbb{R}$ such that $(6, 5, 4) = c(1, 2, 3)$. Comparing the first two coordinates forces $c = 6$ and $c = \frac{5}{2}$ simultaneously, which is impossible. Thus $k = 2$ fails.
>- **Case $k = 3$:** The condition $v_3 \in \operatorname{span}(v_1, v_2)$ holds if and only if there exist scalars $a, b \in \mathbb{R}$ such that:
>$$
>\begin{gather}
>(15, 16, 17) = a(1, 2, 3) + b(6, 5, 4) \tag{14}
>\end{gather}
>$$
>Equating components in step 14 yields three linear equations in two unknowns:
>$$
>\begin{align}
>a + 6b &= 15 \\[2mm]
>2a + 5b &= 16 \\[2mm]
>3a + 4b &= 17 \tag{15}
>\end{align}
>$$
>Solving the first equation of step 15 for $a$ gives $a = 15 - 6b$. Substituting this expression into the second equation produces $2(15 - 6b) + 5b = 16$, which simplifies to $30 - 7b = 16$, yielding $7b = 14$ and thus $b = 2$. Back-substituting into $a = 15 - 6b$ gives $a = 15 - 12 = 3$. Evaluating the third equation of step 15 at $(a, b) = (3, 2)$ confirms $3(3) + 4(2) = 9 + 8 = 17$. Therefore $(15, 16, 17) = 3(1, 2, 3) + 2(6, 5, 4) \in \operatorname{span}((1, 2, 3), (6, 5, 4))$, which also confirms that the entire list in step 13 is linearly dependent via $3(1, 2, 3) + 2(6, 5, 4) - (15, 16, 17) + 0(8, 9, 7) = (0, 0, 0)$. Hence $k = 3$ is the smallest index satisfying *Lemma: The Linear Dependence Lemma*, and removing $(15, 16, 17)$ preserves the span of step 13.

### Comparing Independent Lists, Spanning Lists, and Subspaces
Repeatedly invoking *Lemma: The Linear Dependence Lemma* while swapping elements from a linearly independent list into a spanning list establishes the central capacity theorem of finite-dimensional vector spaces: no linearly independent list can ever outnumber a spanning list.
$$
\begin{gather}
\textbf{Theorem: Length of a Linearly Independent List Bounds the Length of a Spanning List} \\[5mm]
\text{In a finite-dimensional vector space } V\text{, the length of every linearly independent list of} \\[2mm]
\text{vectors is less than or equal to the length of every spanning list of vectors.}
\end{gather}
$$
(see [[Proof that Length of Linearly Independent List is at Most Length of Spanning List]])

>[!danger]+ Intuition: Capacity Ceilings on Non-Redundant Directions
>A spanning list of length $n$ acts like an exchange budget of $n$ active coordinate slots. Whenever a genuinely independent direction $u_k$ is introduced, it forces at least one remaining spanning vector $w_j$ to become redundant and exit the budget via *Lemma: The Linear Dependence Lemma*. If more than $n$ independent directions existed, the replacement process would exhaust all $n$ spanning slots before accommodating the $(n + 1)$-th independent vector, forcing an algebraic contradiction.

>[!question]+ Application: Non-Redundant Synthesis and Sensor Capacity Bounds
>*Theorem: Length of a Linearly Independent List Bounds the Length of a Spanning List* eliminates wasted search across modeling and engineering design before any system of equations is solved. Whenever a state space is spanned by $n$ reference modes, any sensor array, control input channel, or spectral dictionary of $m > n$ elements is guaranteed *a priori* to contain redundant dependencies; conversely, whenever $m$ mutually independent modes have been verified, no reduced surrogate model using fewer than $m$ generators can span the space.

>[!example]- Example: Non-Independent Lists in $\mathbb{R}^3$ and Non-Spanning Lists in $\mathbb{R}^4$
>Applying *Theorem: Length of a Linearly Independent List Bounds the Length of a Spanning List* establishes failure of independence or spanning immediately from list lengths alone, with zero coordinate arithmetic:
>1. **No List of Length $4$ Is Linearly Independent in $\mathbb{R}^3$:** The standard list $(1, 0, 0), (0, 1, 0), (0, 0, 1)$ of length $3$ spans $\mathbb{R}^3$. Consequently, every linearly independent list in $\mathbb{R}^3$ has length at most $3$. In particular, the length-$4$ list $(1, 2, 3), (4, 5, 8), (9, 6, 7), (-3, 2, 8)$ cannot be linearly independent in $\mathbb{R}^3$.
>2. **No List of Length $3$ Spans $\mathbb{R}^4$:** The standard list $(1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)$ of length $4$ is linearly independent in $\mathbb{R}^4$. Consequently, every spanning list of $\mathbb{R}^4$ has length at least $4$. In particular, the length-$3$ list $(1, 2, 3, -5), (4, 5, 8, 3), (9, 6, 7, -1)$ cannot span $\mathbb{R}^4$.

>[!info]+ Remark: Degree Bounds and Point-Evaluation Constraints in $\mathcal{P}_4(\mathbb{F})$ and $\mathcal{P}_m(\mathbb{F})$
>Combining *Theorem: Length of a Linearly Independent List Bounds the Length of a Spanning List* with *Proposition: Vector Space Structure, Coefficient Uniqueness, and Dimensionality of Polynomial Spaces* resolves structural bounds on polynomial lists without solving linear systems:
>1. **Upper Bound on Independence in $\mathcal{P}_4(\mathbb{F})$:** Because $1, z, z^2, z^3, z^4$ is a spanning list of $\mathcal{P}_4(\mathbb{F})$ of length $5$, no list of $6$ polynomials in $\mathcal{P}_4(\mathbb{F})$ can be linearly independent.
>2. **Lower Bound on Spanning in $\mathcal{P}_4(\mathbb{F})$:** Because $1, z, z^2, z^3, z^4$ is linearly independent in $\mathcal{P}_4(\mathbb{F})$ with length $5$, no list of $4$ polynomials can span $\mathcal{P}_4(\mathbb{F})$.
>3. **Vanishing-Point Obstruction in $\mathcal{P}_m(\mathbb{F})$:** Suppose $p_0, p_1, \dots, p_m$ is a list of $m + 1$ polynomials in $\mathcal{P}_m(\mathbb{F})$ satisfying $p_k(2) = 0_{\mathbb{F}}$ for every $k \in \{0, \dots, m\}$. Every polynomial in $\operatorname{span}(p_0, \dots, p_m)$ vanishes at $z = 2$, so the constant polynomial $q(z) := 1 \in \mathcal{P}_m(\mathbb{F})$ (which satisfies $q(2) = 1 \neq 0_{\mathbb{F}}$) cannot lie in $\operatorname{span}(p_0, \dots, p_m)$. If $p_0, \dots, p_m$ were linearly independent, item 5 of *Proposition: Unique Representation and Elementary Characterizations of Linear Independence* would imply that the length-$(m + 2)$ list $p_0, \dots, p_m, 1$ is linearly independent in $\mathcal{P}_m(\mathbb{F})$, contradicting *Theorem: Length of a Linearly Independent List Bounds the Length of a Spanning List* because $1, z, \dots, z^m$ spans $\mathcal{P}_m(\mathbb{F})$ with length $m + 1$. Thus $p_0, p_1, \dots, p_m$ is necessarily linearly dependent in $\mathcal{P}_m(\mathbb{F})$.

Because every linearly independent list inside a subspace $U \subseteq V$ is also linearly independent inside the ambient space $V$, *Theorem: Length of a Linearly Independent List Bounds the Length of a Spanning List* caps the growth of any sequentially constructed independent list inside $U$, ensuring that finite-dimensionality passes downward to every subspace:
$$
\begin{gather}
\textbf{Theorem: Subspaces of Finite-Dimensional Vector Spaces are Finite-Dimensional} \\[5mm]
\text{Every subspace of a finite-dimensional vector space is finite-dimensional.}
\end{gather}
$$
(see [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional]])

### Sequential Characterization of Infinite-Dimensional Spaces
Finite-dimensionality can also be characterized negatively: whenever an ambient space $V$ fails to be finite-dimensional, *Lemma: The Linear Dependence Lemma* cannot terminate the construction of independent vectors at any finite stage. Conversely, exhibiting an unbounded sequence whose finite prefixes remain linearly independent rules out every finite spanning list via *Theorem: Length of a Linearly Independent List Bounds the Length of a Spanning List*:
$$
\begin{gather}
\textbf{Theorem: Sequential Characterization of Infinite-Dimensional Vector Spaces} \\[5mm]
\text{A vector space } V \text{ over } \mathbb{F} \text{ is infinite-dimensional if and only if there exists an} \\[2mm]
\text{infinite sequence } v_1, v_2, \dots \text{ of vectors in } V \text{ such that the list } v_1, \dots, v_m \text{ is linearly} \\[2mm]
\text{independent for every positive integer } m.
\end{gather}
$$
(see [[Proof of Sequential Characterization of Infinite-Dimensional Vector Spaces]])

Applying *Theorem: Sequential Characterization of Infinite-Dimensional Vector Spaces* to the standard unit sequences in $\mathbb{F}^\infty$ and to the monomial functions $1, x, x^2, \dots$ restricted to $[0, 1]$ establishes immediately that both canonical analytical spaces introduced in [[Chapter 2 - Axiomatic Vector Spaces and Elementary Properties]] and [[Chapter 3 - Subspaces, Sums, and Direct Sums]] are infinite-dimensional:
$$
\begin{align}
& \textbf{Corollary: Infinite-Dimensionality of Sequence Space } \mathbb{F}^\infty \textbf{ and Continuous Function Space } C([0, 1]) \\[5mm]
& \quad \text{1. The sequence space } \mathbb{F}^\infty \text{ is an infinite-dimensional vector space over } \mathbb{F}. \\[2mm]
& \quad \text{2. The space } C([0, 1]) \text{ of all continuous real-valued functions on } [0, 1] \text{ is an infinite-dimensional} \\[2mm]
& \qquad \text{vector space over } \mathbb{R}.
\end{align}
$$
(see [[Proof of Infinite-Dimensionality of Sequence and Continuous Function Spaces]])

---
# Applications of Vector Spans and Linear Independence

The algebraic machinery of span, linear independence, sequential pruning, and capacity bounds resolves concrete problems across chemical stoichiometry, structural statics, acoustics, continuum fluid mechanics, and discrete-time control theory.

>[!example]- Example: Atomic-Species Stoichiometry in Combustion Reactions (Physical Chemistry)
>
>**Premise:**
>In a high-temperature carbon-oxygen gasifier, track molar changes across the four chemical species arranged in the fixed tuple $(\text{C}, \text{O}_2, \text{CO}, \text{CO}_2)$ as a state vector $x = (x_1, x_2, x_3, x_4) \in \mathbb{R}^4$. Conservation of carbon ($\text{C}$) and oxygen ($\text{O}$) atoms confines all physically valid reaction-change vectors to the intersection subspace $U \subseteq \mathbb{R}^4$ defined by:
>$$
>\begin{gather}
>U := \big\{(x_1, x_2, x_3, x_4) \in \mathbb{R}^4 : x_1 + x_3 + x_4 = 0 \text{ and } 2x_2 + x_3 + 2x_4 = 0\big\} \tag{16}
>\end{gather}
>$$
>Four elementary reaction pathways are cataloged in a kinetic mechanism:
>- Partial oxidation ($2\text{C} + \text{O}_2 \to 2\text{CO}$): $r_1 := (-2, -1, 2, 0)$
>- Carbon monoxide oxidation ($2\text{CO} + \text{O}_2 \to 2\text{CO}_2$): $r_2 := (0, -1, -2, 2)$
>- Complete combustion ($\text{C} + \text{O}_2 \to \text{CO}_2$): $r_3 := (-1, -1, 0, 1)$
>- Boudouard gasification ($\text{C} + \text{CO}_2 \to 2\text{CO}$): $r_4 := (-1, 0, 2, -1)$
>
>**Problem Statement:**
>1. Verify that every $r_k$ ($k \in \{1, 2, 3, 4\}$) lies in $U$ of step 16, prove that $r_1, r_2$ is linearly independent in $\mathbb{R}^4$, and prove that $\operatorname{span}(r_1, r_2) = U$.
>2. Apply *Lemma: The Linear Dependence Lemma* to the full four-reaction list $r_1, r_2, r_3, r_4$ to identify the smallest redundant index $k$, express $r_4$ as a linear combination of $r_1, r_2$, and verify that $\operatorname{span}(r_1, r_2, r_3, r_4) = \operatorname{span}(r_1, r_2) = U$.
>3. Using *Theorem: Length of a Linearly Independent List Bounds the Length of a Spanning List*, determine the maximum length of any linearly independent reaction list in $U$ and the minimum length of any spanning list for $U$, and test membership in $U$ for $y = (-3, -2, 2, 1)$ and $z = (-1, -1, 1, 1)$.
>
>**Solution:**
>
>**Step 1: Linear Independence and Spanning of $U$ by $r_1, r_2$:**
>Direct substitution into step 16 confirms $r_1, r_2, r_3, r_4 \in U$: for instance, $r_1$ satisfies $-2 + 2 + 0 = 0$ and $2(-1) + 2 + 0 = 0$, while $r_4$ satisfies $-1 + 2 - 1 = 0$ and $0 + 2 + 2(-1) = 0$. To test linear independence of $r_1, r_2$, set $a_1 r_1 + a_2 r_2 = (0, 0, 0, 0)$:
>$$
>\begin{gather}
>(-2a_1,\, -a_1 - a_2,\, 2a_1 - 2a_2,\, 2a_2) = (0, 0, 0, 0) \tag{17}
>\end{gather}
>$$
>Equating the first and fourth entries of step 17 forces $-2a_1 = 0$ and $2a_2 = 0$, so $a_1 = a_2 = 0$. Hence $r_1, r_2$ is linearly independent. By *Theorem: Span as the Smallest Containing Subspace*, $\operatorname{span}(r_1, r_2) \subseteq U$ because $r_1, r_2 \in U$. Conversely, let $x = (x_1, x_2, x_3, x_4) \in U$. Selecting $a_1 := -\frac{1}{2}x_1$ and $a_2 := \frac{1}{2}x_4$, the atomic balances $x_3 = -x_1 - x_4$ and $x_2 = -\frac{1}{2}x_3 - x_4 = \frac{1}{2}x_1 - \frac{1}{2}x_4$ yield:
>$$
>\begin{gather}
>a_1 r_1 + a_2 r_2 = \left(x_1,\, \frac{1}{2}x_1 - \frac{1}{2}x_4,\, -x_1 - x_4,\, x_4\right) = (x_1, x_2, x_3, x_4) \tag{18}
>\end{gather}
>$$
>Step 18 establishes $U \subseteq \operatorname{span}(r_1, r_2)$, proving $\operatorname{span}(r_1, r_2) = U$.
>
>**Step 2: Sequential Pruning via the Linear Dependence Lemma:**
>Inspect $r_1, r_2, r_3, r_4$ sequentially:
>- $r_1 \neq (0, 0, 0, 0)$, so $k = 1$ fails.
>- Because $r_1, r_2$ is linearly independent, $r_2 \notin \operatorname{span}(r_1)$ by item 5 of *Proposition: Unique Representation and Elementary Characterizations of Linear Independence*, so $k = 2$ fails.
>- Applying step 18 to $r_3 = (-1, -1, 0, 1)$ gives $a_1 = -\frac{1}{2}(-1) = \frac{1}{2}$ and $a_2 = \frac{1}{2}(1) = \frac{1}{2}$, verifying:
>$$
>\begin{gather}
>r_3 = \frac{1}{2} r_1 + \frac{1}{2} r_2 \tag{19}
>\end{gather}
>$$
>Thus $k = 3$ is the smallest index satisfying *Lemma: The Linear Dependence Lemma*, and removing $r_3$ preserves the span. Applying step 18 to $r_4 = (-1, 0, 2, -1)$ similarly gives $a_1 = \frac{1}{2}$ and $a_2 = -\frac{1}{2}$, yielding $r_4 = \frac{1}{2} r_1 - \frac{1}{2} r_2 \in \operatorname{span}(r_1, r_2)$. Removing $r_4$ by a second application of *Lemma: The Linear Dependence Lemma* yields $\operatorname{span}(r_1, r_2, r_3, r_4) = \operatorname{span}(r_1, r_2) = U$.
>
>**Step 3: Capacity Bounds and Membership Testing:**
>Because $r_1, r_2$ spans $U$ with length $2$ and is linearly independent with length $2$, *Theorem: Length of a Linearly Independent List Bounds the Length of a Spanning List* guarantees that every linearly independent list in $U$ has length at most $2$ and every spanning list of $U$ has length at least $2$. For $y = (-3, -2, 2, 1)$, checking step 16 gives $-3 + 2 + 1 = 0$ and $2(-2) + 2 + 2 = 0$, so $y \in U = \operatorname{span}(r_1, r_2)$ with unique reaction extents $y = \frac{3}{2}r_1 + \frac{1}{2}r_2$ via step 18 and item 1 of *Proposition: Unique Representation and Elementary Characterizations of Linear Independence*. For $z = (-1, -1, 1, 1)$, carbon conservation fails because $-1 + 1 + 1 = 1 \neq 0$, so $z \notin U = \operatorname{span}(r_1, r_2)$.

>[!example]- Example: Planar Truss Nodal Force Independence (Structural Engineering)
>
>**Premise:**
>At a pin-jointed structural node, axial forces transmitted by connected truss members act along unit direction vectors in either the planar workspace $\mathbb{R}^2$ or the spatial workspace $\mathbb{R}^3$. Consider first a planar joint carrying three concurrent member directions at angles $0^\circ$, $60^\circ$, and $120^\circ$:
>$$
>\begin{gather}
>f_1 := (1, 0), \qquad f_2 := \left(\frac{1}{2}, \frac{\sqrt{3}}{2}\right), \qquad f_3 := \left(-\frac{1}{2}, \frac{\sqrt{3}}{2}\right) \tag{20}
>\end{gather}
>$$
>Consider next a spatial joint obtained by elevating the third member out of the horizontal plane into $\mathbb{R}^3$:
>$$
>\begin{gather}
>g_1 := (1, 0, 0), \qquad g_2 := \left(\frac{1}{2}, \frac{\sqrt{3}}{2}, 0\right), \qquad g_3 := \left(-\frac{1}{2}, \frac{\sqrt{3}}{2}, 1\right) \tag{21}
>\end{gather}
>$$
>
>**Problem Statement:**
>1. Using *Theorem: Length of a Linearly Independent List Bounds the Length of a Spanning List*, prove without solving equations that $f_1, f_2, f_3$ in step 20 cannot be linearly independent in $\mathbb{R}^2$, exhibit an explicit nonzero self-equilibrating relation among $f_1, f_2, f_3$, and explain its physical implication via *Proposition: Unique Representation and Elementary Characterizations of Linear Independence*.
>2. Prove that the spatial list $g_1, g_2, g_3$ in step 21 is both linearly independent in $\mathbb{R}^3$ and spans $\mathbb{R}^3$.
>3. Determine the unique axial force multipliers $(c_1, c_2, c_3)$ required to equilibrate the spatial nodal load $p = (3, 2\sqrt{3}, 2) \in \mathbb{R}^3$, and prove why adding any fourth member $g_4 \in \mathbb{R}^3$ renders the member list linearly dependent.
>
>**Solution:**
>
>**Step 1: Planar Over-Constrained Indeterminacy in $\mathbb{R}^2$:**
>By step 3 with $n = 2$, the standard list $(1, 0), (0, 1)$ of length $2$ spans $\mathbb{R}^2$. By *Theorem: Length of a Linearly Independent List Bounds the Length of a Spanning List*, no list of length $3$ can be linearly independent in $\mathbb{R}^2$; hence $f_1, f_2, f_3$ in step 20 is linearly dependent. Direct arithmetic exhibits a nontrivial zero combination:
>$$
>\begin{gather}
>1 \cdot f_1 - 1 \cdot f_2 + 1 \cdot f_3 = (1, 0) - \left(\frac{1}{2}, \frac{\sqrt{3}}{2}\right) + \left(-\frac{1}{2}, \frac{\sqrt{3}}{2}\right) = (0, 0) \tag{22}
>\end{gather}
>$$
>Physically, step 22 represents a nonzero internal self-stress state carrying zero external load. By item 1 of *Proposition: Unique Representation and Elementary Characterizations of Linear Independence*, any planar nodal load $q \in \operatorname{span}(f_1, f_2, f_3) = \mathbb{R}^2$ admits infinitely many distinct axial force assignments $(c_1, c_2, c_3)$—specifically $(c_1 + t, c_2 - t, c_3 + t)$ for every $t \in \mathbb{R}$—rendering the planar joint statically indeterminate.
>
>**Step 2: Linear Independence and Spanning of Spatial Members in $\mathbb{R}^3$:**
>Test linear independence of $g_1, g_2, g_3$ in step 21 by setting $c_1 g_1 + c_2 g_2 + c_3 g_3 = (0, 0, 0)$:
>$$
>\begin{gather}
>\left(c_1 + \frac{1}{2}c_2 - \frac{1}{2}c_3,\; \frac{\sqrt{3}}{2}c_2 + \frac{\sqrt{3}}{2}c_3,\; c_3\right) = (0, 0, 0) \tag{23}
>\end{gather}
>$$
>Equating the third coordinate of step 23 forces $c_3 = 0$. Substituting $c_3 = 0$ into the second coordinate gives $\frac{\sqrt{3}}{2}c_2 = 0$, forcing $c_2 = 0$. Substituting $c_2 = c_3 = 0$ into the first coordinate forces $c_1 = 0$. Hence $g_1, g_2, g_3$ is linearly independent in $\mathbb{R}^3$. Moreover, for an arbitrary target load $(p_x, p_y, p_z) \in \mathbb{R}^3$, setting:
>$$
>\begin{gather}
>c_3 := p_z, \qquad c_2 := \frac{2}{\sqrt{3}} p_y - p_z, \qquad c_1 := p_x - \frac{1}{\sqrt{3}} p_y + p_z \tag{24}
>\end{gather}
>$$
>satisfies $c_1 g_1 + c_2 g_2 + c_3 g_3 = (p_x, p_y, p_z)$ identically, proving that $g_1, g_2, g_3$ spans $\mathbb{R}^3$.
>
>**Step 3: Unique Force Resolution and Spatial Capacity Limit:**
>Substituting $p = (3, 2\sqrt{3}, 2)$ into step 24 yields $c_3 = 2$, $c_2 = \frac{2}{\sqrt{3}}(2\sqrt{3}) - 2 = 2$, and $c_1 = 3 - \frac{1}{\sqrt{3}}(2\sqrt{3}) + 2 = 3$. Direct verification confirms:
>$$
>\begin{gather}
>3(1, 0, 0) + 2\left(\frac{1}{2}, \frac{\sqrt{3}}{2}, 0\right) + 2\left(-\frac{1}{2}, \frac{\sqrt{3}}{2}, 1\right) = (3 + 1 - 1,\, \sqrt{3} + \sqrt{3},\, 2) = (3, 2\sqrt{3}, 2) \tag{25}
>\end{gather}
>$$
>Because $g_1, g_2, g_3$ is linearly independent, item 1 of *Proposition: Unique Representation and Elementary Characterizations of Linear Independence* guarantees that $(3, 2, 2)$ in step 25 is the sole axial force assignment equilibrating $p$. Finally, because $(1, 0, 0), (0, 1, 0), (0, 0, 1)$ spans $\mathbb{R}^3$ with length $3$, *Theorem: Length of a Linearly Independent List Bounds the Length of a Spanning List* guarantees that adjoining any fourth member $g_4 \in \mathbb{R}^3$ creates a length-$4$ list in $\mathbb{R}^3$ that is necessarily linearly dependent.

>[!example]- Example: Harmonic Mode Independence via Strategic Phase Evaluation (Acoustics and Signal Processing)
>
>**Premise:**
>In acoustic resonance synthesis inside the real function space $\mathbb{R}^{\mathbb{R}}$, steady-state pressure envelopes are superposed from harmonic cosine partials $h_0, h_1, h_2, h_3 \in \mathbb{R}^{\mathbb{R}}$ defined for all $t \in \mathbb{R}$ by:
>$$
>\begin{gather}
>h_0(t) := 1, \qquad h_1(t) := \cos t, \qquad h_2(t) := \cos(2t), \qquad h_3(t) := \cos(3t) \tag{26}
>\end{gather}
>$$
>
>**Problem Statement:**
>1. Prove that the four-mode list $h_0, h_1, h_2, h_3$ in step 26 is linearly independent in $\mathbb{R}^{\mathbb{R}}$ strictly by evaluating a zero linear combination at the four strategic phases $t = 0$, $t = \pi$, $t = \frac{\pi}{2}$, and $t = \frac{\pi}{3}$.
>2. Express the composite nonlinear acoustic response $s(t) := 4\cos^3 t - 3\cos t + 2\cos^2 t$ as a linear combination of $h_0, h_1, h_2, h_3$, and justify why those spectral weights are unique.
>3. Prove that the quadrature fundamental $g(t) := \sin t$ does not belong to $\operatorname{span}(h_0, h_1, h_2, h_3)$, and deduce that $h_0, h_1, h_2, h_3, g$ is linearly independent in $\mathbb{R}^{\mathbb{R}}$.
>
>**Solution:**
>
>**Step 1: Linear Independence via Strategic Phase Evaluation:**
>Suppose $a_0, a_1, a_2, a_3 \in \mathbb{R}$ satisfy $a_0 h_0 + a_1 h_1 + a_2 h_2 + a_3 h_3 = 0_{\mathbb{R}^{\mathbb{R}}}$, meaning:
>$$
>\begin{gather}
>a_0 + a_1 \cos t + a_2 \cos(2t) + a_3 \cos(3t) = 0 \quad \text{for all } t \in \mathbb{R} \tag{27}
>\end{gather}
>$$
>Evaluating step 27 at $t = 0$ and $t = \pi$ gives:
>$$
>\begin{align}
>a_0 + a_1 + a_2 + a_3 &= 0 \\[2mm]
>a_0 - a_1 + a_2 - a_3 &= 0 \tag{28}
>\end{align}
>$$
>Adding the two equations of step 28 yields $2(a_0 + a_2) = 0$, so $a_2 = -a_0$; subtracting the second from the first yields $2(a_1 + a_3) = 0$, so $a_3 = -a_1$. Next, evaluating step 27 at $t = \frac{\pi}{2}$ (where $\cos(\frac{\pi}{2}) = 0$, $\cos(\pi) = -1$, and $\cos(\frac{3\pi}{2}) = 0$) gives $a_0 - a_2 = 0$, or $a_2 = a_0$. Combining $a_2 = -a_0$ with $a_2 = a_0$ forces $2a_0 = 0$, hence $a_0 = 0$ and $a_2 = 0$. Finally, evaluating step 27 at $t = \frac{\pi}{3}$ with $a_0 = a_2 = 0$ (and $\cos(\frac{\pi}{3}) = \frac{1}{2}$, $\cos(\pi) = -1$) gives:
>$$
>\begin{gather}
>\frac{1}{2}a_1 - a_3 = 0 \tag{29}
>\end{gather}
>$$
>Substituting $a_3 = -a_1$ into step 29 gives $\frac{3}{2}a_1 = 0$, forcing $a_1 = 0$ and $a_3 = 0$. Therefore $h_0, h_1, h_2, h_3$ is linearly independent in $\mathbb{R}^{\mathbb{R}}$.
>
>**Step 2: Unique Harmonic Expansion of the Nonlinear Acoustic Waveform:**
>Applying the trigonometric identities $\cos(3t) = 4\cos^3 t - 3\cos t$ and $2\cos^2 t = 1 + \cos(2t)$ established via [[Proof of Trigonometric Addition Formulas via Euler's Homomorphism]] converts $s(t)$ into:
>$$
>\begin{gather}
>s(t) = 1 \cdot h_0(t) + 0 \cdot h_1(t) + 1 \cdot h_2(t) + 1 \cdot h_3(t) \tag{30}
>\end{gather}
>$$
>Thus $s \in \operatorname{span}(h_0, h_1, h_2, h_3)$ with harmonic amplitudes $(1, 0, 1, 1)$. Because $h_0, h_1, h_2, h_3$ was proved linearly independent in step 1, item 1 of *Proposition: Unique Representation and Elementary Characterizations of Linear Independence* guarantees that the decomposition in step 30 is unique.
>
>**Step 3: Exclusion of the Quadrature Mode and Extension of Independence:**
>Every function $f \in \operatorname{span}(h_0, h_1, h_2, h_3)$ is a linear combination of even cosine functions and therefore satisfies $f(-t) = f(t)$ for all $t \in \mathbb{R}$. By contrast, $g(t) := \sin t$ satisfies $g(\frac{\pi}{2}) = 1 \neq -1 = g(-\frac{\pi}{2})$, so $g \notin \operatorname{span}(h_0, h_1, h_2, h_3)$. By item 5 of *Proposition: Unique Representation and Elementary Characterizations of Linear Independence*, adjoining $g$ preserves linear independence, making $h_0, h_1, h_2, h_3, g$ linearly independent in $\mathbb{R}^{\mathbb{R}}$.

>[!example]- Example: Admissible Laminar Pipe-Flow Velocity Profiles (Fluid Mechanics)
>
>**Premise:**
>In steady axisymmetric flow through a cylindrical pipe of normalized radius $1$, candidate radial velocity profiles $u : \mathbb{R} \to \mathbb{R}$ are approximated within the polynomial space $\mathcal{P}_4(\mathbb{R})$ of degree at most $4$. The physical no-slip condition at the pipe wall ($r = 1$) restricts admissible profiles to the set:
>$$
>\begin{gather}
>U := \big\{p \in \mathcal{P}_4(\mathbb{R}) : p(1) = 0\big\} \tag{31}
>\end{gather}
>$$
>Consider the four wall-vanishing polynomial modes $q_1, q_2, q_3, q_4 \in U$ defined for all $r \in \mathbb{R}$ by:
>$$
>\begin{gather}
>q_1(r) := r - 1, \qquad q_2(r) := r^2 - 1, \qquad q_3(r) := r^3 - 1, \qquad q_4(r) := r^4 - 1 \tag{32}
>\end{gather}
>$$
>
>**Problem Statement:**
>1. Prove via *Theorem: Subspace Criterion* and *Theorem: Subspaces of Finite-Dimensional Vector Spaces are Finite-Dimensional* that $U$ in step 31 is a finite-dimensional subspace of $\mathcal{P}_4(\mathbb{R})$, and prove that $\operatorname{span}(q_1, q_2, q_3, q_4) = U$.
>2. Prove using *Proposition: Vector Space Structure, Coefficient Uniqueness, and Dimensionality of Polynomial Spaces* that $q_1, q_2, q_3, q_4$ in step 32 is linearly independent in $U$, and express the classical parabolic Hagen–Poiseuille profile $u_{\text{HP}}(r) := U_{\max}(1 - r^2)$ (for centerline speed $U_{\max} > 0$) uniquely in terms of $q_1, q_2, q_3, q_4$.
>3. Apply *Theorem: Length of a Linearly Independent List Bounds the Length of a Spanning List* to prove both that no three polynomials can span $U$ and that any five polynomials $p_0, p_1, p_2, p_3, p_4 \in U$ must be linearly dependent.
>
>**Solution:**
>
>**Step 1: Subspace Verification, Finite-Dimensionality, and Spanning of $U$:**
>By *Proposition: Vector Space Structure, Coefficient Uniqueness, and Dimensionality of Polynomial Spaces*, $\mathcal{P}_4(\mathbb{F})$ with $\mathbb{F} = \mathbb{R}$ is finite-dimensional. Test $U$ in step 31 against *Theorem: Subspace Criterion*:
>- The zero polynomial $0_{\mathcal{P}_4(\mathbb{R})}$ satisfies $0_{\mathcal{P}_4(\mathbb{R})}(1) = 0$, so $0_{\mathcal{P}_4(\mathbb{R})} \in U$.
>- For any $p, q \in U$ and $a \in \mathbb{R}$, $(p + q)(1) = p(1) + q(1) = 0 + 0 = 0$ and $(ap)(1) = a p(1) = 0$, while $p + q, ap \in \mathcal{P}_4(\mathbb{R})$.
>
>Thus $U$ is a subspace of $\mathcal{P}_4(\mathbb{R})$, and *Theorem: Subspaces of Finite-Dimensional Vector Spaces are Finite-Dimensional* guarantees that $U$ is finite-dimensional. Because $q_k(1) = 1^k - 1 = 0$ for each $k \in \{1, 2, 3, 4\}$, every $q_k \in U$, so $\operatorname{span}(q_1, q_2, q_3, q_4) \subseteq U$ by *Theorem: Span as the Smallest Containing Subspace*. Conversely, let $p \in U$, and write $p(r) = a_0 + a_1 r + a_2 r^2 + a_3 r^3 + a_4 r^4$. Evaluating at $r = 1$ forces $p(1) = a_0 + a_1 + a_2 + a_3 + a_4 = 0$, so $a_0 = -(a_1 + a_2 + a_3 + a_4)$. Substituting $a_0$ yields:
>$$
>\begin{gather}
>p(r) = a_1(r - 1) + a_2(r^2 - 1) + a_3(r^3 - 1) + a_4(r^4 - 1) = a_1 q_1(r) + a_2 q_2(r) + a_3 q_3(r) + a_4 q_4(r) \tag{33}
>\end{gather}
>$$
>Step 33 establishes $U \subseteq \operatorname{span}(q_1, q_2, q_3, q_4)$, whence $\operatorname{span}(q_1, q_2, q_3, q_4) = U$.
>
>**Step 2: Linear Independence of $q_1, q_2, q_3, q_4$ and the Hagen–Poiseuille Profile:**
>Suppose $c_1, c_2, c_3, c_4 \in \mathbb{R}$ satisfy $c_1 q_1 + c_2 q_2 + c_3 q_3 + c_4 q_4 = 0_{\mathcal{P}_4(\mathbb{R})}$. Expanding by powers of $r$ gives for all $r \in \mathbb{R}$:
>$$
>\begin{gather}
>-(c_1 + c_2 + c_3 + c_4) + c_1 r + c_2 r^2 + c_3 r^3 + c_4 r^4 = 0 \tag{34}
>\end{gather}
>$$
>By item 2 of *Proposition: Vector Space Structure, Coefficient Uniqueness, and Dimensionality of Polynomial Spaces*, every coefficient in step 34 vanishes identically, forcing $c_1 = c_2 = c_3 = c_4 = 0$. Therefore $q_1, q_2, q_3, q_4$ is linearly independent in $U$. In particular, the Hagen–Poiseuille profile $u_{\text{HP}}(r) = U_{\max}(1 - r^2)$ admits the unique modal representation $u_{\text{HP}} = 0 \cdot q_1 - U_{\max} q_2 + 0 \cdot q_3 + 0 \cdot q_4$ by item 1 of *Proposition: Unique Representation and Elementary Characterizations of Linear Independence*.
>
>**Step 3: Lower Spanning Bound and Five-Profile Dependence in $U$:**
>Because $q_1, q_2, q_3, q_4$ is a linearly independent list of length $4$ in $U$, *Theorem: Length of a Linearly Independent List Bounds the Length of a Spanning List* forbids any list of length $3$ from spanning $U$. Next, let $p_0, p_1, p_2, p_3, p_4 \in U$ be any five admissible profiles. Because every function in $\operatorname{span}(p_0, p_1, p_2, p_3, p_4)$ vanishes at $r = 1$, the constant polynomial $1 \in \mathcal{P}_4(\mathbb{R})$ (which satisfies $1 \neq 0$ at $r = 1$) does not belong to $\operatorname{span}(p_0, p_1, p_2, p_3, p_4)$. If $p_0, p_1, p_2, p_3, p_4$ were linearly independent, item 5 of *Proposition: Unique Representation and Elementary Characterizations of Linear Independence* would imply that $p_0, p_1, p_2, p_3, p_4, 1$ is a linearly independent list of length $6$ in $\mathcal{P}_4(\mathbb{R})$, violating *Theorem: Length of a Linearly Independent List Bounds the Length of a Spanning List* against the length-$5$ spanning list $1, r, r^2, r^3, r^4$ of $\mathcal{P}_4(\mathbb{R})$. Thus $p_0, p_1, p_2, p_3, p_4$ is linearly dependent in $U$.

>[!example]- Example: Discrete-Time Geometric Impulse Response Modes (Control Engineering)
>
>**Premise:**
>In discrete-time linear systems modeled inside the real sequence space $\mathbb{R}^\infty$, a single-pole mode with decay rate $r \in (0, 1)$ generates the geometric impulse response sequence:
>$$
>\begin{gather}
>e_r := (1, r, r^2, r^3, \dots) \in \mathbb{R}^\infty \tag{35}
>\end{gather}
>$$
>whose $k$-th entry ($k \in \{1, 2, 3, \dots\}$) equals $r^{k - 1}$. Let $U_{\text{stab}} \subseteq \mathbb{R}^\infty$ denote the subspace of all sequences $(x_1, x_2, \dots) \in \mathbb{R}^\infty$ satisfying $\lim_{k \to \infty} x_k = 0$ (verified to be a subspace in [[Chapter 3 - Subspaces, Sums, and Direct Sums]]).
>
>**Problem Statement:**
>1. For any finite collection of distinct pole rates $0 < r_1 < r_2 < \cdots < r_m < 1$, prove that the geometric mode list $e_{r_1}, \dots, e_{r_m}$ from step 35 is linearly independent in $\mathbb{R}^\infty$ (and in $U_{\text{stab}}$) using asymptotic ratio limits.
>2. Invoke *Theorem: Sequential Characterization of Infinite-Dimensional Vector Spaces* with the explicit pole sequence $r_j := \frac{j}{j + 1}$ ($j = 1, 2, \dots$) to prove that $U_{\text{stab}}$ (and $\mathbb{R}^\infty$) is infinite-dimensional.
>3. For the three-mode transient $y := 2 e_{1/2} - 3 e_{2/3} + 4 e_{3/4}$, compute the initial samples $(y_1, y_2, y_3)$, justify why the modal weights $(2, -3, 4)$ are uniquely determined by $y$, and verify that adjoining a fourth pole mode $e_{4/5}$ preserves linear independence.
>
>**Solution:**
>
>**Step 1: Linear Independence via Dominant-Pole Asymptotic Ratios:**
>Because $0 < r_j < 1$, [[Proof of Theorem About r and n]] confirms $\lim_{k \to \infty} r_j^{k - 1} = 0$, so $e_{r_j} \in U_{\text{stab}}$. Suppose $c_1, \dots, c_m \in \mathbb{R}$ satisfy $c_1 e_{r_1} + \cdots + c_m e_{r_m} = 0_{\mathbb{R}^\infty}$, which states coordinatewise that:
>$$
>\begin{gather}
>c_1 r_1^{k - 1} + c_2 r_2^{k - 1} + \cdots + c_m r_m^{k - 1} = 0 \quad \text{for all } k \in \{1, 2, 3, \dots\} \tag{36}
>\end{gather}
>$$
>Assume toward a contradiction that not all $c_1, \dots, c_m$ equal zero, and let $p \in \{1, \dots, m\}$ be the largest index such that $c_p \neq 0$ (the dominant surviving pole). Dropping zero terms with $j > p$ and dividing step 36 by $r_p^{k - 1} > 0$ produces:
>$$
>\begin{gather}
>c_p + \sum_{j = 1}^{p - 1} c_j \left(\frac{r_j}{r_p}\right)^{k - 1} = 0 \quad \text{for all } k \in \{1, 2, 3, \dots\} \tag{37}
>\end{gather}
>$$
>For every $j \in \{1, \dots, p - 1\}$, the strict ordering $0 < r_j < r_p$ implies $0 < \frac{r_j}{r_p} < 1$, so $\lim_{k \to \infty} \left(\frac{r_j}{r_p}\right)^{k - 1} = 0$. Passing to the limit $k \to \infty$ in step 37 via [[Proof of Arithmetic Operations Involving Limits]] forces $c_p = 0$, contradicting $c_p \neq 0$. Therefore $c_1 = \cdots = c_m = 0$, proving that $e_{r_1}, \dots, e_{r_m}$ is linearly independent.
>
>**Step 2: Infinite-Dimensionality of $U_{\text{stab}}$ via Sequential Poles:**
>Define the infinite sequence of vectors $v_1, v_2, \dots \in U_{\text{stab}}$ by setting $v_j := e_{r_j}$ with $r_j := \frac{j}{j + 1}$ for each $j \in \{1, 2, 3, \dots\}$. Because $\frac{1}{2} < \frac{2}{3} < \cdots < \frac{m}{m + 1} < 1$ holds for every positive integer $m$, step 1 proves that every finite prefix $v_1, \dots, v_m$ is linearly independent in $U_{\text{stab}}$. By *Theorem: Sequential Characterization of Infinite-Dimensional Vector Spaces*, $U_{\text{stab}}$ is infinite-dimensional; furthermore, by the contrapositive of *Theorem: Subspaces of Finite-Dimensional Vector Spaces are Finite-Dimensional*, the ambient space $\mathbb{R}^\infty$ is infinite-dimensional as well.
>
>**Step 3: Modal Synthesis, Uniqueness, and Mode Extension:**
>For $y := 2 e_{1/2} - 3 e_{2/3} + 4 e_{3/4}$, entrywise evaluation gives:
>$$
>\begin{align}
>y_1 &= 2(1) - 3(1) + 4(1) = 3 \\[2mm]
>y_2 &= 2\left(\frac{1}{2}\right) - 3\left(\frac{2}{3}\right) + 4\left(\frac{3}{4}\right) = 1 - 2 + 3 = 2 \\[2mm]
>y_3 &= 2\left(\frac{1}{4}\right) - 3\left(\frac{4}{9}\right) + 4\left(\frac{9}{16}\right) = \frac{1}{2} - \frac{4}{3} + \frac{9}{4} = \frac{17}{12} \tag{38}
>\end{align}
>$$
>Because $e_{1/2}, e_{2/3}, e_{3/4}$ is linearly independent by step 1, item 1 of *Proposition: Unique Representation and Elementary Characterizations of Linear Independence* guarantees that $(2, -3, 4)$ in step 38 are the unique modal weights synthesizing the full trajectory $y$. Finally, because $\frac{1}{2} < \frac{2}{3} < \frac{3}{4} < \frac{4}{5} < 1$, step 1 also guarantees that $e_{1/2}, e_{2/3}, e_{3/4}, e_{4/5}$ is linearly independent; equivalently, by item 5 of *Proposition: Unique Representation and Elementary Characterizations of Linear Independence*, the slower mode $e_{4/5}$ cannot lie in $\operatorname{span}(e_{1/2}, e_{2/3}, e_{3/4})$.

