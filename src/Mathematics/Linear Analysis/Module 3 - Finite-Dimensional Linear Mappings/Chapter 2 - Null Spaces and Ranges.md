---
dg-publish: true
---
# Null Spaces and Ranges
In [[Chapter 1 - Vector Space of Linear Maps]], linear maps $T \in \mathcal{L}(V, W)$ were defined by additivity and homogeneity, determined completely on bases via *Lemma: The Linear Map Lemma*, and organized into the vector space $\mathcal{L}(V, W)$ and the noncommutative operator algebra $\mathcal{L}(V)$. Yet a linear map does more than carry individual vectors from $V$ to $W$: it partitions the domain $V$ according to which vectors collapse to zero and carves out an image inside the codomain $W$ consisting of all reachable outputs.

Throughout this chapter, $\mathbb{F}$ denotes either $\mathbb{R}$ or $\mathbb{C}$, and $U$, $V$, and $W$ denote vector spaces over $\mathbb{F}$. Analyzing the *null space* inside $V$ and the *range* inside $W$ reveals an exact conservation law governing finite-dimensional mappings—*Theorem: The Fundamental Theorem of Linear Maps*—from which dimensional obstructions to injectivity and surjectivity, solvability criteria for linear systems, one-sided inverse characterizations, composition inequalities, projection splittings, and complexification preservations all follow.

---
# Null Space and Injectivity

### The Null Space of a Linear Map
Because every linear map satisfies $T(0_V) = 0_W$ by item 1 of *Proposition: Preservation of Additive Identity, Inverses, and Finite Linear Combinations* in [[Chapter 1 - Vector Space of Linear Maps]], the zero vector $0_V$ always maps to $0_W$. Collecting every vector in $V$ annihilated by $T$ defines the *null space* (frequently termed the *kernel* in abstract algebra and functional analysis):
$$
\begin{align}
& \textbf{Definition: Null Space of a Linear Map} \\[5mm]
& \quad \text{For } T \in \mathcal{L}(V, W)\text{, the \textit{null space} (also called the \textit{kernel}) of } T\text{, denoted by } \operatorname{null} T\text{,} \\[2mm]
& \quad \text{is the subset of } V \text{ consisting of those vectors that } T \text{ maps to } 0_W: \\[3.5mm]
& \qquad \qquad \operatorname{null} T := \{v \in V : Tv = 0_W\}
\end{align}
$$

>[!danger]+ Intuition: Degrees of Freedom Annihilated by a Mapping
>Think of $T \in \mathcal{L}(V, W)$ as a linear measurement or mechanical transmission taking input configurations $v \in V$ to observable readings $Tv \in W$. Any vector $v \in \operatorname{null} T$ is completely invisible to the measurement: adding $v$ to another state $u$ leaves the reading unchanged because $T(u + v) = Tu + Tv = Tu + 0_W = Tu$. Thus $\operatorname{null} T$ isolates all redundant, unobservable, or zero-output modes of $V$.

>[!example]- Example: Null Spaces Across Zero, Coordinate, Polynomial, and Sequence Maps
>Evaluating the condition $Tv = 0_W$ across five standard linear maps illustrates how widely $\operatorname{null} T$ can vary inside $V$:
>1. **Zero Linear Map ($0_{\mathcal{L}(V, W)}$):** Because $0_{\mathcal{L}(V, W)} v = 0_W$ for every $v \in V$, every domain vector belongs to the null space, giving $\operatorname{null} 0_{\mathcal{L}(V, W)} = V$.
>2. **Coordinate Functional ($\varphi \in \mathcal{L}(\mathbb{C}^3, \mathbb{C})$):** Define $\varphi(z_1, z_2, z_3) := z_1 + 2z_2 + 3z_3$. Setting $\varphi(z_1, z_2, z_3) = 0$ yields the complex plane through the origin $\operatorname{null} \varphi = \{(z_1, z_2, z_3) \in \mathbb{C}^3 : z_1 + 2z_2 + 3z_3 = 0\}$.
>3. **Polynomial Differentiation ($D \in \mathcal{L}(\mathcal{P}(\mathbb{R}))$):** For $Dp := p'$, a polynomial $p \in \mathcal{P}(\mathbb{R})$ satisfies $p' = 0_{\mathcal{P}(\mathbb{R})}$ if and only if $p$ is a constant polynomial. Hence $\operatorname{null} D$ equals the set of constant polynomials $\{a \in \mathcal{P}(\mathbb{R}) : a \in \mathbb{R}\}$.
>4. **Multiplication by $x^2$ ($T \in \mathcal{L}(\mathcal{P}(\mathbb{R}))$):** Define $(Tp)(x) := x^2 p(x)$. If $x^2 p(x) = 0$ for all $x \in \mathbb{R}$, then $p(x) = 0$ for every $x \neq 0$, forcing every coefficient of $p$ to vanish by *Proposition: Vector Space Structure, Coefficient Uniqueness, and Dimensionality of Polynomial Spaces* in [[Chapter 1 - Span and Linear Independence]]. Thus $\operatorname{null} T = \{0_{\mathcal{P}(\mathbb{R})}\}$.
>5. **Backward Shift ($T \in \mathcal{L}(\mathbb{F}^\infty)$):** Define $T(x_1, x_2, x_3, \dots) := (x_2, x_3, \dots)$. The shifted sequence equals $(0, 0, \dots)$ if and only if $x_k = 0$ for every $k \ge 2$, leaving the first coordinate free: $\operatorname{null} T = \{(a, 0, 0, \dots) : a \in \mathbb{F}\}$.

In every example above, $\operatorname{null} T$ is closed under linear combinations and contains $0_V$. By *Theorem: Subspace Criterion* in [[Chapter 3 - Subspaces, Sums, and Direct Sums]] (see [[Proof of the Subspace Criterion]]), this holds universally for every linear map:
$$
\begin{gather}
\textbf{Proposition: The Null Space Is a Subspace} \\[5mm]
\text{Suppose } T \in \mathcal{L}(V, W). \text{ Then } \operatorname{null} T \text{ is a subspace of } V.
\end{gather}
$$
(see [[Proof that the Null Space Is a Subspace]])

### Injectivity and the Zero-Kernel Criterion
By *Definition: Injection (One-to-One)* in [[Chapter 4 - Functions and Cardinality]], a function $T : V \to W$ is *injective* (also termed *one-to-one*) if $Tu = Tv$ implies $u = v$ for all $u, v \in V$—equivalently, if $u \neq v$ implies $Tu \neq Tv$. For a general nonlinear function, verifying injectivity requires testing pairs $(u, v)$ across the entire domain. For a linear map $T \in \mathcal{L}(V, W)$, however, the equation $Tu = Tv$ rearranges via linearity to $T(u - v) = 0_W$, compressing all pairwise comparisons into a single check at $0_W$:
$$
\begin{gather}
\textbf{Theorem: Null-Space Criterion for Injectivity} \\[5mm]
\text{Let } T \in \mathcal{L}(V, W). \text{ Then } T \text{ is injective if and only if } \operatorname{null} T = \{0_V\}.
\end{gather}
$$
(see [[Proof of Null-Space Criterion for Injectivity]])

>[!danger]+ Intuition: Why Uniqueness Collapses to Checking $0_V$
>Suppose two distinct inputs $u \neq v$ produced the exact same output $Tu = Tv$. Because $T$ preserves subtraction, their nonzero difference $u - v \neq 0_V$ would map to $T(u - v) = Tu - Tv = 0_W$, landing inside $\operatorname{null} T$. Conversely, any nonzero vector $w \in \operatorname{null} T$ creates collisions everywhere in $V$: every input $u$ shares its output with $u + w$, because $T(u + w) = Tu + 0_W = Tu$. Either collisions occur everywhere along translates of $\operatorname{null} T$, or $\operatorname{null} T = \{0_V\}$ and no collisions occur anywhere.

>[!info]+ Remark: Injectivity Classification of Canonical Examples
>Applying *Theorem: Null-Space Criterion for Injectivity* to the five maps in the preceding example immediately classifies their injectivity:
>1. **Injective Map:** Multiplication by $x^2$ on $\mathcal{P}(\mathbb{R})$ satisfies $\operatorname{null} T = \{0_{\mathcal{P}(\mathbb{R})}\}$ and is therefore injective.
>2. **Non-Injective Maps:** The coordinate functional $\varphi \in \mathcal{L}(\mathbb{C}^3, \mathbb{C})$ (containing $(2, -1, 0) \in \operatorname{null} \varphi$), polynomial differentiation $D \in \mathcal{L}(\mathcal{P}(\mathbb{R}))$ (containing $1 \in \operatorname{null} D$), and the backward shift $T \in \mathcal{L}(\mathbb{F}^\infty)$ (containing $(1, 0, 0, \dots) \in \operatorname{null} T$) all possess nonzero vectors in their null spaces and therefore fail to be injective.
>3. **Zero-Map Boundary Case:** The zero map $0_{\mathcal{L}(V, W)}$ has null space $V$; hence $0_{\mathcal{L}(V, W)}$ is injective if and only if $V = \{0_V\}$.

---
# Range and Surjectivity

### The Range of a Linear Map and Target-Space Dependence
Whereas the null space lives inside the domain $V$, the set of all realized outputs lives inside the codomain $W$. Specializing *Definition: Range (Image) of a Function* in [[Chapter 4 - Functions and Cardinality]] to linear maps yields the *range* of $T$:
$$
\begin{align}
& \textbf{Definition: Range of a Linear Map} \\[5mm]
& \quad \text{For } T \in \mathcal{L}(V, W)\text{, the \textit{range} of } T\text{, denoted by } \operatorname{range} T\text{, is the subset of } W \text{ consisting of} \\[2mm]
& \quad \text{those vectors that are equal to } Tv \text{ for some } v \in V: \\[3.5mm]
& \qquad \qquad \operatorname{range} T := \{Tv : v \in V\}
\end{align}
$$
Recall from *Definition: Surjection (Onto)* in [[Chapter 4 - Functions and Cardinality]] that $T : V \to W$ is *surjective* (also termed *onto*) if and only if $\operatorname{range} T = W$—that is, for every $w \in W$ there exists at least one $v \in V$ satisfying $Tv = w$.

>[!example]- Example: Ranges of Zero, Coordinate, and Differentiation Maps
>Evaluating $\operatorname{range} T$ across three canonical linear maps illustrates both proper-subspace and full-codomain images:
>1. **Zero Linear Map ($0_{\mathcal{L}(V, W)}$):** Because $0_{\mathcal{L}(V, W)} v = 0_W$ for every $v \in V$, $\operatorname{range} 0_{\mathcal{L}(V, W)} = \{0_W\}$. Thus $0_{\mathcal{L}(V, W)}$ is surjective if and only if $W = \{0_W\}$.
>2. **Coordinate Embedding ($\mathbb{R}^2 \to \mathbb{R}^3$):** For $T \in \mathcal{L}(\mathbb{R}^2, \mathbb{R}^3)$ defined by $T(x, y) := (2x, 5y, x + y)$, the range is $\operatorname{range} T = \{(2x, 5y, x + y) : x, y \in \mathbb{R}\}$. Since $(0, 0, 1) \notin \operatorname{range} T$ (as $2x = 0$ and $5y = 0$ force $x + y = 0 \neq 1$), $\operatorname{range} T \neq \mathbb{R}^3$, so $T$ is not surjective.
>3. **Polynomial Differentiation ($D \in \mathcal{L}(\mathcal{P}(\mathbb{R}))$):** For $Dp := p'$, every polynomial $q(x) = \sum_{k=0}^m a_k x^k \in \mathcal{P}(\mathbb{R})$ equals $p'(x)$ for the antiderivative polynomial $p(x) := \sum_{k=0}^m \frac{a_k}{k + 1} x^{k+1} \in \mathcal{P}(\mathbb{R})$. Hence $\operatorname{range} D = \mathcal{P}(\mathbb{R})$, proving that $D$ is surjective.

>[!warning]+ Warning: Surjectivity Depends on the Codomain
>Unlike injectivity—which depends solely on $\operatorname{null} T \subseteq V$ and remains unchanged if the target space $W$ is enlarged—surjectivity depends explicitly on which vector space is specified as the codomain $W$.
>
>Consider the differentiation map on degree-at-most-$5$ polynomials. Viewed as an operator $D \in \mathcal{L}(\mathcal{P}_5(\mathbb{R}))$ defined by $Dp := p'$, every output $p'$ has degree at most $4$, so $x^5 \notin \operatorname{range} D$ and $D$ is *not* surjective. By contrast, shrinking the codomain to $\mathcal{P}_4(\mathbb{R})$ and defining $S \in \mathcal{L}(\mathcal{P}_5(\mathbb{R}), \mathcal{P}_4(\mathbb{R}))$ by the identical formula $Sp := p'$ yields $\operatorname{range} S = \mathcal{P}_4(\mathbb{R})$, rendering $S$ *surjective*.

Just as $\operatorname{null} T$ always forms a subspace of the domain $V$, $\operatorname{range} T$ always forms a subspace of the codomain $W$:
$$
\begin{gather}
\textbf{Proposition: The Range Is a Subspace} \\[5mm]
\text{If } T \in \mathcal{L}(V, W)\text{, then } \operatorname{range} T \text{ is a subspace of } W.
\end{gather}
$$
(see [[Proof that the Range Is a Subspace]])

### Image Preservation and Synthesis Maps
In [[Chapter 1 - Vector Space of Linear Maps]], *Proposition: Preimage Preservation of Linear Independence under Linear Maps* showed that linear independence of $Tv_1, \dots, Tv_m$ always pulls back to linear independence of $v_1, \dots, v_m$, whereas forward images of linearly independent lists can become linearly dependent when $T$ collapses directions into $\operatorname{null} T$. Ruling out nonzero null-space vectors via injectivity restores forward preservation of linear independence, while spanning lists always push forward to span $\operatorname{range} T$:
$$
\begin{align}
& \textbf{Proposition: Image Preservation of Linear Independence and Spanning Lists} \\[5mm]
& \quad \text{Let } T \in \mathcal{L}(V, W) \text{ and let } v_1, \dots, v_n \text{ be a list of vectors in } V. \\[3.5mm]
& \qquad \text{1. If } T \text{ is injective and } v_1, \dots, v_n \text{ is linearly independent in } V\text{, then } Tv_1, \dots, Tv_n \\[2mm]
& \qquad \quad \text{is linearly independent in } W. \\[3.5mm]
& \qquad \text{2. If } v_1, \dots, v_n \text{ spans } V\text{, then } Tv_1, \dots, Tv_n \text{ spans } \operatorname{range} T.
\end{align}
$$
(see [[Proof of Image Preservation of Linear Independence and Spanning Lists]])

Viewing any finite list $v_1, \dots, v_m \in V$ as the images of the standard basis $e_1, \dots, e_m$ of $\mathbb{F}^m$ under a *synthesis map* $T \in \mathcal{L}(\mathbb{F}^m, V)$ translates the two defining properties of a basis from [[Chapter 2 - Bases]] directly into surjectivity and injectivity:
$$
\begin{align}
& \textbf{Proposition: Synthesis-Map Characterization of Spanning and Linear Independence} \\[5mm]
& \quad \text{Suppose } v_1, \dots, v_m \text{ is a list of vectors in } V\text{, and define } T \in \mathcal{L}(\mathbb{F}^m, V) \text{ by} \\[3.5mm]
& \qquad \qquad T(z_1, \dots, z_m) := z_1 v_1 + \cdots + z_m v_m \\[3.5mm]
& \quad \text{for all } (z_1, \dots, z_m) \in \mathbb{F}^m. \text{ Then:} \\[3.5mm]
& \qquad \text{1. } T \text{ is surjective if and only if } v_1, \dots, v_m \text{ spans } V. \\[2mm]
& \qquad \text{2. } T \text{ is injective if and only if } v_1, \dots, v_m \text{ is linearly independent in } V.
\end{align}
$$
(see [[Proof of Synthesis-Map Characterization of Spanning and Linear Independence]])

>[!danger]+ Intuition: Synthesis Maps as Universal Coordinate Decoders
>The synthesis map $T(z_1, \dots, z_m) = \sum_{k=1}^m z_k v_k$ treats the scalar tuple $(z_1, \dots, z_m) \in \mathbb{F}^m$ as a recipe of weights assembling a vector in $V$. Asking whether every state in $V$ has at least one recipe (spanning) is identical to asking whether $\operatorname{range} T = V$ (surjectivity). Asking whether $0_V$ has only the all-zero recipe (linear independence) is identical to asking whether $\operatorname{null} T = \{0_{\mathbb{F}^m}\}$ (injectivity). Consequently, $v_1, \dots, v_m$ is a basis of $V$ if and only if its synthesis map is bijective.

---
# The Fundamental Theorem of Linear Maps and Dimensional Bounds

### Rank-Nullity Balance and Complementary Restrictions
When the domain $V$ is finite-dimensional, extending any basis $u_1, \dots, u_m$ of $\operatorname{null} T$ to a basis $u_1, \dots, u_m, v_1, \dots, v_n$ of $V$ via *Theorem: Extension of a Linearly Independent List to a Basis* in [[Chapter 2 - Bases]] demonstrates that the images $Tv_1, \dots, Tv_n$ form a basis of $\operatorname{range} T$. Consequently, the dimension of the domain splits cleanly into the sum of the dimension of the collapsed subspace $\operatorname{null} T$ and the dimension of the realized image $\operatorname{range} T$:
$$
\begin{gather}
\textbf{Theorem: The Fundamental Theorem of Linear Maps} \\[5mm]
\text{Suppose } V \text{ is finite-dimensional and } T \in \mathcal{L}(V, W). \text{ Then } \operatorname{range} T \text{ is finite-dimensional and} \\[3.5mm]
\dim V = \dim \operatorname{null} T + \dim \operatorname{range} T.
\end{gather}
$$
(see [[Proof of the Fundamental Theorem of Linear Maps]])

>[!danger]+ Intuition: Conservation of Degrees of Freedom Under a Linear Map
>*Theorem: The Fundamental Theorem of Linear Maps* acts as an exact accounting identity for degrees of freedom. Every independent basis direction in $V$ is either annihilated (contributing $1$ to $\dim \operatorname{null} T$) or survives into the output space as an independent direction in $\operatorname{range} T$ (contributing $1$ to $\dim \operatorname{range} T$). No degree of freedom can vanish without registering in $\dim \operatorname{null} T$, and no linear map can manufacture extra output dimensions beyond $\dim V$.

```easy-tikz
title $\text{Fundamental Theorem of Linear Maps: } \dim V = \dim \operatorname{null} T + \dim \operatorname{range} T$
xlabel $x_1$
ylabel $x_2$
show x from -0.2 to 12.2 and y from -0.3 to 5.6
axes on the edges
equal scale
size 12 x 8
draw a segment from (5.8, 0.2) to (5.8, 5.2), in gray, dashed
draw a line from (0.6, 1.3) to (5.0, 1.3) in teal, very thick
draw a line from (2.6, 0.3) to (3.5, 4.9) in orange, very thick
draw a segment from (2.8, 1.3) to (3.3, 3.8), in orange, dashed
draw a segment from (3.3, 3.8) to (4.5, 3.8), in teal, dashed
draw an arrow from (2.8, 1.3) to (4.5, 3.8) in green, very thick
draw an arrow from (2.8, 1.3) to (4.0, 1.3) in teal, very thick
draw an arrow from (2.8, 1.3) to (3.3, 3.8) in orange, very thick
draw a segment from (7.0, 0.5) to (11.5, 0.5) in purple, thick
draw a segment from (11.5, 0.5) to (11.5, 4.8) in purple, thick
draw a segment from (11.5, 4.8) to (7.0, 4.8) in purple, thick
draw a segment from (7.0, 4.8) to (7.0, 0.5) in purple, thick
draw a line from (7.3, 1.1) to (11.2, 4.4) in green, very thick
draw an arrow from (8.1, 1.78) to (10.3, 3.64) in orange, very thick
draw an arrow from (4.0, 1.3) to (8.1, 1.78) in teal, dashed
draw an arrow from (3.3, 3.8) to (10.3, 3.64) in orange, dashed
draw an arrow from (4.5, 3.8) to (10.3, 3.64) in green, dashed
mark (2.8, 1.3), in black, small
mark (4.0, 1.3), in teal, large
mark (3.3, 3.8), in orange, large
mark (4.5, 3.8), in green, large
mark (8.1, 1.78), in black, large
mark (10.3, 3.64), in green, large
write "$V \\text{ (Domain)}$" at (1.5, 5.1) in black, above
write "$W \\text{ (Codomain)}$" at (9.2, 5.1) in purple, above
write "$0_V$" at (2.55, 1.05) in black, left
write "$\\operatorname{null} T$" at (1.2, 1.55) in teal, above
write "$U$" at (3.7, 4.65) in orange, right
write "$v_0 \\in \\operatorname{null} T$" at (4.3, 0.85) in teal, below
write "$u \\in U$" at (2.85, 3.4) in orange, left
write "$v = u + v_0$" at (4.6, 4.0) in green, above
write "$0_W = T v_0$" at (8.2, 1.35) in black, below
write "$\\operatorname{range} T$" at (10.6, 4.25) in green, right
write "$Tv = Tu$" at (10.2, 3.2) in green, below
```

Notice in the diagram above that any complementary subspace $U \subseteq V$ satisfying $V = \operatorname{null} T \oplus U$ (such as the span of the extended basis vectors $v_1, \dots, v_n$ in [[Proof of the Fundamental Theorem of Linear Maps]]) captures the entirety of $\operatorname{range} T$ without losing injectivity on $U$:
$$
\begin{align}
& \textbf{Proposition: Complementary-Subspace Restriction onto the Range} \\[5mm]
& \quad \text{Suppose } V \text{ is finite-dimensional and } T \in \mathcal{L}(V, W). \text{ Then there exists a subspace } U \text{ of } V \text{ such that} \\[3.5mm]
& \qquad \qquad U \cap \operatorname{null} T = \{0_V\} \qquad \text{and} \qquad \operatorname{range} T = \{Tu : u \in U\}.
\end{align}
$$
(see [[Proof of Complementary-Subspace Restriction onto the Range]])

*Theorem: The Fundamental Theorem of Linear Maps* takes finite-dimensionality of $V$ as a hypothesis and deduces finite-dimensionality of $\operatorname{range} T$. Conversely, knowing that both $\operatorname{null} T$ and $\operatorname{range} T$ are finite-dimensional for even a single linear map $T \in \mathcal{L}(V, W)$ forces the domain $V$ itself to be finite-dimensional:
$$
\begin{gather}
\textbf{Proposition: Finite-Dimensionality Criterion from Null Space and Range} \\[5mm]
\text{Suppose there exists a linear map } T \in \mathcal{L}(V, W) \text{ such that } \operatorname{null} T \text{ and } \operatorname{range} T \\[2mm]
\text{are both finite-dimensional. Then } V \text{ is finite-dimensional.}
\end{gather}
$$
(see [[Proof of Finite-Dimensionality Criterion from Null Space and Range]])

### Dimensional Obstructions and Linear Equation Systems
Combining *Theorem: The Fundamental Theorem of Linear Maps* with *Proposition: Monotonicity of Subspace Dimension* in [[Chapter 3 - Dimension]] (see [[Proof of Monotonicity of Subspace Dimension]]) yields two immediate structural obstructions whenever $\dim V \neq \dim W$. First, a linear map from a higher-dimensional space to a lower-dimensional space cannot reserve enough independent directions in $W$ to separate all inputs in $V$:
$$
\begin{gather}
\textbf{Corollary: Non-Injectivity of Linear Maps to Lower-Dimensional Spaces} \\[5mm]
\text{Suppose } V \text{ and } W \text{ are finite-dimensional vector spaces such that } \dim V > \dim W. \\[2mm]
\text{Then no linear map from } V \text{ to } W \text{ is injective.}
\end{gather}
$$
(see [[Proof of Non-Injectivity of Linear Maps to Lower-Dimensional Spaces]])

>[!example]- Example: Immediate Non-Injectivity Without Calculation
>Define $T \in \mathcal{L}(\mathbb{F}^4, \mathbb{F}^3)$ by:
>$$
>\begin{gather}
>T(z_1, z_2, z_3, z_4) := \big(\sqrt{7}\,z_1 + \pi z_2 + z_4,\; 97z_1 + 3z_2 + 2z_3,\; z_2 + 6z_3 + 7z_4\big) \tag{1}
>\end{gather}
>$$
>Because $\dim \mathbb{F}^4 = 4 > 3 = \dim \mathbb{F}^3$, *Corollary: Non-Injectivity of Linear Maps to Lower-Dimensional Spaces* certifies immediately that $T$ in step 1 is not injective, without solving a single equation.

Dually, a linear map from a lower-dimensional space into a higher-dimensional space lacks enough independent dimensions to cover the entire codomain:
$$
\begin{gather}
\textbf{Corollary: Non-Surjectivity of Linear Maps to Higher-Dimensional Spaces} \\[5mm]
\text{Suppose } V \text{ and } W \text{ are finite-dimensional vector spaces such that } \dim V < \dim W. \\[2mm]
\text{Then no linear map from } V \text{ to } W \text{ is surjective.}
\end{gather}
$$
(see [[Proof of Non-Surjectivity of Linear Maps to Higher-Dimensional Spaces]])

Both dimensional obstructions translate directly into classical theorems on systems of linear equations via the canonical coordinate map of [[Chapter 1 - Vector Space of Linear Maps]]. Fix positive integers $m$ and $n$, together with scalars $A_{j, k} \in \mathbb{F}$ for $j \in \{1, \dots, m\}$ and $k \in \{1, \dots, n\}$, and define $T \in \mathcal{L}(\mathbb{F}^n, \mathbb{F}^m)$ by:
$$
\begin{gather}
T(x_1, \dots, x_n) := \left(\sum_{k=1}^n A_{1, k} x_k,\; \dots,\; \sum_{k=1}^n A_{m, k} x_k\right) \tag{2}
\end{gather}
$$
A *homogeneous* system of $m$ linear equations in $n$ variables $x_1, \dots, x_n$ (meaning every right-hand constant term equals $0$) reads:
$$
\begin{gather}
\sum_{k=1}^n A_{1, k} x_k = 0, \quad \dots, \quad \sum_{k=1}^n A_{m, k} x_k = 0 \tag{3}
\end{gather}
$$
Because step 3 is identical to the single vector equation $T(x_1, \dots, x_n) = 0_{\mathbb{F}^m}$, nonzero solutions to step 3 exist if and only if $\operatorname{null} T \neq \{0_{\mathbb{F}^n}\}$, which by *Theorem: Null-Space Criterion for Injectivity* and *Corollary: Non-Injectivity of Linear Maps to Lower-Dimensional Spaces* is guaranteed whenever $n > m$:
$$
\begin{gather}
\textbf{Corollary: Nontrivial Solutions to Underdetermined Homogeneous Linear Systems} \\[5mm]
\text{A homogeneous system of } m \text{ linear equations in } n \text{ variables with } n > m \\[2mm]
\text{always has nonzero solutions.}
\end{gather}
$$
(see [[Proof of Nontrivial Solutions to Underdetermined Homogeneous Linear Systems]])

Conversely, for prescribed constant terms $c_1, \dots, c_m \in \mathbb{F}$, an *inhomogeneous* system of $m$ linear equations in $n$ variables reads:
$$
\begin{gather}
\sum_{k=1}^n A_{1, k} x_k = c_1, \quad \dots, \quad \sum_{k=1}^n A_{m, k} x_k = c_m \tag{4}
\end{gather}
$$
Because step 4 is identical to $T(x_1, \dots, x_n) = (c_1, \dots, c_m)$ using $T$ from step 2, a choice of $(c_1, \dots, c_m) \in \mathbb{F}^m$ admits no solution if and only if $\operatorname{range} T \neq \mathbb{F}^m$. Whenever $m > n$, *Corollary: Non-Surjectivity of Linear Maps to Higher-Dimensional Spaces* guarantees that $T$ fails to be surjective:
$$
\begin{gather}
\textbf{Corollary: Inconsistency of Overdetermined Inhomogeneous Linear Systems} \\[5mm]
\text{An inhomogeneous system of } m \text{ linear equations in } n \text{ variables with } m > n \\[2mm]
\text{has no solution for some choice of the constant terms.}
\end{gather}
$$
(see [[Proof of Inconsistency of Overdetermined Inhomogeneous Linear Systems]])

>[!info]+ Remark: Dimension-Counting Versus Coordinate Elimination
>Both *Corollary: Nontrivial Solutions to Underdetermined Homogeneous Linear Systems* and *Corollary: Inconsistency of Overdetermined Inhomogeneous Linear Systems* can be proved algorithmically through Gaussian elimination on augmented coordinate arrays. Formulating the systems via the linear map in step 2 derives both results cleanly in two lines from *Theorem: The Fundamental Theorem of Linear Maps* without any coordinate bookkeeping. For instance, any homogeneous system of $4$ linear equations in $5$ variables admits nonzero solutions immediately, while any system of $5$ linear equations in $4$ variables is inconsistent for some choice of right-hand constants.

### Realizability Bounds and Non-Subspace Phenomena
*Corollary: Non-Injectivity of Linear Maps to Lower-Dimensional Spaces* and *Corollary: Non-Surjectivity of Linear Maps to Higher-Dimensional Spaces* establish necessary dimensional conditions for injectivity ($\dim V \le \dim W$) and surjectivity ($\dim V \ge \dim W$). Using *Lemma: The Linear Map Lemma* from [[Chapter 1 - Vector Space of Linear Maps]] to map a basis of $V$ onto a linearly independent list or spanning list in $W$ confirms that these necessary conditions are also sufficient:
$$
\begin{align}
& \textbf{Proposition: Dimensional Criteria for Existence of Injective and Surjective Linear Maps} \\[5mm]
& \quad \text{Suppose } V \text{ and } W \text{ are finite-dimensional vector spaces over } \mathbb{F}. \text{ Then:} \\[3.5mm]
& \qquad \text{1. There exists an injective linear map } T \in \mathcal{L}(V, W) \text{ if and only if } \dim V \le \dim W. \\[2mm]
& \qquad \text{2. There exists a surjective linear map } T \in \mathcal{L}(V, W) \text{ if and only if } \dim V \ge \dim W.
\end{align}
$$
(see [[Proof of Dimensional Criteria for Existence of Injective and Surjective Linear Maps]])

Extending this constructive principle via *Theorem: Extension of a Linearly Independent List to a Basis* in [[Chapter 2 - Bases]] specifies the exact dimensional threshold governing when a prescribed subspace $U \subseteq V$ can serve as $\operatorname{null} T$, and when a prescribed pair $(X, Y)$ can be realized simultaneously as $(\operatorname{null} T, \operatorname{range} T)$:
$$
\begin{align}
& \textbf{Proposition: Realizability of Prescribed Null Spaces and Ranges} \\[5mm]
& \quad \text{1. Suppose } V \text{ and } W \text{ are finite-dimensional and } U \text{ is a subspace of } V. \text{ Then there exists} \\[2mm]
& \qquad T \in \mathcal{L}(V, W) \text{ such that } \operatorname{null} T = U \text{ if and only if } \dim U \ge \dim V - \dim W. \\[3.5mm]
& \quad \text{2. Suppose } V \text{ is finite-dimensional, } X \text{ is a subspace of } V\text{, and } Y \text{ is a finite-dimensional} \\[2mm]
& \qquad \text{subspace of } W. \text{ Then there exists } T \in \mathcal{L}(V, W) \text{ such that } \operatorname{null} T = X \text{ and } \operatorname{range} T = Y \\[2mm]
& \qquad \text{if and only if } \dim X + \dim Y = \dim V.
\end{align}
$$
(see [[Proof of Realizability of Prescribed Null Spaces and Ranges]])

For example, no linear map $T \in \mathcal{L}(\mathbb{F}^5, \mathbb{F}^2)$ can have null space $U := \{(x_1, x_2, x_3, x_4, x_5) \in \mathbb{F}^5 : x_1 = 3x_2 \text{ and } x_3 = x_4 = x_5\}$, because $U = \operatorname{span}((3, 1, 0, 0, 0), (0, 0, 1, 1, 1))$ has $\dim U = 2 < 5 - 2 = \dim \mathbb{F}^5 - \dim \mathbb{F}^2$.

Although $\mathcal{L}(V, W)$ itself is a vector space over $\mathbb{F}$, neither the subset of non-injective maps nor the subset of non-surjective maps inherits closure under addition as soon as the smaller space has dimension at least $2$:
$$
\begin{align}
& \textbf{Proposition: Non-Subspace Property of Non-Injective and Non-Surjective Maps} \\[5mm]
& \quad \text{Suppose } V \text{ and } W \text{ are finite-dimensional vector spaces over } \mathbb{F}. \\[3.5mm]
& \qquad \text{1. If } 2 \le \dim V \le \dim W\text{, then } \{T \in \mathcal{L}(V, W) : T \text{ is not injective}\} \text{ is not a subspace of } \mathcal{L}(V, W). \\[2mm]
& \qquad \text{2. If } \dim V \ge \dim W \ge 2\text{, then } \{T \in \mathcal{L}(V, W) : T \text{ is not surjective}\} \text{ is not a subspace of } \mathcal{L}(V, W).
\end{align}
$$
(see [[Proof of Non-Subspace Property of Non-Injective and Non-Surjective Linear Maps]])

>[!warning]+ Warning: Singular Maps Fail Closure Under Addition
>Two linear maps that individually destroy information (failing injectivity) or fail to cover the codomain (failing surjectivity) can sum to a map that is both injective and surjective. For instance, on $\mathbb{R}^2$, the coordinate projections $P_1(x, y) := (x, 0)$ and $P_2(x, y) := (0, y)$ are neither injective nor surjective, yet their sum $P_1 + P_2 = I_{\mathbb{R}^2}$ is bijective. Likewise, in $\mathcal{L}(\mathbb{R}^5, \mathbb{R}^4)$, the subset $\{T \in \mathcal{L}(\mathbb{R}^5, \mathbb{R}^4) : \dim \operatorname{null} T > 2\}$ fails closure under addition and is not a subspace of $\mathcal{L}(\mathbb{R}^5, \mathbb{R}^4)$.

---
# One-Sided Inverses, Compositions, and Structural Decompositions

### Left and Right Inverses, Preimages, and Composition Inequalities
In [[Chapter 4 - Functions and Cardinality]], bijectivity of a set function was characterized by the existence of a two-sided inverse function. Within finite-dimensional linear maps, injectivity and surjectivity split cleanly into the existence of *linear* left inverses and *linear* right inverses:
$$
\begin{align}
& \textbf{Theorem: Left-Inverse and Right-Inverse Characterizations of Injectivity and Surjectivity} \\[5mm]
& \quad \text{Suppose } W \text{ is finite-dimensional and } T \in \mathcal{L}(V, W). \text{ Then:} \\[3.5mm]
& \qquad \text{1. } T \text{ is injective if and only if there exists } S \in \mathcal{L}(W, V) \text{ such that } ST = I_V. \\[2mm]
& \qquad \text{2. } T \text{ is surjective if and only if there exists } S \in \mathcal{L}(W, V) \text{ such that } TS = I_W.
\end{align}
$$
(see [[Proof of One-Sided Inverse Characterizations of Injectivity and Surjectivity]])

In [[Chapter 4 - Functions and Cardinality]], the *preimage* $T^{-1}(U) := \{v \in V : Tv \in U\}$ was defined for every function $T : V \to W$ and every subset $U \subseteq W$. When $T$ is linear and $U$ is a subspace of $W$, the preimage $T^{-1}(U)$ forms a subspace of $V$ whose dimension generalizes *Theorem: The Fundamental Theorem of Linear Maps* (which corresponds to the special case $U = \{0_W\}$):
$$
\begin{align}
& \textbf{Proposition: Preimage Subspace and Dimension Formula} \\[5mm]
& \quad \text{Suppose } V \text{ is finite-dimensional, } T \in \mathcal{L}(V, W)\text{, and } U \text{ is a subspace of } W. \text{ Then the preimage} \\[3.5mm]
& \qquad \qquad T^{-1}(U) := \{v \in V : Tv \in U\} \\[3.5mm]
& \quad \text{is a subspace of } V\text{, and} \\[3.5mm]
& \qquad \qquad \dim T^{-1}(U) = \dim \operatorname{null} T + \dim(U \cap \operatorname{range} T).
\end{align}
$$
(see [[Proof of Preimage Subspace and Dimension Formula]])

Applying *Proposition: Preimage Subspace and Dimension Formula* to the composite map $ST$ with $U = \operatorname{null} S$ (since $v \in \operatorname{null}(ST) \iff Tv \in \operatorname{null} S$) bounds the nullity of a composition by the sum of the factor nullities, while the rank of a composition cannot exceed the rank of either factor:
$$
\begin{align}
& \textbf{Proposition: Nullity and Rank Inequalities for Compositions} \\[5mm]
& \quad \text{Suppose } U \text{ and } V \text{ are finite-dimensional vector spaces, } T \in \mathcal{L}(U, V)\text{, and } S \in \mathcal{L}(V, W). \text{ Then:} \\[3.5mm]
& \qquad \text{1. } \dim \operatorname{null}(ST) \le \dim \operatorname{null} S + \dim \operatorname{null} T. \\[2mm]
& \qquad \text{2. } \dim \operatorname{range}(ST) \le \min\{\dim \operatorname{range} S,\; \dim \operatorname{range} T\}.
\end{align}
$$
(see [[Proof of Nullity and Rank Inequalities for Compositions]])

Comparing two linear maps $S, T \in \mathcal{L}(V, W)$ sharing the same domain and codomain reveals a striking duality between subspace inclusions and one-sided operator factorizations:
$$
\begin{align}
& \textbf{Theorem: Factorization Criteria via Null-Space and Range Inclusions} \\[5mm]
& \quad \text{Let } S, T \in \mathcal{L}(V, W). \\[3.5mm]
& \qquad \text{1. If } W \text{ is finite-dimensional, then } \operatorname{null} S \subseteq \operatorname{null} T \text{ if and only if there exists } E \in \mathcal{L}(W) \text{ such that } T = ES. \\[2mm]
& \qquad \text{2. If } V \text{ is finite-dimensional, then } \operatorname{range} S \subseteq \operatorname{range} T \text{ if and only if there exists } E \in \mathcal{L}(V) \text{ such that } S = TE.
\end{align}
$$
(see [[Proof of Factorization Criteria via Null-Space and Range Inclusions]])

>[!question]+ Application: Signal Recovery, Bottlenecks, and Observer Factorization
>Together, *Theorem: Left-Inverse and Right-Inverse Characterizations of Injectivity and Surjectivity*, *Proposition: Nullity and Rank Inequalities for Compositions*, and *Theorem: Factorization Criteria via Null-Space and Range Inclusions* govern linear signal pipelines:
>1. **Lossless Decoding vs. Target Realization:** An encoder $T \in \mathcal{L}(V, W)$ admits a linear decoder $S \in \mathcal{L}(W, V)$ recovering every input ($ST = I_V$) precisely when $T$ is injective; a plant actuator $T$ admits a linear feedforward pre-compensator achieving any desired target output ($TS = I_W$) precisely when $T$ is surjective.
>2. **Information Bottlenecks:** In a two-stage cascade $ST$, item 2 of *Proposition: Nullity and Rank Inequalities for Compositions* states that no downstream stage $S$ can recover dimensions already lost by $T$, nor can $T$ force more independent outputs through $S$ than $\dim \operatorname{range} S$ permits.
>3. **Measurement Reconstruction:** Item 1 of *Theorem: Factorization Criteria via Null-Space and Range Inclusions* certifies that a target observable $Tv$ can be reconstructed linearly from an existing sensor array $Sv$ via $T = ES$ if and only if every state invisible to $S$ is also invisible to $T$ ($\operatorname{null} S \subseteq \operatorname{null} T$).

### Idempotents, Hyperplane Functionals, and Operator Algebras
An operator $P \in \mathcal{L}(V)$ satisfying $P^2 = P$ (where $P^2 := PP$) is called *idempotent* (or a *projection*): applying $P$ twice produces the same vector as applying $P$ once. Every idempotent operator splits the entire space $V$ into a direct sum of its annihilated vectors and its fixed-image vectors:
$$
\begin{gather}
\textbf{Proposition: Direct-Sum Decomposition Induced by Idempotent Operators} \\[5mm]
\text{Suppose } P \in \mathcal{L}(V) \text{ satisfies } P^2 = P. \text{ Then } V = \operatorname{null} P \oplus \operatorname{range} P.
\end{gather}
$$
(see [[Proof of Direct-Sum Decomposition Induced by Idempotent Operators]])

>[!danger]+ Intuition: Projections Splitting a Space into Annihilated and Fixed States
>When $P^2 = P$, every vector $w = Pv \in \operatorname{range} P$ satisfies $Pw = P^2 v = Pv = w$: on $\operatorname{range} P$, the operator $P$ acts as the identity. Meanwhile, every arbitrary $v \in V$ writes automatically as $v = (v - Pv) + Pv$, where $P(v - Pv) = Pv - P^2 v = 0_V$ places $v - Pv \in \operatorname{null} P$ and $Pv \in \operatorname{range} P$. If a vector $u$ belongs to both $\operatorname{null} P$ and $\operatorname{range} P$, then being in $\operatorname{range} P$ forces $Pu = u$ while being in $\operatorname{null} P$ forces $Pu = 0_V$, collapsing $u = 0_V$ and confirming the direct sum by *Theorem: Intersection Criterion for Direct Sums of Two Subspaces* in [[Chapter 3 - Subspaces, Sums, and Direct Sums]].

```easy-tikz
title $\text{Direct-Sum Decomposition } V = \operatorname{null} P \oplus \operatorname{range} P \text{ for } P^2 = P$
xlabel $x_1$
ylabel $x_2$
show x from -1.4 to 5.4 and y from -1.2 to 4.2
axes in the middle
equal scale
size 12 x 8
draw a line from (-1.2, -0.4) to (5.1, 1.7) in teal, very thick
draw a line from (-0.6, -1.0) to (2.4, 4.0) in orange, very thick
draw a segment from (3.0, 1.0) to (4.2, 3.0), in orange, dashed
draw a segment from (1.2, 2.0) to (4.2, 3.0), in teal, dashed
draw an arrow from (0.0, 0.0) to (3.0, 1.0) in teal, very thick
draw an arrow from (0.0, 0.0) to (1.2, 2.0) in orange, very thick
draw an arrow from (0.0, 0.0) to (4.2, 3.0) in green, very thick
draw an arrow from (4.2, 3.0) to (3.1, 1.15) in purple, thick, dashed
mark (0.0, 0.0), in black, small
mark (3.0, 1.0), in teal, large
mark (1.2, 2.0), in orange, large
mark (4.2, 3.0), in green, large
write "$\\operatorname{range} P$" at (4.8, 1.95) in teal, above
write "$\\operatorname{null} P$" at (2.25, 3.8) in orange, left
write "$Pv$" at (2.8, 0.72) in teal, below
write "$v - Pv$" at (0.85, 2.15) in orange, left
write "$v = (v - Pv) + Pv$" at (4.25, 3.15) in green, above
write "$P$" at (3.9, 1.85) in purple, right
```

A linear map $\varphi \in \mathcal{L}(V, \mathbb{F})$ taking values in the one-dimensional scalar field $\mathbb{F}$ is called a *linear functional* on $V$. Whenever $\varphi$ is nonzero, its range equals $\mathbb{F}$ (of dimension $1$), so choosing any single vector $u \in V$ outside $\operatorname{null} \varphi$ splits $V$ into $\operatorname{null} \varphi$ plus a one-dimensional complement, even without assuming $V$ is finite-dimensional:
$$
\begin{gather}
\textbf{Proposition: Codimension-One Decomposition for Nonzero Linear Functionals} \\[5mm]
\text{Suppose } \varphi \in \mathcal{L}(V, \mathbb{F}) \text{ with } \varphi \neq 0_{\mathcal{L}(V, \mathbb{F})}\text{, and suppose } u \in V \setminus \operatorname{null} \varphi. \\[2mm]
\text{Then } V = \operatorname{null} \varphi \oplus \{au : a \in \mathbb{F}\}.
\end{gather}
$$
(see [[Proof of Codimension-One Decomposition for Nonzero Linear Functionals]])

In [[Chapter 1 - Vector Space of Linear Maps]], *Theorem: Simplicity of the Operator Algebra $\mathcal{L}(V)$* (see [[Proof of Simplicity of the Operator Algebra]]) established that for finite-dimensional $V$, $\mathcal{L}(V)$ admits no two-sided ideals other than $\{0_{\mathcal{L}(V)}\}$ and $\mathcal{L}(V)$. When $\dim V > 1$, this algebraic simplicity immediately forces any multiplicative linear functional on $\mathcal{L}(V)$ to vanish identically, because $\operatorname{null} \varphi$ forms a two-sided ideal of $\mathcal{L}(V)$:
$$
\begin{align}
& \textbf{Proposition: Nonexistence of Nontrivial Multiplicative Linear Functionals on } \mathcal{L}(V) \\[5mm]
& \quad \text{Suppose } V \text{ is finite-dimensional with } \dim V > 1\text{, and suppose } \varphi \in \mathcal{L}(\mathcal{L}(V), \mathbb{F}) \text{ satisfies} \\[3.5mm]
& \qquad \qquad \varphi(ST) = \varphi(S)\varphi(T) \quad \text{for all } S, T \in \mathcal{L}(V). \\[3.5mm]
& \quad \text{Then } \varphi = 0_{\mathcal{L}(\mathcal{L}(V), \mathbb{F})}.
\end{align}
$$
(see [[Proof of Nonexistence of Nontrivial Multiplicative Linear Functionals on Operator Spaces]])

---
# Complexification of Real Linear Maps

### Lifting Real Linear Maps to Complexified Spaces
In [[Chapter 2 - Axiomatic Vector Spaces and Elementary Properties]], *Definition: Complexification of a Real Vector Space* embedded every real vector space $V$ into the complex vector space $V_{\mathbb{C}}$ consisting of formal sums $u + iv$ ($u, v \in V$) under componentwise addition and complex scalar multiplication $(a + bi)(u + iv) := (au - bv) + i(av + bu)$ (see [[Proof of Complex Vector Space Structure of Complexification]]). Extending a real linear map $T \in \mathcal{L}(V, W)$ separately to the real and imaginary components lifts $T$ canonically to a mapping between $V_{\mathbb{C}}$ and $W_{\mathbb{C}}$:
$$
\begin{align}
& \textbf{Definition: Complexification of a Real Linear Map} \\[5mm]
& \quad \text{Suppose } V \text{ and } W \text{ are real vector spaces and } T \in \mathcal{L}(V, W). \text{ The \textit{complexification} of } T\text{,} \\[2mm]
& \quad \text{denoted } T_{\mathbb{C}} : V_{\mathbb{C}} \to W_{\mathbb{C}}\text{, is defined for all } u, v \in V \text{ by:} \\[3.5mm]
& \qquad \qquad T_{\mathbb{C}}(u + iv) := Tu + iTv
\end{align}
$$

Acting entrywise across the real and imaginary parts preserves complex linearity without introducing cross-channel distortion, and faithfully mirrors both injectivity and surjectivity of the underlying real map $T$:
$$
\begin{align}
& \textbf{Proposition: Linearity, Injectivity, and Surjectivity under Complexification} \\[5mm]
& \quad \text{Suppose } V \text{ and } W \text{ are real vector spaces, } T \in \mathcal{L}(V, W)\text{, and } T_{\mathbb{C}} : V_{\mathbb{C}} \to W_{\mathbb{C}} \text{ is the} \\[2mm]
& \quad \text{complexification of } T. \text{ Then:} \\[3.5mm]
& \qquad \text{1. } T_{\mathbb{C}} \in \mathcal{L}(V_{\mathbb{C}}, W_{\mathbb{C}})\text{ (that is, } T_{\mathbb{C}} \text{ is a complex linear map).} \\[2mm]
& \qquad \text{2. } T_{\mathbb{C}} \text{ is injective if and only if } T \text{ is injective.} \\[2mm]
& \qquad \text{3. } \operatorname{range} T_{\mathbb{C}} = W_{\mathbb{C}} \text{ if and only if } \operatorname{range} T = W.
\end{align}
$$
(see [[Proof of Preservation of Linearity Injectivity and Surjectivity under Complexification]])

>[!danger]+ Intuition: Channel-by-Channel Action on Quadrature Pairs
>Viewing $u + iv \in V_{\mathbb{C}}$ as a two-channel quadrature pair $(u, v)$, the complexified map $T_{\mathbb{C}}$ simply applies $T$ independently to the real channel $u$ and the imaginary channel $v$. Because the two channels separate uniquely, $T_{\mathbb{C}}(u + iv) = 0_{W_{\mathbb{C}}}$ holds if and only if $Tu = 0_W$ and $Tv = 0_W$ simultaneously—forcing $\operatorname{null} T_{\mathbb{C}} = \{u + iv : u, v \in \operatorname{null} T\}$. Likewise, hitting $w_1 + iw_2 \in W_{\mathbb{C}}$ amounts to hitting $w_1$ and $w_2$ independently in $W$. Consequently, complexifying a real linear map neither creates spurious annihilated modes nor blocks reachable states.

---
# Applied Examples

>[!example]- Example: Static Equilibrium Operator of a Pin-Jointed Planar Truss (Structural Civil Engineering)
>
>**Premise:**
>Consider a planar rectangular steel truss bay anchored to rigid foundation pins at $P_1 = (0, 0)$ and $P_2 = (1, 0)$, with two free upper pin joints at $A = (0, 1)$ and $B = (1, 1)$ connected by five axial members: vertical column $1$ ($P_1$–$A$), vertical column $2$ ($P_2$–$B$), horizontal chord $3$ ($A$–$B$), ascending diagonal $4$ ($P_1$–$B$), and descending diagonal $5$ ($P_2$–$A$). Parameterizing internal member tensions by force densities $q = (q_1, q_2, q_3, q_4, q_5) \in \mathbb{R}^5$ (axial force divided by member length) and external nodal loads at the free joints by $p = (p_{Ax}, p_{Ay}, p_{Bx}, p_{By}) \in \mathbb{R}^4$ defines the static equilibrium operator $T \in \mathcal{L}(\mathbb{R}^5, \mathbb{R}^4)$:
>$$
>\begin{gather}
>T(q_1, q_2, q_3, q_4, q_5) := \big(-q_3 - q_5,\;\; q_1 + q_5,\;\; q_3 + q_4,\;\; q_2 + q_4\big) \tag{5}
>\end{gather}
>$$
>
>**Problem Statement:**
>1. Compute $\operatorname{null} T$ from step 5, identify a basis for the space of self-stress states (internal force patterns balancing zero external load), and apply *Corollary: Non-Injectivity of Linear Maps to Lower-Dimensional Spaces* and *Theorem: Null-Space Criterion for Injectivity* to explain why $T$ cannot be injective.
>2. Prove that $\operatorname{range} T = \mathbb{R}^4$ via *Theorem: The Fundamental Theorem of Linear Maps*, construct an explicit complementary subspace $U \subseteq \mathbb{R}^5$ satisfying $U \cap \operatorname{null} T = \{0_{\mathbb{R}^5}\}$ and $\operatorname{range} T = \{Tu : u \in U\}$ as guaranteed by *Proposition: Complementary-Subspace Restriction onto the Range*, and construct a linear right inverse $S \in \mathcal{L}(\mathbb{R}^4, \mathbb{R}^5)$ satisfying $TS = I_{\mathbb{R}^4}$ in accordance with *Theorem: Left-Inverse and Right-Inverse Characterizations of Injectivity and Surjectivity*.
>
>**Solution:**
>
>**Step 1: Self-Stress States in $\operatorname{null} T$ and Non-Injectivity:**
>Setting $T(q_1, q_2, q_3, q_4, q_5) = (0, 0, 0, 0)$ in step 5 produces four homogeneous linear equations:
>$$
>\begin{gather}
>-q_3 - q_5 = 0, \qquad q_1 + q_5 = 0, \qquad q_3 + q_4 = 0, \qquad q_2 + q_4 = 0 \tag{6}
>\end{gather}
>$$
>Expressing every variable in step 6 in terms of $q_5$ yields $q_3 = -q_5$, $q_1 = -q_5$, $q_4 = -q_3 = q_5$, and $q_2 = -q_4 = -q_5$. Thus:
>$$
>\begin{gather}
>\operatorname{null} T = \big\{t(-1, -1, -1, 1, 1) : t \in \mathbb{R}\big\} = \operatorname{span}\big((-1, -1, -1, 1, 1)\big) \tag{7}
>\end{gather}
>$$
>Because $(-1, -1, -1, 1, 1) \neq 0_{\mathbb{R}^5}$, it forms a basis of $\operatorname{null} T$, giving $\dim \operatorname{null} T = 1$. Physically, tightening both cross-diagonals in tension ($+t$) induces equal compression ($-t$) in the two columns and top chord without exerting any net force on joints $A$ or $B$. Because $\dim \mathbb{R}^5 = 5 > 4 = \dim \mathbb{R}^4$, *Corollary: Non-Injectivity of Linear Maps to Lower-Dimensional Spaces* already guaranteed $T$ could not be injective, and step 7 exhibits the exact nonzero null-space obstruction ruled out by *Theorem: Null-Space Criterion for Injectivity*.
>
>**Step 2: Rank-Nullity Balance, Complementary Restriction, and Right Inverse $S$:**
>By *Theorem: The Fundamental Theorem of Linear Maps* and step 7:
>$$
>\begin{gather}
>\dim \operatorname{range} T = \dim \mathbb{R}^5 - \dim \operatorname{null} T = 5 - 1 = 4 = \dim \mathbb{R}^4 \tag{8}
>\end{gather}
>$$
>By *Corollary: Subspace of Full Dimension Equals the Ambient Space* in [[Chapter 3 - Dimension]], step 8 forces $\operatorname{range} T = \mathbb{R}^4$, proving that $T$ is surjective: every external load $p \in \mathbb{R}^4$ can be equilibrated by the five-bar truss.
>
>To isolate a complementary subspace $U \subseteq \mathbb{R}^5$ as in *Proposition: Complementary-Subspace Restriction onto the Range*, set:
>$$
>\begin{gather}
>U := \big\{(q_1, q_2, q_3, q_4, 0) : q_1, q_2, q_3, q_4 \in \mathbb{R}\big\} \tag{9}
>\end{gather}
>$$
>Removing bar $5$ ($q_5 = 0$) leaves $U \cap \operatorname{null} T = \{0_{\mathbb{R}^5}\}$, because any vector $t(-1, -1, -1, 1, 1) \in U$ from step 7 must satisfy $t = 0$. Moreover, for any load $p = (p_1, p_2, p_3, p_4) \in \mathbb{R}^4$, solving $T(q_1, q_2, q_3, q_4, 0) = (p_1, p_2, p_3, p_4)$ in step 5 yields $-q_3 = p_1$, $q_1 = p_2$, $q_3 + q_4 = p_3$, and $q_2 + q_4 = p_4$, which determines unique force densities inside $U$:
>$$
>\begin{gather}
>S(p_1, p_2, p_3, p_4) := \big(p_2,\;\; p_4 - p_3 - p_1,\;\; -p_1,\;\; p_3 + p_1,\;\; 0\big) \tag{10}
>\end{gather}
>$$
>The map $S \in \mathcal{L}(\mathbb{R}^4, \mathbb{R}^5)$ in step 10 is linear and satisfies:
>$$
>\begin{gather}
>(TS)(p_1, p_2, p_3, p_4) = \big(-(-p_1) - 0,\;\; p_2 + 0,\;\; (-p_1) + (p_3 + p_1),\;\; (p_4 - p_3 - p_1) + (p_3 + p_1)\big) = (p_1, p_2, p_3, p_4) \tag{11}
>\end{gather}
>$$
>Step 11 verifies both that $\operatorname{range} T = \{Tu : u \in U\}$ for $U$ in step 9 and that $TS = I_{\mathbb{R}^4}$, exhibiting the linear right inverse guaranteed by *Theorem: Left-Inverse and Right-Inverse Characterizations of Injectivity and Surjectivity*.
>
>---

>[!example]- Example: Metabolic Flux Network Stoichiometry Map (Biochemistry / Systems Biology)
>
>**Premise:**
>An intracellular metabolic subnetwork tracks four internal metabolites $(M_1, M_2, M_3, M_4)$ linked by five enzymatic reaction channels with steady flux vector $v = (v_1, v_2, v_3, v_4, v_5) \in \mathbb{R}^5$:
>- Channel 1: $M_1 \to M_2$ (rate $v_1$)
>- Channel 2: $M_2 \to M_3$ (rate $v_2$)
>- Channel 3: $M_3 \to M_1$ (rate $v_3$)
>- Channel 4: $M_2 \to M_4$ (rate $v_4$)
>- Channel 5: $M_4 \to M_3$ (rate $v_5$)
>
>The stoichiometric rate map $N \in \mathcal{L}(\mathbb{R}^5, \mathbb{R}^4)$ sending reaction fluxes $v$ to metabolite accumulation rates $r = (r_1, r_2, r_3, r_4) \in \mathbb{R}^4$ is:
>$$
>\begin{gather}
>N(v_1, v_2, v_3, v_4, v_5) := \big(-v_1 + v_3,\;\; v_1 - v_2 - v_4,\;\; v_2 - v_3 + v_5,\;\; v_4 - v_5\big) \tag{12}
>\end{gather}
>$$
>
>**Problem Statement:**
>1. Compute a basis of the steady-state flux subspace $\operatorname{null} N$ (where all metabolite concentrations remain constant, $N(v) = 0_{\mathbb{R}^4}$), and determine $\dim \operatorname{null} N$.
>2. Use *Theorem: The Fundamental Theorem of Linear Maps* and *Corollary: Subspace of Full Dimension Equals the Ambient Space* in [[Chapter 3 - Dimension]] to prove that the reachable accumulation space $\operatorname{range} N$ equals the total-mass conservation hyperplane $H := \{(r_1, r_2, r_3, r_4) \in \mathbb{R}^4 : r_1 + r_2 + r_3 + r_4 = 0\}$.
>3. Consider the partial-homeostasis constraint subspace $U := \{(r_1, r_2, r_3, r_4) \in \mathbb{R}^4 : r_1 = 0 \text{ and } r_4 = 0\}$ (metabolites $M_1$ and $M_4$ held steady while $M_2$ and $M_3$ may drift). Apply *Proposition: Preimage Subspace and Dimension Formula* to compute $\dim N^{-1}(U)$ and exhibit a basis of $N^{-1}(U)$.
>
>**Solution:**
>
>**Step 1: Basis and Dimension of the Steady-State Flux Space $\operatorname{null} N$:**
>Setting $N(v) = (0, 0, 0, 0)$ in step 12 enforces:
>$$
>\begin{gather}
>-v_1 + v_3 = 0, \qquad v_1 - v_2 - v_4 = 0, \qquad v_2 - v_3 + v_5 = 0, \qquad v_4 - v_5 = 0 \tag{13}
>\end{gather}
>$$
>From step 13, $v_3 = v_1$, $v_5 = v_4$, and $v_2 = v_1 - v_4$; substituting these into the third equation gives $(v_1 - v_4) - v_1 + v_4 = 0$, which holds identically. Every steady-state flux therefore decomposes as:
>$$
>\begin{gather}
>v = (v_1,\; v_1 - v_4,\; v_1,\; v_4,\; v_4) = v_1(1, 1, 1, 0, 0) + v_4(0, -1, 0, 1, 1) \tag{14}
>\end{gather}
>$$
>Define $c_1 := (1, 1, 1, 0, 0)$ (representing the primary futile cycle $M_1 \to M_2 \to M_3 \to M_1$) and $c_2 := (0, -1, 0, 1, 1)$ (representing the bypass loop $M_2 \to M_4 \to M_3 \to M_2$). Step 14 shows that $c_1, c_2$ spans $\operatorname{null} N$, and setting $a_1 c_1 + a_2 c_2 = (a_1, a_1 - a_2, a_1, a_2, a_2) = 0_{\mathbb{R}^5}$ forces $a_1 = a_2 = 0$. Hence $c_1, c_2$ is a basis of $\operatorname{null} N$, giving $\dim \operatorname{null} N = 2$.
>
>**Step 2: Exact Identification of $\operatorname{range} N$ via Rank-Nullity:**
>Adding all four coordinates of $N(v)$ in step 12 gives:
>$$
>\begin{gather}
>(-v_1 + v_3) + (v_1 - v_2 - v_4) + (v_2 - v_3 + v_5) + (v_4 - v_5) = 0 \tag{15}
>\end{gather}
>$$
>Step 15 shows that $\operatorname{range} N \subseteq H := \{(r_1, r_2, r_3, r_4) \in \mathbb{R}^4 : r_1 + r_2 + r_3 + r_4 = 0\}$. Because every element of $H$ has the form $(-r_2 - r_3 - r_4, r_2, r_3, r_4) = r_2(-1, 1, 0, 0) + r_3(-1, 0, 1, 0) + r_4(-1, 0, 0, 1)$ and these three vectors are linearly independent (looking at coordinates $2, 3, 4$), $\dim H = 3$. By *Theorem: The Fundamental Theorem of Linear Maps* and step 14:
>$$
>\begin{gather}
>\dim \operatorname{range} N = \dim \mathbb{R}^5 - \dim \operatorname{null} N = 5 - 2 = 3 = \dim H \tag{16}
>\end{gather}
>$$
>Since $\operatorname{range} N$ is a subspace of $H$ with $\dim \operatorname{range} N = \dim H$ in step 16, *Corollary: Subspace of Full Dimension Equals the Ambient Space* guarantees $\operatorname{range} N = H$.
>
>**Step 3: Preimage Subspace $N^{-1}(U)$ for Partial Homeostasis:**
>By *Proposition: Preimage Subspace and Dimension Formula*, $N^{-1}(U) = \{v \in \mathbb{R}^5 : Nv \in U\}$ is a subspace of $\mathbb{R}^5$ with:
>$$
>\begin{gather}
>\dim N^{-1}(U) = \dim \operatorname{null} N + \dim(U \cap \operatorname{range} N) \tag{17}
>\end{gather}
>$$
>Using step 16 ($\operatorname{range} N = H$), the intersection $U \cap \operatorname{range} N$ consists of all $(r_1, r_2, r_3, r_4) \in \mathbb{R}^4$ satisfying $r_1 = 0$, $r_4 = 0$, and $r_1 + r_2 + r_3 + r_4 = 0$, leaving $r_2 + r_3 = 0$:
>$$
>\begin{gather}
>U \cap \operatorname{range} N = \big\{(0, r_2, -r_2, 0) : r_2 \in \mathbb{R}\big\} = \operatorname{span}\big((0, 1, -1, 0)\big) \tag{18}
>\end{gather}
>$$
>From step 18, $\dim(U \cap \operatorname{range} N) = 1$, so step 17 yields $\dim N^{-1}(U) = 2 + 1 = 3$. Direct inspection of step 12 confirms that $Nv \in U$ holds if and only if $v_3 = v_1$ and $v_5 = v_4$, leaving $v_1, v_2, v_4$ independent:
>$$
>\begin{gather}
>v = v_1(1, 0, 1, 0, 0) + v_2(0, 1, 0, 0, 0) + v_4(0, 0, 0, 1, 1) \tag{19}
>\end{gather}
>$$
>Reading coordinates $1, 2, 4$ in step 19 verifies linear independence of the three generators $(1, 0, 1, 0, 0)$, $(0, 1, 0, 0, 0)$, and $(0, 0, 0, 1, 1)$, forming a basis of $N^{-1}(U)$ of exact length $3$.
>
>---

>[!example]- Example: Discrete Finite-Frame Convolution and Downsampling Operator (Acoustics / Signal Processing)
>
>**Premise:**
>In digital audio decimation, a six-sample acoustic frame $x = (x_1, x_2, x_3, x_4, x_5, x_6) \in \mathbb{R}^6$ passes sequentially through a valid-mode three-tap finite-impulse-response anti-aliasing filter $T \in \mathcal{L}(\mathbb{R}^6, \mathbb{R}^4)$ and a factor-$2$ even-sample downsampler $S \in \mathcal{L}(\mathbb{R}^4, \mathbb{R}^2)$ defined by:
>$$
>\begin{align}
>T(x_1, x_2, x_3, x_4, x_5, x_6) &:= \big(x_1 + 2x_2 + x_3,\;\; x_2 + 2x_3 + x_4,\;\; x_3 + 2x_4 + x_5,\;\; x_4 + 2x_5 + x_6\big) \\[2mm]
>S(y_1, y_2, y_3, y_4) &:= (y_2, y_4) \tag{20}
>\end{align}
>$$
>
>**Problem Statement:**
>1. Compute $\operatorname{null} T$, determine $\dim \operatorname{null} T$, and apply *Theorem: The Fundamental Theorem of Linear Maps* to prove that $T$ is surjective onto $\mathbb{R}^4$ while failing injectivity (identifying the annihilated acoustic oscillation modes).
>2. Compute the composite decimation operator $ST \in \mathcal{L}(\mathbb{R}^6, \mathbb{R}^2)$, determine $\dim \operatorname{null}(ST)$ and $\dim \operatorname{range}(ST)$, and verify both inequalities of *Proposition: Nullity and Rank Inequalities for Compositions* explicitly.
>
>**Solution:**
>
>**Step 1: Null Space, Rank, and Surjectivity of the Filter $T$:**
>Setting $T(x) = (0, 0, 0, 0)$ in step 20 yields the recurrence $x_{k+2} = -2x_{k+1} - x_k$ for $k = 1, 2, 3, 4$. Solving sequentially in terms of the initial pair $(x_1, x_2)$ gives:
>$$
>\begin{align}
>x_3 &= -x_1 - 2x_2, \qquad & x_4 &= -x_2 - 2(-x_1 - 2x_2) = 2x_1 + 3x_2, \\[2mm]
>x_5 &= -(-x_1 - 2x_2) - 2(2x_1 + 3x_2) = -3x_1 - 4x_2, \qquad & x_6 &= -(2x_1 + 3x_2) - 2(-3x_1 - 4x_2) = 4x_1 + 5x_2 \tag{21}
>\end{align}
>$$
>Hence every $x \in \operatorname{null} T$ expands as $x_1 w_1 + x_2 w_2$, where:
>$$
>\begin{gather}
>w_1 := (1, 0, -1, 2, -3, 4), \qquad w_2 := (0, 1, -2, 3, -4, 5) \tag{22}
>\end{gather}
>$$
>Direct substitution into step 20 confirms $Tw_1 = Tw_2 = (0, 0, 0, 0)$, and reading the first two coordinates of $a_1 w_1 + a_2 w_2 = (a_1, a_2, \dots)$ proves that $w_1, w_2$ is linearly independent. Thus $w_1, w_2$ in step 22 is a basis of $\operatorname{null} T$, giving $\dim \operatorname{null} T = 2$. In particular, $w_2 - w_1 = (-1, 1, -1, 1, -1, 1) \in \operatorname{null} T$ is a purely alternating Nyquist-frequency oscillation completely rejected by the $(1, 2, 1)$ filter, confirming non-injectivity by *Theorem: Null-Space Criterion for Injectivity* (and *Corollary: Non-Injectivity of Linear Maps to Lower-Dimensional Spaces*). Applying *Theorem: The Fundamental Theorem of Linear Maps* gives:
>$$
>\begin{gather}
>\dim \operatorname{range} T = \dim \mathbb{R}^6 - \dim \operatorname{null} T = 6 - 2 = 4 = \dim \mathbb{R}^4 \tag{23}
>\end{gather}
>$$
>By *Corollary: Subspace of Full Dimension Equals the Ambient Space* in [[Chapter 3 - Dimension]], step 23 proves $\operatorname{range} T = \mathbb{R}^4$, so $T$ is surjective.
>
>**Step 2: Composite Decimation $ST$ and Nullity-Rank Composition Inequalities:**
>Composing $S$ and $T$ from step 20 yields:
>$$
>\begin{gather}
>(ST)(x_1, x_2, x_3, x_4, x_5, x_6) = \big(x_2 + 2x_3 + x_4,\;\; x_4 + 2x_5 + x_6\big) \tag{24}
>\end{gather}
>$$
>For $S$, setting $S(y_1, y_2, y_3, y_4) = (y_2, y_4) = (0, 0)$ yields $\operatorname{null} S = \operatorname{span}((1, 0, 0, 0), (0, 0, 1, 0))$, so $\dim \operatorname{null} S = 2$ and $\dim \operatorname{range} S = 4 - 2 = 2$. For $ST$ in step 24, setting $(ST)(x) = (0, 0)$ gives $x_4 = -x_2 - 2x_3$ and $x_6 = -x_4 - 2x_5 = x_2 + 2x_3 - 2x_5$, leaving $(x_1, x_2, x_3, x_5) \in \mathbb{R}^4$ free:
>$$
>\begin{gather}
>x = x_1(1, 0, 0, 0, 0, 0) + x_2(0, 1, 0, -1, 0, 1) + x_3(0, 0, 1, -2, 0, 2) + x_5(0, 0, 0, 0, 1, -2) \tag{25}
>\end{gather}
>$$
>Inspecting coordinates $1, 2, 3, 5$ in step 25 verifies linear independence of the four generators, so $\dim \operatorname{null}(ST) = 4$. By *Theorem: The Fundamental Theorem of Linear Maps*, $\dim \operatorname{range}(ST) = 6 - 4 = 2$. Substituting these dimensions confirms both inequalities of *Proposition: Nullity and Rank Inequalities for Compositions*:
>$$
>\begin{gather}
>\dim \operatorname{null}(ST) = 4 \le 2 + 2 = \dim \operatorname{null} S + \dim \operatorname{null} T, \qquad \dim \operatorname{range}(ST) = 2 \le \min\{2, 4\} = \min\{\dim \operatorname{range} S,\; \dim \operatorname{range} T\} \tag{26}
>\end{gather}
>$$
>Step 26 illustrates exact saturation of both bounds: downsampling strips away two additional degrees of freedom from the four-dimensional output of $T$, enlarging the nullity from $2$ to $4$ and compressing the output dimension from $4$ to $2$.
>
>---

>[!example]- Example: Two-Step Reachability Map and Factorization in a Triple Integrator (Control Systems Engineering)
>
>**Premise:**
>A discrete-time triple-integrator positioning system tracks position, velocity, and acceleration $x[k] = (x_1[k], x_2[k], x_3[k]) \in \mathbb{R}^3$ from rest $x[0] = (0, 0, 0)$ under scalar jerk commands $u[k] \in \mathbb{R}$ via $x[k+1] = A x[k] + B u[k]$, where $A(x_1, x_2, x_3) := (x_1 + x_2, x_2 + x_3, x_3)$ and $B u := (0, 0, u)$. Over a two-step control horizon ($m = 2 < 3 = n$), the command sequence $u = (u_0, u_1) \in \mathbb{R}^2$ produces $x[1] = (0, 0, u_0)$ and terminal state $x[2] = R_2(u_0, u_1)$, defining the two-step reachability map $R_2 \in \mathcal{L}(\mathbb{R}^2, \mathbb{R}^3)$ alongside a modified target-profile map $Q \in \mathcal{L}(\mathbb{R}^2, \mathbb{R}^3)$:
>$$
>\begin{gather}
>R_2(u_0, u_1) := (0,\; u_0,\; u_0 + u_1), \qquad Q(u_0, u_1) := (0,\; 2u_0,\; u_0 - u_1) \tag{27}
>\end{gather}
>$$
>
>**Problem Statement:**
>1. Apply *Corollary: Non-Surjectivity of Linear Maps to Higher-Dimensional Spaces* to prove that $R_2$ in step 27 cannot reach arbitrary states in $\mathbb{R}^3$, and use *Theorem: Left-Inverse and Right-Inverse Characterizations of Injectivity and Surjectivity* to explain why $R_2$ admits no right inverse $S' \in \mathcal{L}(\mathbb{R}^3, \mathbb{R}^2)$ satisfying $R_2 S' = I_{\mathbb{R}^3}$.
>2. Prove that $R_2$ is injective via *Theorem: Null-Space Criterion for Injectivity*, and construct a parametric family of linear left inverses $S_\alpha \in \mathcal{L}(\mathbb{R}^3, \mathbb{R}^2)$ ($\alpha \in \mathbb{R}$) satisfying $S_\alpha R_2 = I_{\mathbb{R}^2}$.
>3. Verify both $\operatorname{range} Q \subseteq \operatorname{range} R_2$ and $\operatorname{null} R_2 \subseteq \operatorname{null} Q$ for the maps in step 27, and exhibit explicit factoring operators $E_R \in \mathcal{L}(\mathbb{R}^2)$ and $E_L \in \mathcal{L}(\mathbb{R}^3)$ satisfying $Q = R_2 E_R$ and $Q = E_L R_2$ as guaranteed by *Theorem: Factorization Criteria via Null-Space and Range Inclusions*.
>
>**Solution:**
>
>**Step 1: Non-Surjectivity and Nonexistence of a Right Inverse:**
>Because $\dim \mathbb{R}^2 = 2 < 3 = \dim \mathbb{R}^3$, *Corollary: Non-Surjectivity of Linear Maps to Higher-Dimensional Spaces* guarantees that no linear map in $\mathcal{L}(\mathbb{R}^2, \mathbb{R}^3)$ can be surjective; in particular, $\operatorname{range} R_2 = \{(0, y, z) : y, z \in \mathbb{R}\} \neq \mathbb{R}^3$, so no two-step command can produce any nonzero position displacement $x_1[2] \neq 0$ (for example, $(1, 0, 0) \notin \operatorname{range} R_2$). By item 2 of *Theorem: Left-Inverse and Right-Inverse Characterizations of Injectivity and Surjectivity*, because $R_2$ is not surjective, there exists no linear map $S' \in \mathcal{L}(\mathbb{R}^3, \mathbb{R}^2)$ satisfying $R_2 S' = I_{\mathbb{R}^3}$.
>
>**Step 2: Injectivity and Parametric Left Inverses $S_\alpha$:**
>Setting $R_2(u_0, u_1) = (0, u_0, u_0 + u_1) = (0, 0, 0)$ in step 27 forces $u_0 = 0$ and $u_1 = -u_0 = 0$, so $\operatorname{null} R_2 = \{0_{\mathbb{R}^2}\}$. By *Theorem: Null-Space Criterion for Injectivity*, $R_2$ is injective. Consequently, item 1 of *Theorem: Left-Inverse and Right-Inverse Characterizations of Injectivity and Surjectivity* guarantees the existence of at least one linear left inverse $S \in \mathcal{L}(\mathbb{R}^3, \mathbb{R}^2)$ satisfying $S R_2 = I_{\mathbb{R}^2}$. For any scalar $\alpha \in \mathbb{R}$, define $S_\alpha \in \mathcal{L}(\mathbb{R}^3, \mathbb{R}^2)$ by:
>$$
>\begin{gather}
>S_\alpha(x_1, x_2, x_3) := \big(\alpha x_1 + x_2,\;\; x_3 - x_2\big) \tag{28}
>\end{gather}
>$$
>Composing $S_\alpha$ in step 28 with $R_2$ in step 27 yields:
>$$
>\begin{gather}
>(S_\alpha R_2)(u_0, u_1) = S_\alpha(0, u_0, u_0 + u_1) = \big(\alpha(0) + u_0,\;\; (u_0 + u_1) - u_0\big) = (u_0, u_1) \tag{29}
>\end{gather}
>$$
>Step 29 confirms $S_\alpha R_2 = I_{\mathbb{R}^2}$ for every $\alpha \in \mathbb{R}$, demonstrating that a left inverse recovers the input sequence $(u_0, u_1)$ uniquely from any reachable state in $\operatorname{range} R_2$ while leaving freedom on the unreachable $x_1$-direction.
>
>**Step 3: Right and Left Factorizations via Range and Null-Space Inclusions:**
>For every $(u_0, u_1) \in \mathbb{R}^2$, $Q(u_0, u_1) = (0, 2u_0, u_0 - u_1)$ has first coordinate $0$, placing $\operatorname{range} Q \subseteq \{(0, y, z) : y, z \in \mathbb{R}\} = \operatorname{range} R_2$. Simultaneously, $\operatorname{null} R_2 = \{0_{\mathbb{R}^2}\} \subseteq \operatorname{null} Q$. Both hypotheses of *Theorem: Factorization Criteria via Null-Space and Range Inclusions* are therefore satisfied:
>- *Right factorization ($Q = R_2 E_R$):* Define $E_R \in \mathcal{L}(\mathbb{R}^2)$ by $E_R(u_0, u_1) := (2u_0,\; -u_0 - u_1)$. Then:
>$$
>\begin{gather}
>(R_2 E_R)(u_0, u_1) = R_2(2u_0,\; -u_0 - u_1) = \big(0,\;\; 2u_0,\;\; 2u_0 + (-u_0 - u_1)\big) = (0, 2u_0, u_0 - u_1) = Q(u_0, u_1) \tag{30}
>\end{gather}
>$$
>- *Left factorization ($Q = E_L R_2$):* Define $E_L \in \mathcal{L}(\mathbb{R}^3)$ by $E_L(x_1, x_2, x_3) := (0,\; 2x_2,\; 2x_2 - x_3)$. Then:
>$$
>\begin{gather}
>(E_L R_2)(u_0, u_1) = E_L(0,\; u_0,\; u_0 + u_1) = \big(0,\;\; 2u_0,\;\; 2u_0 - (u_0 + u_1)\big) = (0, 2u_0, u_0 - u_1) = Q(u_0, u_1) \tag{31}
>\end{gather}
>$$
>Steps 30 and 31 realize both $Q = R_2 E_R$ (command-space reparameterization) and $Q = E_L R_2$ (state-space post-transformation).
>
>---

>[!example]- Example: Second-Order Differential Operator on Polynomials and Its Complexification (Wave and Mathematical Physics)
>
>**Premise:**
>In critically damped one-dimensional oscillator and boundary-layer modeling, the second-order linear differential operator $L : \mathcal{P}_4(\mathbb{R}) \to \mathcal{P}_4(\mathbb{R})$ acts on real polynomials of degree at most $4$ via:
>$$
>\begin{gather}
>L(p) := p'' - 2p' + p \tag{32}
>\end{gather}
>$$
>Because differentiation $D$ decreases polynomial degree (or sends constants to $0_{\mathcal{P}_4(\mathbb{R})}$) and is linear by [[Proof of The Linearity of Differentiation]], $L = D^2 - 2D + I_{\mathcal{P}_4(\mathbb{R})}$ belongs to $\mathcal{L}(\mathcal{P}_4(\mathbb{R}))$ by *Proposition: Vector Space Structure of $\mathcal{L}(V, W)$* and *Proposition: Linearity and Algebraic Properties of Products of Linear Maps* in [[Chapter 1 - Vector Space of Linear Maps]].
>
>**Problem Statement:**
>1. Evaluate $L$ in step 32 on the standard monomial basis $1, x, x^2, x^3, x^4$ of $\mathcal{P}_4(\mathbb{R})$, compute $\operatorname{null} L$, and invoke *Theorem: Null-Space Criterion for Injectivity* to prove that $L$ is injective.
>2. Apply *Theorem: The Fundamental Theorem of Linear Maps* and *Corollary: Subspace of Full Dimension Equals the Ambient Space* in [[Chapter 3 - Dimension]] to prove that $\operatorname{range} L = \mathcal{P}_4(\mathbb{R})$.
>3. Construct the complexification $L_{\mathbb{C}} \in \mathcal{L}\big((\mathcal{P}_4(\mathbb{R}))_{\mathbb{C}}\big)$ according to *Definition: Complexification of a Real Linear Map*, deduce via *Proposition: Linearity, Injectivity, and Surjectivity under Complexification* that $L_{\mathbb{C}}$ is both injective and surjective, and find the unique complexified polynomial $p + iq \in (\mathcal{P}_4(\mathbb{R}))_{\mathbb{C}}$ satisfying $L_{\mathbb{C}}(p + iq) = x^2 + i(3x)$.
>
>**Solution:**
>
>**Step 1: Action on Monomials, $\operatorname{null} L$, and Injectivity:**
>Applying step 32 to each standard basis monomial $1, x, x^2, x^3, x^4 \in \mathcal{P}_4(\mathbb{R})$ gives:
>$$
>\begin{align}
>L(1) &= 1, \qquad & L(x) &= x - 2, \qquad & L(x^2) &= x^2 - 4x + 2, \\[2mm]
>L(x^3) &= x^3 - 6x^2 + 6x, \qquad & L(x^4) &= x^4 - 8x^3 + 12x^2 \tag{33}
>\end{align}
>$$
>Take an arbitrary $p(x) = a_0 + a_1 x + a_2 x^2 + a_3 x^3 + a_4 x^4 \in \operatorname{null} L$. Using linearity of $L$ and step 33:
>$$
>\begin{align}
>0 &= L(p)(x) \\[2mm]
>&= a_4 x^4 + (a_3 - 8a_4)x^3 + (a_2 - 6a_3 + 12a_4)x^2 + (a_1 - 4a_2 + 6a_3)x + (a_0 - 2a_1 + 2a_2) \tag{34}
>\end{align}
>$$
>By *Proposition: Vector Space Structure, Coefficient Uniqueness, and Dimensionality of Polynomial Spaces* in [[Chapter 1 - Span and Linear Independence]], every coefficient in step 34 must vanish sequentially from $x^4$ down to the constant term: $a_4 = 0$, then $a_3 = 8a_4 = 0$, then $a_2 = 6a_3 - 12a_4 = 0$, then $a_1 = 4a_2 - 6a_3 = 0$, and finally $a_0 = 2a_1 - 2a_2 = 0$. Consequently, $\operatorname{null} L = \{0_{\mathcal{P}_4(\mathbb{R})}\}$, so $L$ is injective by *Theorem: Null-Space Criterion for Injectivity*.
>
>**Step 2: Surjectivity via Rank-Nullity:**
>Because $\dim \mathcal{P}_4(\mathbb{R}) = 5$ and $\dim \operatorname{null} L = 0$, *Theorem: The Fundamental Theorem of Linear Maps* yields:
>$$
>\begin{gather}
>\dim \operatorname{range} L = \dim \mathcal{P}_4(\mathbb{R}) - \dim \operatorname{null} L = 5 - 0 = 5 \tag{35}
>\end{gather}
>$$
>Since $\operatorname{range} L$ is a subspace of $\mathcal{P}_4(\mathbb{R})$ by *Proposition: The Range Is a Subspace* and matches $\dim \mathcal{P}_4(\mathbb{R}) = 5$ in step 35, *Corollary: Subspace of Full Dimension Equals the Ambient Space* in [[Chapter 3 - Dimension]] certifies $\operatorname{range} L = \mathcal{P}_4(\mathbb{R})$, proving that $L$ is surjective. (Note also that the five output polynomials in step 33 have exact degrees $0, 1, 2, 3, 4$ and therefore form a basis of $\mathcal{P}_4(\mathbb{R})$ by *Proposition: Graded-Degree Basis Criterion for $\mathcal{P}_m(\mathbb{F})$* in [[Chapter 3 - Dimension]].)
>
>**Step 3: Complexification $L_{\mathbb{C}}$ and Complex Harmonic Polynomial Forcing:**
>By *Definition: Complexification of a Real Linear Map*, $L_{\mathbb{C}} : (\mathcal{P}_4(\mathbb{R}))_{\mathbb{C}} \to (\mathcal{P}_4(\mathbb{R}))_{\mathbb{C}}$ is defined for all $p, q \in \mathcal{P}_4(\mathbb{R})$ by:
>$$
>\begin{gather}
>L_{\mathbb{C}}(p + iq) := L(p) + iL(q) = (p'' - 2p' + p) + i(q'' - 2q' + q) \tag{36}
>\end{gather}
>$$
>By *Proposition: Linearity, Injectivity, and Surjectivity under Complexification*, $L_{\mathbb{C}}$ is a complex linear operator on $(\mathcal{P}_4(\mathbb{R}))_{\mathbb{C}}$; moreover, because $L$ was proved injective in step 1 and surjective in step 2, $L_{\mathbb{C}}$ is simultaneously injective and surjective onto $(\mathcal{P}_4(\mathbb{R}))_{\mathbb{C}}$.
>
>To solve $L_{\mathbb{C}}(p + iq) = x^2 + i(3x)$ in step 36, separate the real and imaginary polynomial components into $L(p) = x^2$ and $L(q) = 3x$. Using step 34:
>- For $L(p) = x^2$, set $a_4 = a_3 = 0$, $a_2 = 1$, $a_1 - 4a_2 = 0 \implies a_1 = 4$, and $a_0 - 2a_1 + 2a_2 = 0 \implies a_0 = 6$, yielding $p(x) = x^2 + 4x + 6$.
>- For $L(q) = 3x$, set $b_4 = b_3 = b_2 = 0$, $b_1 = 3$, and $b_0 - 2b_1 = 0 \implies b_0 = 6$, yielding $q(x) = 3x + 6$.
>
>Direct differentiation verifies $(x^2 + 4x + 6)'' - 2(x^2 + 4x + 6)' + (x^2 + 4x + 6) = 2 - (4x + 8) + (x^2 + 4x + 6) = x^2$ and $(3x + 6)'' - 2(3x + 6)' + (3x + 6) = -6 + (3x + 6) = 3x$. Hence the unique solution in $(\mathcal{P}_4(\mathbb{R}))_{\mathbb{C}}$ is:
>$$
>\begin{gather}
>p(x) + iq(x) = (x^2 + 4x + 6) + i(3x + 6) \tag{37}
>\end{gather}
>$$
