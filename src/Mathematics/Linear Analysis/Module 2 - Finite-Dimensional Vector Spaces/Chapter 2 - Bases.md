---
dg-publish: true
---
# Bases
In [[Chapter 1 - Span and Linear Independence]], two complementary properties of a finite list of vectors $v_1, \dots, v_m$ in a vector space $V$ over $\mathbb{F}$ were analyzed in isolation. When $\operatorname{span}(v_1, \dots, v_m) = V$, the list *spans* $V$, guaranteeing that every vector in $V$ can be synthesized as a linear combination $a_1 v_1 + \cdots + a_m v_m$, though potentially with redundant generators and conflicting scalar weights. Conversely, when $v_1, \dots, v_m$ is *linearly independent*, every vector inside $\operatorname{span}(v_1, \dots, v_m)$ admits at most one scalar representation, though the list may fail to reach the entirety of $V$.

Uniting spanning and linear independence in a single list produces a *basis*—an exact generating scaffold containing enough vectors to synthesize every state in $V$ and no surplus vectors capable of creating ambiguity. Throughout this chapter, $\mathbb{F}$ denotes either $\mathbb{R}$ or $\mathbb{C}$, and $V$ denotes a vector space over $\mathbb{F}$.

---
# Definition and Unique Representation of a Basis

### Minimal Spanning and Non-Redundant Coordinates
A list of vectors in $V$ earns the status of a basis precisely when it satisfies both the reachability requirement of spanning and the non-redundancy requirement of linear independence:
$$
\begin{align}
& \textbf{Definition: Basis of a Vector Space} \\[5mm]
& \quad \text{Let } V \text{ be a vector space over } \mathbb{F}. \text{ A list } v_1, \dots, v_n \text{ of vectors in } V \text{ is called a \textit{basis} of } V \\[2mm]
& \quad \text{if } v_1, \dots, v_n \text{ is linearly independent in } V \text{ and spans } V. \\[3.5mm]
& \quad \text{1. \textit{Standard Basis of } } \mathbb{F}^n\text{:} \text{ For each positive integer } n\text{, the list } e_1, \dots, e_n \text{ defined by} \\[2mm]
& \qquad e_1 := (1, 0, \dots, 0),\; e_2 := (0, 1, 0, \dots, 0),\; \dots,\; e_n := (0, \dots, 0, 1) \text{ is the \textit{standard basis} of } \mathbb{F}^n. \\[3.5mm]
& \quad \text{2. \textit{Standard Basis of } } \mathcal{P}_m(\mathbb{F})\text{:} \text{ For each nonnegative integer } m\text{, the monomial list } 1, z, \dots, z^m \\[2mm]
& \qquad \text{is the \textit{standard basis} of } \mathcal{P}_m(\mathbb{F}). \\[3.5mm]
& \quad \text{3. \textit{Zero Space Basis:}} \text{ The empty list } () \text{ is linearly independent and spans } \{0_V\}\text{, and is} \\[2mm]
& \qquad \text{therefore a basis of the zero vector space } \{0_V\}.
\end{align}
$$

>[!danger]+ Intuition: Minimum Spanning and Maximum Non-Redundancy
>A basis occupies the exact equilibrium between under-specification and over-specification. Dropping even a single vector from a basis breaks spanning and leaves part of $V$ unreachable; adjoining even a single extra vector breaks linear independence and introduces a redundant dependency. A basis therefore acts as a tightly calibrated coordinate frame: every element in the list is indispensable, and together the elements account for every degree of freedom in $V$.

>[!example]- Example: Bases and Non-Bases in $\mathbb{F}^n$, Subspaces, and $\mathcal{P}_m(\mathbb{F})$
>Testing candidate lists against *Definition: Basis of a Vector Space* distinguishes true bases from lists that lack spanning, lack linear independence, or generate proper subspaces:
>1. **Standard Basis of $\mathbb{F}^n$:** By [[Chapter 1 - Span and Linear Independence]], the list $e_1, \dots, e_n$ spans $\mathbb{F}^n$ because every $(x_1, \dots, x_n) \in \mathbb{F}^n$ equals $x_1 e_1 + \cdots + x_n e_n$. Setting $a_1 e_1 + \cdots + a_n e_n = (a_1, \dots, a_n) = (0, \dots, 0)$ forces $a_1 = \cdots = a_n = 0_{\mathbb{F}}$, confirming linear independence. Thus $e_1, \dots, e_n$ is a basis of $\mathbb{F}^n$.
>2. **Alternative Bases of $\mathbb{F}^2$:** Consider $(1, 2), (3, 5)$ in $\mathbb{F}^2$. Neither vector is a scalar multiple of the other, so $(1, 2), (3, 5)$ is linearly independent by item 2 of *Proposition: Unique Representation and Elementary Characterizations of Linear Independence*. To verify spanning, take any $(x_1, x_2) \in \mathbb{F}^2$ and solve $a_1(1, 2) + a_2(3, 5) = (x_1, x_2)$:
>$$
>\begin{gather}
>a_1 = -5x_1 + 3x_2, \qquad a_2 = 2x_1 - x_2 \tag{1}
>\end{gather}
>$$
>Direct substitution verifies $(-5x_1 + 3x_2)(1, 2) + (2x_1 - x_2)(3, 5) = (x_1, x_2)$, so $(1, 2), (3, 5)$ is a basis of $\mathbb{F}^2$. Note that both $(1, 2), (3, 5)$ and the standard basis $(1, 0), (0, 1)$ have length $2$, a structural invariance established in the next chapter. Likewise, $(7, 5), (-4, 9)$ is a basis of $\mathbb{F}^2$: neither vector is a scalar multiple of the other, and every $(x_1, x_2) \in \mathbb{F}^2$ equals $\frac{9x_1 + 4x_2}{83}(7, 5) + \frac{-5x_1 + 7x_2}{83}(-4, 9)$.
>3. **Linearly Independent Non-Basis in $\mathbb{F}^3$:** The list $(1, 2, -4), (7, -5, 6)$ is linearly independent in $\mathbb{F}^3$ because neither vector is a scalar multiple of the other. However, it is not a basis of $\mathbb{F}^3$ because it fails to span $\mathbb{F}^3$: attempting to write $(1, 0, 0) = a_1(1, 2, -4) + a_2(7, -5, 6)$ forces $2a_1 - 5a_2 = 0$ and $-4a_1 + 6a_2 = 0$ in the second and third coordinates, yielding $a_1 = a_2 = 0_{\mathbb{F}}$, which contradicts the first coordinate $a_1 + 7a_2 = 1$.
>4. **Spanning Non-Basis in $\mathbb{F}^2$:** The list $(1, 2), (3, 5), (4, 13)$ spans $\mathbb{F}^2$ because its first two terms already span $\mathbb{F}^2$ by step 1. However, it is not linearly independent—and therefore not a basis of $\mathbb{F}^2$—because substituting $(4, 13)$ into step 1 gives $a_1 = -5(4) + 3(13) = 19$ and $a_2 = 2(4) - 13 = -5$, producing the nontrivial zero combination $19(1, 2) - 5(3, 5) - (4, 13) = (0, 0)$.
>5. **Basis of a Coordinate Subspace of $\mathbb{F}^3$:** Let $U_1 := \{(x, x, y) \in \mathbb{F}^3 : x, y \in \mathbb{F}\}$. Both $(1, 1, 0)$ and $(0, 0, 1)$ lie in $U_1$, and every $(x, x, y) \in U_1$ expands as $x(1, 1, 0) + y(0, 0, 1)$, so $(1, 1, 0), (0, 0, 1)$ spans $U_1$. Setting $a_1(1, 1, 0) + a_2(0, 0, 1) = (a_1, a_1, a_2) = (0, 0, 0)$ forces $a_1 = a_2 = 0_{\mathbb{F}}$, proving linear independence. Hence $(1, 1, 0), (0, 0, 1)$ is a basis of $U_1$.
>6. **Basis of a Zero-Sum Plane in $\mathbb{F}^3$:** Let $U_2 := \{(x, y, z) \in \mathbb{F}^3 : x + y + z = 0\}$. Both $(1, -1, 0)$ and $(1, 0, -1)$ belong to $U_2$ because $1 + (-1) + 0 = 0$ and $1 + 0 + (-1) = 0$. Neither is a scalar multiple of the other, so the list is linearly independent. Moreover, every $(x, y, z) \in U_2$ satisfies $x = -y - z$, yielding $(x, y, z) = (-y)(1, -1, 0) + (-z)(1, 0, -1)$, so $(1, -1, 0), (1, 0, -1)$ spans $U_2$ and forms a basis of $U_2$.
>7. **Standard Basis of $\mathcal{P}_m(\mathbb{F})$:** By *Proposition: Vector Space Structure, Coefficient Uniqueness, and Dimensionality of Polynomial Spaces* in [[Chapter 1 - Span and Linear Independence]], $1, z, \dots, z^m$ spans $\mathcal{P}_m(\mathbb{F})$ and $a_0 + a_1 z + \cdots + a_m z^m = 0_{\mathcal{P}_m(\mathbb{F})}$ forces $a_0 = a_1 = \cdots = a_m = 0_{\mathbb{F}}$. Thus $1, z, \dots, z^m$ is a basis of $\mathcal{P}_m(\mathbb{F})$.

### The Unique Representation Criterion and Coordinate Systems
In [[Chapter 1 - Span and Linear Independence]], item 1 of *Proposition: Unique Representation and Elementary Characterizations of Linear Independence* established that linear independence characterizes uniqueness of representations inside $\operatorname{span}(v_1, \dots, v_n)$. Extending that requirement from the span of the list to the entire space $V$ yields an exact equivalence for bases:
$$
\begin{gather}
\textbf{Theorem: Unique Representation Criterion for a Basis} \\[5mm]
\text{A list } v_1, \dots, v_n \text{ of vectors in } V \text{ is a basis of } V \text{ if and only if every } v \in V \\[2mm]
\text{can be written uniquely in the form} \\[3.5mm]
v = a_1 v_1 + \cdots + a_n v_n \\[3.5mm]
\text{where } a_1, \dots, a_n \in \mathbb{F}.
\end{gather}
$$
(see [[Proof of the Unique Representation Criterion for a Basis]])

>[!danger]+ Intuition: Coordinate Dictionaries and Lossless State Encoding
>*Theorem: Unique Representation Criterion for a Basis* explains why bases sit at the center of finite-dimensional linear analysis. Once a basis $v_1, \dots, v_n$ of $V$ is fixed, every abstract vector $v \in V$ corresponds in a one-to-one fashion to an ordered coordinate tuple $(a_1, \dots, a_n) \in \mathbb{F}^n$. Existence of the representation guarantees that no state in $V$ escapes the dictionary; uniqueness guarantees that no two distinct coordinate tuples ever encode the same state.

Switching between bases alters the scalar coordinates of a fixed vector $v \in V$ without altering the underlying vector itself, as illustrated in $\mathbb{R}^2$ for the standard basis $e_1 = (1, 0), e_2 = (0, 1)$ and the skew basis $v_1 = (2, 1), v_2 = (1, 2)$:
```easy-tikz
title $\text{Standard Basis versus Skew Basis Coordinates in } \mathbb{R}^2$
xlabel $x_1$
ylabel $x_2$
show x from -0.8 to 5.8 and y from -0.8 to 4.8
axes in the middle
equal scale
size 12 x 8
draw a segment from (5.0, 0.0) to (5.0, 4.0), in gray, dashed
draw a segment from (0.0, 4.0) to (5.0, 4.0), in gray, dashed
draw an arrow from (0.0, 0.0) to (1.0, 0.0) in purple, very thick
draw an arrow from (0.0, 0.0) to (0.0, 1.0) in purple, very thick
draw an arrow from (0.0, 0.0) to (4.0, 2.0) in teal, thick, dashed
draw an arrow from (0.0, 0.0) to (2.0, 1.0) in teal, very thick
draw an arrow from (0.0, 0.0) to (1.0, 2.0) in orange, very thick
draw a segment from (4.0, 2.0) to (5.0, 4.0), in orange, dashed
draw a segment from (1.0, 2.0) to (5.0, 4.0), in teal, dashed
draw an arrow from (0.0, 0.0) to (5.0, 4.0) in black, very thick
mark (0.0, 0.0), in black, small
mark (1.0, 0.0), in purple, large
mark (0.0, 1.0), in purple, large
mark (2.0, 1.0), in teal, large
mark (4.0, 2.0), in teal, small
mark (1.0, 2.0), in orange, large
mark (5.0, 4.0), in black, large
write "$e_1$" at (1.0, -0.22) in purple, below
write "$e_2$" at (-0.22, 1.0) in purple, left
write "$v_1$" at (2.05, 0.8) in teal, below
write "$2v_1$" at (4.1, 1.8) in teal, below
write "$v_2$" at (0.8, 2.1) in orange, left
write "$w = 5e_1 + 4e_2 = 2v_1 + v_2$" at (3.25, 4.32) in black, above
```

>[!question]+ Application: Unique Coordinate Parameterization in Physical State Spaces
>In continuum mechanics, electrical circuit analysis, and polynomial curve fitting, physical states live in abstract spaces of force configurations, current patterns, or interpolation polynomials rather than raw coordinate tuples. Selecting a basis $v_1, \dots, v_n$ converts every admissible physical configuration into a unique finite parameter vector $(a_1, \dots, a_n) \in \mathbb{F}^n$ via *Theorem: Unique Representation Criterion for a Basis*, ensuring that measured states determine model parameters without aliasing or non-uniqueness.

>[!warning]+ Warning: The Missing-Degree Polynomial Fallacy
>A list $p_0, p_1, p_2, p_3$ of four polynomials in $\mathcal{P}_3(\mathbb{F})$ can form a basis of $\mathcal{P}_3(\mathbb{F})$ even when *none* of the individual polynomials has degree $2$.
>
>Consider the list $1,\, z,\, z^3,\, z^3 + z^2$ in $\mathcal{P}_3(\mathbb{F})$. By *Definition: Polynomial Spaces $\mathcal{P}(\mathbb{F})$ and $\mathcal{P}_m(\mathbb{F})$ and Polynomial Degree* in [[Chapter 1 - Span and Linear Independence]], the degrees of these four polynomials are $0$, $1$, $3$, and $3$, respectively—none equals $2$. Yet any polynomial $p(z) = a_0 + a_1 z + a_2 z^2 + a_3 z^3 \in \mathcal{P}_3(\mathbb{F})$ decomposes uniquely as:
>$$
>\begin{gather}
>p(z) = a_0(1) + a_1(z) + (a_3 - a_2)(z^3) + a_2(z^3 + z^2) \tag{2}
>\end{gather}
>$$
>because $z^2 = (z^3 + z^2) - z^3$. Moreover, if $c_0(1) + c_1(z) + c_2(z^3) + c_3(z^3 + z^2) = 0_{\mathcal{P}_3(\mathbb{F})}$, collecting powers yields $c_0 + c_1 z + c_3 z^2 + (c_2 + c_3)z^3 = 0_{\mathcal{P}_3(\mathbb{F})}$, forcing $c_0 = c_1 = c_3 = 0_{\mathbb{F}}$ and $c_2 = -c_3 = 0_{\mathbb{F}}$ by coefficient uniqueness. By *Theorem: Unique Representation Criterion for a Basis* and step 2, $1, z, z^3, z^3 + z^2$ is a valid basis of $\mathcal{P}_3(\mathbb{F})$ despite having no degree-$2$ member.

---
# Reduction, Extension, and Basis Construction

### Reducing Spanning Lists and Existence of Bases
In practice, an initial generating list for $V$ frequently contains redundant vectors. Scanning a spanning list sequentially from left to right and discarding every vector that already lies in the span of its surviving predecessors strips away all redundancy without losing a single vector in the span:
$$
\begin{gather}
\textbf{Theorem: Spanning-List Reduction to a Basis} \\[5mm]
\text{Every spanning list in a vector space can be reduced to a basis of the vector space} \\[2mm]
\text{(by deleting zero or more redundant vectors from the list).}
\end{gather}
$$
(see [[Proof that Every Spanning List Contains a Basis]])

>[!danger]+ Intuition: Pruning Redundant Generators Without Losing Reach
>Think of a spanning list $v_1, \dots, v_n$ as a sequence of candidate propulsion directions reviewed one by one. Whenever the $k$-th candidate $v_k$ can already be synthesized out of the retained directions preceding it, deleting $v_k$ leaves the reachable workspace completely untouched. Once the scan reaches the end of the list, every remaining vector lies outside the span of its predecessors, so *Lemma: The Linear Dependence Lemma* guarantees that no redundancy survives.

>[!example]- Example: Reducing a Spanning List to a Basis in $\mathbb{F}^2$
>Consider the list $v_1, v_2, v_3, v_4$ in $\mathbb{F}^2$ given by:
>$$
>\begin{gather}
>(1, 2),\; (3, 6),\; (4, 7),\; (5, 9) \tag{3}
>\end{gather}
>$$
>To confirm that step 3 spans $\mathbb{F}^2$, note that $(1, 2), (4, 7)$ already produces any $(x_1, x_2) \in \mathbb{F}^2$ via $(-7x_1 + 4x_2)(1, 2) + (2x_1 - x_2)(4, 7) = (x_1, x_2)$. Applying the sequential reduction procedure of [[Proof that Every Spanning List Contains a Basis]] to step 3 proceeds through four inspections, starting with $B$ equal to $(1, 2), (3, 6), (4, 7), (5, 9)$:
>1. **Step 1 ($v_1 = (1, 2)$):** Because $(1, 2) \neq (0, 0)$, retain $v_1$ in $B$.
>2. **Step 2 ($v_2 = (3, 6)$):** Because $(3, 6) = 3(1, 2) \in \operatorname{span}((1, 2))$, delete $(3, 6)$ from $B$.
>3. **Step 3 ($v_3 = (4, 7)$):** Any scalar $c \in \mathbb{F}$ satisfying $c(1, 2) = (4, 7)$ would require $c = 4$ and $2c = 7$, which is impossible; hence $(4, 7) \notin \operatorname{span}((1, 2))$, and $(4, 7)$ is retained in $B$.
>4. **Step 4 ($v_4 = (5, 9)$):** Direct arithmetic gives $(5, 9) = 1(1, 2) + 1(4, 7) \in \operatorname{span}((1, 2), (4, 7))$, so $(5, 9)$ is deleted from $B$.
>
>Deleting the second and fourth entries leaves the reduced list $(1, 2), (4, 7)$, which spans $\mathbb{F}^2$ and is linearly independent, forming a basis of $\mathbb{F}^2$.

Because every finite-dimensional vector space possesses at least one spanning list by *Definition: Finite-Dimensional and Infinite-Dimensional Vector Spaces* in [[Chapter 1 - Span and Linear Independence]], *Theorem: Spanning-List Reduction to a Basis* guarantees that bases always exist inside finite-dimensional spaces:
$$
\begin{gather}
\textbf{Corollary: Existence of a Basis in Finite-Dimensional Vector Spaces} \\[5mm]
\text{Every finite-dimensional vector space has a basis.}
\end{gather}
$$
(see [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces]])

While *Corollary: Existence of a Basis in Finite-Dimensional Vector Spaces* guarantees at least one basis in every finite-dimensional space, nonzero spaces over $\mathbb{R}$ or $\mathbb{C}$ admit infinitely many bases (obtained, for instance, by rescaling any basis vector by a nonzero scalar $\lambda \neq 1_{\mathbb{F}}$). Only the zero space possesses a single basis:
$$
\begin{gather}
\textbf{Proposition: Uniqueness of Basis Classification} \\[5mm]
\text{Let } V \text{ be a vector space over } \mathbb{F}\text{ (where } \mathbb{F} = \mathbb{R} \text{ or } \mathbb{F} = \mathbb{C}\text{).} \\[2mm]
\text{Then } V \text{ has exactly one basis if and only if } V = \{0_V\}\text{,} \\[2mm]
\text{in which case its unique basis is the empty list } ().
\end{gather}
$$
(see [[Proof of Uniqueness of Basis Classification]])

### Extending Linearly Independent Lists to a Basis
*Theorem: Spanning-List Reduction to a Basis* prunes an oversized spanning list down to a basis. The dual construction starts from an undersized linearly independent list $u_1, \dots, u_m$ inside a finite-dimensional space $V$ and adjoins vectors from a spanning list $w_1, \dots, w_n$ until the entire space is spanned without violating linear independence:
$$
\begin{gather}
\textbf{Theorem: Extension of a Linearly Independent List to a Basis} \\[5mm]
\text{Every linearly independent list of vectors in a finite-dimensional vector space} \\[2mm]
\text{can be extended to a basis of the vector space (by adjoining zero or more vectors).}
\end{gather}
$$
(see [[Proof that Every Linearly Independent List Extends to a Basis]])

>[!danger]+ Intuition: Completing Partial Coordinate Frames Without Redundancy
>Concatenating a linearly independent list $u_1, \dots, u_m$ ahead of a known spanning list $w_1, \dots, w_n$ produces a combined list $u_1, \dots, u_m, w_1, \dots, w_n$ that spans $V$. Applying the sequential reduction scan from left to right cannot delete any of the initial vectors $u_1, \dots, u_m$, because linear independence guarantees that no $u_j$ lies in the span of its predecessors. The scan therefore keeps all of $u_1, \dots, u_m$ intact and retains precisely those vectors among $w_1, \dots, w_n$ needed to cover the remaining directions of $V$.

>[!example]- Example: Extending a Linearly Independent List to a Basis in $\mathbb{F}^3$
>Start with the list $(2, 3, 4), (9, 6, 8)$ in $\mathbb{F}^3$. Because $\frac{9}{2} \neq \frac{6}{3}$, neither vector is a scalar multiple of the other, so $(2, 3, 4), (9, 6, 8)$ is linearly independent in $\mathbb{F}^3$. Append the standard basis of $\mathbb{F}^3$ to form the spanning list:
>$$
>\begin{gather}
>(2, 3, 4),\; (9, 6, 8),\; (1, 0, 0),\; (0, 1, 0),\; (0, 0, 1) \tag{4}
>\end{gather}
>$$
>Applying the reduction scan to step 4 preserves $(2, 3, 4)$ and $(9, 6, 8)$, and then tests each standard basis vector in turn:
>1. **Testing $(1, 0, 0)$:** Direct calculation gives:
>$$
>\begin{gather}
>-\frac{2}{5}(2, 3, 4) + \frac{1}{5}(9, 6, 8) = \left(\frac{-4 + 9}{5},\; \frac{-6 + 6}{5},\; \frac{-8 + 8}{5}\right) = (1, 0, 0) \tag{5}
>\end{gather}
>$$
>Because $(1, 0, 0) \in \operatorname{span}((2, 3, 4), (9, 6, 8))$ by step 5, delete $(1, 0, 0)$.
>2. **Testing $(0, 1, 0)$:** Every linear combination $a_1(2, 3, 4) + a_2(9, 6, 8) = (x_1, x_2, x_3)$ satisfies $4x_2 - 3x_3 = a_1(12 - 12) + a_2(24 - 24) = 0$. Since $(0, 1, 0)$ satisfies $4(1) - 3(0) = 4 \neq 0$, $(0, 1, 0) \notin \operatorname{span}((2, 3, 4), (9, 6, 8))$, so retain $(0, 1, 0)$.
>3. **Testing $(0, 0, 1)$:** Checking linear combinations of the surviving vectors yields:
>$$
>\begin{gather}
>\frac{9}{20}(2, 3, 4) - \frac{1}{10}(9, 6, 8) - \frac{3}{4}(0, 1, 0) = \left(\frac{9}{10} - \frac{9}{10},\; \frac{27}{20} - \frac{12}{20} - \frac{15}{20},\; \frac{36}{20} - \frac{16}{20}\right) = (0, 0, 1) \tag{6}
>\end{gather}
>$$
>Because $(0, 0, 1) \in \operatorname{span}((2, 3, 4), (9, 6, 8), (0, 1, 0))$ by step 6, delete $(0, 0, 1)$.
>
>The surviving list $(2, 3, 4), (9, 6, 8), (0, 1, 0)$ extends the original list to a basis of $\mathbb{F}^3$.

>[!info]+ Remark: Finite-Dimensionality Hypothesis and Infinite-Dimensional Contrast
>Notice the structural asymmetry in the hypotheses of this section. *Theorem: Spanning-List Reduction to a Basis* makes no explicit assumption that $V$ is finite-dimensional, because any spanning list $v_1, \dots, v_n$ has finite length by definition and therefore automatically forces $V$ to be finite-dimensional. By contrast, *Corollary: Existence of a Basis in Finite-Dimensional Vector Spaces*, *Theorem: Extension of a Linearly Independent List to a Basis*, and *Theorem: Existence of Complementary Subspaces in Finite-Dimensional Vector Spaces* depend directly on finite-dimensionality: infinite-dimensional spaces such as $\mathcal{P}(\mathbb{F})$, $\mathbb{F}^\infty$, and $C([0, 1])$ admit no finite spanning list and therefore possess no basis in the sense of *Definition: Basis of a Vector Space*.

>[!question]+ Application: Minimal Sensor Selection and Mode Completion in Experimental Design
>When an engineering workspace is spanned by a redundant catalog of actuator commands or modal profiles, *Theorem: Spanning-List Reduction to a Basis* systematically isolates a minimal, non-redundant basis without sacrificing reachable control authority. Conversely, when a physical model already incorporates a verified set of linearly independent modes $u_1, \dots, u_m$ (such as conservation-constrained modes inside a subspace $U \subseteq V$), *Theorem: Extension of a Linearly Independent List to a Basis* certifies that additional independent modes exist to complete the frame across the entire ambient space $V$.

>[!warning]+ Warning: The Partial Basis Containment Fallacy
>If $v_1, v_2, v_3, v_4$ is a basis of $V$ and $U$ is a subspace of $V$ satisfying $v_1, v_2 \in U$ while $v_3 \notin U$ and $v_4 \notin U$, it does *not* follow that $v_1, v_2$ is a basis of $U$.
>
>Let $V := \mathbb{R}^4$ with standard basis $e_1, e_2, e_3, e_4$, and define the subspace $U := \operatorname{span}(e_1, e_2, e_3 + e_4)$. By construction, $e_1, e_2 \in U$. Neither $e_3$ nor $e_4$ belongs to $U$, because any vector $(x_1, x_2, x_3, x_4) = a_1 e_1 + a_2 e_2 + a_3(e_3 + e_4) = (a_1, a_2, a_3, a_3)$ in $U$ must have equal third and fourth coordinates ($x_3 = x_4$), whereas $e_3 = (0, 0, 1, 0)$ has $1 \neq 0$ and $e_4 = (0, 0, 0, 1)$ has $0 \neq 1$. Nevertheless, $e_3 + e_4 = (0, 0, 1, 1) \in U$ cannot lie in $\operatorname{span}(e_1, e_2) = \{(a_1, a_2, 0, 0) : a_1, a_2 \in \mathbb{R}\}$, so $e_1, e_2$ fails to span $U$ and is not a basis of $U$.

---
# Complementary Subspaces, Direct Sums, and Basis Transformations

### Complementary Subspaces in Finite-Dimensional Vector Spaces
In [[Chapter 3 - Subspaces, Sums, and Direct Sums]], a direct sum $V = U \oplus W$ required checking both $V = U + W$ and $U \cap W = \{0_V\}$. Combining *Theorem: Subspaces of Finite-Dimensional Vector Spaces are Finite-Dimensional* from [[Chapter 1 - Span and Linear Independence]] with *Theorem: Extension of a Linearly Independent List to a Basis* proves that every subspace $U$ of a finite-dimensional vector space $V$ can always be paired with a complementary subspace $W$ splitting $V$ as a direct sum:
$$
\begin{gather}
\textbf{Theorem: Existence of Complementary Subspaces in Finite-Dimensional Vector Spaces} \\[5mm]
\text{Suppose } V \text{ is finite-dimensional and } U \text{ is a subspace of } V. \\[2mm]
\text{Then there exists a subspace } W \text{ of } V \text{ such that } V = U \oplus W.
\end{gather}
$$
(see [[Proof of Existence of Complementary Subspaces]])

>[!example]- Example: Constructing a Basis, Extension, and Complementary Subspace in $\mathbb{R}^5$
>Consider the subspace $U \subseteq \mathbb{R}^5$ defined by two homogeneous coordinate constraints:
>$$
>\begin{gather}
>U := \big\{(x_1, x_2, x_3, x_4, x_5) \in \mathbb{R}^5 : x_1 = 3x_2 \text{ and } x_3 = 7x_4\big\} \tag{7}
>\end{gather}
>$$
>1. **Basis of $U$:** Every element $x \in U$ in step 7 satisfies $x_1 = 3x_2$ and $x_3 = 7x_4$, leaving $x_2, x_4, x_5 \in \mathbb{R}$ free:
>$$
>\begin{gather}
>x = (3x_2, x_2, 7x_4, x_4, x_5) = x_2(3, 1, 0, 0, 0) + x_4(0, 0, 7, 1, 0) + x_5(0, 0, 0, 0, 1) \tag{8}
>\end{gather}
>$$
>Define $u_1 := (3, 1, 0, 0, 0)$, $u_2 := (0, 0, 7, 1, 0)$, and $u_3 := (0, 0, 0, 0, 1)$. All three satisfy step 7 and therefore lie in $U$, while step 8 shows that $u_1, u_2, u_3$ spans $U$. Setting $a_1 u_1 + a_2 u_2 + a_3 u_3 = (3a_1, a_1, 7a_2, a_2, a_3) = (0, 0, 0, 0, 0)$ forces $a_1 = a_2 = a_3 = 0$, proving linear independence. Thus $u_1, u_2, u_3$ is a basis of $U$.
>2. **Extension to a Basis of $\mathbb{R}^5$:** Adjoin $w_1 := (1, 0, 0, 0, 0)$ and $w_2 := (0, 0, 1, 0, 0)$. Setting $a_1 u_1 + a_2 u_2 + a_3 u_3 + b_1 w_1 + b_2 w_2 = (0, 0, 0, 0, 0)$ yields $(3a_1 + b_1, a_1, 7a_2 + b_2, a_2, a_3) = (0, 0, 0, 0, 0)$, forcing $a_1 = a_2 = a_3 = 0$ from the second, fourth, and fifth coordinates and consequently $b_1 = b_2 = 0$ from the first and third coordinates. Moreover, any $(x_1, x_2, x_3, x_4, x_5) \in \mathbb{R}^5$ expands as:
>$$
>\begin{gather}
>(x_1, x_2, x_3, x_4, x_5) = x_2 u_1 + x_4 u_2 + x_5 u_3 + (x_1 - 3x_2)w_1 + (x_3 - 7x_4)w_2 \tag{9}
>\end{gather}
>$$
>Hence $u_1, u_2, u_3, w_1, w_2$ is a basis of $\mathbb{R}^5$ extending $u_1, u_2, u_3$.
>3. **Complementary Subspace $W$:** Define $W := \operatorname{span}(w_1, w_2) = \{(s, 0, t, 0, 0) : s, t \in \mathbb{R}\}$. Step 9 writes every vector in $\mathbb{R}^5$ as a sum of an element of $U$ and an element of $W$, so $\mathbb{R}^5 = U + W$. If $v \in U \cap W$, then $v = (s, 0, t, 0, 0)$ satisfies $s = 3(0) = 0$ and $t = 7(0) = 0$, forcing $v = 0_{\mathbb{R}^5}$. By *Theorem: Intersection Criterion for Direct Sums of Two Subspaces* in [[Chapter 3 - Subspaces, Sums, and Direct Sums]], $\mathbb{R}^5 = U \oplus W$.

>[!warning]+ Warning: Non-Uniqueness of Complementary Subspaces
>Although *Theorem: Existence of Complementary Subspaces in Finite-Dimensional Vector Spaces* guarantees that at least one complementary subspace $W$ exists for any subspace $U \subseteq V$, that complement is almost never unique. Whenever $U \neq \{0_V\}$ and $U \neq V$, distinct basis extensions yield genuinely different complementary subspaces $W_1 \neq W_2$ both satisfying $V = U \oplus W_1 = U \oplus W_2$.
>
>In $\mathbb{R}^2$, let $U := \operatorname{span}((1, 0)) = \{(x, 0) : x \in \mathbb{R}\}$, and compare the two subspaces:
>$$
>\begin{gather}
>W_1 := \operatorname{span}((0, 1)) = \{(0, y) : y \in \mathbb{R}\}, \qquad W_2 := \operatorname{span}((1, 1)) = \{(t, t) : t \in \mathbb{R}\} \tag{10}
>\end{gather}
>$$
>Every $(x, y) \in \mathbb{R}^2$ decomposes both as $(x, 0) + (0, y) \in U + W_1$ and as $(x - y, 0) + (y, y) \in U + W_2$, while $U \cap W_1 = \{0_{\mathbb{R}^2}\}$ and $U \cap W_2 = \{0_{\mathbb{R}^2}\}$. By *Theorem: Intersection Criterion for Direct Sums of Two Subspaces*, step 10 satisfies $\mathbb{R}^2 = U \oplus W_1 = U \oplus W_2$ even though $W_1 \neq W_2$ (and notice that the $U$-component of $(3, 2)$ shifts from $(3, 0)$ under $W_1$ to $(1, 0)$ under $W_2$).

```easy-tikz
title $\text{Non-Uniqueness of Complementary Subspaces in } \mathbb{R}^2$
xlabel $x_1$
ylabel $x_2$
show x from -1.5 to 4.5 and y from -1.2 to 3.6
axes in the middle
equal scale
size 12 x 8
draw a line from (-1.4, 0.0) to (4.4, 0.0) in teal, very thick
draw a line from (0.0, -1.1) to (0.0, 3.5) in orange, very thick
draw a line from (-1.1, -1.1) to (3.4, 3.4) in purple, very thick
draw a segment from (3.0, 0.0) to (3.0, 2.0), in orange, dashed
draw a segment from (0.0, 2.0) to (3.0, 2.0), in gray, dashed
draw a segment from (1.0, 0.0) to (3.0, 2.0), in purple, dashed
draw a segment from (2.0, 2.0) to (3.0, 2.0), in gray, dashed
draw an arrow from (0.0, 0.0) to (3.0, 2.0) in black, very thick
mark (0.0, 0.0), in black, small
mark (3.0, 0.0), in teal, large
mark (1.0, 0.0), in teal, large
mark (0.0, 2.0), in orange, large
mark (2.0, 2.0), in purple, large
mark (3.0, 2.0), in black, large
write "$U$" at (4.15, -0.25) in teal, below
write "$W_1$" at (-0.25, 3.25) in orange, left
write "$W_2$" at (3.2, 3.65) in purple, right
write "$(3, 0)$" at (3.0, -0.25) in teal, below
write "$(1, 0)$" at (1.0, -0.25) in teal, below
write "$(0, 2)$" at (-0.22, 2.0) in orange, left
write "$(2, 2)$" at (2.25, 2.35) in purple, left
write "$v = (3, 2)$" at (3.15, 2.1) in black, right
```

### Bases from Subspace Sums, Direct Sums, and Partial Sums
When a finite-dimensional space is decomposed into subspaces—either as a general sum $V = U + W$ or as a direct sum $V = V_1 \oplus \cdots \oplus V_m$—bases of the whole space can be assembled directly from vectors inside the constituent subspaces.

First, even when $U + W = V$ is not a direct sum, pooling spanning bases of $U$ and $W$ yields a spanning list inside $U \cup W$, which *Theorem: Spanning-List Reduction to a Basis* trims to a basis of $V$ drawn solely from $U \cup W$:
$$
\begin{gather}
\textbf{Proposition: Existence of a Basis within the Union of Spanning Subspaces} \\[5mm]
\text{Suppose } V \text{ is finite-dimensional and } U, W \text{ are subspaces of } V \text{ such that } V = U + W. \\[2mm]
\text{Then there exists a basis of } V \text{ consisting exclusively of vectors in } U \cup W.
\end{gather}
$$
(see [[Proof of Existence of a Basis within the Union of Spanning Subspaces]])

Second, invertible recombinations of a list preserve both spanning and linear independence. In particular, *Proposition: Invariance of Span and Linear Independence under Partial-Sum Transformations* from [[Chapter 1 - Span and Linear Independence]] translates directly to basis preservation:
$$
\begin{gather}
\textbf{Corollary: Basis Preservation under Partial-Sum Transformations} \\[5mm]
\text{Let } v_1, \dots, v_m \text{ be a list of vectors in } V\text{, and for each } k \in \{1, \dots, m\}\text{, define } w_k := v_1 + \cdots + v_k. \\[2mm]
\text{Then } v_1, \dots, v_m \text{ is a basis of } V \text{ if and only if } w_1, \dots, w_m \text{ is a basis of } V.
\end{gather}
$$
(see [[Proof of Basis Preservation under Partial-Sum Transformations]])

>[!info]+ Remark: Adjacent-Sum and Triangular Basis Transformations
>Two structural observations refine *Corollary: Basis Preservation under Partial-Sum Transformations*:
>1. **Empty-List Boundary Case ($m = 0$):** When $m = 0$, the list $v_1, \dots, v_m$ is the empty list $()$ and the transformed list $w_1, \dots, w_m$ is also $()$, so both are bases of $V$ if and only if $V = \{0_V\}$.
>2. **Adjacent-Sum Triangular Replacements:** If $v_1, v_2, v_3, v_4$ is a basis of $V$, then the adjacent-sum list $u_1 := v_1 + v_2$, $u_2 := v_2 + v_3$, $u_3 := v_3 + v_4$, $u_4 := v_4$ is also a basis of $V$. Indeed, every original basis vector recovers explicitly as $v_4 = u_4$, $v_3 = u_3 - u_4$, $v_2 = u_2 - u_3 + u_4$, and $v_1 = u_1 - u_2 + u_3 - u_4$, guaranteeing $\operatorname{span}(u_1, u_2, u_3, u_4) = V$ by *Theorem: Span as the Smallest Containing Subspace*. Furthermore, setting $c_1 u_1 + c_2 u_2 + c_3 u_3 + c_4 u_4 = 0_V$ regroups into $c_1 v_1 + (c_1 + c_2)v_2 + (c_2 + c_3)v_3 + (c_3 + c_4)v_4 = 0_V$, which forces $c_1 = 0$, $c_2 = -c_1 = 0$, $c_3 = -c_2 = 0$, and $c_4 = -c_3 = 0$ by linear independence of $v_1, v_2, v_3, v_4$.

Third, when a sum $V = V_1 \oplus \cdots \oplus V_m$ *is* a direct sum, *no reduction is needed*: concatenating bases of the individual summands produces a basis of $V$ with zero redundancy:
$$
\begin{align}
& \textbf{Proposition: Concatenation of Bases for Direct Sums} \\[5mm]
& \quad \text{1. \textit{Two-Subspace Direct Sum:}} \text{ Suppose } U \text{ and } W \text{ are subspaces of } V \text{ such that } V = U \oplus W. \\[2mm]
& \qquad \text{If } u_1, \dots, u_m \text{ is a basis of } U \text{ and } w_1, \dots, w_n \text{ is a basis of } W\text{, then the concatenated list} \\[2mm]
& \qquad u_1, \dots, u_m, w_1, \dots, w_n \text{ is a basis of } V. \\[3.5mm]
& \quad \text{2. \textit{Finite-Family Direct Sum:}} \text{ More generally, suppose } V_1, \dots, V_m \text{ are subspaces of } V \text{ such that} \\[2mm]
& \qquad V = V_1 \oplus \cdots \oplus V_m. \text{ If } v_{k, 1}, \dots, v_{k, n_k} \text{ is a basis of } V_k \text{ for each } k \in \{1, \dots, m\}\text{, then the} \\[2mm]
& \qquad \text{concatenated list } v_{1, 1}, \dots, v_{1, n_1}, \dots, v_{m, 1}, \dots, v_{m, n_m} \text{ is a basis of } V.
\end{align}
$$
(see [[Proof of Concatenation of Bases for Direct Sums]])

### Bases under Complexification
In [[Chapter 2 - Axiomatic Vector Spaces and Elementary Properties]], any real vector space $V$ was embedded into its complexification $V_{\mathbb{C}}$ consisting of elements $u + iv$ ($u, v \in V$) under $(a + bi)(u + iv) := (au - bv) + i(av + bu)$, identifying each $u \in V$ with $u + i0_V$ inside the real slice of $V_{\mathbb{C}}$. Every real basis of $V$ passes cleanly to a complex basis of $V_{\mathbb{C}}$:
$$
\begin{gather}
\textbf{Proposition: Basis Preservation under Complexification} \\[5mm]
\text{Let } V \text{ be a real vector space and let } V_{\mathbb{C}} \text{ be its complexification (consisting of elements } u + iv \\[2mm]
\text{with } u, v \in V\text{). If } v_1, \dots, v_n \text{ is a basis of } V \text{ as a real vector space, then the embedded list} \\[2mm]
v_1 + i0_V, \dots, v_n + i0_V \text{ is a basis of } V_{\mathbb{C}} \text{ as a complex vector space.}
\end{gather}
$$
(see [[Proof of Basis Preservation under Complexification]])

>[!question]+ Application: Subspace Splitting and Complexified Bases in Signal and Modal Analysis
>Combining *Proposition: Concatenation of Bases for Direct Sums* with *Proposition: Basis Preservation under Complexification* turns structural decompositions into immediate coordinate bases. When a multi-body mechanical system or multi-channel signal space splits into decoupled direct-sum modes $V = V_1 \oplus \cdots \oplus V_m$, concatenating modal bases of each $V_k$ yields a global basis of $V$ automatically; when a real spatial configuration space $V$ is lifted to harmonic phasors in $V_{\mathbb{C}}$, the embedded real basis $v_1 + i0_V, \dots, v_n + i0_V$ spans every complexified state uniquely without requiring new spatial modes.

---
# Applications of  Vector Spaces

The concepts of basis reduction, basis extension, unique coordinate representation, complementary subspaces, partial-sum transformations, direct-sum basis concatenation, and complexification govern concrete modeling problems across materials engineering, electrical engineering, aerospace telemetry, classical mechanics, and electromagnetism.

>[!example]- Example: Crystallographic Lattice Directions in Hexagonal Coordinates (Materials Engineering)
>
>**Premise:**
>In a planar hexagonal crystal lattice modeled in $\mathbb{R}^2$, atomic glide hops occur along four cataloged nearest-neighbor and next-nearest-neighbor displacement vectors:
>$$
>\begin{gather}
>j_1 := (1, 0), \qquad j_2 := (2, 0), \qquad j_3 := \left(\frac{1}{2}, \frac{\sqrt{3}}{2}\right), \qquad j_4 := \left(\frac{3}{2}, \frac{\sqrt{3}}{2}\right) \tag{11}
>\end{gather}
>$$
>A lattice dislocation exhibits the planar Burgers vector $b := (4, 2\sqrt{3}) \in \mathbb{R}^2$. When modeling spatial crystal stacking in $\mathbb{R}^3$, basal vectors in $\mathbb{R}^2$ embed into the horizontal plane via $(x_1, x_2) \mapsto (x_1, x_2, 0)$.
>
>**Problem Statement:**
>1. Verify that $j_1, j_2, j_3, j_4$ in step 11 spans $\mathbb{R}^2$, and apply *Theorem: Spanning-List Reduction to a Basis* sequentially to reduce step 11 to a minimal crystallographic basis of $\mathbb{R}^2$.
>2. Using *Theorem: Unique Representation Criterion for a Basis*, determine the unique crystallographic coordinates $(c_1, c_2)$ of the Burgers vector $b = (4, 2\sqrt{3})$ relative to the reduced basis from item 1.
>3. Embed the surviving basis vectors into $\mathbb{R}^3$ as $\tilde{j}_1 := (1, 0, 0)$ and $\tilde{j}_3 := \left(\frac{1}{2}, \frac{\sqrt{3}}{2}, 0\right)$, confirm linear independence, and execute the construction of *Theorem: Extension of a Linearly Independent List to a Basis* against the standard basis $e_1, e_2, e_3$ of $\mathbb{R}^3$ to obtain a full spatial crystal basis.
>
>**Solution:**
>
>**Step 1: Spanning Verification and Sequential Basis Reduction in $\mathbb{R}^2$:**
>Any target displacement $(x_1, x_2) \in \mathbb{R}^2$ can be written using $j_1$ and $j_3$ alone:
>$$
>\begin{gather}
>\left(x_1 - \frac{x_2}{\sqrt{3}}\right)(1, 0) + \frac{2x_2}{\sqrt{3}}\left(\frac{1}{2}, \frac{\sqrt{3}}{2}\right) = (x_1, x_2) \tag{12}
>\end{gather}
>$$
>Hence $j_1, j_2, j_3, j_4$ spans $\mathbb{R}^2$. Initialize $B$ as the list $j_1, j_2, j_3, j_4$ and apply the sequential pruning rule of [[Proof that Every Spanning List Contains a Basis]]:
>- *Inspection of $j_1$:* Because $j_1 = (1, 0) \neq (0, 0)$, retain $j_1$.
>- *Inspection of $j_2$:* Because $j_2 = (2, 0) = 2j_1 \in \operatorname{span}(j_1)$, delete $j_2$.
>- *Inspection of $j_3$:* Every vector in $\operatorname{span}(j_1)$ has second coordinate $0$, whereas $j_3$ has second coordinate $\frac{\sqrt{3}}{2} \neq 0$; thus $j_3 \notin \operatorname{span}(j_1)$, so retain $j_3$.
>- *Inspection of $j_4$:* Direct addition gives $j_4 = (1, 0) + \left(\frac{1}{2}, \frac{\sqrt{3}}{2}\right) = j_1 + j_3 \in \operatorname{span}(j_1, j_3)$, so delete $j_4$.
>
>The surviving list $j_1, j_3$ is a basis of $\mathbb{R}^2$.
>
>**Step 2: Unique Burgers Vector Coordinates:**
>Because $j_1, j_3$ is a basis of $\mathbb{R}^2$, *Theorem: Unique Representation Criterion for a Basis* guarantees a unique pair $(c_1, c_2) \in \mathbb{R}^2$ such that $b = c_1 j_1 + c_2 j_3$. Evaluating step 12 at $(x_1, x_2) = (4, 2\sqrt{3})$ gives:
>$$
>\begin{gather}
>c_2 = \frac{2(2\sqrt{3})}{\sqrt{3}} = 4, \qquad c_1 = 4 - \frac{2\sqrt{3}}{\sqrt{3}} = 2 \tag{13}
>\end{gather}
>$$
>Direct verification confirms $2(1, 0) + 4\left(\frac{1}{2}, \frac{\sqrt{3}}{2}\right) = (4, 2\sqrt{3}) = b$. Thus $(2, 4)$ in step 13 is the unique crystallographic coordinate tuple of $b$ in the basis $j_1, j_3$.
>
>**Step 3: Spatial Stacking Extension in $\mathbb{R}^3$:**
>Consider $\tilde{j}_1 = (1, 0, 0)$ and $\tilde{j}_3 = \left(\frac{1}{2}, \frac{\sqrt{3}}{2}, 0\right)$ in $\mathbb{R}^3$. Because neither vector is a scalar multiple of the other, $\tilde{j}_1, \tilde{j}_3$ is linearly independent in $\mathbb{R}^3$. Adjoining the standard basis of $\mathbb{R}^3$ produces the spanning list $\tilde{j}_1, \tilde{j}_3, e_1, e_2, e_3$. Executing the reduction scan preserves $\tilde{j}_1$ and $\tilde{j}_3$ and evaluates the remaining three vectors:
>- *Testing $e_1 = (1, 0, 0)$:* Since $e_1 = \tilde{j}_1 \in \operatorname{span}(\tilde{j}_1, \tilde{j}_3)$, delete $e_1$.
>- *Testing $e_2 = (0, 1, 0)$:* Step 12 with $(x_1, x_2) = (0, 1)$ gives $e_2 = -\frac{1}{\sqrt{3}}\tilde{j}_1 + \frac{2}{\sqrt{3}}\tilde{j}_3 \in \operatorname{span}(\tilde{j}_1, \tilde{j}_3)$, so delete $e_2$.
>- *Testing $e_3 = (0, 0, 1)$:* Every vector in $\operatorname{span}(\tilde{j}_1, \tilde{j}_3)$ has third coordinate $0$, whereas $e_3$ has third coordinate $1 \neq 0$; thus $e_3 \notin \operatorname{span}(\tilde{j}_1, \tilde{j}_3)$, so retain $e_3$.
>
>Therefore $\tilde{j}_1, \tilde{j}_3, e_3$ extends the basal basis to a basis of $\mathbb{R}^3$.

>[!example]- Example: Kirchhoff Current-Conservation Subspace Reduction (Electrical Engineering)
>
>**Premise:**
>In a four-branch resistive network, branch currents $I = (I_1, I_2, I_3, I_4) \in \mathbb{R}^4$ (in amperes) satisfying Kirchhoff's current law at two internal nodes form the conservation set:
>$$
>\begin{gather}
>U := \big\{(I_1, I_2, I_3, I_4) \in \mathbb{R}^4 : I_1 - I_2 + I_3 = 0 \text{ and } I_2 + I_3 - I_4 = 0\big\} \tag{14}
>\end{gather}
>$$
>An automated circuit analyzer proposes four candidate mesh-current vectors inside $U$:
>$$
>\begin{gather}
>c_1 := (1, 1, 0, 1), \quad c_2 := (2, 1, -1, 0), \quad c_3 := (0, 1, 1, 2), \quad c_4 := (-1, 0, 1, 1) \tag{15}
>\end{gather}
>$$
>Under an insulation fault, sensor readings record the non-conserving branch current vector $I_{\text{meas}} := (5, 3, -1, 4) \in \mathbb{R}^4$.
>
>**Problem Statement:**
>1. Verify via *Theorem: Subspace Criterion* that $U$ in step 14 is a subspace of $\mathbb{R}^4$, confirm that $c_1, c_2, c_3, c_4$ in step 15 spans $U$, and apply *Theorem: Spanning-List Reduction to a Basis* to prune step 15 to a basis of $U$.
>2. Apply *Theorem: Extension of a Linearly Independent List to a Basis* to the reduced basis from item 1 together with the standard basis $e_1, e_2, e_3, e_4$ of $\mathbb{R}^4$ to construct a basis of $\mathbb{R}^4$.
>3. Form a complementary fault-leakage subspace $W \subseteq \mathbb{R}^4$ satisfying $\mathbb{R}^4 = U \oplus W$ via *Theorem: Existence of Complementary Subspaces in Finite-Dimensional Vector Spaces*, and compute the unique decomposition $I_{\text{meas}} = I_U + I_W$ ($I_U \in U$, $I_W \in W$) and its unique basis coordinates.
>
>**Solution:**
>
>**Step 1: Subspace Verification, Spanning, and Mesh-Current Reduction:**
>The zero vector $(0, 0, 0, 0)$ satisfies both equations of step 14, and because each equation is linear and homogeneous, closure under addition and scalar multiplication holds directly by *Theorem: Subspace Criterion*. Every $I = (I_1, I_2, I_3, I_4) \in U$ satisfies $I_1 = I_2 - I_3$ and $I_4 = I_2 + I_3$. Direct evaluation verifies $c_1, c_2, c_3, c_4 \in U$, and any $I \in U$ satisfies:
>$$
>\begin{gather}
>(I_2 + I_3)c_1 - I_3 c_2 = (I_2 + I_3)(1, 1, 0, 1) - I_3(2, 1, -1, 0) = (I_2 - I_3, I_2, I_3, I_2 + I_3) = I \tag{16}
>\end{gather}
>$$
>Thus step 16 confirms that $c_1, c_2, c_3, c_4$ spans $U$. Applying the reduction scan to step 15:
>- Retain $c_1 \neq (0, 0, 0, 0)$.
>- Retain $c_2 \notin \operatorname{span}(c_1)$ (the fourth entry of $c_2$ is $0$ whereas $c_1$ has fourth entry $1$, forcing any scalar multiple $a c_1 = c_2$ to have $a = 0$ and contradicting $c_2 \neq 0_{\mathbb{R}^4}$).
>- Delete $c_3$, because $c_3 = (0, 1, 1, 2) = 2(1, 1, 0, 1) - (2, 1, -1, 0) = 2c_1 - c_2 \in \operatorname{span}(c_1, c_2)$.
>- Delete $c_4$, because $c_4 = (-1, 0, 1, 1) = (1, 1, 0, 1) - (2, 1, -1, 0) = c_1 - c_2 \in \operatorname{span}(c_1, c_2)$.
>
>Hence $c_1, c_2$ is a basis of $U$.
>
>**Step 2: Extension to a Basis of $\mathbb{R}^4$:**
>Form the spanning list $c_1, c_2, e_1, e_2, e_3, e_4$ of $\mathbb{R}^4$ and run the sequential reduction scan past the linearly independent pair $c_1, c_2$:
>- *Testing $e_1 = (1, 0, 0, 0)$:* Setting $a_1 c_1 + a_2 c_2 = (a_1 + 2a_2, a_1 + a_2, -a_2, a_1) = (1, 0, 0, 0)$ forces $a_1 = 0$ (fourth coordinate) and $a_2 = 0$ (third coordinate), contradicting the first coordinate $1$. Thus $e_1 \notin \operatorname{span}(c_1, c_2)$; retain $e_1$.
>- *Testing $e_2 = (0, 1, 0, 0)$:* Setting $a_1 c_1 + a_2 c_2 + b_1 e_1 = (a_1 + 2a_2 + b_1, a_1 + a_2, -a_2, a_1) = (0, 1, 0, 0)$ forces $a_1 = 0$ and $a_2 = 0$, giving second coordinate $0 \neq 1$. Thus $e_2 \notin \operatorname{span}(c_1, c_2, e_1)$; retain $e_2$.
>- *Testing $e_3 = (0, 0, 1, 0)$:* Direct computation gives $-c_2 + 2e_1 + e_2 = (-2 + 2, -1 + 1, 1, 0) = (0, 0, 1, 0)$, so $e_3 \in \operatorname{span}(c_1, c_2, e_1, e_2)$; delete $e_3$.
>- *Testing $e_4 = (0, 0, 0, 1)$:* Direct computation gives $c_1 - e_1 - e_2 = (1 - 1, 1 - 1, 0, 1) = (0, 0, 0, 1)$, so $e_4 \in \operatorname{span}(c_1, c_2, e_1, e_2)$; delete $e_4$.
>
>The resulting list $c_1, c_2, e_1, e_2$ is a basis of $\mathbb{R}^4$.
>
>**Step 3: Complementary Fault Subspace and Unique Decomposition:**
>Define $W := \operatorname{span}(e_1, e_2) = \{(s, t, 0, 0) : s, t \in \mathbb{R}\}$. By the proof construction of *Theorem: Existence of Complementary Subspaces in Finite-Dimensional Vector Spaces*, $\mathbb{R}^4 = U \oplus W$ (indeed, any $(s, t, 0, 0) \in U \cap W$ satisfies $s - t + 0 = 0$ and $t + 0 - 0 = 0$, forcing $s = t = 0$). Writing $I_{\text{meas}} = (5, 3, -1, 4)$ in the extended basis $c_1, c_2, e_1, e_2$ gives:
>$$
>\begin{gather}
>(a_1 + 2a_2 + b_1,\; a_1 + a_2 + b_2,\; -a_2,\; a_1) = (5, 3, -1, 4) \tag{17}
>\end{gather}
>$$
>Matching the fourth and third coordinates of step 17 yields $a_1 = 4$ and $a_2 = 1$; substituting into the second and first coordinates gives $b_2 = 3 - 4 - 1 = -2$ and $b_1 = 5 - 4 - 2(1) = -1$. Consequently:
>$$
>\begin{gather}
>I_U = 4c_1 + c_2 = (6, 5, -1, 4) \in U, \qquad I_W = -e_1 - 2e_2 = (-1, -2, 0, 0) \in W \tag{18}
>\end{gather}
>$$
>By *Theorem: Unique Representation Criterion for a Basis*, $(4, 1, -1, -2)$ are the unique basis coordinates of $I_{\text{meas}}$, and step 18 uniquely isolates the conserved circulating current $I_U$ from the fault leakage $I_W$.

>[!example]- Example: Lagrange Interpolation Basis for Thermal Sensor Calibration (Aerospace Telemetry)
>
>**Premise:**
>Three surface thermocouples mounted along a thermal protection tile at normalized coordinates $z_0 = -1$, $z_1 = 0$, and $z_2 = 1$ calibrate a quadratic temperature profile $T \in \mathcal{P}_2(\mathbb{R})$ (in kelvin). Define the three cardinal Lagrange polynomials $\ell_0, \ell_1, \ell_2 \in \mathcal{P}_2(\mathbb{R})$ for all $z \in \mathbb{R}$ by:
>$$
>\begin{gather}
>\ell_0(z) := \frac{1}{2}z(z - 1) = \frac{1}{2}z^2 - \frac{1}{2}z, \quad \ell_1(z) := 1 - z^2, \quad \ell_2(z) := \frac{1}{2}z(z + 1) = \frac{1}{2}z^2 + \frac{1}{2}z \tag{19}
>\end{gather}
>$$
>Flight telemetry records the three station temperatures $T(-1) = 120\text{ K}$, $T(0) = 160\text{ K}$, and $T(1) = 240\text{ K}$.
>
>**Problem Statement:**
>1. Prove directly via *Theorem: Unique Representation Criterion for a Basis* that $\ell_0, \ell_1, \ell_2$ in step 19 is a basis of $\mathcal{P}_2(\mathbb{R})$.
>2. Determine the unique calibration polynomial $T \in \mathcal{P}_2(\mathbb{R})$ matching the telemetry readings, and express $T$ in both the Lagrange basis $\ell_0, \ell_1, \ell_2$ and the standard monomial basis $1, z, z^2$.
>3. Define the cumulative partial-sum polynomials $w_1 := \ell_0$, $w_2 := \ell_0 + \ell_1$, and $w_3 := \ell_0 + \ell_1 + \ell_2$. Invoke *Corollary: Basis Preservation under Partial-Sum Transformations* to prove that $w_1, w_2, w_3$ is a basis of $\mathcal{P}_2(\mathbb{R})$, simplify $w_3(z)$ explicitly, and find the unique coordinates $(d_1, d_2, d_3)$ of $T$ in the basis $w_1, w_2, w_3$.
>
>**Solution:**
>
>**Step 1: Basis Verification via the Unique Representation Criterion:**
>Direct evaluation of step 19 at $z_0 = -1$, $z_1 = 0$, and $z_2 = 1$ gives $\ell_j(z_k) = 1$ when $j = k$ and $\ell_j(z_k) = 0$ when $j \neq k$. Suppose any polynomial $p(z) = a_0 + a_1 z + a_2 z^2 \in \mathcal{P}_2(\mathbb{R})$ admits a representation $p = c_0 \ell_0 + c_1 \ell_1 + c_2 \ell_2$. Evaluating both sides at $z = -1, 0, 1$ forces:
>$$
>\begin{gather}
>c_0 = p(-1), \qquad c_1 = p(0), \qquad c_2 = p(1) \tag{20}
>\end{gather}
>$$
>proving that at most one scalar triple $(c_0, c_1, c_2)$ can represent $p$. Conversely, substituting $p(-1) = a_0 - a_1 + a_2$, $p(0) = a_0$, and $p(1) = a_0 + a_1 + a_2$ into $p(-1)\ell_0(z) + p(0)\ell_1(z) + p(1)\ell_2(z)$ yields:
>$$
>\begin{align}
>(a_0 - a_1 + a_2)\left(\frac{1}{2}z^2 - \frac{1}{2}z\right) + a_0(1 - z^2) + (a_0 + a_1 + a_2)\left(\frac{1}{2}z^2 + \frac{1}{2}z\right) &= a_0 + a_1 z + a_2 z^2 = p(z) \tag{21}
>\end{align}
>$$
>Because step 20 and step 21 show that every $p \in \mathcal{P}_2(\mathbb{R})$ has one and only one representation as a linear combination of $\ell_0, \ell_1, \ell_2$, *Theorem: Unique Representation Criterion for a Basis* establishes that $\ell_0, \ell_1, \ell_2$ is a basis of $\mathcal{P}_2(\mathbb{R})$.
>
>**Step 2: Unique Telemetry Reconstruction:**
>Substituting the measured temperatures $T(-1) = 120$, $T(0) = 160$, and $T(1) = 240$ into step 20 gives the unique Lagrange-basis expansion:
>$$
>\begin{gather}
>T(z) = 120 \ell_0(z) + 160 \ell_1(z) + 240 \ell_2(z) \tag{22}
>\end{gather}
>$$
>Expanding step 22 using step 19 converts $T$ into the standard basis $1, z, z^2$:
>$$
>\begin{gather}
>T(z) = 120\left(\frac{1}{2}z^2 - \frac{1}{2}z\right) + 160(1 - z^2) + 240\left(\frac{1}{2}z^2 + \frac{1}{2}z\right) = 160 + 60z + 20z^2 \tag{23}
>\end{gather}
>$$
>Evaluating step 23 confirms $T(-1) = 120$, $T(0) = 160$, and $T(1) = 240$.
>
>**Step 3: Partial-Sum Basis Transformation:**
>Because $\ell_0, \ell_1, \ell_2$ is a basis of $\mathcal{P}_2(\mathbb{R})$, *Corollary: Basis Preservation under Partial-Sum Transformations* proves immediately that $w_1 = \ell_0$, $w_2 = \ell_0 + \ell_1$, and $w_3 = \ell_0 + \ell_1 + \ell_2$ form a basis of $\mathcal{P}_2(\mathbb{R})$. Adding the three formulas in step 19 gives:
>$$
>\begin{gather}
>w_3(z) = \left(\frac{1}{2}z^2 - \frac{1}{2}z\right) + (1 - z^2) + \left(\frac{1}{2}z^2 + \frac{1}{2}z\right) = 1 \tag{24}
>\end{gather}
>$$
>For $T = d_1 w_1 + d_2 w_2 + d_3 w_3 = (d_1 + d_2 + d_3)\ell_0 + (d_2 + d_3)\ell_1 + d_3 \ell_2$, equating coefficients against step 22 via uniqueness in the basis $\ell_0, \ell_1, \ell_2$ yields $d_3 = 240$, $d_2 = 160 - 240 = -80$, and $d_1 = 120 - 160 = -40$. Thus $T = -40 w_1 - 80 w_2 + 240 w_3$, encoding the consecutive station temperature differences $T(-1) - T(0) = -40\text{ K}$ and $T(0) - T(1) = -80\text{ K}$ alongside the uniform thermal baseline $240 w_3(z) = 240\text{ K}$ of step 24.

>[!example]- Example: Coupled Mechanical Modes and Non-Unique Complementary Subspaces (Classical Mechanics)
>
>**Premise:**
>Three identical coupled masses translating along a linear track have instantaneous coordinate displacements $x = (x_1, x_2, x_3) \in \mathbb{R}^3$. Uniform rigid-body translation spans the subspace:
>$$
>\begin{gather}
>U := \operatorname{span}((1, 1, 1)) = \big\{(c, c, c) : c \in \mathbb{R}\big\} \subseteq \mathbb{R}^3 \tag{25}
>\end{gather}
>$$
>To separate rigid-body motion from internal distortion, compare two alternative complementary subspaces:
>$$
>\begin{gather}
>W_1 := \big\{(x_1, x_2, x_3) \in \mathbb{R}^3 : x_1 + x_2 + x_3 = 0\big\}, \qquad W_2 := \big\{(0, x_2, x_3) \in \mathbb{R}^3 : x_2, x_3 \in \mathbb{R}\big\} \tag{26}
>\end{gather}
>$$
>At a given instant, the system occupies the displacement state $x = (2, 5, 8) \in \mathbb{R}^3$.
>
>**Problem Statement:**
>1. Exhibit a basis of $U$ in step 25, a basis of $W_1$, and a basis of $W_2$ in step 26, and verify that $W_1 \neq W_2$.
>2. Prove via *Theorem: Intersection Criterion for Direct Sums of Two Subspaces* that both $\mathbb{R}^3 = U \oplus W_1$ and $\mathbb{R}^3 = U \oplus W_2$ hold.
>3. Apply *Proposition: Concatenation of Bases for Direct Sums* to construct two resulting bases $B_1$ and $B_2$ of $\mathbb{R}^3$, and compare the unique decompositions of $x = (2, 5, 8)$ across $U \oplus W_1$ and $U \oplus W_2$.
>
>**Solution:**
>
>**Step 1: Modal Subspace Bases and Non-Equality of $W_1$ and $W_2$:**
>Because $(1, 1, 1) \neq (0, 0, 0)$, the single-vector list $u_1 := (1, 1, 1)$ is linearly independent and spans $U$ in step 25, forming a basis of $U$. From item 6 of *Example: Bases and Non-Bases in $\mathbb{F}^n$, Subspaces, and $\mathcal{P}_m(\mathbb{F})$*, the list $w_1 := (1, -1, 0), w_2 := (1, 0, -1)$ is a basis of the zero-sum vibrational subspace $W_1$. For $W_2$ in step 26, every $(0, x_2, x_3) \in W_2$ equals $x_2(0, 1, 0) + x_3(0, 0, 1)$ and $a_2(0, 1, 0) + a_3(0, 0, 1) = (0, 0, 0)$ forces $a_2 = a_3 = 0$, so $e_2 := (0, 1, 0), e_3 := (0, 0, 1)$ is a basis of $W_2$. Because $w_1 = (1, -1, 0) \in W_1$ has first coordinate $1 \neq 0$, $w_1 \notin W_2$, proving $W_1 \neq W_2$.
>
>**Step 2: Direct-Sum Proofs for Both Complements:**
>Apply *Theorem: Intersection Criterion for Direct Sums of Two Subspaces* to both pairs:
>- *Pair $(U, W_1)$:* For any $(x_1, x_2, x_3) \in \mathbb{R}^3$, setting $c := \frac{x_1 + x_2 + x_3}{3}$ decomposes:
>$$
>\begin{gather}
>(x_1, x_2, x_3) = (c, c, c) + (x_1 - c, x_2 - c, x_3 - c) \tag{27}
>\end{gather}
>$$
>where $(c, c, c) \in U$ and $(x_1 - c) + (x_2 - c) + (x_3 - c) = 0$, placing the second term in $W_1$. If $(c, c, c) \in U \cap W_1$, then $c + c + c = 3c = 0$, forcing $c = 0$ and hence $U \cap W_1 = \{0_{\mathbb{R}^3}\}$. Thus $\mathbb{R}^3 = U \oplus W_1$.
>- *Pair $(U, W_2)$:* Every $(x_1, x_2, x_3) \in \mathbb{R}^3$ decomposes as:
>$$
>\begin{gather}
>(x_1, x_2, x_3) = (x_1, x_1, x_1) + (0, x_2 - x_1, x_3 - x_1) \in U + W_2 \tag{28}
>\end{gather}
>$$
>If $(c, c, c) \in U \cap W_2$, membership in $W_2$ forces the first coordinate $c = 0$, giving $U \cap W_2 = \{0_{\mathbb{R}^3}\}$. Thus $\mathbb{R}^3 = U \oplus W_2$.
>
>**Step 3: Concatenated Bases and Distinct Rigid-Body Projections:**
>By *Proposition: Concatenation of Bases for Direct Sums*, concatenating the bases of $U$ with those of $W_1$ and $W_2$ certifies both:
>- $B_1$: $(1, 1, 1),\, (1, -1, 0),\, (1, 0, -1)$
>- $B_2$: $(1, 1, 1),\, (0, 1, 0),\, (0, 0, 1)$
>
>as bases of $\mathbb{R}^3$. Evaluating step 27 at $x = (2, 5, 8)$ yields $c = \frac{2 + 5 + 8}{3} = 5$, giving:
>$$
>\begin{gather}
>(2, 5, 8) = (5, 5, 5) + (-3, 0, 3) = 5(1, 1, 1) + 0(1, -1, 0) - 3(1, 0, -1) \tag{29}
>\end{gather}
>$$
>Evaluating step 28 at $x = (2, 5, 8)$ yields $x_1 = 2$, giving:
>$$
>\begin{gather}
>(2, 5, 8) = (2, 2, 2) + (0, 3, 6) = 2(1, 1, 1) + 3(0, 1, 0) + 6(0, 0, 1) \tag{30}
>\end{gather}
>$$
>Comparing step 29 and step 30 demonstrates that even though $U$ is fixed, its assigned rigid-body amplitude shifts from $5$ (center-of-mass translation relative to $W_1$) to $2$ (anchor-mass translation relative to $W_2$) because the complementary subspace is not unique.

>[!example]- Example: Complexified Harmonic Polarization Phasors (Electromagnetism and Optics)
>
>**Premise:**
>Monochromatic plane-wave electric fields transverse to the propagation axis have real instantaneous transverse amplitudes in $V := \mathbb{R}^2$ and harmonic complex phasor representations in the complexification $(\mathbb{R}^2)_{\mathbb{C}}$ defined in [[Chapter 2 - Axiomatic Vector Spaces and Elementary Properties]], whose elements are written $u + iv$ ($u, v \in \mathbb{R}^2$) with zero vector $0_{\mathbb{R}^2} + i0_{\mathbb{R}^2}$ and complex scalar multiplication $(a + bi)(u + iv) = (au - bv) + i(av + bu)$.
>
>Consider the diagonal real linear-polarization vectors $p_1 := (1, 1)$ and $p_2 := (1, -1)$ in $\mathbb{R}^2$, the standard vectors $e_1 := (1, 0)$ and $e_2 := (0, 1)$ in $\mathbb{R}^2$, and the concrete elliptically polarized phasor:
>$$
>\begin{gather}
>E := (3, 1) + i(-1, 5) \in (\mathbb{R}^2)_{\mathbb{C}} \tag{31}
>\end{gather}
>$$
>
>**Problem Statement:**
>1. Prove that $p_1, p_2$ is a basis of $\mathbb{R}^2$ (as a real vector space), and apply *Proposition: Basis Preservation under Complexification* to conclude that $\tilde{p}_1 := p_1 + i0_{\mathbb{R}^2}$ and $\tilde{p}_2 := p_2 + i0_{\mathbb{R}^2}$ form a basis of $(\mathbb{R}^2)_{\mathbb{C}}$ (as a complex vector space).
>2. Find the unique complex coordinates $(z_1, z_2) \in \mathbb{C}^2$ representing the phasor $E$ in step 31 relative to the complexified basis $\tilde{p}_1, \tilde{p}_2$.
>3. Define the helical polarization vectors $c_+ := e_1 + i e_2 = (1, 0) + i(0, 1)$ and $c_- := e_1 + i(-e_2) = (1, 0) + i(0, -1)$ and the complex subspaces $V_+ := \operatorname{span}(c_+)$ and $V_- := \operatorname{span}(c_-)$ of $(\mathbb{R}^2)_{\mathbb{C}}$. Prove that $(\mathbb{R}^2)_{\mathbb{C}} = V_+ \oplus V_-$, deduce via *Proposition: Concatenation of Bases for Direct Sums* that $c_+, c_-$ is a basis of $(\mathbb{R}^2)_{\mathbb{C}}$, and decompose $E$ in step 31 uniquely across $V_+ \oplus V_-$.
>
>**Solution:**
>
>**Step 1: Real Diagonal Basis and Complexified Lift:**
>Every $(x_1, x_2) \in \mathbb{R}^2$ expands as $\frac{x_1 + x_2}{2}(1, 1) + \frac{x_1 - x_2}{2}(1, -1)$, so $p_1, p_2$ spans $\mathbb{R}^2$. Because $(1, -1)$ is not a real scalar multiple of $(1, 1)$, $p_1, p_2$ is linearly independent and hence a basis of $\mathbb{R}^2$. By *Proposition: Basis Preservation under Complexification*, the embedded real-slice vectors:
>$$
>\begin{gather}
>\tilde{p}_1 := (1, 1) + i(0, 0), \qquad \tilde{p}_2 := (1, -1) + i(0, 0) \tag{32}
>\end{gather}
>$$
>form a basis of $(\mathbb{R}^2)_{\mathbb{C}}$ as a complex vector space.
>
>**Step 2: Unique Diagonal Phasor Coordinates:**
>Write $z_1 = a_1 + b_1 i$ and $z_2 = a_2 + b_2 i$ with $a_1, b_1, a_2, b_2 \in \mathbb{R}$. By the complexification multiplication rule on step 32, $(a_k + b_k i)(p_k + i0_{\mathbb{R}^2}) = (a_k p_k) + i(b_k p_k)$, so $z_1 \tilde{p}_1 + z_2 \tilde{p}_2 = E$ becomes:
>$$
>\begin{gather}
>\big(a_1(1, 1) + a_2(1, -1)\big) + i\big(b_1(1, 1) + b_2(1, -1)\big) = (3, 1) + i(-1, 5) \tag{33}
>\end{gather}
>$$
>Equating real and imaginary channels in step 33 gives $a_1 + a_2 = 3$, $a_1 - a_2 = 1$ (forcing $a_1 = 2$, $a_2 = 1$) and $b_1 + b_2 = -1$, $b_1 - b_2 = 5$ (forcing $b_1 = 2$, $b_2 = -3$). By *Theorem: Unique Representation Criterion for a Basis*, the unique complex coordinates of $E$ in $\tilde{p}_1, \tilde{p}_2$ are $z_1 = 2 + 2i$ and $z_2 = 1 - 3i$, giving:
>$$
>\begin{gather}
>E = (2 + 2i)\tilde{p}_1 + (1 - 3i)\tilde{p}_2 \tag{34}
>\end{gather}
>$$
>
>**Step 3: Helical Direct Sum and Concatenated Basis Decomposition:**
>For any $u + iv = (u_1, u_2) + i(v_1, v_2) \in (\mathbb{R}^2)_{\mathbb{C}}$ and complex scalars $z_+ = \alpha_+ + \beta_+ i$, $z_- = \alpha_- + \beta_- i$ ($\alpha_\pm, \beta_\pm \in \mathbb{R}$), expanding $z_+ c_+ + z_- c_-$ yields:
>$$
>\begin{align}
>z_+ c_+ + z_- c_- &= \big((\alpha_+ + \alpha_-,\, -\beta_+ + \beta_-)\big) + i\big((\beta_+ + \beta_-,\, \alpha_+ - \alpha_-)\big) \tag{35}
>\end{align}
>$$
>Equating step 35 to $(u_1, u_2) + i(v_1, v_2)$ determines $\alpha_\pm$ and $\beta_\pm$ uniquely for every $u + iv \in (\mathbb{R}^2)_{\mathbb{C}}$:
>$$
>\begin{gather}
>\alpha_+ = \frac{u_1 + v_2}{2}, \quad \alpha_- = \frac{u_1 - v_2}{2}, \quad \beta_+ = \frac{v_1 - u_2}{2}, \quad \beta_- = \frac{v_1 + u_2}{2} \tag{36}
>\end{gather}
>$$
>Because step 36 generates every element of $(\mathbb{R}^2)_{\mathbb{C}}$ as a sum in $V_+ + V_-$ and forces $z_+ = z_- = 0$ when $u + iv = 0_{\mathbb{R}^2} + i0_{\mathbb{R}^2}$, *Theorem: Zero-Representation Criterion for Direct Sums* in [[Chapter 3 - Subspaces, Sums, and Direct Sums]] proves $(\mathbb{R}^2)_{\mathbb{C}} = V_+ \oplus V_-$. Since $c_+$ is a nonzero vector spanning $V_+$ and $c_-$ is a nonzero vector spanning $V_-$, $c_+$ is a basis of $V_+$ and $c_-$ is a basis of $V_-$, so *Proposition: Concatenation of Bases for Direct Sums* confirms that $c_+, c_-$ is a basis of $(\mathbb{R}^2)_{\mathbb{C}}$. Finally, evaluating step 36 on $E = (3, 1) + i(-1, 5)$ produces $\alpha_+ = 4$, $\beta_+ = -1$, $\alpha_- = -1$, and $\beta_- = 0$, giving the unique helical decomposition:
>$$
>\begin{gather}
>E = (4 - i)c_+ + (-1)c_- = \big((4, 1) + i(-1, 4)\big) + \big((-1, 0) + i(0, 1)\big) \tag{37}
>\end{gather}
>$$
>comparing step 37 directly with step 34 while separating $E$ into its left-circular and right-circular polarization modes in $V_+ \oplus V_-$.

