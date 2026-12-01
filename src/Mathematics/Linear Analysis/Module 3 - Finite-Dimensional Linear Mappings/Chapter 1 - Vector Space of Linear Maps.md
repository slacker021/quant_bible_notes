---
dg-publish: true
---
# Vector Space of Linear Maps
Modules 1 and 2 established the internal architecture of vector spaces over $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$: closure under addition and scalar multiplication, subspaces and direct sums, linear independence, spanning, bases, and dimension. In isolation, however, vector spaces remain static containers of states. The central objects of linear analysis are the mappings between vector spaces that preserve their linear algebraic structure.

Throughout this chapter, $\mathbb{F}$ denotes either $\mathbb{R}$ or $\mathbb{C}$, and $U$, $V$, and $W$ denote vector spaces over $\mathbb{F}$. Extending the set-theoretic formalism of functions in [[Chapter 4 - Functions and Cardinality]], this chapter defines linear maps, establishes their complete determination on a basis via the Linear Map Lemma, equips the set of all linear maps from $V$ to $W$ with its own vector space structure, and analyzes the noncommutative algebra formed by composing linear operators on $V$.

---
# Definition, Canonical Examples, and Elementary Preservation

### Linear Maps and the Space $\mathcal{L}(V, W)$
A function $T : V \to W$ in the sense of [[Chapter 4 - Functions and Cardinality]] preserves the vector space structure of $V$ precisely when it commutes with both vector addition and scalar multiplication:
$$
\begin{align}
& \textbf{Definition: Linear Map} \\[5mm]
& \quad \text{Let } V \text{ and } W \text{ be vector spaces over } \mathbb{F}. \text{ A \textit{linear map} (also called a \textit{linear transformation})} \\[2mm]
& \quad \text{from } V \text{ to } W \text{ is a function } T : V \to W \text{ satisfying the following two conditions:} \\[3.5mm]
& \qquad \text{1. \textit{Additivity:}} \quad T(u + v) = Tu + Tv \quad \text{for all } u, v \in V. \\[2mm]
& \qquad \text{2. \textit{Homogeneity:}} \quad T(\lambda v) = \lambda(Tv) \quad \text{for all } \lambda \in \mathbb{F} \text{ and all } v \in V.
\end{align}
$$
For linear maps, the shorthand juxtaposition $Tv$ is routinely used alongside the standard function notation $T(v)$, and parentheses in expressions such as $\lambda(Tv)$ may be written as $\lambda Tv$ whenever unambiguous.

>[!danger]+ Intuition: Structure-Preserving Mappings Between Vector Spaces
>Additivity means that combining two input states $u$ and $v$ before applying $T$ yields the same output as applying $T$ separately to $u$ and $v$ and combining the outputs in $W$. Homogeneity means that scaling an input state by $\lambda$ simply scales the resulting output by the exact same factor $\lambda$. Together, these two laws guarantee that $T$ respects every linear relationship inside $V$: straight lines through the origin map to points or lines through the origin, and superposition of inputs translates directly into superposition of outputs.

Collecting all linear maps sharing a common domain $V$ and codomain $W$ isolates a distinguished subset of the function space $W^V$ defined in [[Chapter 2 - Axiomatic Vector Spaces and Elementary Properties]], together with two universal benchmark maps:
$$
\begin{align}
& \textbf{Definition: Space of Linear Maps, Zero Map, and Identity Operator} \\[5mm]
& \quad \text{Let } V \text{ and } W \text{ be vector spaces over } \mathbb{F}. \\[3.5mm]
& \qquad \text{1. The set of all linear maps from } V \text{ to } W \text{ is denoted by } \mathcal{L}(V, W). \\[2mm]
& \qquad \text{2. The set of all linear maps from } V \text{ to itself is denoted by } \mathcal{L}(V) := \mathcal{L}(V, V). \\[3.5mm]
& \qquad \text{3. The \textit{zero linear map} } 0_{\mathcal{L}(V, W)} \in \mathcal{L}(V, W) \text{ (often abbreviated } 0 \text{ when clear from context)} \\[2mm]
& \qquad \quad \text{is the function defined by } 0_{\mathcal{L}(V, W)} v := 0_W \text{ for every } v \in V. \\[3.5mm]
& \qquad \text{4. The \textit{identity operator} } I_V \in \mathcal{L}(V) \text{ (often abbreviated } I \text{ when clear from context)} \\[2mm]
& \qquad \quad \text{is the function defined by } I_V v := v \text{ for every } v \in V.
\end{align}
$$

>[!example]- Example: Canonical Linear Maps Across Coordinate, Polynomial, and Sequence Spaces
>Each of the following mappings satisfies both additivity and homogeneity and therefore belongs to the indicated space of linear maps:
>1. **Zero Linear Map ($0_{\mathcal{L}(V, W)} \in \mathcal{L}(V, W)$):** Because $0_W + 0_W = 0_W$ and $\lambda 0_W = 0_W$ for all $\lambda \in \mathbb{F}$, the constant zero map is linear. Context distinguishes the mapping $0_{\mathcal{L}(V, W)} : V \to W$ from the scalar $0_{\mathbb{F}}$ and the additive identities $0_V$ and $0_W$.
>2. **Identity Operator ($I_V \in \mathcal{L}(V)$):** Directly from definition, $I_V(u + v) = u + v = I_V u + I_V v$ and $I_V(\lambda v) = \lambda v = \lambda(I_V v)$.
>3. **Differentiation ($D \in \mathcal{L}(\mathcal{P}(\mathbb{R}))$):** Defining $Dp := p'$ on the polynomial space $\mathcal{P}(\mathbb{R})$ yields a linear map because $(f + g)' = f' + g'$ and $(\lambda f)' = \lambda f'$ for all differentiable functions $f, g$ and $\lambda \in \mathbb{R}$ (see [[Proof of The Linearity of Differentiation]]).
>4. **Definite Integration ($T \in \mathcal{L}(\mathcal{P}(\mathbb{R}), \mathbb{R})$):** Defining $Tp := \int_0^1 p(x)\,dx$ yields a linear map into $\mathbb{R}$ because $\int_0^1 (p + q) = \int_0^1 p + \int_0^1 q$ and $\int_0^1 (\lambda p) = \lambda \int_0^1 p$ (see [[Proof of the Linearity of the Riemann Integral]]).
>5. **Multiplication by $x^2$ ($T \in \mathcal{L}(\mathcal{P}(\mathbb{R}))$):** Defining $(Tp)(x) := x^2 p(x)$ for each $x \in \mathbb{R}$ preserves polynomials and satisfies $x^2(p(x) + q(x)) = x^2 p(x) + x^2 q(x)$ and $x^2(\lambda p(x)) = \lambda(x^2 p(x))$.
>6. **Backward Shift ($T \in \mathcal{L}(\mathbb{F}^\infty)$):** On the sequence space $\mathbb{F}^\infty$ defined in [[Chapter 2 - Axiomatic Vector Spaces and Elementary Properties]], the map $T(x_1, x_2, x_3, \dots) := (x_2, x_3, \dots)$ is linear under entrywise sequence operations.
>7. **Linear Map from $\mathbb{R}^3$ to $\mathbb{R}^2$:** Defining $T(x, y, z) := (2x - y + 3z, 7x + 5y - 6z)$ produces a member of $\mathcal{L}(\mathbb{R}^3, \mathbb{R}^2)$ by coordinatewise distributivity in $\mathbb{R}$.
>8. **Scalar-Coefficient Maps from $\mathbb{F}^n$ to $\mathbb{F}^m$:** For positive integers $m, n$ and arbitrary scalars $A_{j, k} \in \mathbb{F}$ ($1 \le j \le m$, $1 \le k \le n$), defining $T \in \mathcal{L}(\mathbb{F}^n, \mathbb{F}^m)$ by
>$$
>\begin{gather}
>T(x_1, \dots, x_n) := \left(\sum_{k=1}^n A_{1, k} x_k, \dots, \sum_{k=1}^n A_{m, k} x_k\right) \tag{1}
>\end{gather}
>$$
>yields a linear map by the field axioms of [[Chapter 1 - Scalar Fields and Coordinate Spaces]].
>9. **Polynomial Right-Composition ($T \in \mathcal{L}(\mathcal{P}(\mathbb{R}))$):** Fixing a polynomial $q \in \mathcal{P}(\mathbb{R})$ and defining $(Tp)(x) := p(q(x))$ produces a linear map because $(p_1 + p_2)(q(x)) = p_1(q(x)) + p_2(q(x))$ and $(\lambda p)(q(x)) = \lambda p(q(x))$.

>[!warning]+ Warning: Nonlinear Affine Functions, Left-Composition, and Independence of Axioms
>Careful verification of both axioms in *Definition: Linear Map* prevents four recurrent errors:
>1. **Affine Functions ($f(x) = mx + b$ with $b \neq 0$):** Although elementary algebra calls $f(x) = mx + b$ a "linear function," $f : \mathbb{R} \to \mathbb{R}$ fails additivity whenever $b \neq 0$, because $f(0 + 0) = b \neq 2b = f(0) + f(0)$. Hence $f \in \mathcal{L}(\mathbb{R})$ if and only if $b = 0$.
>2. **Left-Composition on $\mathcal{P}(\mathbb{R})$:** Reversing the composition order in item 9 of the preceding example by fixing $q \in \mathcal{P}(\mathbb{R})$ and defining $Tp := q \circ p$ fails linearity in general. For example, taking $q(x) := x^2$ and $p(x) := x$ gives $(T(2p))(x) = (2x)^2 = 4x^2 \neq 2x^2 = 2(Tp)(x)$, violating homogeneity; even taking the constant polynomial $q(x) := 1$ yields $T(0_{\mathcal{P}(\mathbb{R})}) = 1 \neq 0_{\mathcal{P}(\mathbb{R})}$.
>3. **Homogeneity Without Additivity:** The function $\varphi : \mathbb{R}^2 \to \mathbb{R}$ defined by $\varphi(x, y) := \sqrt[3]{x^3 + y^3}$ satisfies $\varphi(a(x, y)) = \sqrt[3]{a^3(x^3 + y^3)} = a\varphi(x, y)$ for all $a \in \mathbb{R}$ and $(x, y) \in \mathbb{R}^2$, yet $\varphi((1, 0) + (0, 1)) = \varphi(1, 1) = \sqrt[3]{2} \neq 2 = \varphi(1, 0) + \varphi(0, 1)$. Thus homogeneity alone does not imply linearity.
>4. **Additivity Without Homogeneity:** Viewing $\mathbb{C}$ as a complex vector space over $\mathbb{C}$, complex conjugation $\varphi : \mathbb{C} \to \mathbb{C}$ defined by $\varphi(z) := \bar{z}$ satisfies $\varphi(w + z) = \overline{w + z} = \bar{w} + \bar{z} = \varphi(w) + \varphi(z)$ for all $w, z \in \mathbb{C}$, yet $\varphi(i \cdot 1) = \overline{i} = -i \neq i = i\varphi(1)$. Thus additivity alone does not imply linearity.

### Preservation of Zero, Additive Inverses, and Finite Linear Combinations
Combining additivity and homogeneity forces every linear map to preserve the additive identity, additive inverses, and arbitrary finite linear combinations:
$$
\begin{align}
& \textbf{Proposition: Preservation of Additive Identity, Inverses, and Finite Linear Combinations} \\[5mm]
& \quad \text{Let } T \in \mathcal{L}(V, W). \text{ Then:} \\[3.5mm]
& \qquad \text{1. } T(0_V) = 0_W. \\[2mm]
& \qquad \text{2. } T(-v) = -Tv \quad \text{for every } v \in V. \\[2mm]
& \qquad \text{3. For every positive integer } m\text{, scalars } c_1, \dots, c_m \in \mathbb{F}\text{, and vectors } v_1, \dots, v_m \in V\text{,} \\[2mm]
& \qquad \quad T\!\left(\sum_{k=1}^m c_k v_k\right) = \sum_{k=1}^m c_k T(v_k).
\end{align}
$$
(see [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]])

In particular, item 1 provides an immediate falsification test for nonlinearity: any function $f : V \to W$ satisfying $f(0_V) \neq 0_W$ (such as $f(x) = mx + b$ with $b \neq 0$, or nonlinear perturbations like $T(x, y, z) = (2x - 4y + 3z + b, 6x)$ with $b \neq 0$) cannot belong to $\mathcal{L}(V, W)$. Similarly, item 3 shows that knowing the action of $T$ on a generating set determines the action of $T$ on every vector in its span.

---
# Basis Prescription, Representation, and Extension

### The Linear Map Lemma
Item 3 of *Proposition: Preservation of Additive Identity, Inverses, and Finite Linear Combinations* implies that any linear map $T \in \mathcal{L}(V, W)$ satisfies $T(c_1 v_1 + \cdots + c_n v_n) = c_1 Tv_1 + \cdots + c_n Tv_n$. When $v_1, \dots, v_n$ is a basis of $V$, *Theorem: Unique Representation Criterion for a Basis* in [[Chapter 2 - Bases]] guarantees that every $v \in V$ expands in one and only one way as $v = c_1 v_1 + \cdots + c_n v_n$, allowing the images $Tv_1, \dots, Tv_n$ to be assigned freely and uniquely:
$$
\begin{align}
& \textbf{Lemma: The Linear Map Lemma} \\[5mm]
& \quad \text{1. Suppose } v_1, \dots, v_n \text{ is a basis of } V \text{ and } w_1, \dots, w_n \in W \text{ are arbitrary vectors in } W. \\[2mm]
& \qquad \text{Then there exists a unique linear map } T \in \mathcal{L}(V, W) \text{ such that} \\[3.5mm]
& \qquad \qquad Tv_k = w_k \quad \text{for each } k \in \{1, \dots, n\}, \\[3.5mm]
& \qquad \text{given explicitly by } T(c_1 v_1 + \cdots + c_n v_n) := c_1 w_1 + \cdots + c_n w_n \text{ for all } c_1, \dots, c_n \in \mathbb{F}. \\[3.5mm]
& \quad \text{2. In the degenerate case } V = \{0_V\} \text{ (where the empty list } () \text{ of length } n = 0 \text{ is the unique basis of } V\text{),} \\[2mm]
& \qquad \text{the unique linear map from } \{0_V\} \text{ to } W \text{ is the zero linear map } 0_{\mathcal{L}(\{0_V\}, W)}.
\end{align}
$$
(see [[Proof of the Linear Map Lemma]])

>[!danger]+ Intuition: Free Prescription and Total Determination on a Basis
>*Lemma: The Linear Map Lemma* splits into two complementary guarantees. Its *existence* clause asserts complete freedom on a basis: regardless of the dimension of $V$ or the structure of $W$, any list of target vectors $w_1, \dots, w_n \in W$ can be realized as the images of the basis vectors $v_1, \dots, v_n$ without internal contradiction, because no nontrivial linear combination of $v_1, \dots, v_n$ equals $0_V$. Its *uniqueness* clause asserts total rigidity once those images are chosen: specifying $T$ on just $n$ basis vectors locks down $T(v)$ at all infinitely many vectors $v \in V$.

```easy-tikz
title $\text{The Linear Map Lemma: Basis Prescription } (v_1, v_2) \mapsto (w_1, w_2)$
xlabel $x_1$
ylabel $x_2$
show x from -0.2 to 11.8 and y from -0.2 to 5.2
axes on the edges
equal scale
size 12 x 8
draw a segment from (5.6, 0.2) to (5.6, 4.9), in gray, dashed
draw an arrow from (1.2, 1.2) to (3.0, 1.6) in teal, very thick
draw an arrow from (1.2, 1.2) to (1.8, 3.0) in orange, very thick
draw a segment from (3.9, 1.8) to (4.5, 3.6), in orange, dashed
draw a segment from (1.8, 3.0) to (4.5, 3.6), in teal, dashed
draw an arrow from (1.2, 1.2) to (4.5, 3.6) in green, very thick
draw an arrow from (4.8, 2.5) to (6.4, 2.5) in red, very thick
draw an arrow from (7.2, 1.1) to (9.2, 1.4) in teal, very thick
draw an arrow from (7.2, 1.1) to (7.9, 3.0) in orange, very thick
draw a segment from (10.2, 1.55) to (10.9, 3.45), in orange, dashed
draw a segment from (7.9, 3.0) to (10.9, 3.45), in teal, dashed
draw an arrow from (7.2, 1.1) to (10.9, 3.45) in green, very thick
mark (1.2, 1.2), in black, small
mark (3.0, 1.6), in teal, large
mark (1.8, 3.0), in orange, large
mark (4.5, 3.6), in green, large
mark (7.2, 1.1), in black, small
mark (9.2, 1.4), in teal, large
mark (7.9, 3.0), in orange, large
mark (10.9, 3.45), in green, large
write "$V \\text{ (Domain)}$" at (2.8, 4.6) in black, above
write "$W \\text{ (Codomain)}$" at (8.9, 4.6) in black, above
write "$0_V$" at (1.0, 1.0) in black, left
write "$0_W$" at (7.0, 0.9) in black, left
write "$v_1$" at (2.3, 1.25) in teal, below
write "$v_2$" at (1.5, 2.3) in orange, left
write "$v = c_1 v_1 + c_2 v_2$" at (3.2, 3.8) in green, above
write "$T$" at (5.1, 2.5) in red
write "$w_1 = T v_1$" at (8.4, 1.05) in teal, below
write "$w_2 = T v_2$" at (7.5, 2.3) in orange, left
write "$Tv = c_1 w_1 + c_2 w_2$" at (9.4, 3.65) in green, above
```

>[!question]+ Application: Parameterizing Linear Models via Basis Responses
>In experimental physics, structural testing, and linear systems identification, determining a linear response map $T \in \mathcal{L}(V, W)$ does not require measuring every state in $V$. Once a basis $v_1, \dots, v_n$ of elementary test modes is selected, measuring only the $n$ basis responses $w_k := Tv_k$ suffices via *Lemma: The Linear Map Lemma* to reconstruct the output $Tv$ for every superposition of modes in $V$.

### Coordinate Representation, Independence Preservation, and Linearly Dependent Obstructions
Applying *Lemma: The Linear Map Lemma* to the standard basis $e_1, \dots, e_n$ of $\mathbb{F}^n$ from [[Chapter 2 - Bases]] demonstrates that step 1 is not merely an example of a map in $\mathcal{L}(\mathbb{F}^n, \mathbb{F}^m)$—every linear map between finite-dimensional coordinate spaces assumes that exact scalar-coefficient form:
$$
\begin{align}
& \textbf{Proposition: Canonical Coordinate Representation of Linear Maps from } \mathbb{F}^n \textbf{ to } \mathbb{F}^m \\[5mm]
& \quad \text{Let } m \text{ and } n \text{ be positive integers, and suppose } T \in \mathcal{L}(\mathbb{F}^n, \mathbb{F}^m). \text{ Then there exist unique scalars} \\[2mm]
& \quad A_{j, k} \in \mathbb{F} \text{ for } j \in \{1, \dots, m\} \text{ and } k \in \{1, \dots, n\} \text{ such that for every } (x_1, \dots, x_n) \in \mathbb{F}^n\text{,} \\[3.5mm]
& \qquad \qquad T(x_1, \dots, x_n) = \left(\sum_{k=1}^n A_{1, k} x_k, \dots, \sum_{k=1}^n A_{m, k} x_k\right).
\end{align}
$$
(see [[Proof of Canonical Coordinate Representation of Linear Maps between Coordinate Spaces]])

Examining how linear maps interact with linear independence and linear dependence reveals a sharp asymmetry. Because a linear map preserves zero combinations, any linear dependence among input vectors $v_1, \dots, v_m \in V$ forces an identical linear dependence among their images $Tv_1, \dots, Tv_m \in W$. Taking the contrapositive yields the preimage preservation of linear independence:
$$
\begin{align}
& \textbf{Proposition: Preimage Preservation of Linear Independence under Linear Maps} \\[5mm]
& \quad \text{Suppose } T \in \mathcal{L}(V, W) \text{ and } v_1, \dots, v_m \text{ is a list of vectors in } V \text{ such that} \\[2mm]
& \quad Tv_1, \dots, Tv_m \text{ is linearly independent in } W. \text{ Then } v_1, \dots, v_m \text{ is linearly independent in } V.
\end{align}
$$
(see [[Proof of Preimage Preservation of Linear Independence under Linear Maps]])

>[!warning]+ Warning: Forward Images Need Not Preserve Linear Independence
>Although linear independence pulls back from $Tv_1, \dots, Tv_m$ to $v_1, \dots, v_m$, it need not push forward from $v_1, \dots, v_m$ to $Tv_1, \dots, Tv_m$. For instance, under the zero map $0_{\mathcal{L}(\mathbb{R}^2, \mathbb{R})}$, the linearly independent standard basis $e_1, e_2$ maps to $0, 0$, which is linearly dependent in $\mathbb{R}$.

Whereas *Lemma: The Linear Map Lemma* permits arbitrary image assignment on a basis (and indeed on any linearly independent list that can be extended to a basis), linear dependence in $V$ creates an immediate obstruction whenever the codomain $W$ contains at least one nonzero vector:
$$
\begin{align}
& \textbf{Proposition: Obstruction to Arbitrary Prescription on Linearly Dependent Lists} \\[5mm]
& \quad \text{Suppose } v_1, \dots, v_m \text{ is a linearly dependent list of vectors in } V \text{ and } W \neq \{0_W\}. \\[2mm]
& \quad \text{Then there exist vectors } w_1, \dots, w_m \in W \text{ such that no linear map } T \in \mathcal{L}(V, W) \\[2mm]
& \quad \text{satisfies } Tv_k = w_k \text{ for every } k \in \{1, \dots, m\}.
\end{align}
$$
(see [[Proof of Obstruction to Arbitrary Prescription on Linearly Dependent Lists]])

In finite-dimensional spaces, combining *Theorem: Existence of a Basis in Finite-Dimensional Vector Spaces* and *Theorem: Extension of a Linearly Independent List to a Basis* from [[Chapter 2 - Bases]] (see [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces]] and [[Proof that Every Linearly Independent List Extends to a Basis]]) with *Lemma: The Linear Map Lemma* guarantees that any linear map defined initially on a subspace $U \subseteq V$ extends to a linear map on the entire ambient space $V$:
$$
\begin{align}
& \textbf{Theorem: Extension of Linear Maps from Subspaces in Finite-Dimensional Spaces} \\[5mm]
& \quad \text{Suppose } V \text{ is finite-dimensional, } U \text{ is a subspace of } V\text{, and } S \in \mathcal{L}(U, W). \\[2mm]
& \quad \text{Then there exists } T \in \mathcal{L}(V, W) \text{ such that } Tu = Su \text{ for all } u \in U.
\end{align}
$$
(see [[Proof of Extension of Linear Maps from Subspaces]])

>[!warning]+ Warning: Failure of Naive Piecewise Zero-Extension and Non-Uniqueness of Extensions
>Two subtleties govern *Theorem: Extension of Linear Maps from Subspaces in Finite-Dimensional Spaces*:
>1. **Failure of Piecewise Extension by Zero:** Suppose $U$ is a proper subspace of $V$ ($U \neq V$) and $S \in \mathcal{L}(U, W)$ is nonzero ($S \neq 0_{\mathcal{L}(U, W)}$). Defining $T : V \to W$ piecewise by $Tv := Sv$ for $v \in U$ and $Tv := 0_W$ for $v \in V \setminus U$ *never* yields a linear map: choosing $u \in U$ with $Su \neq 0_W$ and $v \in V \setminus U$ puts $u + v \in V \setminus U$ (otherwise $v = (u + v) - u \in U$), forcing $T(u + v) = 0_W \neq Su = Tu + Tv$.
>2. **Non-Uniqueness of Linear Extensions:** Whenever $U \neq V$ and $W \neq \{0_W\}$, extending a basis of $U$ to a basis of $V$ leaves at least one appended basis vector $v_{m+1} \notin U$ whose image $Tv_{m+1} \in W$ can be prescribed arbitrarily, producing infinitely many distinct linear extensions $T \in \mathcal{L}(V, W)$ of $S$.

---
# Vector Space Structure of $\mathcal{L}(V, W)$

### Pointwise Operations on Linear Maps
Because $\mathcal{L}(V, W)$ is a subset of the pointwise function space $W^V$ introduced in [[Chapter 2 - Axiomatic Vector Spaces and Elementary Properties]], the pointwise vector addition and scalar multiplication on $W^V$ restrict naturally to pairs of linear maps:
$$
\begin{align}
& \textbf{Definition: Addition and Scalar Multiplication on } \mathcal{L}(V, W) \\[5mm]
& \quad \text{Let } S, T \in \mathcal{L}(V, W) \text{ and } \lambda \in \mathbb{F}. \text{ The \textit{sum} } S + T \text{ and the \textit{scalar product} } \lambda T \\[2mm]
& \quad \text{are the functions from } V \text{ to } W \text{ defined for all } v \in V \text{ by:} \\[3.5mm]
& \qquad \qquad (S + T)(v) := Sv + Tv \qquad \text{and} \qquad (\lambda T)(v) := \lambda(Tv)
\end{align}
$$

By *Proposition: Vector Space Structure of Function Spaces $V^S$* in [[Chapter 2 - Axiomatic Vector Spaces and Elementary Properties]] (see [[Proof of Vector Space Structure of Function Spaces]]) and *Theorem: Subspace Criterion* in [[Chapter 3 - Subspaces, Sums, and Direct Sums]] (see [[Proof of the Subspace Criterion]]), verifying that $\mathcal{L}(V, W)$ contains $0_{\mathcal{L}(V, W)}$ and is closed under pointwise addition and scalar multiplication elevates $\mathcal{L}(V, W)$ to a vector space over $\mathbb{F}$ in its own right:
$$
\begin{align}
& \textbf{Proposition: Vector Space Structure of } \mathcal{L}(V, W) \\[5mm]
& \quad \text{Let } V \text{ and } W \text{ be vector spaces over } \mathbb{F}. \text{ Then:} \\[3.5mm]
& \qquad \text{1. For all } S, T \in \mathcal{L}(V, W) \text{ and } \lambda \in \mathbb{F}\text{, both } S + T \in \mathcal{L}(V, W) \text{ and } \lambda T \in \mathcal{L}(V, W). \\[2mm]
& \qquad \text{2. Equipped with these operations, } \mathcal{L}(V, W) \text{ is a subspace of } W^V \text{ and hence a vector space over } \mathbb{F}\text{,} \\[2mm]
& \qquad \quad \text{with additive identity } 0_{\mathcal{L}(V, W)} \text{ and additive inverse } (-T)(v) := -(Tv).
\end{align}
$$
(see [[Proof of Vector Space Structure of the Space of Linear Maps]])

When both $V$ and $W$ are finite-dimensional, $\mathcal{L}(V, W)$ will later be shown to be finite-dimensional of exact dimension $(\dim V)(\dim W)$. By contrast, as soon as the domain has at least one independent direction and the codomain is infinite-dimensional, embedding $W$ into $\mathcal{L}(V, W)$ forces $\mathcal{L}(V, W)$ to be infinite-dimensional as well:
$$
\begin{align}
& \textbf{Proposition: Infinite-Dimensionality of } \mathcal{L}(V, W) \text{ with Infinite-Dimensional Codomain} \\[5mm]
& \quad \text{Suppose } V \text{ is finite-dimensional with } \dim V > 0\text{, and suppose } W \text{ is infinite-dimensional.} \\[2mm]
& \quad \text{Then } \mathcal{L}(V, W) \text{ is infinite-dimensional.}
\end{align}
$$
(see [[Proof of Infinite-Dimensionality of Linear Map Spaces with Infinite-Dimensional Codomain]])

---
# Composition and Algebra of Linear Operators

### Product of Linear Maps and Algebraic Laws
Unlike vectors in a generic space $V$, linear maps whose codomain and domain align can be composed sequentially. For linear maps, composition is written multiplicatively as a product:
$$
\begin{align}
& \textbf{Definition: Product (Composition) of Linear Maps} \\[5mm]
& \quad \text{Let } T \in \mathcal{L}(U, V) \text{ and } S \in \mathcal{L}(V, W). \text{ The \textit{product} } ST : U \to W \text{ is defined for all } u \in U \text{ by:} \\[3.5mm]
& \qquad \qquad (ST)(u) := S(Tu)
\end{align}
$$
Note carefully that $ST$ is defined only when the codomain of the right factor $T$ lies in—and by convention here matches—the domain $V$ of the left factor $S$, corresponding to the function composition $S \circ T$ in [[Chapter 4 - Functions and Cardinality]].

```easy-tikz
title $\text{Composition of Linear Maps } U \xrightarrow{T} V \xrightarrow{S} W$
xlabel $x_1$
ylabel $x_2$
show x from 0.0 to 12.0 and y from 0.0 to 6.2
axes on the edges
equal scale
size 12 x 8
draw a segment from (0.6, 3.4) to (3.4, 3.4) in teal, thick
draw a segment from (3.4, 3.4) to (3.4, 5.5) in teal, thick
draw a segment from (3.4, 5.5) to (0.6, 5.5) in teal, thick
draw a segment from (0.6, 5.5) to (0.6, 3.4) in teal, thick
draw a segment from (8.6, 3.4) to (11.4, 3.4) in orange, thick
draw a segment from (11.4, 3.4) to (11.4, 5.5) in orange, thick
draw a segment from (11.4, 5.5) to (8.6, 5.5) in orange, thick
draw a segment from (8.6, 5.5) to (8.6, 3.4) in orange, thick
draw a segment from (4.5, 0.3) to (7.5, 0.3) in green, thick
draw a segment from (7.5, 0.3) to (7.5, 2.5) in green, thick
draw a segment from (7.5, 2.5) to (4.5, 2.5) in green, thick
draw a segment from (4.5, 2.5) to (4.5, 0.3) in green, thick
draw an arrow from (1.2, 3.9) to (2.7, 4.7) in teal, very thick
draw an arrow from (9.2, 3.9) to (10.6, 4.8) in orange, very thick
draw an arrow from (5.1, 0.8) to (6.7, 1.6) in green, very thick
draw an arrow from (3.6, 4.45) to (8.4, 4.45) in teal, very thick
draw an arrow from (9.5, 3.2) to (7.7, 1.6) in orange, very thick
draw an arrow from (2.5, 3.2) to (4.3, 1.6) in red, very thick
mark (1.2, 3.9), in black, small
mark (2.7, 4.7), in teal, large
mark (9.2, 3.9), in black, small
mark (10.6, 4.8), in orange, large
mark (5.1, 0.8), in black, small
mark (6.7, 1.6), in green, large
write "$U$" at (2.0, 5.65) in teal, above
write "$V$" at (10.0, 5.65) in orange, above
write "$W$" at (6.0, 2.65) in green, above
write "$u$" at (2.75, 4.85) in teal, above
write "$Tu$" at (10.6, 4.95) in orange, above
write "$(ST)(u) = S(Tu)$" at (6.0, 1.85) in green, above
write "$T \\in \\mathcal{L}(U, V)$" at (6.0, 4.65) in teal, above
write "$S \\in \\mathcal{L}(V, W)$" at (9.0, 2.2) in orange, right
write "$ST \\in \\mathcal{L}(U, W)$" at (3.0, 2.2) in red, left
```

Written as a product, composition of linear maps is itself linear and satisfies associativity, two-sided identity laws, left and right distributivity over map addition, and compatibility with scalar multiplication:
$$
\begin{align}
& \textbf{Proposition: Linearity and Algebraic Properties of Products of Linear Maps} \\[5mm]
& \quad \text{1. \textit{Linearity:}} \text{ If } T \in \mathcal{L}(U, V) \text{ and } S \in \mathcal{L}(V, W)\text{, then } ST \in \mathcal{L}(U, W). \\[3.5mm]
& \quad \text{2. \textit{Associativity:}} \text{ Whenever } T_3 \in \mathcal{L}(U_1, U_2)\text{, } T_2 \in \mathcal{L}(U_2, U_3)\text{, and } T_1 \in \mathcal{L}(U_3, U_4)\text{,} \\[2mm]
& \qquad \qquad (T_1 T_2) T_3 = T_1 (T_2 T_3). \\[3.5mm]
& \quad \text{3. \textit{Identity Laws:}} \text{ For every } T \in \mathcal{L}(V, W)\text{,} \\[2mm]
& \qquad \qquad T I_V = I_W T = T. \\[3.5mm]
& \quad \text{4. \textit{Distributivity:}} \text{ Whenever } T, T_1, T_2 \in \mathcal{L}(U, V) \text{ and } S, S_1, S_2 \in \mathcal{L}(V, W)\text{,} \\[2mm]
& \qquad \qquad (S_1 + S_2)T = S_1 T + S_2 T \qquad \text{and} \qquad S(T_1 + T_2) = S T_1 + S T_2. \\[3.5mm]
& \quad \text{5. \textit{Scalar Compatibility:}} \text{ Whenever } \lambda \in \mathbb{F}\text{, } T \in \mathcal{L}(U, V)\text{, and } S \in \mathcal{L}(V, W)\text{,} \\[2mm]
& \qquad \qquad (\lambda S)T = S(\lambda T) = \lambda(ST).
\end{align}
$$
(see [[Proof of Algebraic Properties of Products of Linear Maps]])

Unlike scalar multiplication in $\mathbb{F}$, multiplication of linear maps in $\mathcal{L}(V)$ is *not* commutative in general: even when both $ST$ and $TS$ belong to $\mathcal{L}(V)$, $ST$ and $TS$ need not agree.

>[!example]- Example: Noncommuting Polynomial Operators on $\mathcal{P}(\mathbb{R})$
>Let $D \in \mathcal{L}(\mathcal{P}(\mathbb{R}))$ be the differentiation operator $Dp = p'$ and let $T \in \mathcal{L}(\mathcal{P}(\mathbb{R}))$ be the multiplication-by-$x^2$ operator $(Tp)(x) = x^2 p(x)$. For every $p \in \mathcal{P}(\mathbb{R})$ and $x \in \mathbb{R}$,
>$$
>\begin{gather}
>((TD)p)(x) = x^2 p'(x), \qquad \text{whereas} \qquad ((DT)p)(x) = \frac{d}{dx}\big(x^2 p(x)\big) = x^2 p'(x) + 2x p(x). \tag{2}
>\end{gather}
>$$
>Evaluating step 2 on the constant polynomial $p(x) = 1$ gives $((TD)p)(x) = 0$ and $((DT)p)(x) = 2x$, confirming that $TD \neq DT$.

### Commutativity, the Center, and Simplicity of $\mathcal{L}(V)$
When $V$ has dimension $0$ or $1$, $\mathcal{L}(V)$ is exceptionally rigid. On $\{0_V\}$, $\mathcal{L}(\{0_V\}) = \{0_{\mathcal{L}(\{0_V\})}\}$ contains only a single map. On a one-dimensional space, every linear operator reduces to scalar multiplication by a unique scalar in $\mathbb{F}$:
$$
\begin{align}
& \textbf{Proposition: Scalar-Multiple Classification of Linear Operators on One-Dimensional Spaces} \\[5mm]
& \quad \text{Suppose } \dim V = 1 \text{ and } T \in \mathcal{L}(V). \text{ Then there exists a unique scalar } \lambda \in \mathbb{F} \\[2mm]
& \quad \text{such that } Tv = \lambda v \text{ for every } v \in V \text{ (equivalently, } T = \lambda I_V\text{).}
\end{align}
$$
(see [[Proof of Scalar-Multiple Classification of Operators on One-Dimensional Spaces]])

Consequently, whenever $\dim V \le 1$, any two operators $S, T \in \mathcal{L}(V)$ commute: if $S = \mu I_V$ and $T = \lambda I_V$, then $ST = (\mu \lambda) I_V = (\lambda \mu) I_V = TS$. As soon as $\dim V > 1$, however, this commutativity breaks down completely:
$$
\begin{align}
& \textbf{Proposition: Noncommutativity of } \mathcal{L}(V) \text{ for } \dim V > 1 \\[5mm]
& \quad \text{Suppose } V \text{ is finite-dimensional with } \dim V > 1. \\[2mm]
& \quad \text{Then there exist } S, T \in \mathcal{L}(V) \text{ such that } ST \neq TS.
\end{align}
$$
(see [[Proof of Noncommutativity of the Operator Space in Dimension Exceeding One]])

Although $\mathcal{L}(V)$ is noncommutative for $\dim V > 1$, one can ask which distinguished operators $T \in \mathcal{L}(V)$ commute with *every* operator $S \in \mathcal{L}(V)$. In algebraic terminology, this subset is the *center* of the algebra $\mathcal{L}(V)$. Testing $T$ against elementary basis-swapping and single-axis projection operators constructed via *Lemma: The Linear Map Lemma* proves that the center of $\mathcal{L}(V)$ consists exclusively of scalar multiples of the identity operator:
$$
\begin{align}
& \textbf{Theorem: Center of the Operator Algebra } \mathcal{L}(V) \\[5mm]
& \quad \text{Suppose } V \text{ is finite-dimensional and } T \in \mathcal{L}(V). \text{ Then } T = \lambda I_V \text{ for some } \lambda \in \mathbb{F} \\[2mm]
& \quad \text{if and only if } ST = TS \text{ for every } S \in \mathcal{L}(V).
\end{align}
$$
(see [[Proof of Center of the Operator Algebra]])

A related structural question concerns subspaces of $\mathcal{L}(V)$ that absorb multiplication on both sides by arbitrary operators in $\mathcal{L}(V)$. A subspace $\mathcal{E}$ of $\mathcal{L}(V)$ is called a *two-sided ideal* of $\mathcal{L}(V)$ if $TE \in \mathcal{E}$ and $ET \in \mathcal{E}$ for every $E \in \mathcal{E}$ and every $T \in \mathcal{L}(V)$. In finite dimensions, $\mathcal{L}(V)$ is algebraically *simple*: it admits no nontrivial proper two-sided ideals whatsoever:
$$
\begin{align}
& \textbf{Theorem: Simplicity of the Operator Algebra } \mathcal{L}(V) \\[5mm]
& \quad \text{Suppose } V \text{ is finite-dimensional, and let } \mathcal{E} \text{ be a two-sided ideal of } \mathcal{L}(V) \text{ (meaning } \mathcal{E} \text{ is a} \\[2mm]
& \quad \text{subspace of } \mathcal{L}(V) \text{ satisfying } TE \in \mathcal{E} \text{ and } ET \in \mathcal{E} \text{ for all } E \in \mathcal{E} \text{ and all } T \in \mathcal{L}(V)\text{).} \\[2mm]
& \quad \text{Then either } \mathcal{E} = \{0_{\mathcal{L}(V)}\} \text{ or } \mathcal{E} = \mathcal{L}(V).
\end{align}
$$
(see [[Proof of Simplicity of the Operator Algebra]])

>[!danger]+ Intuition: Why Universal Commutants Collapse to Scalars and Ideals Collapse to $\{0\}$ or $\mathcal{L}(V)$
>In a space $V$ with $\dim V \ge 2$, *Lemma: The Linear Map Lemma* allows the construction of highly selective operators $S \in \mathcal{L}(V)$ that isolate a single basis vector $v_j$ and send it to any chosen target $v_k$ while annihilating all other basis vectors. If an operator $T$ fails to be a scalar multiple of $I_V$, it either maps some vector $v$ outside $\operatorname{span}(v)$ or scales two basis vectors by unequal factors; in either case, a custom basis-isolating operator $S$ exposes $ST \neq TS$. By the exact same mechanism, once a two-sided ideal $\mathcal{E}$ contains even a single nonzero operator $E$ (sending some $v_0$ to a nonzero vector $Ev_0$), composing $E$ on the left and right with basis-isolating operators manufactures every elementary basis-to-basis map $E_{j, k}$ inside $\mathcal{E}$; summing scalar multiples of these elementary maps reconstructs all of $\mathcal{L}(V)$.

---
# Applied Examples

>[!example]- Example: Linearized Phase-Space Evolution of a Coupled Two-Mass Harmonic Oscillator (Classical Mechanics)
>
>**Premise:**
>Two equal unit masses oscillating along a frictionless linear track are coupled by identical wall springs and an interconnecting spring. Near static equilibrium, the instantaneous phase-space state of the system is $v = (q_1, q_2, p_1, p_2) \in \mathbb{R}^4$, where $q_1, q_2$ denote mass displacements and $p_1, p_2$ denote linear momenta. Rather than describing the infinitesimal time-evolution generator $T \in \mathcal{L}(\mathbb{R}^4)$ directly in standard coordinates, physical normal-mode measurements prescribe $T$ on four symmetric and antisymmetric modal vectors:
>$$
>\begin{align}
>v_1 &:= (1, 1, 0, 0) \mapsto w_1 := (0, 0, -2, -2), \qquad & v_2 &:= (1, -1, 0, 0) \mapsto w_2 := (0, 0, -6, 6), \\[2mm]
>v_3 &:= (0, 0, 1, 1) \mapsto w_3 := (1, 1, 0, 0), \qquad & v_4 &:= (0, 0, 1, -1) \mapsto w_4 := (1, -1, 0, 0). \tag{3}
>\end{align}
>$$
>
>**Problem Statement:**
>1. Prove that $v_1, v_2, v_3, v_4$ in step 3 is a basis of $\mathbb{R}^4$, and invoke *Lemma: The Linear Map Lemma* to deduce that the prescription in step 3 uniquely defines a linear operator $T \in \mathcal{L}(\mathbb{R}^4)$.
>2. Derive the canonical coordinate formula for $T(q_1, q_2, p_1, p_2)$ guaranteed by *Proposition: Canonical Coordinate Representation of Linear Maps from $\mathbb{F}^n$ to $\mathbb{F}^m$*, and compute $T(3, -1, 2, 0)$.
>3. Compute the action of the second-order acceleration operator $T^2 := TT \in \mathcal{L}(\mathbb{R}^4)$ on the displacement modes $v_1$ and $v_2$.
>
>**Solution:**
>
>**Step 1: Basis Verification and Existence-Uniqueness of $T$:**
>Let $c_1, c_2, c_3, c_4 \in \mathbb{R}$ satisfy $c_1 v_1 + c_2 v_2 + c_3 v_3 + c_4 v_4 = (0, 0, 0, 0)$. Writing out the four coordinates yields:
>$$
>\begin{gather}
>(c_1 + c_2,\; c_1 - c_2,\; c_3 + c_4,\; c_3 - c_4) = (0, 0, 0, 0) \tag{4}
>\end{gather}
>$$
>Adding and subtracting the first two equations in step 4 forces $2c_1 = 0$ and $2c_2 = 0$, so $c_1 = c_2 = 0$; adding and subtracting the last two equations forces $c_3 = c_4 = 0$. Hence $v_1, v_2, v_3, v_4$ is linearly independent in $\mathbb{R}^4$. Because $\dim \mathbb{R}^4 = 4$, *Theorem: Linearly Independent List of Full Dimension Is a Basis* in [[Chapter 3 - Dimension]] certifies that $v_1, v_2, v_3, v_4$ is a basis of $\mathbb{R}^4$. By *Lemma: The Linear Map Lemma*, there exists a unique linear operator $T \in \mathcal{L}(\mathbb{R}^4)$ satisfying $Tv_k = w_k$ for $k \in \{1, 2, 3, 4\}$.
>
>**Step 2: Canonical Coordinate Representation of $T$:**
>Equating an arbitrary state $(q_1, q_2, p_1, p_2) \in \mathbb{R}^4$ to $c_1 v_1 + c_2 v_2 + c_3 v_3 + c_4 v_4$ in step 4 gives:
>$$
>\begin{gather}
>c_1 = \frac{q_1 + q_2}{2}, \qquad c_2 = \frac{q_1 - q_2}{2}, \qquad c_3 = \frac{p_1 + p_2}{2}, \qquad c_4 = \frac{p_1 - p_2}{2} \tag{5}
>\end{gather}
>$$
>Applying *Proposition: Preservation of Additive Identity, Inverses, and Finite Linear Combinations* to step 5 and substituting $w_1, w_2, w_3, w_4$ from step 3 gives:
>$$
>\begin{align}
>T(q_1, q_2, p_1, p_2) &= \frac{q_1 + q_2}{2}(0, 0, -2, -2) + \frac{q_1 - q_2}{2}(0, 0, -6, 6) + \frac{p_1 + p_2}{2}(1, 1, 0, 0) + \frac{p_1 - p_2}{2}(1, -1, 0, 0) \\[2mm]
>&= \big(p_1,\; p_2,\; -4q_1 + 2q_2,\; 2q_1 - 4q_2\big) \tag{6}
>\end{align}
>$$
>Step 6 exhibits the canonical coordinate representation of $T$ with scalar coefficients $A_{1,3} = A_{2,4} = 1$, $A_{3,1} = A_{4,2} = -4$, $A_{3,2} = A_{4,1} = 2$, and all remaining $A_{j,k} = 0$. Evaluating step 6 at $(3, -1, 2, 0)$ yields $T(3, -1, 2, 0) = (2, 0, -14, 10)$.
>
>**Step 3: Action of the Composite Operator $T^2$ on Displacement Modes:**
>By *Definition: Product (Composition) of Linear Maps* and step 3:
>$$
>\begin{align}
>T^2 v_1 &= T(Tv_1) = T(0, 0, -2, -2) = T(-2v_3) = -2Tv_3 = -2(1, 1, 0, 0) = -2v_1 \\[2mm]
>T^2 v_2 &= T(Tv_2) = T(0, 0, -6, 6) = T(-6v_4) = -6Tv_4 = -6(1, -1, 0, 0) = -6v_2 \tag{7}
>\end{align}
>$$
>Step 7 confirms that the in-phase displacement mode $v_1$ experiences a restoring acceleration factor of $-2$ (stretching only the two wall springs), whereas the out-of-phase displacement mode $v_2$ experiences a stiffer restoring acceleration factor of $-6$ (stretching both the wall springs and the central coupling spring).
>
>---

>[!example]- Example: Noncommutativity of a Differencing Filter and a Time-Varying Gain Window (Electrical Engineering)
>
>**Premise:**
>A digital signal processor operates on finite four-sample voltage buffers $x = (x_1, x_2, x_3, x_4) \in \mathbb{R}^4$ using two sequential linear stages: a discrete first-difference filter $D : \mathbb{R}^4 \to \mathbb{R}^4$ and a linearly ramped gain window $W : \mathbb{R}^4 \to \mathbb{R}^4$, defined by:
>$$
>\begin{gather}
>D(x_1, x_2, x_3, x_4) := (x_1,\; x_2 - x_1,\; x_3 - x_2,\; x_4 - x_3), \qquad W(x_1, x_2, x_3, x_4) := (x_1,\; 2x_2,\; 3x_3,\; 4x_4) \tag{8}
>\end{gather}
>$$
>Compare two cascade architectures: $WD$ (differencing before windowing) and $DW$ (windowing before differencing).
>
>**Problem Statement:**
>1. Verify directly from *Definition: Linear Map* that $D, W \in \mathcal{L}(\mathbb{R}^4)$.
>2. Compute the explicit coordinate formulas for $(WD)(x)$ and $(DW)(x)$, and evaluate the residual operator $(DW - WD) \in \mathcal{L}(\mathbb{R}^4)$ to establish $WD \neq DW$ in accordance with *Proposition: Noncommutativity of $\mathcal{L}(V)$ for $\dim V > 1$*.
>3. Evaluate both cascades on a constant DC bias buffer $x_{\text{DC}} := (c, c, c, c)$ ($c \neq 0$) and on a unit sample pulse $e_2 := (0, 1, 0, 0)$ to quantify the stage-ordering discrepancy.
>
>**Solution:**
>
>**Step 1: Verification of Linearity for $D$ and $W$:**
>For any $x = (x_1, x_2, x_3, x_4), y = (y_1, y_2, y_3, y_4) \in \mathbb{R}^4$ and $\lambda \in \mathbb{R}$, step 8 gives:
>$$
>\begin{align}
>D(x + y) &= (x_1 + y_1,\; (x_2 + y_2) - (x_1 + y_1),\; (x_3 + y_3) - (x_2 + y_2),\; (x_4 + y_4) - (x_3 + y_3)) = Dx + Dy \\[2mm]
>D(\lambda x) &= (\lambda x_1,\; \lambda(x_2 - x_1),\; \lambda(x_3 - x_2),\; \lambda(x_4 - x_3)) = \lambda(Dx) \tag{9}
>\end{align}
>$$
>Likewise, $W(x + y) = (x_1 + y_1, 2(x_2 + y_2), 3(x_3 + y_3), 4(x_4 + y_4)) = Wx + Wy$ and $W(\lambda x) = (\lambda x_1, 2\lambda x_2, 3\lambda x_3, 4\lambda x_4) = \lambda(Wx)$. Thus $D, W \in \mathcal{L}(\mathbb{R}^4)$.
>
>**Step 2: Noncommuting Cascades $WD$ and $DW$:**
>By *Proposition: Linearity and Algebraic Properties of Products of Linear Maps*, both $WD$ and $DW$ lie in $\mathcal{L}(\mathbb{R}^4)$, and by *Proposition: Vector Space Structure of $\mathcal{L}(V, W)$*, their difference $DW - WD$ also lies in $\mathcal{L}(\mathbb{R}^4)$. Composing step 8 in both orders yields:
>$$
>\begin{align}
>(WD)(x) &= W(x_1,\; x_2 - x_1,\; x_3 - x_2,\; x_4 - x_3) = (x_1,\; 2x_2 - 2x_1,\; 3x_3 - 3x_2,\; 4x_4 - 4x_3) \\[2mm]
>(DW)(x) &= D(x_1,\; 2x_2,\; 3x_3,\; 4x_4) = (x_1,\; 2x_2 - x_1,\; 3x_3 - 2x_2,\; 4x_4 - 3x_3) \tag{10}
>\end{align}
>$$
>Subtracting the two expressions in step 10 reveals the exact delay-shift discrepancy:
>$$
>\begin{gather}
>(DW - WD)(x) = (DW)(x) - (WD)(x) = (0,\; x_1,\; x_2,\; x_3) \tag{11}
>\end{gather}
>$$
>Because step 11 is nonzero whenever $(x_1, x_2, x_3) \neq (0, 0, 0)$, it follows that $WD \neq DW$.
>
>**Step 3: Response on a Constant DC Bias and a Unit Impulse:**
>Evaluating step 10 and step 11 on $x_{\text{DC}} = (c, c, c, c)$ with $c \neq 0$ yields $(WD)(x_{\text{DC}}) = (c, 0, 0, 0)$ whereas $(DW)(x_{\text{DC}}) = (c, c, c, c)$, with discrepancy $(DW - WD)(x_{\text{DC}}) = (0, c, c, c) \neq 0_{\mathbb{R}^4}$: differencing first rejects the steady DC offset across channels $2, 3, 4$, whereas windowing first turns the flat bias into a ramp whose differences leak a false constant signal $c$ into every downstream channel. On $e_2 = (0, 1, 0, 0)$, $(WD)(e_2) = (0, 2, -3, 0)$ while $(DW)(e_2) = (0, 2, -2, 0)$, leaving a single-sample residual $(DW - WD)(e_2) = (0, 0, 1, 0) = e_3$.
>
>---

>[!example]- Example: Stoichiometric Element-Conservation Mapping on Reaction-Extent Space (Chemical Engineering)
>
>**Premise:**
>In a syngas conversion reactor tracking five gas species $(\text{CO}, \text{H}_2, \text{CO}_2, \text{H}_2\text{O}, \text{CH}_4)$ with molar change vector $n = (n_1, n_2, n_3, n_4, n_5) \in \mathbb{R}^5$, three balanced reaction channels (water-gas shift, CO methanation, and $\text{CO}_2$ methanation) alongside a fourth uncompensated boundary feed channel are parameterized by an extent vector $\xi = (\xi_1, \xi_2, \xi_3, \xi_4) \in \mathbb{R}^4$. The species production map $S \in \mathcal{L}(\mathbb{R}^4, \mathbb{R}^5)$ and the atomic inventory map $E \in \mathcal{L}(\mathbb{R}^5, \mathbb{R}^3)$ into $(\Delta N_{\text{C}}, \Delta N_{\text{H}}, \Delta N_{\text{O}}) \in \mathbb{R}^3$ are defined by:
>$$
>\begin{align}
>S(\xi_1, \xi_2, \xi_3, \xi_4) &:= (-\xi_1 - \xi_2,\; \xi_1 - 3\xi_2 - 4\xi_3,\; \xi_1 - \xi_3 + \xi_4,\; -\xi_1 + \xi_2 + 2\xi_3 + \xi_4,\; \xi_2 + \xi_3) \\[2mm]
>E(n_1, n_2, n_3, n_4, n_5) &:= (n_1 + n_3 + n_5,\; 2n_2 + 2n_4 + 4n_5,\; n_1 + 2n_3 + n_4) \tag{12}
>\end{align}
>$$
>
>**Problem Statement:**
>1. Compute the composite element-balance map $T := ES \in \mathcal{L}(\mathbb{R}^4, \mathbb{R}^3)$ in canonical coordinate form, and determine which standard basis channels $e_1, e_2, e_3, e_4 \in \mathbb{R}^4$ conserve all three atomic species ($\text{C}, \text{H}, \text{O}$).
>2. Let $s_k := Se_k \in \mathbb{R}^5$ for $k \in \{1, 2, 3, 4\}$. Prove that $s_1, s_2, s_4$ is linearly independent in $\mathbb{R}^5$, whereas $s_1, s_2, s_3$ is linearly dependent, and invoke *Proposition: Preimage Preservation of Linear Independence under Linear Maps* to draw an immediate conclusion about $e_1, e_2, e_4$.
>3. Apply *Proposition: Obstruction to Arbitrary Prescription on Linearly Dependent Lists* to explain why no linear species-to-element law $\tilde{E} \in \mathcal{L}(\mathbb{R}^5, \mathbb{R}^3)$ can assign arbitrary atomic balances $(w_1, w_2, w_3)$ to $(s_1, s_2, s_3)$ unless $w_1 - w_2 + w_3 = 0_{\mathbb{R}^3}$.
>
>**Solution:**
>
>**Step 1: Composite Atomic Balance Map $T = ES$:**
>By *Proposition: Linearity and Algebraic Properties of Products of Linear Maps*, $T := ES$ belongs to $\mathcal{L}(\mathbb{R}^4, \mathbb{R}^3)$. Substituting the five coordinates of $S(\xi)$ from step 12 into $E$ yields:
>$$
>\begin{align}
>\Delta N_{\text{C}} &= (-\xi_1 - \xi_2) + (\xi_1 - \xi_3 + \xi_4) + (\xi_2 + \xi_3) = \xi_4 \\[2mm]
>\Delta N_{\text{H}} &= 2(\xi_1 - 3\xi_2 - 4\xi_3) + 2(-\xi_1 + \xi_2 + 2\xi_3 + \xi_4) + 4(\xi_2 + \xi_3) = 2\xi_4 \\[2mm]
>\Delta N_{\text{O}} &= (-\xi_1 - \xi_2) + 2(\xi_1 - \xi_3 + \xi_4) + (-\xi_1 + \xi_2 + 2\xi_3 + \xi_4) = 3\xi_4 \tag{13}
>\end{align}
>$$
>Thus $T(\xi_1, \xi_2, \xi_3, \xi_4) = (\xi_4, 2\xi_4, 3\xi_4)$. Evaluating step 13 on the standard basis of $\mathbb{R}^4$ gives $Te_1 = Te_2 = Te_3 = (0, 0, 0)$, verifying exact atomic conservation for the first three reactions, while $Te_4 = (1, 2, 3)$ reflects the open feed of one mole of $\text{CO}_2$ and one mole of $\text{H}_2\text{O}$ per unit extent $\xi_4$.
>
>**Step 2: Linear Independence of Reaction Stoichiometries and Preimage Preservation:**
>Evaluating $S$ in step 12 on the standard basis $e_1, e_2, e_3, e_4 \in \mathbb{R}^4$ produces:
>$$
>\begin{align}
>s_1 &= (-1, 1, 1, -1, 0), \qquad & s_2 &= (-1, -3, 0, 1, 1), \\[2mm]
>s_3 &= (0, -4, -1, 2, 1), \qquad & s_4 &= (0, 0, 1, 1, 0). \tag{14}
>\end{align}
>$$
>To test $s_1, s_2, s_4$, suppose $c_1 s_1 + c_2 s_2 + c_4 s_4 = (0, 0, 0, 0, 0)$. Reading coordinates $5$, $1$, and $3$ in step 14 sequentially yields $c_2 = 0$, then $-c_1 - c_2 = 0 \implies c_1 = 0$, and finally $c_1 + c_4 = 0 \implies c_4 = 0$. Hence $s_1, s_2, s_4$ is linearly independent in $\mathbb{R}^5$, so *Proposition: Preimage Preservation of Linear Independence under Linear Maps* immediately confirms that $e_1, e_2, e_4$ is linearly independent in $\mathbb{R}^4$. By contrast, subtracting $s_2$ from $s_1$ in step 14 yields $s_1 - s_2 + s_3 = 0_{\mathbb{R}^5}$ (because $\text{CO}_2$ methanation equals $\text{CO}$ methanation minus the water-gas shift), proving that $s_1, s_2, s_3$ is linearly dependent.
>
>**Step 3: Obstruction to Arbitrary Balance Prescription:**
>Because $s_1 - s_2 + s_3 = 0_{\mathbb{R}^5}$ and $\mathbb{R}^3 \neq \{0_{\mathbb{R}^3}\}$, *Proposition: Obstruction to Arbitrary Prescription on Linearly Dependent Lists* guarantees that arbitrary target triples $(w_1, w_2, w_3) \in (\mathbb{R}^3)^3$ cannot be prescribed on $(s_1, s_2, s_3)$. Specifically, for any linear conservation map $\tilde{E} \in \mathcal{L}(\mathbb{R}^5, \mathbb{R}^3)$ satisfying $\tilde{E}s_k = w_k$, item 3 of *Proposition: Preservation of Additive Identity, Inverses, and Finite Linear Combinations* forces:
>$$
>\begin{gather}
>w_1 - w_2 + w_3 = \tilde{E}(s_1 - s_2 + s_3) = \tilde{E}(0_{\mathbb{R}^5}) = (0, 0, 0) \tag{15}
>\end{gather}
>$$
>Consequently, any target assignment violating step 15—such as $(w_1, w_2, w_3) = ((0, 0, 0), (0, 0, 0), (1, 0, 0))$—admits no linear map $\tilde{E} \in \mathcal{L}(\mathbb{R}^5, \mathbb{R}^3)$ realizing it.
>
>---

>[!example]- Example: Subspace Extension of an Aerodynamic Control-Surface Sensitivity Map (Aerospace Engineering)
>
>**Premise:**
>Linearized aerodynamic control inputs for a fixed-wing aircraft lie in $\mathbb{R}^4$ with coordinates $(\delta_e, \delta_a, \delta_r, \delta_T)$ (elevator, aileron, rudder, and thrust deflections), mapping into body-axis incremental lift and moment responses $(\Delta L, \Delta M, \Delta N) \in \mathbb{R}^3$. Wind-tunnel trim calibration is conducted strictly within the symmetric-flight subspace:
>$$
>\begin{gather}
>U := \big\{(\delta_e, \delta_a, \delta_r, \delta_T) \in \mathbb{R}^4 : \delta_a = 0 \text{ and } \delta_r = 0\big\} \tag{16}
>\end{gather}
>$$
>On $U$, calibrated measurements establish the linear longitudinal sensitivity map $S \in \mathcal{L}(U, \mathbb{R}^3)$ given by:
>$$
>\begin{gather}
>S(\delta_e, 0, 0, \delta_T) := (-4\delta_e + \delta_T,\; -5\delta_e + 2\delta_T,\; 0) \tag{17}
>\end{gather}
>$$
>
>**Problem Statement:**
>1. Exhibit a basis $u_1, u_2$ of $U$ in step 16, extend it to a basis of $\mathbb{R}^4$, and apply *Theorem: Extension of Linear Maps from Subspaces in Finite-Dimensional Spaces* (via *Lemma: The Linear Map Lemma*) to construct two distinct linear extensions $T_1, T_2 \in \mathcal{L}(\mathbb{R}^4, \mathbb{R}^3)$ of $S$ in step 17: $T_1$ with zero lateral-directional response on $e_2, e_3$, and $T_2$ satisfying $T_2 e_2 = (0, 0, -1)$ (aileron adverse yaw) and $T_2 e_3 = (0, 0, 3)$ (rudder yaw authority).
>2. Show explicitly that the naive piecewise zero-extension $T_{\text{naive}} : \mathbb{R}^4 \to \mathbb{R}^3$ defined by $T_{\text{naive}}(v) := Sv$ for $v \in U$ and $T_{\text{naive}}(v) := (0, 0, 0)$ for $v \notin U$ fails to be a linear map.
>3. Compute the discrepancy operator $T_2 - T_1 \in \mathcal{L}(\mathbb{R}^4, \mathbb{R}^3)$ and verify that it vanishes identically on $U$.
>
>**Solution:**
>
>**Step 1: Basis of $U$, Extension to $\mathbb{R}^4$, and Construction of $T_1$ and $T_2$:**
>Every vector in $U$ in step 16 has the form $(\delta_e, 0, 0, \delta_T) = \delta_e e_1 + \delta_T e_4$, where $e_1 = (1, 0, 0, 0)$ and $e_4 = (0, 0, 0, 1)$ are linearly independent because $a_1 e_1 + a_4 e_4 = (a_1, 0, 0, a_4) = (0, 0, 0, 0)$ forces $a_1 = a_4 = 0$. Hence $u_1 := e_1, u_2 := e_4$ is a basis of $U$. Adjoining $u_3 := e_2 = (0, 1, 0, 0)$ and $u_4 := e_3 = (0, 0, 1, 0)$ yields the permuted standard basis $u_1, u_2, u_3, u_4$ of $\mathbb{R}^4$. From step 17, $Su_1 = (-4, -5, 0)$ and $Su_2 = (1, 2, 0)$. Applying *Lemma: The Linear Map Lemma* to construct two extensions in *Theorem: Extension of Linear Maps from Subspaces in Finite-Dimensional Spaces*:
>- Defining $T_1 u_1 := (-4, -5, 0)$, $T_1 u_2 := (1, 2, 0)$, $T_1 u_3 := (0, 0, 0)$, and $T_1 u_4 := (0, 0, 0)$ produces:
>$$
>\begin{gather}
>T_1(\delta_e, \delta_a, \delta_r, \delta_T) = \delta_e(-4, -5, 0) + \delta_T(1, 2, 0) = (-4\delta_e + \delta_T,\; -5\delta_e + 2\delta_T,\; 0) \tag{18}
>\end{gather}
>$$
>- Defining $T_2 u_1 := (-4, -5, 0)$, $T_2 u_2 := (1, 2, 0)$, $T_2 u_3 := (0, 0, -1)$, and $T_2 u_4 := (0, 0, 3)$ produces:
>$$
>\begin{gather}
>T_2(\delta_e, \delta_a, \delta_r, \delta_T) = (-4\delta_e + \delta_T,\; -5\delta_e + 2\delta_T,\; -\delta_a + 3\delta_r) \tag{19}
>\end{gather}
>$$
>Setting $\delta_a = \delta_r = 0$ in both step 18 and step 19 recovers step 17 identically, confirming that both $T_1$ and $T_2$ extend $S$.
>
>**Step 2: Breakdown of the Naive Piecewise Zero-Extension:**
>Test $T_{\text{naive}}$ on $u_1 = (1, 0, 0, 0) \in U$ and $u_3 = (0, 1, 0, 0) \notin U$. Because $u_1 + u_3 = (1, 1, 0, 0)$ has second coordinate $1 \neq 0$, $u_1 + u_3 \notin U$, so:
>$$
>\begin{gather}
>T_{\text{naive}}(u_1 + u_3) = (0, 0, 0) \neq (-4, -5, 0) = (-4, -5, 0) + (0, 0, 0) = T_{\text{naive}}(u_1) + T_{\text{naive}}(u_3) \tag{20}
>\end{gather}
>$$
>Step 20 violates additivity, proving $T_{\text{naive}} \notin \mathcal{L}(\mathbb{R}^4, \mathbb{R}^3)$.
>
>**Step 3: Discrepancy Operator $T_2 - T_1$:**
>By *Proposition: Vector Space Structure of $\mathcal{L}(V, W)$*, $T_2 - T_1 \in \mathcal{L}(\mathbb{R}^4, \mathbb{R}^3)$. Subtracting step 18 from step 19 gives:
>$$
>\begin{gather}
>(T_2 - T_1)(\delta_e, \delta_a, \delta_r, \delta_T) = (0,\; 0,\; -\delta_a + 3\delta_r) \tag{21}
>\end{gather}
>$$
>For every $u = (\delta_e, 0, 0, \delta_T) \in U$, step 21 evaluates to $(0, 0, 0)$, demonstrating how any two extensions of $S$ agree on $U$ while diverging on the off-trim lateral-directional modes $\delta_a$ and $\delta_r$.
>
>---

>[!example]- Example: Composition of Thin-Lens Refraction and Free-Space Propagation Maps (Optics (Paraxial Ray Tracing))
>
>**Premise:**
>In paraxial geometric optics along an optical bench axis $z$, a light ray crossing a transverse reference plane is parameterized by $(y, \theta) \in \mathbb{R}^2$, where $y$ is its height above the optical axis (in millimeters) and $\theta$ is its small paraxial angle (in radians). Free-space propagation over distance $d > 0$ and refraction through a thin converging lens of focal length $f > 0$ act as operators $P_d, L_f : \mathbb{R}^2 \to \mathbb{R}^2$ defined by:
>$$
>\begin{gather}
>P_d(y, \theta) := (y + d\theta,\; \theta), \qquad L_f(y, \theta) := \left(y,\; -\frac{1}{f}y + \theta\right) \tag{22}
>\end{gather}
>$$
>Fix $d = 2$ and $f = 1$ to compare the two-element cascades $P_2 L_1$ and $L_1 P_2$, as well as the symmetric three-stage imaging relay $T_{\text{relay}} := P_1 L_1 P_1$.
>
>**Problem Statement:**
>1. Verify that $P_d, L_f \in \mathcal{L}(\mathbb{R}^2)$ for all $d, f > 0$, and prove that $P_2 L_1 \neq L_1 P_2$ by deriving both composite formulas via *Proposition: Linearity and Algebraic Properties of Products of Linear Maps*.
>2. Track an incoming collimated ray $r_0 := (3, 0)$ through $P_2 L_1$ (lens at $z = 0$ followed by $2\text{ m}$ propagation) versus $L_1 P_2$ ($2\text{ m}$ propagation followed by the lens), and interpret the physical difference.
>3. Compute $T_{\text{relay}} := P_1 L_1 P_1 \in \mathcal{L}(\mathbb{R}^2)$ using associativity, and apply *Theorem: Center of the Operator Algebra $\mathcal{L}(V)$* to determine whether $T_{\text{relay}}$ commutes with every operator in $\mathcal{L}(\mathbb{R}^2)$.
>
>**Solution:**
>
>**Step 1: Linearity of $P_d$ and $L_f$ and Noncommutativity of $P_2$ and $L_1$:**
>Both $P_d$ and $L_f$ in step 22 have the canonical coordinate form of step 1 (with $m = n = 2$) and are therefore linear maps in $\mathcal{L}(\mathbb{R}^2)$ (verified directly: $P_d(\lambda u + v) = \lambda P_d u + P_d v$ and $L_f(\lambda u + v) = \lambda L_f u + L_f v$). Setting $d = 2$ and $f = 1$ gives $P_2(y, \theta) = (y + 2\theta, \theta)$ and $L_1(y, \theta) = (y, -y + \theta)$. By *Proposition: Linearity and Algebraic Properties of Products of Linear Maps*, both $P_2 L_1$ and $L_1 P_2$ belong to $\mathcal{L}(\mathbb{R}^2)$, with:
>$$
>\begin{align}
>(P_2 L_1)(y, \theta) &= P_2(y,\; -y + \theta) = (y + 2(-y + \theta),\; -y + \theta) = (-y + 2\theta,\; -y + \theta) \\[2mm]
>(L_1 P_2)(y, \theta) &= L_1(y + 2\theta,\; \theta) = (y + 2\theta,\; -(y + 2\theta) + \theta) = (y + 2\theta,\; -y - \theta) \tag{23}
>\end{align}
>$$
>Because $(-y + 2\theta, -y + \theta) \neq (y + 2\theta, -y - \theta)$ for $(y, \theta) = (1, 0)$ (where $(P_2 L_1)(1, 0) = (-1, -1)$ while $(L_1 P_2)(1, 0) = (1, -1)$), $P_2 L_1 \neq L_1 P_2$.
>
>**Step 2: Ray Tracing of the Collimated Input $r_0 = (3, 0)$:**
>Evaluating step 23 at $r_0 = (3, 0)$ yields:
>$$
>\begin{gather}
>(P_2 L_1)(3, 0) = (-3, -3), \qquad (L_1 P_2)(3, 0) = (3, -3) \tag{24}
>\end{gather}
>$$
>In step 24, placing the unit-focal-length lens first ($P_2 L_1$) bends the parallel ray downward to angle $-3$, causing it to cross the optical axis at $z = 1$ (its focal plane) and arrive at height $-3$ at $z = 2$. Propagating $2\text{ m}$ first ($L_1 P_2$) leaves the parallel ray unchanged at height $3$ until it strikes the lens at $z = 2$, exiting at height $+3$ with angle $-3$.
>
>**Step 3: Associativity of $T_{\text{relay}} = P_1 L_1 P_1$ and Non-Membership in the Center:**
>Using $P_1(y, \theta) = (y + \theta, \theta)$ from step 22 and associativity in *Proposition: Linearity and Algebraic Properties of Products of Linear Maps*:
>$$
>\begin{align}
>(L_1 P_1)(y, \theta) &= L_1(y + \theta, \theta) = (y + \theta,\; -(y + \theta) + \theta) = (y + \theta,\; -y) \\[2mm]
>T_{\text{relay}}(y, \theta) &= P_1\big((L_1 P_1)(y, \theta)\big) = P_1(y + \theta,\; -y) = ((y + \theta) + (-y),\; -y) = (\theta,\; -y) \tag{25}
>\end{align}
>$$
>Grouping in the opposite order confirms associativity: $(P_1 L_1)(y, \theta) = (\theta, -y + \theta)$, and $((P_1 L_1) P_1)(y, \theta) = (\theta, -(y + \theta) + \theta) = (\theta, -y)$. By *Theorem: Center of the Operator Algebra $\mathcal{L}(V)$*, $T_{\text{relay}}$ commutes with every $S \in \mathcal{L}(\mathbb{R}^2)$ if and only if $T_{\text{relay}} = \lambda I_{\mathbb{R}^2}$ for some $\lambda \in \mathbb{R}$. Because $T_{\text{relay}}(1, 0) = (0, -1)$ in step 25 is not a scalar multiple of $(1, 0)$, no such $\lambda$ exists; hence $T_{\text{relay}}$ does not lie in the center of $\mathcal{L}(\mathbb{R}^2)$ (for instance, $P_1 T_{\text{relay}}(1, 0) = (-1, -1) \neq (0, -1) = T_{\text{relay}} P_1(1, 0)$).
