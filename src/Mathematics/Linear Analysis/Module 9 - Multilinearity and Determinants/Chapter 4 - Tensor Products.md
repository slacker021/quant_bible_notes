---
dg-publish: true
---
# Tensor Products
In [[Chapter 1 - Bilinear Forms and Quadratic Forms]], bilinear forms on a single vector space $V$ were studied as two-slot scalar-valued pairings linear in each argument separately, and in [[Chapter 2 - Alternating Multilinear Forms]] and [[Chapter 3 - Determinants]], multilinear forms on $V^m$ provided the basis-free foundation for determinants. Extending bilinear pairings from $V \times V$ to the Cartesian product $V \times W$ of two distinct vector spaces—and dualizing that construction—yields the *tensor product* $V \otimes W$. Unlike the direct product $V \times W$, whose dimension is $\dim V + \dim W$ ([[Chapter 5 - Products and Quotients of Vector Spaces]]), the tensor product $V \otimes W$ has dimension $(\dim V)(\dim W)$ and converts bilinear maps out of $V \times W$ into genuine linear maps out of $V \otimes W$ via a canonical universal property.

Throughout this chapter, $\mathbb{F}$ denotes either $\mathbb{R}$ or $\mathbb{C}$ in the sense of [[Chapter 1 - Scalar Fields and Coordinate Spaces]], $V$, $W$, $U$, and $V_1, \dots, V_m$ denote finite-dimensional nonzero vector spaces over $\mathbb{F}$, and $m > 1$ is an integer in the context of multi-fold tensor products. Notation such as $\mathcal{L}(V, W)$, $\mathcal{L}(V)$, $I_V$, $V'$, $T^*$, $\mathbb{F}^{m, n}$, and $\langle \cdot, \cdot \rangle$ retains its meaning from [[Chapter 3 - Dimension]], [[Chapter 1 - Vector Space of Linear Maps]], [[Chapter 3 - Matrices]], [[Chapter 4 - Invertibility and Isomorphisms]], [[Chapter 6 - Duality]], [[Chapter 1 - Inner Products and Norms]], and [[Chapter 2 - The Spectral Theorem]]. Starting from bilinear functionals on $V \times W$, this chapter constructs $V \otimes W$, establishes its dimension, basis, and non-subspace rank-one geometry, proves the universal property and the canonical identification $V' \otimes W \cong \mathcal{L}(V, W)$, develops tensor products of linear operators and inner product spaces, and extends the entire framework to $m$-fold tensor products $V_1 \otimes \cdots \otimes V_m$.

---
# Bilinear Functionals and the Tensor Product of Two Vector Spaces

### Bilinear Functionals on $V \times W$
When two finite-dimensional vector spaces $V$ and $W$ over $\mathbb{F}$ are paired together, a scalar-valued function on $V \times W$ that is linear in each slot independently is called a *bilinear functional*:
$$
\begin{align}
& \textbf{Definition: Bilinear Functional on } V \times W \textbf{ and the Space } \mathcal{B}(V, W) \\[5mm]
& \quad \text{Let } V \text{ and } W \text{ be finite-dimensional nonzero vector spaces over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}. \\[2mm]
& \quad \text{1. \textit{Bilinear Functional:}} \quad \text{A \textit{bilinear functional} on } V \times W \text{ is a function } \beta : V \times W \to \mathbb{F} \text{ such that} \\[2mm]
& \qquad \quad v \longmapsto \beta(v, w) \text{ is a linear functional on } V \text{ for every } w \in W, \text{ and} \\[2mm]
& \qquad \quad w \longmapsto \beta(v, w) \text{ is a linear functional on } W \text{ for every } v \in V. \\[2mm]
& \quad \text{2. \textit{Space } } \mathcal{B}(V, W)\text{:} \quad \text{The set of all bilinear functionals on } V \times W\text{, equipped with pointwise addition} \\[2mm]
& \qquad \quad \text{and scalar multiplication of functions, is a vector space over } \mathbb{F} \text{ denoted by } \mathcal{B}(V, W).
\end{align}
$$

>[!danger]+ Intuition: Two-Channel Scalar Pairing Between Distinct Spaces
>A bilinear functional $\beta \in \mathcal{B}(V, W)$ acts as a two-input scalar measurement device whose two channels are decoupled: holding the second input $w \in W$ fixed produces a covector in $V'$, while holding the first input $v \in V$ fixed produces a covector in $W'$. When $W = V$, $\mathcal{B}(V, V)$ coincides with the space $V^{(2)}$ of bilinear forms studied in [[Chapter 1 - Bilinear Forms and Quadratic Forms]]. For example, given $\varphi \in V'$ and $\tau \in W'$, the product $(v, w) \mapsto \varphi(v)\tau(w)$ defines an element of $\mathcal{B}(V, W)$; similarly, $(v, \varphi) \mapsto \varphi(v)$ belongs to $\mathcal{B}(V, V')$, and $(A, B) \mapsto \operatorname{tr}(AB)$ belongs to $\mathcal{B}(\mathbb{F}^{m, n}, \mathbb{F}^{n, m})$.

Evaluating a bilinear functional on pairs of basis vectors $(e_j, f_k)$ from bases of $V$ and $W$ yields an $m \times n$ coordinate matrix and establishes an isomorphism $\mathcal{B}(V, W) \cong \mathbb{F}^{m, n}$:
$$
\begin{align}
& \textbf{Theorem: Dimension of the Vector Space of Bilinear Functionals} \\[5mm]
& \quad \text{Let } V \text{ and } W \text{ be finite-dimensional nonzero vector spaces over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}. \text{ Then:} \\[3.5mm]
& \qquad \qquad \dim \mathcal{B}(V, W) = (\dim V)(\dim W).
\end{align}
$$
(see [[Proof of Dimension of the Vector Space of Bilinear Functionals]])

### Construction of $V \otimes W$ and Elementary Tensors
Although $\mathcal{B}(V, W)$, $\mathcal{L}(V, W)$, and $\mathbb{F}^{\dim V, \dim W}$ all have the target dimension $(\dim V)(\dim W)$, none of those spaces provides a basis-free definition of the product $v \otimes w$ of a vector $v \in V$ and a vector $w \in W$. Replacing $V$ and $W$ by their dual spaces $V'$ and $W'$ ([[Chapter 6 - Duality]]) yields a canonical, coordinate-free construction of both $V \otimes W$ and every elementary tensor $v \otimes w$:
$$
\begin{align}
& \textbf{Definition: Tensor Product of Two Vector Spaces and Elementary Tensors} \\[5mm]
& \quad \text{Let } V \text{ and } W \text{ be finite-dimensional nonzero vector spaces over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}. \\[2mm]
& \quad \text{1. \textit{Tensor Product Space:}} \quad \text{The \textit{tensor product} } V \otimes W \text{ is defined to be the vector space of bilinear} \\[2mm]
& \qquad \quad \text{functionals on } V' \times W'\text{:} \\[3.5mm]
& \qquad \qquad V \otimes W := \mathcal{B}(V', W'). \\[3.5mm]
& \quad \text{2. \textit{Elementary Tensor:}} \quad \text{For } v \in V \text{ and } w \in W\text{, the \textit{elementary tensor} } v \otimes w \in V \otimes W \text{ is the} \\[2mm]
& \qquad \quad \text{bilinear functional on } V' \times W' \text{ defined by} \\[3.5mm]
& \qquad \qquad (v \otimes w)(\varphi, \tau) := \varphi(v)\tau(w) \qquad \text{for all } (\varphi, \tau) \in V' \times W'.
\end{align}
$$

>[!danger]+ Intuition: Basis-Free Dual Pairing Rather Than Coordinate Matrices
>In finite dimensions, a vector $v \in V$ acts canonically as a linear functional on $V'$ via evaluation $\varphi \mapsto \varphi(v)$. Defining $V \otimes W$ as $\mathcal{B}(V', W')$ allows $v \in V$ and $w \in W$ to act simultaneously on a pair of covectors $(\varphi, \tau) \in V' \times W'$ by multiplying their evaluations $\varphi(v)\tau(w)$. This definition requires no choice of basis in either $V$ or $W$, yet immediately supplies a vector space of dimension $(\dim V)(\dim W)$ in which every pair $(v, w)$ has an intrinsic product $v \otimes w$.

Because every finite-dimensional vector space has the same dimension as its dual space ($\dim V' = \dim V$ and $\dim W' = \dim W$ by [[Chapter 6 - Duality]]), *Theorem: Dimension of the Vector Space of Bilinear Functionals* applied to $V' \times W'$ gives the exact dimension of $V \otimes W$:
$$
\begin{align}
& \textbf{Theorem: Dimension of the Tensor Product of Two Vector Spaces} \\[5mm]
& \quad \text{Let } V \text{ and } W \text{ be finite-dimensional nonzero vector spaces over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}. \text{ Then:} \\[3.5mm]
& \qquad \qquad \dim(V \otimes W) = (\dim V)(\dim W).
\end{align}
$$
(see [[Proof of Dimension of the Tensor Product of Two Vector Spaces]])

Evaluating elementary tensors on $(\varphi, \tau) \in V' \times W'$ confirms that the tensor product obeys bilinearity in both factors and vanishes precisely when at least one factor is the zero vector:
$$
\begin{align}
& \textbf{Proposition: Bilinearity and Zero-Vanishing Criterion for Elementary Tensors} \\[5mm]
& \quad \text{Let } V \text{ and } W \text{ be finite-dimensional nonzero vector spaces over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}. \\[2mm]
& \quad \text{1. \textit{Bilinearity:}} \quad \text{For all } v, v_1, v_2 \in V\text{, } w, w_1, w_2 \in W\text{, and } \lambda \in \mathbb{F}\text{,} \\[3.5mm]
& \qquad \qquad (v_1 + v_2) \otimes w = v_1 \otimes w + v_2 \otimes w, \qquad v \otimes (w_1 + w_2) = v \otimes w_1 + v \otimes w_2, \\[2.5mm]
& \qquad \qquad \lambda(v \otimes w) = (\lambda v) \otimes w = v \otimes (\lambda w). \\[3.5mm]
& \quad \text{2. \textit{Zero-Vanishing Criterion:}} \quad \text{For all } v \in V \text{ and } w \in W\text{,} \\[3.5mm]
& \qquad \qquad v \otimes w = 0 \quad \Longleftrightarrow \quad v = 0 \text{ or } w = 0.
\end{align}
$$
(see [[Proof of Bilinearity and Zero-Vanishing Criterion for Elementary Tensors]])

### Tensor-Product Bases and Rank-One Geometry
Linear independence in $V$ and in $W$ passes cleanly to the grid of elementary tensors in $V \otimes W$, ensuring that combining any basis of $V$ with any basis of $W$ produces a basis of $V \otimes W$:
$$
\begin{align}
& \textbf{Theorem: Tensor-Product Basis and Linear Independence Preservation} \\[5mm]
& \quad \text{Let } e_1, \dots, e_m \text{ be a list of vectors in } V \text{ and } f_1, \dots, f_n \text{ be a list of vectors in } W. \\[2mm]
& \quad \text{1. \textit{Linear Independence Preservation:}} \quad \text{If } e_1, \dots, e_m \text{ and } f_1, \dots, f_n \text{ are both linearly independent lists,} \\[2mm]
& \qquad \quad \text{then the doubly indexed list } \{e_j \otimes f_k\}_{j=1, \dots, m;\; k=1, \dots, n} \text{ is linearly independent in } V \otimes W. \\[2mm]
& \quad \text{2. \textit{Tensor-Product Basis:}} \quad \text{If } e_1, \dots, e_m \text{ is a basis of } V \text{ and } f_1, \dots, f_n \text{ is a basis of } W\text{,} \\[2mm]
& \qquad \quad \text{then } \{e_j \otimes f_k\}_{j=1, \dots, m;\; k=1, \dots, n} \text{ is a basis of } V \otimes W.
\end{align}
$$
(see [[Proof of Tensor-Product Basis and Linear Independence Preservation]])

In *Theorem: Tensor-Product Basis and Linear Independence Preservation*, the ordering of the doubly indexed list $\{e_j \otimes f_k\}_{j=1, \dots, m;\; k=1, \dots, n}$ does not affect linear independence or spanning; whenever a matrix representation is formed, any fixed ordering (such as lexicographic or column-major) may be chosen. In particular, part 2 implies that every element of $V \otimes W$ (and not $V \times W$) is a finite linear combination—and hence, by absorbing scalars via bilinearity, a finite sum—of elementary tensors $v \otimes w$.

When $\dim V > 1$ and $\dim W > 1$, however, sums of two or more elementary tensors generally fail to collapse into a single elementary tensor. Identifying $\mathbb{F}^m \otimes \mathbb{F}^n$ with $\mathbb{F}^{m, n}$ via standard-basis coordinates makes this geometric obstruction completely transparent:
$$
\begin{align}
& \textbf{Proposition: Non-Subspace Geometry of Elementary Tensors and Rank-One Matrix Identification} \\[5mm]
& \quad \text{Let } V \text{ and } W \text{ be finite-dimensional nonzero vector spaces over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}. \\[2mm]
& \quad \text{1. \textit{Non-Subspace of Elementary Tensors:}} \quad \text{If } \dim V > 1 \text{ and } \dim W > 1\text{, then the set of elementary tensors} \\[3.5mm]
& \qquad \qquad \mathcal{E}(V, W) := \{v \otimes w : (v, w) \in V \times W\} \\[3.5mm]
& \qquad \quad \text{is not a subspace of } V \otimes W\text{, and in particular } \mathcal{E}(V, W) \neq V \otimes W. \\[2mm]
& \quad \text{2. \textit{Rank-One Matrix Identification:}} \quad \text{Let } m, n \ge 1 \text{ be positive integers, let } (e_1, \dots, e_m) \text{ and } (f_1, \dots, f_n) \\[2mm]
& \qquad \quad \text{be the standard bases of } \mathbb{F}^m \text{ and } \mathbb{F}^n\text{, and identify } \sum_{k=1}^n \sum_{j=1}^m A_{j, k} (e_j \otimes f_k) \in \mathbb{F}^m \otimes \mathbb{F}^n \text{ with } A \in \mathbb{F}^{m, n}. \\[2mm]
& \qquad \quad \text{Under this isomorphism, } v \otimes w \text{ corresponds to the outer-product matrix } (v_j w_k)_{1 \le j \le m,\, 1 \le k \le n}\text{,} \\[2mm]
& \qquad \quad \text{and } \mathcal{E}(\mathbb{F}^m, \mathbb{F}^n) \text{ corresponds precisely to the set of } m \times n \text{ matrices of rank at most } 1.
\end{align}
$$
(see [[Proof of Non-Subspace Geometry of Elementary Tensors and Rank-One Identification]])

>[!warning]+ Warning: Non-Uniqueness of Tensor Decompositions and Failure of Elementary Exhaustion
>Elements of $V \otimes W$ do *not* possess unique representations as finite sums of elementary tensors. For instance, by bilinearity, $(v_1 + v_2) \otimes w = v_1 \otimes w + v_2 \otimes w$, and $(2v) \otimes w = v \otimes (2w)$ represent the exact same element of $V \otimes W$. Furthermore, whenever $\dim V > 1$ and $\dim W > 1$, elementary tensors do not exhaust $V \otimes W$: a generic tensor is a sum of multiple elementary tensors that cannot be written as a single $v \otimes w$. More generally, when $\dim V > 2$ and $\dim W > 2$, sums of at most two elementary tensors $\{v_1 \otimes w_1 + v_2 \otimes w_2 : v_1, v_2 \in V,\, w_1, w_2 \in W\}$ correspond to matrices of rank at most $2$ and likewise fail to exhaust $V \otimes W$.

```easy-tikz
title $\text{Separable Rank-1 Manifold } \mathcal{E}(V, W) \text{ vs. Ambient Space } V \otimes W$
xlabel $\text{Elementary Component } e_1 \otimes f_1 + e_2 \otimes f_2 \text{ Direction}$
ylabel $\text{Cross-Term Component } e_1 \otimes f_2 \text{ Direction}$
show x from -1.0 to 7.0 and y from -0.5 to 5.0
axes at the origin
equal scale
size 12 x 7
draw a segment from (0.0, 0.0) to (6.0, 0.0) in teal, thick
draw a segment from (0.0, 0.0) to (0.0, 4.2) in teal, thick
draw an arrow from (0.0, 0.0) to (2.5, 0.0) in green, very thick
write "$e_1 \\otimes f_1 \\in \\mathcal{E}(V, W)$" at (1.5, -0.35) in green, below
draw an arrow from (0.0, 0.0) to (0.0, 2.5) in orange, very thick
write "$e_2 \\otimes f_2 \\in \\mathcal{E}(V, W)$" at (0.15, 2.5) in orange, right
draw an arrow from (0.0, 0.0) to (2.5, 2.5) in red, very thick
mark (2.5, 2.5), in red, large
write "$e_1 \\otimes f_1 + e_2 \\otimes f_2 \\notin \\mathcal{E}(V, W)$" at (2.7, 2.65) in red, right
draw a segment from (2.5, 0.0) to (2.5, 2.5) in orange, dashed
draw a segment from (0.0, 2.5) to (2.5, 2.5) in green, dashed
write "$\\text{Rank-1 Cone } \\mathcal{E}(V, W): \\; \\det = 0$" at (4.5, 0.5) in purple, above
write "$\\text{Entangled / Rank } \\ge 2 \\text{ Ambient Space } V \\otimes W$" at (3.6, 3.8) in red, above
```

---
# The Universal Property, Linear Maps, and Kronecker Operators

### Bilinear Maps and the Universal Property
Generalizing bilinear functionals from the scalar field $\mathbb{F}$ to an arbitrary target vector space $U$ over $\mathbb{F}$ produces *bilinear maps*:
$$
\begin{align}
& \textbf{Definition: Bilinear Map into an Arbitrary Vector Space} \\[5mm]
& \quad \text{Let } V\text{, } W\text{, and } U \text{ be vector spaces over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}. \\[2mm]
& \quad \text{A \textit{bilinear map} from } V \times W \text{ to } U \text{ is a function } \Gamma : V \times W \to U \text{ such that} \\[2mm]
& \qquad \quad v \longmapsto \Gamma(v, w) \text{ is a linear map from } V \text{ to } U \text{ for every } w \in W, \text{ and} \\[2mm]
& \qquad \quad w \longmapsto \Gamma(v, w) \text{ is a linear map from } W \text{ to } U \text{ for every } v \in V.
\end{align}
$$

>[!danger]+ Intuition: Vector-Valued Bilinear Channels
>Every bilinear functional in $\mathcal{B}(V, W)$ is a bilinear map into $U = \mathbb{F}$. Beyond scalar pairings, bilinear maps pervade linear analysis: operator composition $(S, T) \mapsto ST$ is a bilinear map $\mathcal{L}(V) \times \mathcal{L}(V) \to \mathcal{L}(V)$, operator evaluation $(v, T) \mapsto Tv$ is a bilinear map $V \times \mathcal{L}(V, W) \to W$, and the canonical tensor-product map $\otimes : V \times W \to V \otimes W$ sending $(v, w) \mapsto v \otimes w$ is itself a bilinear map by *Proposition: Bilinearity and Zero-Vanishing Criterion for Elementary Tensors*.

The defining raison d'être of $V \otimes W$ is that it linearizes all bilinear maps out of $V \times W$: every bilinear map $\Gamma : V \times W \to U$ factors uniquely through $V \otimes W$ via a linear map $\widehat{\Gamma} : V \otimes W \to U$, and conversely every linear map $T : V \otimes W \to U$ restricts on elementary tensors to a unique bilinear map $T^{\#} : V \times W \to U$.
$$
\begin{align}
& \textbf{Theorem: Universal Property of the Tensor Product of Two Vector Spaces} \\[5mm]
& \quad \text{Let } V \text{ and } W \text{ be finite-dimensional nonzero vector spaces over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}\text{, and let } U \text{ be a vector space over } \mathbb{F}. \\[2mm]
& \quad \text{1. \textit{Linearization of Bilinear Maps:}} \quad \text{If } \Gamma : V \times W \to U \text{ is a bilinear map, then there exists a unique} \\[2mm]
& \qquad \quad \text{linear map } \widehat{\Gamma} : V \otimes W \to U \text{ such that} \\[3.5mm]
& \qquad \qquad \widehat{\Gamma}(v \otimes w) = \Gamma(v, w) \qquad \text{for all } (v, w) \in V \times W. \\[3.5mm]
& \quad \text{2. \textit{Pullback to Bilinear Maps:}} \quad \text{Conversely, if } T : V \otimes W \to U \text{ is a linear map, then there exists a unique} \\[2mm]
& \qquad \quad \text{bilinear map } T^{\#} : V \times W \to U \text{ such that} \\[3.5mm]
& \qquad \qquad T^{\#}(v, w) = T(v \otimes w) \qquad \text{for all } (v, w) \in V \times W.
\end{align}
$$
(see [[Proof of Universal Property of the Tensor Product of Two Vector Spaces]])

Because elements of $V \otimes W$ do not have unique representations as finite sums of elementary tensors, $\widehat{\Gamma}$ cannot be defined simply by declaring $\widehat{\Gamma}(v \otimes w) := \Gamma(v, w)$ and extending linearly without verifying well-definedness. Using a basis of $V$ and a basis of $W$ together with *Theorem: Tensor-Product Basis and Linear Independence Preservation* circumvents this non-uniqueness; the resulting map $\widehat{\Gamma}$ satisfies $\widehat{\Gamma}(v \otimes w) = \Gamma(v, w)$ for all $(v, w) \in V \times W$ and is therefore completely independent of the bases chosen during its construction.

```easy-tikz
title $\text{Universal Property Commutative Triangle of } V \otimes W$
xlabel $\text{Domain and Factorized Space}$
ylabel $\text{Target Space } U$
show x from 0.0 to 10.0 and y from 0.0 to 6.5
axes on the edges
equal scale
size 12 x 7
mark (2.0, 5.0), in teal, large
write "$V \\times W$" at (2.0, 5.35) in teal, above
mark (8.0, 5.0), in orange, large
write "$V \\otimes W$" at (8.0, 5.35) in orange, above
mark (5.0, 1.2), in purple, large
write "$U$" at (5.0, 0.8) in purple, below
draw an arrow from (2.25, 5.0) to (7.7, 5.0) in teal, very thick
write "$\\otimes : (v, w) \\mapsto v \\otimes w \\; (\\text{bilinear})$" at (5.0, 5.35) in teal, above
draw an arrow from (2.15, 4.8) to (4.85, 1.4) in green, very thick
write "$\\Gamma \\; (\\text{bilinear})$" at (2.8, 2.8) in green, left
draw an arrow from (7.85, 4.8) to (5.15, 1.4) in red, very thick
write "$\\exists! \\; \\widehat{\\Gamma} \\; (\\text{linear})$" at (7.1, 2.8) in red, right
write "$\\widehat{\\Gamma}(v \\otimes w) = \\Gamma(v, w)$" at (5.0, 3.3) in orange, above
```

### Canonical Operator Identification and Tensor Products of Operators
Applying *Theorem: Universal Property of the Tensor Product of Two Vector Spaces* to the bilinear map $(\varphi, w) \mapsto \big(v \mapsto \varphi(v)w\big)$ from $V' \times W$ into $\mathcal{L}(V, W)$ identifies $V' \otimes W$ canonically with the space of linear maps $\mathcal{L}(V, W)$:
$$
\begin{align}
& \textbf{Theorem: Canonical Isomorphism Between } V' \otimes W \textbf{ and } \mathcal{L}(V, W) \\[5mm]
& \quad \text{Let } V \text{ and } W \text{ be finite-dimensional nonzero vector spaces over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}. \\[2mm]
& \quad \text{There exists a unique linear isomorphism } \Phi : V' \otimes W \longrightarrow \mathcal{L}(V, W) \text{ such that for all } \varphi \in V'\text{, } w \in W\text{, and } v \in V\text{:} \\[3.5mm]
& \qquad \qquad \big(\Phi(\varphi \otimes w)\big)(v) = \varphi(v)w.
\end{align}
$$
(see [[Proof of Canonical Isomorphism Between Dual Tensor Product and Linear Maps]])

Under this isomorphism, each elementary tensor $\varphi \otimes w \in V' \otimes W$ corresponds to a rank-at-most-one operator $v \mapsto \varphi(v)w$, and an arbitrary linear map $T \in \mathcal{L}(V, W)$ decomposes as a finite sum of such dyadic rank-one operators.

Similarly, given operators $S \in \mathcal{L}(V)$ and $T \in \mathcal{L}(W)$, the bilinear map $(v, w) \mapsto Sv \otimes Tw$ from $V \times W$ into $V \otimes W$ induces a unique operator $S \otimes T \in \mathcal{L}(V \otimes W)$ via the universal property, known as the *tensor product* (or *Kronecker product*) of $S$ and $T$:
$$
\begin{align}
& \textbf{Theorem: Tensor Product of Linear Operators (Kronecker Operator Product)} \\[5mm]
& \quad \text{Let } V \text{ and } W \text{ be finite-dimensional nonzero vector spaces over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}\text{, and let } S \in \mathcal{L}(V) \text{ and } T \in \mathcal{L}(W). \\[2mm]
& \quad \text{1. \textit{Existence and Uniqueness:}} \quad \text{There exists a unique linear operator } S \otimes T \in \mathcal{L}(V \otimes W) \text{ such that} \\[3.5mm]
& \qquad \qquad (S \otimes T)(v \otimes w) = Sv \otimes Tw \qquad \text{for all } v \in V \text{ and } w \in W. \\[3.5mm]
& \quad \text{2. \textit{Invertibility:}} \quad S \otimes T \text{ is invertible if and only if both } S \text{ and } T \text{ are invertible, in which case} \\[3.5mm]
& \qquad \qquad (S \otimes T)^{-1} = S^{-1} \otimes T^{-1}. \\[3.5mm]
& \quad \text{3. \textit{Adjoint:}} \quad \text{If } V \text{ and } W \text{ are inner product spaces and } V \otimes W \text{ is equipped with the canonical tensor-product} \\[2mm]
& \qquad \quad \text{inner product (established in the next section), then} \\[3.5mm]
& \qquad \qquad (S \otimes T)^* = S^* \otimes T^*.
\end{align}
$$
(see [[Proof of Tensor Product of Linear Operators]])

---
# Inner Products on Tensor Products

### Canonical Inner Product and Orthonormal Product Bases
When $V$ and $W$ are finite-dimensional inner product spaces over $\mathbb{F}$ ([[Chapter 1 - Inner Products and Norms]]), $V \otimes W$ inherits a unique inner product whose value on two elementary tensors factors into the product of the inner products on $V$ and $W$:
$$
\begin{align}
& \textbf{Theorem: Existence and Uniqueness of the Tensor-Product Inner Product} \\[5mm]
& \quad \text{Let } V \text{ and } W \text{ be finite-dimensional nonzero inner product spaces over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}. \\[2mm]
& \quad \text{Then there exists a unique inner product } \langle \cdot, \cdot \rangle \text{ on } V \otimes W \text{ such that} \\[3.5mm]
& \qquad \qquad \langle v \otimes w, u \otimes x \rangle = \langle v, u \rangle \langle w, x \rangle \qquad \text{for all } v, u \in V \text{ and } w, x \in W.
\end{align}
$$
(see [[Proof of Existence and Uniqueness of the Tensor-Product Inner Product]])

In the proof of *Theorem: Existence and Uniqueness of the Tensor-Product Inner Product*, choosing orthonormal bases $(e_1, \dots, e_m)$ of $V$ and $(f_1, \dots, f_n)$ of $W$ defines a candidate inner product directly on $V \otimes W$ (rather than $V \times W$) via coordinate sums, and the spanning property of elementary tensors guarantees uniqueness. This theorem justifies the following definition:
$$
\begin{align}
& \textbf{Definition: Inner Product on } V \otimes W \\[5mm]
& \quad \text{Let } V \text{ and } W \text{ be finite-dimensional nonzero inner product spaces over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}. \\[2mm]
& \quad \text{The \textit{inner product} on } V \otimes W \text{ is the unique function } \langle \cdot, \cdot \rangle : (V \otimes W) \times (V \otimes W) \to \mathbb{F} \text{ satisfying} \\[3.5mm]
& \qquad \qquad \langle v \otimes w, u \otimes x \rangle = \langle v, u \rangle \langle w, x \rangle \qquad \text{for all } v, u \in V \text{ and } w, x \in W. \\[3.5mm]
& \quad \text{Setting } u = v \text{ and } x = w \text{ yields the multiplicative norm identity} \\[3.5mm]
& \qquad \qquad \|v \otimes w\| = \|v\|\|w\| \qquad \text{for all } v \in V \text{ and } w \in W.
\end{align}
$$

>[!danger]+ Intuition: Multiplicative Inner Product and Norm Factorization
>Using the same symbol $\langle \cdot, \cdot \rangle$ for the inner products on $V$, $W$, and $V \otimes W$ highlights how geometry transfers across the tensor product: orthogonal vectors in either factor produce orthogonal elementary tensors ($\langle v \otimes w, u \otimes x \rangle = 0$ whenever $v \perp u$ or $w \perp x$), and the Euclidean norm of a rank-one tensor $v \otimes w$ equals the product $\|v\|\|w\|$ of its factor norms.

Consequently, pairing *any* orthonormal basis of $V$ with *any* orthonormal basis of $W$—regardless of which orthonormal bases were used in the existence proof—produces an orthonormal basis of $V \otimes W$:
$$
\begin{align}
& \textbf{Proposition: Orthonormal Basis of the Tensor Product of Inner Product Spaces} \\[5mm]
& \quad \text{Let } V \text{ and } W \text{ be finite-dimensional nonzero inner product spaces over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}. \\[2mm]
& \quad \text{If } e_1, \dots, e_m \text{ is an orthonormal basis of } V \text{ and } f_1, \dots, f_n \text{ is an orthonormal basis of } W\text{,} \\[2mm]
& \quad \text{then the doubly indexed list } \{e_j \otimes f_k\}_{j=1, \dots, m;\; k=1, \dots, n} \text{ is an orthonormal basis of } V \otimes W.
\end{align}
$$
(see [[Proof of Orthonormal Basis of Tensor Product of Inner Product Spaces]])

---
# Multi-Fold Tensor Products

### Multi-Linear Functionals and $m$-Fold Tensor Products
Extending the two-factor theory to $m > 1$ finite-dimensional nonzero vector spaces $V_1, \dots, V_m$ over $\mathbb{F}$ replaces bilinear functionals with $m$-linear functionals and two-factor products with $m$-fold products:
$$
\begin{align}
& \textbf{Definition: } m\textbf{-Linear Functional, } m\textbf{-Fold Tensor Product } V_1 \otimes \cdots \otimes V_m\textbf{, and } m\textbf{-Linear Map} \\[5mm]
& \quad \text{Let } m > 1 \text{ be an integer and let } V_1, \dots, V_m \text{ be finite-dimensional nonzero vector spaces over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}. \\[2mm]
& \quad \text{1. } m\text{\textit{-Linear Functional and } } \mathcal{B}(V_1, \dots, V_m)\text{:} \quad \text{An } m\text{\textit{-linear functional} on } V_1 \times \cdots \times V_m \text{ is a function} \\[2mm]
& \qquad \quad \beta : V_1 \times \cdots \times V_m \to \mathbb{F} \text{ that is a linear functional in each slot when the other } m - 1 \text{ slots are held fixed.} \\[2mm]
& \qquad \quad \text{The vector space of all } m\text{-linear functionals on } V_1 \times \cdots \times V_m \text{ is denoted by } \mathcal{B}(V_1, \dots, V_m). \\[2mm]
& \quad \text{2. } m\text{\textit{-Fold Tensor Product Space and Elementary Tensor:}} \quad \text{The \textit{tensor product} } V_1 \otimes \cdots \otimes V_m \text{ is defined by} \\[3.5mm]
& \qquad \qquad V_1 \otimes \cdots \otimes V_m := \mathcal{B}(V_1', \dots, V_m'). \\[3.5mm]
& \qquad \quad \text{For } v_1 \in V_1, \dots, v_m \in V_m\text{, the elementary tensor } v_1 \otimes \cdots \otimes v_m \in V_1 \otimes \cdots \otimes V_m \text{ is defined by} \\[3.5mm]
& \qquad \qquad (v_1 \otimes \cdots \otimes v_m)(\varphi_1, \dots, \varphi_m) := \varphi_1(v_1) \cdots \varphi_m(v_m) \qquad \text{for all } (\varphi_1, \dots, \varphi_m) \in V_1' \times \cdots \times V_m'. \\[3.5mm]
& \quad \text{3. } m\text{\textit{-Linear Map:}} \quad \text{For any vector space } U \text{ over } \mathbb{F}\text{, an } m\text{\textit{-linear map} from } V_1 \times \cdots \times V_m \text{ to } U \text{ is a function} \\[2mm]
& \qquad \quad \Gamma : V_1 \times \cdots \times V_m \to U \text{ that is a linear map in each slot when the other } m - 1 \text{ slots are held fixed.}
\end{align}
$$

>[!danger]+ Intuition: Multi-Index Arrays and $m$-Channel Multilinearity
>Whereas elements of $V_1 \otimes V_2$ correspond in coordinates to two-index arrays (matrices), elements of $V_1 \otimes \cdots \otimes V_m$ correspond in coordinates to $m$-index arrays $A_{j_1, \dots, j_m}$ (often called order-$m$ tensors in physics and data science). Holding $m - 1$ inputs fixed leaves a linear map in the remaining channel, and every $m$-tuple of covectors $(\varphi_1, \dots, \varphi_m)$ pairs with $(v_1, \dots, v_m)$ by multiplying the $m$ scalar evaluations $\varphi_1(v_1) \cdots \varphi_m(v_m)$.

All structural properties of two-fold tensor products—dimension multiplication, basis formation, and the universal property—generalize directly to $m$ factors:
$$
\begin{align}
& \textbf{Theorem: Dimension, Basis, and Universal Property of } m\textbf{-Fold Tensor Products} \\[5mm]
& \quad \text{Let } m > 1 \text{ be an integer, let } V_1, \dots, V_m \text{ be finite-dimensional nonzero vector spaces over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\} \\[2mm]
& \quad \text{with } n_k := \dim V_k \text{ for } k \in \{1, \dots, m\}\text{, and let } U \text{ be a vector space over } \mathbb{F}. \\[2mm]
& \quad \text{1. \textit{Dimension:}} \quad \dim \mathcal{B}(V_1, \dots, V_m) = \dim(V_1 \otimes \cdots \otimes V_m) = (\dim V_1) \cdots (\dim V_m) = n_1 \cdots n_m. \\[2mm]
& \quad \text{2. \textit{Tensor-Product Basis:}} \quad \text{If } e^{(k)}_1, \dots, e^{(k)}_{n_k} \text{ is a basis of } V_k \text{ for each } k \in \{1, \dots, m\}\text{, then} \\[3.5mm]
& \qquad \qquad \big\{ e^{(1)}_{j_1} \otimes \cdots \otimes e^{(m)}_{j_m} \big\}_{j_1 = 1, \dots, n_1;\;\dots;\; j_m = 1, \dots, n_m} \\[3.5mm]
& \qquad \quad \text{is a basis of } V_1 \otimes \cdots \otimes V_m. \\[2mm]
& \quad \text{3. \textit{Universal Property:}} \quad \text{For every } m\text{-linear map } \Gamma : V_1 \times \cdots \times V_m \to U\text{, there exists a unique linear map} \\[2mm]
& \qquad \quad \widehat{\Gamma} : V_1 \otimes \cdots \otimes V_m \to U \text{ satisfying } \widehat{\Gamma}(v_1 \otimes \cdots \otimes v_m) = \Gamma(v_1, \dots, v_m) \text{ for all } (v_1, \dots, v_m) \in V_1 \times \cdots \times V_m. \\[2mm]
& \qquad \quad \text{Conversely, for every linear map } T : V_1 \otimes \cdots \otimes V_m \to U\text{, there exists a unique } m\text{-linear map} \\[2mm]
& \qquad \quad T^{\#} : V_1 \times \cdots \times V_m \to U \text{ satisfying } T^{\#}(v_1, \dots, v_m) = T(v_1 \otimes \cdots \otimes v_m) \text{ for all } (v_1, \dots, v_m) \in V_1 \times \cdots \times V_m.
\end{align}
$$
(see [[Proof of Dimension, Basis, and Universal Property of Multi-Fold Tensor Products]])

### Inner Products on $m$-Fold Tensor Products
When each factor $V_1, \dots, V_m$ is an inner product space, $V_1 \otimes \cdots \otimes V_m$ likewise carries a unique inner product that factors multiplicatively across all $m$ slots:
$$
\begin{align}
& \textbf{Theorem: Inner Product and Orthonormal Basis on } m\textbf{-Fold Tensor Products} \\[5mm]
& \quad \text{Let } m > 1 \text{ be an integer and let } V_1, \dots, V_m \text{ be finite-dimensional nonzero inner product spaces over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}. \\[2mm]
& \quad \text{1. \textit{Existence and Uniqueness:}} \quad \text{There exists a unique inner product } \langle \cdot, \cdot \rangle \text{ on } V_1 \otimes \cdots \otimes V_m \text{ such that} \\[3.5mm]
& \qquad \qquad \langle v_1 \otimes \cdots \otimes v_m, u_1 \otimes \cdots \otimes u_m \rangle = \langle v_1, u_1 \rangle \cdots \langle v_m, u_m \rangle \\[3.5mm]
& \qquad \quad \text{for all } (v_1, \dots, v_m), (u_1, \dots, u_m) \in V_1 \times \cdots \times V_m\text{. Consequently, } \|v_1 \otimes \cdots \otimes v_m\| = \|v_1\| \cdots \|v_m\|. \\[2mm]
& \quad \text{2. \textit{Orthonormal Basis:}} \quad \text{If } e^{(k)}_1, \dots, e^{(k)}_{n_k} \text{ is an orthonormal basis of } V_k \text{ for each } k \in \{1, \dots, m\}\text{, then} \\[3.5mm]
& \qquad \qquad \big\{ e^{(1)}_{j_1} \otimes \cdots \otimes e^{(m)}_{j_m} \big\}_{j_1 = 1, \dots, n_1;\;\dots;\; j_m = 1, \dots, n_m} \\[3.5mm]
& \qquad \quad \text{is an orthonormal basis of } V_1 \otimes \cdots \otimes V_m.
\end{align}
$$
(see [[Proof of Inner Product and Orthonormal Basis on Multi-Fold Tensor Products]])

---
# Applied Worked Examples

>[!example]- Example: Two-Qubit Bell States and Entanglement as Non-Elementary Tensors (Quantum Information Science)
>In quantum information science, a single qubit has state space $V = \mathbb{C}^2$ with computational orthonormal basis $|0\rangle := (1, 0)^{\mathrm{t}}$ and $|1\rangle := (0, 1)^{\mathrm{t}}$. A two-qubit system has state space $V \otimes V = \mathbb{C}^2 \otimes \mathbb{C}^2$ equipped with the tensor-product inner product of *Definition: Inner Product on $V \otimes W$*. Consider the Bell state:
>$$
>\begin{gather}
>|\Phi^+\rangle := \frac{1}{\sqrt{2}}\big(|0\rangle \otimes |0\rangle + |1\rangle \otimes |1\rangle\big) \in \mathbb{C}^2 \otimes \mathbb{C}^2. \tag{1}
>\end{gather}
>$$
>Verify that $|\Phi^+\rangle$ is a unit vector using *Proposition: Orthonormal Basis of the Tensor Product of Inner Product Spaces*, prove via *Proposition: Non-Subspace Geometry of Elementary Tensors and Rank-One Matrix Identification* that $|\Phi^+\rangle$ is entangled (cannot be written as an elementary tensor $v \otimes w$), and compute its inner product with the product state $|\psi\rangle := \left(\frac{1}{\sqrt{2}}|0\rangle + \frac{1}{\sqrt{2}}|1\rangle\right) \otimes |0\rangle$.
>
>**Step 1 (Normalization in the Orthonormal Product Basis):**
>Because $(|0\rangle, |1\rangle)$ is an orthonormal basis of $\mathbb{C}^2$, *Proposition: Orthonormal Basis of the Tensor Product of Inner Product Spaces* guarantees that $\{|0\rangle \otimes |0\rangle, |0\rangle \otimes |1\rangle, |1\rangle \otimes |0\rangle, |1\rangle \otimes |1\rangle\}$ is an orthonormal basis of $\mathbb{C}^2 \otimes \mathbb{C}^2$. By Pythagorean orthogonality in step 1:
>$$
>\||\Phi^+\rangle\|^2 = \left|\frac{1}{\sqrt{2}}\right|^2 \| |0\rangle \otimes |0\rangle \|^2 + \left|\frac{1}{\sqrt{2}}\right|^2 \| |1\rangle \otimes |1\rangle \|^2 = \frac{1}{2}(1) + \frac{1}{2}(1) = 1,
>$$
>so $\||\Phi^+\rangle\| = 1$.
>
>**Step 2 (Proof of Entanglement via Rank-One Matrix Identification):**
>Under the standard-basis identification $\mathbb{C}^2 \otimes \mathbb{C}^2 \cong \mathbb{C}^{2, 2}$ of *Proposition: Non-Subspace Geometry of Elementary Tensors and Rank-One Matrix Identification*, the state $|\Phi^+\rangle$ in step 1 corresponds to the $2 \times 2$ matrix:
>$$
>M_{\Phi^+} = \frac{1}{\sqrt{2}} \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}.
>$$
>Since $\operatorname{rank}(M_{\Phi^+}) = 2 > 1$ (its determinant is $\frac{1}{2} \neq 0$), *Proposition: Non-Subspace Geometry of Elementary Tensors and Rank-One Identification* implies that $|\Phi^+\rangle \notin \mathcal{E}(\mathbb{C}^2, \mathbb{C}^2)$. Therefore, no single-qubit states $v, w \in \mathbb{C}^2$ satisfy $|\Phi^+\rangle = v \otimes w$: the state is mathematically *entangled*.
>
>**Step 3 (Measurement Overlap via Multiplicative Inner Product):**
>Expanding $|\psi\rangle = \frac{1}{\sqrt{2}}(|0\rangle \otimes |0\rangle + |1\rangle \otimes |0\rangle)$ or applying *Definition: Inner Product on $V \otimes W$* directly to each term of step 1 gives:
>$$
>\begin{align*}
>\langle |\Phi^+\rangle, |\psi\rangle \rangle &= \frac{1}{\sqrt{2}} \left\langle |0\rangle \otimes |0\rangle, \left(\frac{1}{\sqrt{2}}|0\rangle + \frac{1}{\sqrt{2}}|1\rangle\right) \otimes |0\rangle \right\rangle + \frac{1}{\sqrt{2}} \left\langle |1\rangle \otimes |1\rangle, \left(\frac{1}{\sqrt{2}}|0\rangle + \frac{1}{\sqrt{2}}|1\rangle\right) \otimes |0\rangle \right\rangle \\
>&= \frac{1}{\sqrt{2}}\left(\frac{1}{\sqrt{2}}\right)(1) + \frac{1}{\sqrt{2}}(0)(0) = \frac{1}{2}.
>\end{align*}
>$$
>The transition probability is $|\langle |\Phi^+\rangle, |\psi\rangle \rangle|^2 = \frac{1}{4}$.

>[!example]- Example: Fourth-Order Hookean Elasticity Tensor (Continuum Mechanics)
>In three-dimensional linear continuum mechanics ($V = \mathbb{R}^3$ with standard orthonormal basis $e_1, e_2, e_3$), the Cauchy stress tensor $\sigma$ and infinitesimal strain tensor $\varepsilon$ are elements of $\mathbb{R}^3 \otimes \mathbb{R}^3$, while the generalized Hookean elasticity tensor $\mathbb{C}$ is an element of the four-fold tensor product $V^{\otimes 4} := \mathbb{R}^3 \otimes \mathbb{R}^3 \otimes \mathbb{R}^3 \otimes \mathbb{R}^3$:
>$$
>\begin{gather}
>\mathbb{C} = \sum_{i, j, k, l = 1}^3 C_{ijkl} \, e_i \otimes e_j \otimes e_k \otimes e_l \in (\mathbb{R}^3)^{\otimes 4}. \tag{2}
>\end{gather}
>$$
>Determine $\dim (\mathbb{R}^3)^{\otimes 4}$ via *Theorem: Dimension, Basis, and Universal Property of $m$-Fold Tensor Products*, write the isotropic elasticity tensor $\mathbb{C}_{\mathrm{iso}}$ with Lamé parameters $\lambda, \mu > 0$ as an explicit linear combination of basis tensors, and compute $\|\mathbb{C}_{\mathrm{iso}}\|^2$ using *Theorem: Inner Product and Orthonormal Basis on $m$-Fold Tensor Products* for $C_{ijkl} = \lambda \delta_{ij}\delta_{kl} + \mu(\delta_{ik}\delta_{jl} + \delta_{il}\delta_{jk})$.
>
>**Step 1 (Dimension of the Four-Fold Tensor Space):**
>Applying *Theorem: Dimension, Basis, and Universal Property of $m$-Fold Tensor Products* with $m = 4$ and $V_1 = V_2 = V_3 = V_4 = \mathbb{R}^3$ ($n_k = 3$ for each $k \in \{1, 2, 3, 4\}$) yields:
>$$
>\dim (\mathbb{R}^3)^{\otimes 4} = 3 \cdot 3 \cdot 3 \cdot 3 = 81.
>$$
>Moreover, $\{e_i \otimes e_j \otimes e_k \otimes e_l\}_{1 \le i, j, k, l \le 3}$ is an orthonormal basis of $(\mathbb{R}^3)^{\otimes 4}$ by *Theorem: Inner Product and Orthonormal Basis on $m$-Fold Tensor Products*.
>
>**Step 2 (Decomposition of the Isotropic Elasticity Tensor):**
>Substituting $C_{ijkl} = \lambda \delta_{ij}\delta_{kl} + \mu(\delta_{ik}\delta_{jl} + \delta_{il}\delta_{jk})$ into step 2 gives:
>$$
>\mathbb{C}_{\mathrm{iso}} = \lambda \sum_{i=1}^3 \sum_{k=1}^3 e_i \otimes e_i \otimes e_k \otimes e_k + \mu \sum_{i=1}^3 \sum_{j=1}^3 \big(e_i \otimes e_j \otimes e_i \otimes e_j + e_i \otimes e_j \otimes e_j \otimes e_i\big).
>$$
>Notice that the diagonal terms $i = j = k = l$ appear in all three sums, giving $C_{iiii} = \lambda + 2\mu$ for $i \in \{1, 2, 3\}$.
>
>**Step 3 (Frobenius / Tensor Norm via Orthonormal Product Basis):**
>Because $\{e_i \otimes e_j \otimes e_k \otimes e_l\}$ is orthonormal in $(\mathbb{R}^3)^{\otimes 4}$, *Theorem: Inner Product and Orthonormal Basis on $m$-Fold Tensor Products* gives $\|\mathbb{C}_{\mathrm{iso}}\|^2 = \sum_{i,j,k,l=1}^3 C_{ijkl}^2$. Partitioning the $81$ index quadruples into nonzero classes:
>1. $i = j = k = l$ ($3$ terms): $C_{iiii} = \lambda + 2\mu$, contributing $3(\lambda + 2\mu)^2$.
>2. $i = j \neq k = l$ ($3 \times 2 = 6$ terms): $C_{iikk} = \lambda$, contributing $6\lambda^2$.
>3. $i = k \neq j = l$ ($6$ terms): $C_{ijij} = \mu$, contributing $6\mu^2$.
>4. $i = l \neq j = k$ ($6$ terms): $C_{ijji} = \mu$, contributing $6\mu^2$.
>All remaining $81 - 21 = 60$ components vanish. Summing the contributions yields:
>$$
>\|\mathbb{C}_{\mathrm{iso}}\|^2 = 3(\lambda + 2\mu)^2 + 6\lambda^2 + 12\mu^2 = 9\lambda^2 + 12\lambda\mu + 24\mu^2.
>$$

>[!example]- Example: Kronecker-Product 2D Separable Filtering (Signal Processing & Image Compression)
>In digital image processing, a $2 \times 2$ grayscale image patch is represented in $\mathbb{R}^2 \otimes \mathbb{R}^2$. Applying a horizontal filter $S \in \mathcal{L}(\mathbb{R}^2)$ and a vertical filter $T \in \mathcal{L}(\mathbb{R}^2)$ simultaneously acts on $\mathbb{R}^2 \otimes \mathbb{R}^2$ via the Kronecker operator $S \otimes T \in \mathcal{L}(\mathbb{R}^2 \otimes \mathbb{R}^2)$. Let $S$ and $T$ have standard-basis matrices:
>$$
>\begin{gather}
>S = \begin{pmatrix} 2 & 1 \\ 0 & 3 \end{pmatrix}, \qquad T = \begin{pmatrix} 1 & -1 \\ 1 & 1 \end{pmatrix}. \tag{3}
>\end{gather}
>$$
>Compute the action of $S \otimes T$ on $X := e_1 \otimes e_2 + 2(e_2 \otimes e_1)$, verify invertibility and compute $(S \otimes T)^{-1}(e_1 \otimes e_1)$ via *Theorem: Tensor Product of Linear Operators (Kronecker Operator Product)*, and verify the adjoint identity $\langle (S \otimes T)(e_1 \otimes e_2), e_2 \otimes e_1 \rangle = \langle e_1 \otimes e_2, (S^* \otimes T^*)(e_2 \otimes e_1) \rangle$.
>
>**Step 1 (Forward Separable Filtering):**
>From step 3, $Se_1 = 2e_1$, $Se_2 = e_1 + 3e_2$, $Te_1 = e_1 + e_2$, and $Te_2 = -e_1 + e_2$. By linearity of $S \otimes T$ and *Theorem: Tensor Product of Linear Operators (Kronecker Operator Product)*:
>$$
>\begin{align*}
>(S \otimes T)X &= (Se_1 \otimes Te_2) + 2(Se_2 \otimes Te_1) \\
>&= 2e_1 \otimes (-e_1 + e_2) + 2(e_1 + 3e_2) \otimes (e_1 + e_2) \\
>&= (-2e_1 \otimes e_1 + 2e_1 \otimes e_2) + (2e_1 \otimes e_1 + 2e_1 \otimes e_2 + 6e_2 \otimes e_1 + 6e_2 \otimes e_2) \\
>&= 4(e_1 \otimes e_2) + 6(e_2 \otimes e_1) + 6(e_2 \otimes e_2).
>\end{align*}
>$$
>
>**Step 2 (Invertibility and Inverse Filter):**
>Since $\det S = 6 \neq 0$ and $\det T = 2 \neq 0$, both $S$ and $T$ are invertible with:
>$$
>S^{-1} = \frac{1}{6}\begin{pmatrix} 3 & -1 \\ 0 & 2 \end{pmatrix}, \qquad T^{-1} = \frac{1}{2}\begin{pmatrix} 1 & 1 \\ -1 & 1 \end{pmatrix}.
>$$
>By *Theorem: Tensor Product of Linear Operators (Kronecker Operator Product)*, $S \otimes T$ is invertible and $(S \otimes T)^{-1} = S^{-1} \otimes T^{-1}$. Thus:
>$$
>(S \otimes T)^{-1}(e_1 \otimes e_1) = (S^{-1}e_1) \otimes (T^{-1}e_1) = \left(\frac{1}{2}e_1\right) \otimes \left(\frac{1}{2}e_1 - \frac{1}{2}e_2\right) = \frac{1}{4}(e_1 \otimes e_1 - e_1 \otimes e_2).
>$$
>
>**Step 3 (Adjoint Verification):**
>For real matrices, $S^* = S^{\mathrm{t}} = \begin{pmatrix} 2 & 0 \\ 1 & 3 \end{pmatrix}$ and $T^* = T^{\mathrm{t}} = \begin{pmatrix} 1 & 1 \\ -1 & 1 \end{pmatrix}$. Using *Definition: Inner Product on $V \otimes W$*:
>$$
>\langle (S \otimes T)(e_1 \otimes e_2), e_2 \otimes e_1 \rangle = \langle 2e_1 \otimes (-e_1 + e_2), e_2 \otimes e_1 \rangle = \langle 2e_1, e_2 \rangle \langle -e_1 + e_2, e_1 \rangle = 0 \cdot (-1) = 0,
>$$
>while on the adjoint side, $(S^* \otimes T^*)(e_2 \otimes e_1) = (3e_2) \otimes (e_1 - e_2)$, giving:
>$$
>\langle e_1 \otimes e_2, (S^* \otimes T^*)(e_2 \otimes e_1) \rangle = \langle e_1, 3e_2 \rangle \langle e_2, e_1 - e_2 \rangle = 0 \cdot (-1) = 0,
>$$
>confirming $(S \otimes T)^* = S^* \otimes T^*$.

>[!example]- Example: Canonical Identification $V' \otimes W \cong \mathcal{L}(V, W)$ for Rank-$r$ Dyadic Operators (Differential & Algebraic Mechanics)
>Let $V = \mathbb{R}^3$ and $W = \mathbb{R}^2$, and let $\Phi : (\mathbb{R}^3)' \otimes \mathbb{R}^2 \to \mathcal{L}(\mathbb{R}^3, \mathbb{R}^2)$ be the canonical isomorphism of *Theorem: Canonical Isomorphism Between $V' \otimes W$ and $\mathcal{L}(V, W)$*. Consider the linear map $T \in \mathcal{L}(\mathbb{R}^3, \mathbb{R}^2)$ with standard-basis matrix:
>$$
>\begin{gather}
>A = \begin{pmatrix} 1 & -2 & 3 \\ 4 & 0 & -1 \end{pmatrix}. \tag{4}
>\end{gather}
>$$
>Express $\Phi^{-1}(T)$ as a sum of two elementary tensors in $(\mathbb{R}^3)' \otimes \mathbb{R}^2$ using the dual basis $(\varphi_1, \varphi_2, \varphi_3)$ of $(\mathbb{R}^3)'$, and verify directly that $\Phi$ preserves composition with rank-one projections by computing $\Phi(\psi \otimes w)(v)$ for $\psi(x_1, x_2, x_3) := 2x_1 - x_2 + 5x_3$ and $w := (3, -1)^{\mathrm{t}}$.
>
>**Step 1 (Row-Wise Dyadic Decomposition of $T$):**
>Let $f_1 = (1, 0)^{\mathrm{t}}$ and $f_2 = (0, 1)^{\mathrm{t}}$ be the standard basis of $\mathbb{R}^2$, and let $\varphi_k(x_1, x_2, x_3) := x_k$ for $k \in \{1, 2, 3\}$. From step 4, for any $x = (x_1, x_2, x_3)^{\mathrm{t}} \in \mathbb{R}^3$:
>$$
>Tx = (x_1 - 2x_2 + 3x_3)f_1 + (4x_1 - x_3)f_2 = \alpha_1(x)f_1 + \alpha_2(x)f_2,
>$$
>where $\alpha_1 := \varphi_1 - 2\varphi_2 + 3\varphi_3 \in (\mathbb{R}^3)'$ and $\alpha_2 := 4\varphi_1 - \varphi_3 \in (\mathbb{R}^3)'$. By *Theorem: Canonical Isomorphism Between $V' \otimes W$ and $\mathcal{L}(V, W)$*:
>$$
>\Phi(\alpha_1 \otimes f_1 + \alpha_2 \otimes f_2)(x) = \alpha_1(x)f_1 + \alpha_2(x)f_2 = Tx.
>$$
>Since $\Phi$ is an isomorphism, $\Phi^{-1}(T) = (\varphi_1 - 2\varphi_2 + 3\varphi_3) \otimes f_1 + (4\varphi_1 - \varphi_3) \otimes f_2$, expressing $T$ as a sum of two rank-one dyadic operators.
>
>**Step 2 (Evaluation of a Rank-One Dyadic Tensor):**
>For $\psi = 2\varphi_1 - \varphi_2 + 5\varphi_3 \in (\mathbb{R}^3)'$, $w = (3, -1)^{\mathrm{t}} \in \mathbb{R}^2$, and $v = (1, 2, -1)^{\mathrm{t}} \in \mathbb{R}^3$, *Theorem: Canonical Isomorphism Between $V' \otimes W$ and $\mathcal{L}(V, W)$* gives:
>$$
>\psi(v) = 2(1) - 2 + 5(-1) = -5, \qquad \big(\Phi(\psi \otimes w)\big)(v) = \psi(v)w = -5\begin{pmatrix} 3 \\ -1 \end{pmatrix} = \begin{pmatrix} -15 \\ 5 \end{pmatrix}.
>$$
>The matrix of $\Phi(\psi \otimes w)$ is $w \psi^{\mathrm{t}} = \begin{pmatrix} 6 & -3 & 15 \\ -2 & 1 & -5 \end{pmatrix}$, which has rank $1$ as guaranteed by *Proposition: Non-Subspace Geometry of Elementary Tensors and Rank-One Matrix Identification*.

>[!example]- Example: 2D Discrete Laplacian on a Product Grid via Kronecker Sums (Numerical PDEs & Applied Physics)
>In finite-difference discretizations of the two-dimensional Poisson equation on a rectangular grid with $m = 2$ interior $x$-nodes and $n = 2$ interior $y$-nodes, the 1D Dirichlet Laplacian operators $L_x \in \mathcal{L}(\mathbb{R}^2)$ and $L_y \in \mathcal{L}(\mathbb{R}^2)$ have standard-basis matrices:
>$$
>\begin{gather}
>L_x = L_y = \begin{pmatrix} 2 & -1 \\ -1 & 2 \end{pmatrix}. \tag{5}
>\end{gather}
>$$
>The 2D discrete Laplacian $\Delta_h \in \mathcal{L}(\mathbb{R}^2 \otimes \mathbb{R}^2)$ is the Kronecker sum $\Delta_h := L_x \otimes I_2 + I_2 \otimes L_y$. Using *Theorem: Tensor Product of Linear Operators (Kronecker Operator Product)* and *Proposition: Orthonormal Basis of the Tensor Product of Inner Product Spaces*, construct an orthonormal eigenbasis of $\Delta_h$ in $\mathbb{R}^2 \otimes \mathbb{R}^2$, find all four eigenvalues of $\Delta_h$, and certify that $\Delta_h$ is invertible.
>
>**Step 1 (1D Orthonormal Eigenbasis of $L_x$ and $L_y$):**
>In step 5, $L_x$ is symmetric ($\langle L_x u, v \rangle = \langle u, L_x v \rangle$). Direct evaluation shows that the orthonormal pair
>$$
>q_1 := \frac{1}{\sqrt{2}}\begin{pmatrix} 1 \\ 1 \end{pmatrix}, \qquad q_2 := \frac{1}{\sqrt{2}}\begin{pmatrix} 1 \\ -1 \end{pmatrix}
>$$
>satisfies $L_x q_1 = 1 \cdot q_1$ and $L_x q_2 = 3 \cdot q_2$. Thus $(q_1, q_2)$ is an orthonormal eigenbasis of $\mathbb{R}^2$ for both $L_x$ and $L_y$ with eigenvalues $\mu_1 = 1$ and $\mu_2 = 3$.
>
>**Step 2 (2D Orthonormal Product Eigenbasis via Kronecker Sums):**
>By *Proposition: Orthonormal Basis of the Tensor Product of Inner Product Spaces*, the four tensors $\{q_j \otimes q_k\}_{1 \le j, k \le 2}$ form an orthonormal basis of $\mathbb{R}^2 \otimes \mathbb{R}^2$. Applying $\Delta_h = L_x \otimes I_2 + I_2 \otimes L_y$ to each basis tensor via *Theorem: Tensor Product of Linear Operators (Kronecker Operator Product)* yields:
>$$
>\Delta_h(q_j \otimes q_k) = (L_x q_j) \otimes q_k + q_j \otimes (L_y q_k) = (\mu_j + \mu_k)(q_j \otimes q_k).
>$$
>
>**Step 3 (Spectrum and Invertibility of $\Delta_h$):**
>The four eigenvalues of $\Delta_h$ corresponding to $(q_1 \otimes q_1, q_1 \otimes q_2, q_2 \otimes q_1, q_2 \otimes q_2)$ are:
>$$
>\lambda_{1,1} = 1 + 1 = 2, \qquad \lambda_{1,2} = 1 + 3 = 4, \qquad \lambda_{2,1} = 3 + 1 = 4, \qquad \lambda_{2,2} = 3 + 3 = 6.
>$$
>Because $\Delta_h$ maps an orthonormal basis to nonzero scalar multiples of itself ($\lambda_{j, k} > 0$ for all $j, k \in \{1, 2\}$), $\Delta_h$ is positive definite and invertible on $\mathbb{R}^2 \otimes \mathbb{R}^2$, with $\det \Delta_h = 2 \cdot 4 \cdot 4 \cdot 6 = 192$.
