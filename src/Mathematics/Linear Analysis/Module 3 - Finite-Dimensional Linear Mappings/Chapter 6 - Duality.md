---
dg-publish: true
---
# Duality
The preceding chapters of Module 3 developed the theory of general linear mappings $T \in \mathcal{L}(V, W)$ between vector spaces $V$ and $W$ over $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$: basis prescription and operator spaces in [[Chapter 1 - Vector Space of Linear Maps]], null spaces, ranges, and rank–nullity conservation in [[Chapter 2 - Null Spaces and Ranges]], matrix representations and rank invariants in [[Chapter 3 - Matrices]], invertibility and isomorphism classification in [[Chapter 4 - Invertibility and Isomorphisms]], and external products and internal quotients in [[Chapter 5 - Products and Quotients of Vector Spaces]].

Throughout this chapter, $\mathbb{F}$ denotes either $\mathbb{R}$ or $\mathbb{C}$ in the sense of [[Chapter 1 - Scalar Fields and Coordinate Spaces]], and $U$, $V$, and $W$ denote vector spaces over $\mathbb{F}$. Specializing the codomain of linear maps from an arbitrary vector space $W$ to the scalar field $\mathbb{F}$ itself shifts the focus from transforming vectors to *measuring* them. Collecting all scalar-valued linear maps into the *dual space* $V' := \mathcal{L}(V, \mathbb{F})$ produces dual bases that extract coordinates, contravariant *dual maps* $T' \in \mathcal{L}(W', V')$ whose matrices transpose $\mathcal{M}(T)$, *annihilators* $U^0 \subseteq V'$ that encode subspace constraints, exact pairings between $(\operatorname{null} T', \operatorname{range} T')$ and $((\operatorname{range} T)^0, (\operatorname{null} T)^0)$, natural quotient and subspace dual isomorphisms, and the canonical identification of a finite-dimensional space with its double dual $V''$.

---
# Linear Functionals and the Dual Space

### Linear Functionals, Dimension of $V'$, and Separation Properties
Linear maps whose codomain is the underlying scalar field $\mathbb{F}$ serve as the fundamental linear observables, coordinate extractors, and constraint equations on $V$:
$$
\begin{align}
& \textbf{Definition: Linear Functional and Dual Space} \\[5mm]
& \quad \text{Let } V \text{ be a vector space over } \mathbb{F}. \\[3.5mm]
& \qquad \text{1. A \textit{linear functional} on } V \text{ is a linear map from } V \text{ to } \mathbb{F}\text{; that is, an element } \varphi \in \mathcal{L}(V, \mathbb{F}). \\[2mm]
& \qquad \text{2. The \textit{dual space} of } V\text{, denoted } V'\text{, is the vector space of all linear functionals on } V\text{:} \\[3.5mm]
& \qquad \qquad V' := \mathcal{L}(V, \mathbb{F}).
\end{align}
$$
Because $V' = \mathcal{L}(V, \mathbb{F})$ is a special case of the vector space of linear maps from [[Chapter 1 - Vector Space of Linear Maps]] (*Proposition: Vector Space Structure of $\mathcal{L}(V, W)$*), $V'$ is automatically a vector space over $\mathbb{F}$ under pointwise addition $(\varphi + \psi)(v) := \varphi(v) + \psi(v)$ and scalar multiplication $(\lambda \varphi)(v) := \lambda \varphi(v)$, with additive identity $0_{V'} := 0_{\mathcal{L}(V, \mathbb{F})}$.

>[!danger]+ Intuition: Linear Measurements and Scalar Observables
>Whereas a vector $v \in V$ represents an abstract state inside a physical or algebraic system, a linear functional $\varphi \in V'$ represents a single scalar-valued linear probe applied to that state—such as reading one coordinate, evaluating a polynomial at a fixed point, computing a definite integral, or measuring a directional component of a force. Collecting all admissible linear probes into $V'$ turns the space of measurements into a vector space of the exact same dimension as $V$.

>[!info]+ Remark: Dual Notation $V^*, T^*$ Versus $V', T'$
>Many textbooks denote the dual space of $V$ and the dual map of $T$ by $V^*$ and $T^*$. Following Axler's convention, this series adopts the prime notation $V'$ and $T'$ throughout, reserving the asterisk notation $T^*$ for a distinct operator construction introduced in later modules once additional geometric structure is placed on vector spaces, without requiring or anticipating any such structure here.

>[!example]- Example: Canonical Linear Functionals on Coordinate and Polynomial Spaces
>Each of the following mappings is additive and homogeneous into $\mathbb{F}$ and therefore belongs to the indicated dual space:
>1. **Linear Functional on $\mathbb{R}^3$:** Defining $\varphi : \mathbb{R}^3 \to \mathbb{R}$ by $\varphi(x, y, z) := 4x - 5y + 2z$ yields $\varphi \in (\mathbb{R}^3)'$.
>2. **Linear Functional on $\mathbb{F}^n$:** Fixing a coefficient tuple $(c_1, \dots, c_n) \in \mathbb{F}^n$ and defining $\varphi : \mathbb{F}^n \to \mathbb{F}$ by $\varphi(x_1, \dots, x_n) := c_1 x_1 + \cdots + c_n x_n$ yields $\varphi \in (\mathbb{F}^n)'$.
>3. **Point–Derivative Evaluation on $\mathcal{P}(\mathbb{R})$:** Defining $\varphi : \mathcal{P}(\mathbb{R}) \to \mathbb{R}$ by $\varphi(p) := 3p''(5) + 7p(4)$ yields $\varphi \in (\mathcal{P}(\mathbb{R}))'$ by [[Proof of The Linearity of Differentiation]].
>4. **Definite Integration on $\mathcal{P}(\mathbb{R})$:** Defining $\varphi : \mathcal{P}(\mathbb{R}) \to \mathbb{R}$ by $\varphi(p) := \int_0^1 p(x)\,dx$ yields $\varphi \in (\mathcal{P}(\mathbb{R}))'$ by [[Proof of the Linearity of the Riemann Integral]].

Because the codomain $\mathbb{F}$ of any linear functional has dimension $1$ over itself, the range of $\varphi \in V'$ is a subspace of a one-dimensional space, permitting only two possibilities. Moreover, when $V$ is finite-dimensional, *Corollary: Dimension of the Space of Linear Maps* in [[Chapter 4 - Invertibility and Isomorphisms]] equates $\dim V'$ with $\dim V$:
$$
\begin{align}
& \textbf{Proposition: Dichotomy of Linear Functionals and Dimension of the Dual Space} \\[5mm]
& \quad \text{Let } V \text{ be a vector space over } \mathbb{F}. \\[3.5mm]
& \qquad \text{1. Every linear functional } \varphi \in V' \text{ is either surjective (}\operatorname{range} \varphi = \mathbb{F}\text{) or the zero map } 0_{V'}. \\[2mm]
& \qquad \text{2. If } V \text{ is finite-dimensional, then } V' \text{ is finite-dimensional and} \\[3.5mm]
& \qquad \qquad \dim V' = \dim V.
\end{align}
$$
(see [[Proof of Dichotomy of Linear Functionals and Dimension of the Dual Space]])

Combining *Theorem: Extension of a Linearly Independent List to a Basis* in [[Chapter 2 - Bases]] with *Lemma: The Linear Map Lemma* in [[Chapter 1 - Vector Space of Linear Maps]] guarantees that linear functionals in $V'$ separate nonzero vectors from zero and separate proper subspaces from vectors outside them. Furthermore, even without assuming finite-dimensionality, containment between null spaces of two functionals reduces entirely to scalar proportionality:
$$
\begin{align}
& \textbf{Proposition: Separation of Vectors and Proper Subspaces by Linear Functionals} \\[5mm]
& \quad \text{Let } V \text{ be a vector space over } \mathbb{F}. \\[3.5mm]
& \qquad \text{1. If } V \text{ is finite-dimensional and } v \in V \setminus \{0_V\}\text{, then there exists } \varphi \in V' \text{ such that } \varphi(v) = 1_{\mathbb{F}}. \\[2mm]
& \qquad \text{2. If } V \text{ is finite-dimensional and } U \subsetneq V \text{ is a proper subspace of } V\text{, then there exists } \varphi \in V' \setminus \{0_{V'}\} \\[2mm]
& \qquad \quad \text{such that } \varphi(u) = 0_{\mathbb{F}} \text{ for every } u \in U. \\[3.5mm]
& \qquad \text{3. For arbitrary } V \text{ (not necessarily finite-dimensional) and } \varphi, \beta \in V'\text{,} \\[3.5mm]
& \qquad \qquad \operatorname{null} \varphi \subseteq \operatorname{null} \beta \iff \text{there exists } c \in \mathbb{F} \text{ such that } \beta = c\varphi.
\end{align}
$$
(see [[Proof of Separation by Linear Functionals and Null-Space Proportionality]])

Specializing item 1 of *Proposition: Universal-Property Isomorphisms for Linear Maps on and into Products* from [[Chapter 5 - Products and Quotients of Vector Spaces]] to the scalar codomain $W = \mathbb{F}$ shows that taking duals distributes across finite products of vector spaces:
$$
\begin{align}
& \textbf{Proposition: Dual of a Finite Product of Vector Spaces} \\[5mm]
& \quad \text{Suppose } V_1, \dots, V_m \text{ are vector spaces over } \mathbb{F}. \text{ Then} \\[3.5mm]
& \qquad \qquad (V_1 \times \cdots \times V_m)' \cong V_1' \times \cdots \times V_m'.
\end{align}
$$
(see [[Proof of Dual of a Finite Product of Vector Spaces]])

### Dual Bases and Coordinate Extraction
When $v_1, \dots, v_n$ is a basis of a finite-dimensional vector space $V$, *Lemma: The Linear Map Lemma* from [[Chapter 1 - Vector Space of Linear Maps]] produces a unique list of linear functionals on $V$ that isolate one basis direction apiece while vanishing on all remaining basis vectors:
$$
\begin{align}
& \textbf{Definition: Dual Basis} \\[5mm]
& \quad \text{Suppose } v_1, \dots, v_n \text{ is a basis of a finite-dimensional vector space } V \text{ over } \mathbb{F}. \\[2mm]
& \quad \text{The \textit{dual basis} of } v_1, \dots, v_n \text{ is the list } \varphi_1, \dots, \varphi_n \text{ of elements of } V' \text{ where each } \varphi_j \text{ is the unique} \\[2mm]
& \quad \text{linear functional on } V \text{ satisfying} \\[3.5mm]
& \qquad \qquad \varphi_j(v_k) := \delta_{j, k} := \begin{cases} 1_{\mathbb{F}} & \text{if } j = k, \\ 0_{\mathbb{F}} & \text{if } j \neq k \end{cases} \qquad (1 \le j, k \le n). \\[3.5mm]
& \quad \text{In the boundary case } V = \{0_V\} \text{ (empty basis } ()\text{), the dual basis is the empty list } () \text{ in } V'.
\end{align}
$$

>[!danger]+ Intuition: Selective Coordinate Probes
>Each dual basis functional $\varphi_j$ acts like an idealized filter tuned solely to the $j$-th basis vector $v_j$: it returns unit weight $1_{\mathbb{F}}$ on $v_j$ and blocks every other basis vector $v_k$ ($k \neq j$) with output $0_{\mathbb{F}}$. By linearity, feeding an arbitrary vector $v \in V$ into $\varphi_j$ strips away all components along $v_k$ ($k \neq j$) and reads off the exact $j$-th scalar coordinate of $v$.

>[!example]- Example: Standard Coordinate Dual Basis and Taylor Derivative Functionals
>1. **Standard Dual Basis of $\mathbb{F}^n$:** Let $n$ be a positive integer and let $e_1, \dots, e_n$ be the standard basis of $\mathbb{F}^n$. For each $j \in \{1, \dots, n\}$, define $\varphi_j \in (\mathbb{F}^n)'$ to be the functional selecting the $j$-th coordinate:
>$$
>\begin{gather}
>\varphi_j(x_1, \dots, x_n) := x_j. \tag{1}
>\end{gather}
>$$
>Evaluating step 1 on the standard basis gives $\varphi_j(e_k) = 1$ if $j = k$ and $0$ if $j \neq k$; hence $\varphi_1, \dots, \varphi_n$ is the dual basis of $e_1, \dots, e_n$.
>2. **Taylor Derivative Dual Basis of $\mathcal{P}_m(\mathbb{R})$:** Let $m$ be a positive integer and consider the standard monomial basis $1, x, \dots, x^m$ of $\mathcal{P}_m(\mathbb{R})$. Define $\varphi_0, \varphi_1, \dots, \varphi_m \in (\mathcal{P}_m(\mathbb{R}))'$ by:
>$$
>\begin{gather}
>\varphi_j(p) := \frac{p^{(j)}(0)}{j!} \qquad (0 \le j \le m), \tag{2}
>\end{gather}
>$$
>where $p^{(0)} := p$ and $p^{(j)}$ denotes the $j$-th derivative of $p$. Because $\frac{d^j}{dx^j}(x^k)\big|_{x=0}$ equals $j!$ when $j = k$ and $0$ when $j \neq k$, step 2 satisfies $\varphi_j(x^k) = \delta_{j, k}$. Thus $\varphi_0, \varphi_1, \dots, \varphi_m$ is the dual basis of $1, x, \dots, x^m$.

*Definition: Dual Basis* renders coordinate extraction symmetric between $V$ and $V'$: applying $\varphi_1, \dots, \varphi_n$ to a vector $v \in V$ recovers its expansion coefficients in $v_1, \dots, v_n$, and evaluating a functional $\psi \in V'$ on $v_1, \dots, v_n$ recovers its expansion coefficients in $\varphi_1, \dots, \varphi_n$:
$$
\begin{align}
& \textbf{Proposition: Coordinate Extraction and Dual-Basis Expansion} \\[5mm]
& \quad \text{Suppose } v_1, \dots, v_n \text{ is a basis of } V \text{ and } \varphi_1, \dots, \varphi_n \in V' \text{ is its dual basis.} \\[3.5mm]
& \qquad \text{1. For every } v \in V\text{,} \quad v = \sum_{j=1}^n \varphi_j(v)\, v_j = \varphi_1(v) v_1 + \cdots + \varphi_n(v) v_n. \\[3.5mm]
& \qquad \text{2. For every } \psi \in V'\text{,} \quad \psi = \sum_{j=1}^n \psi(v_j)\, \varphi_j = \psi(v_1) \varphi_1 + \cdots + \psi(v_n) \varphi_n.
\end{align}
$$
(see [[Proof of Coordinate Extraction and Dual-Basis Expansion]])

Because evaluating $\sum_{j=1}^n a_j \varphi_j = 0_{V'}$ at $v_k$ isolates $a_k = 0_{\mathbb{F}}$, the dual basis is linearly independent in $V'$ and matches $\dim V'$ by *Proposition: Dichotomy of Linear Functionals and Dimension of the Dual Space*, certifying that the term *dual basis* is mathematically justified:
$$
\begin{gather}
\textbf{Theorem: The Dual Basis Is a Basis of the Dual Space} \\[5mm]
\text{Suppose } V \text{ is finite-dimensional. Then the dual basis of any basis of } V \text{ is a basis of } V'.
\end{gather}
$$
(see [[Proof that the Dual Basis Is a Basis of the Dual Space]])

Conversely, every basis of the dual space $V'$ arises in this exact manner from a unique basis of the original space $V$:
$$
\begin{align}
& \textbf{Proposition: Existence of a Pre-Dual Basis} \\[5mm]
& \quad \text{Suppose } V \text{ is finite-dimensional and } \varphi_1, \dots, \varphi_n \text{ is a basis of } V'. \\[2mm]
& \quad \text{Then there exists a unique basis } v_1, \dots, v_n \text{ of } V \text{ whose dual basis is } \varphi_1, \dots, \varphi_n.
\end{align}
$$
(see [[Proof of Existence of a Pre-Dual Basis]])

---
# The Dual Map and Its Algebraic Structure

### Definition, Contravariance, and Algebraic Laws
Every linear map $T \in \mathcal{L}(V, W)$ induces a companion linear map between the dual spaces $W'$ and $V'$ by pulling linear functionals on $W$ back along $T$ via composition:
$$
\begin{align}
& \textbf{Definition: Dual Map} \\[5mm]
& \quad \text{Suppose } V \text{ and } W \text{ are vector spaces over } \mathbb{F} \text{ and } T \in \mathcal{L}(V, W). \\[2mm]
& \quad \text{The \textit{dual map} of } T \text{ is the mapping } T' : W' \to V' \text{ defined for each } \varphi \in W' \text{ by} \\[3.5mm]
& \qquad \qquad T'(\varphi) := \varphi \circ T \\[3.5mm]
& \quad \text{(explicitly, } (T'(\varphi))(v) = \varphi(Tv) \text{ for all } \varphi \in W' \text{ and } v \in V\text{).}
\end{align}
$$
Notice why $T'(\varphi)$ belongs to $V'$: because $T : V \to W$ and $\varphi : W \to \mathbb{F}$ are both linear, their composition $\varphi \circ T$ is a linear map from $V$ to $\mathbb{F}$ by *Proposition: Linearity and Algebraic Properties of Products of Linear Maps* in [[Chapter 1 - Vector Space of Linear Maps]].

```easy-tikz
title $\text{Contravariant Pullback Definition of the Dual Map } T' : W' \to V'$
xlabel $x_1$
ylabel $x_2$
show x from 0.0 to 12.2 and y from 0.0 to 6.2
axes on the edges
equal scale
size 12 x 8
draw a segment from (6.3, 0.3) to (6.3, 5.8) in gray, dashed
draw an arrow from (1.6, 4.7) to (4.7, 4.7) in teal, very thick
draw an arrow from (5.0, 4.3) to (3.4, 1.8) in orange, very thick
draw an arrow from (1.3, 4.3) to (2.9, 1.8) in green, very thick
draw an arrow from (8.0, 4.7) to (10.7, 4.7) in red, very thick
draw an arrow from (8.1, 2.3) to (10.6, 2.3) in orange, very thick
mark (1.2, 4.7), in teal, large
mark (5.1, 4.7), in orange, large
mark (3.15, 1.4), in green, large
mark (7.6, 4.7), in red, large
mark (11.1, 4.7), in red, large
mark (7.6, 2.3), in orange, large
mark (11.1, 2.3), in green, large
write "$V$" at (0.9, 4.7) in teal, left
write "$W$" at (5.4, 4.7) in orange, right
write "$\\mathbb{F}$" at (3.15, 0.9) in green, below
write "$T$" at (3.15, 4.95) in teal, above
write "$\\varphi$" at (4.55, 2.95) in orange, right
write "$T'(\\varphi) = \\varphi \\circ T$" at (1.75, 2.95) in green, left
write "$W'$" at (7.25, 4.7) in red, left
write "$V'$" at (11.45, 4.7) in red, right
write "$T'$" at (9.35, 4.95) in red, above
write "$\\varphi$" at (7.3, 2.3) in orange, left
write "$\\varphi \\circ T$" at (11.4, 2.3) in green, right
write "$\\text{pullback } \\varphi \\mapsto \\varphi \\circ T$" at (9.35, 1.75) in orange, below
write "$\\text{Arrow reversal: } V \\xrightarrow{T} W \\text{ induces } W' \\xrightarrow{T'} V'$" at (9.35, 0.7) in red, below
```

>[!warning]+ Warning: Contravariant Arrow Reversal and Prime Notation Collision
>Two notational subtleties require strict discipline when working with dual maps:
>1. **Contravariant Direction Reversal:** Although $T$ maps $V$ to $W$, the dual map $T'$ maps $W'$ to $V'$ in the *opposite* direction. If $V \neq W$, applying $T'$ to a functional in $V'$ is undefined because $\varphi \circ T$ requires the domain of $\varphi$ to match the codomain $W$ of $T$.
>2. **Dual-Map Prime Versus Derivative Prime:** In calculus and polynomial examples, the prime symbol appears with two unrelated meanings simultaneously. When $D \in \mathcal{L}(\mathcal{P}(\mathbb{R}))$ is defined by $Dp := p'$, the symbol $p'$ denotes the *derivative* of the polynomial $p$, whereas $D'$ denotes the *dual map* of $D$ (and $\mathcal{P}(\mathbb{R})'$ denotes the dual space).

>[!example]- Example: Dual Map of the Differentiation Operator on $\mathcal{P}(\mathbb{R})$
>Define the differentiation operator $D \in \mathcal{L}(\mathcal{P}(\mathbb{R}))$ by $Dp := p'$.
>1. **Pullback of Point Evaluation:** Let $\varphi \in \mathcal{P}(\mathbb{R})'$ be defined by $\varphi(p) := p(3)$. Then for every $p \in \mathcal{P}(\mathbb{R})$,
>$$
>\begin{gather}
>(D'(\varphi))(p) = (\varphi \circ D)(p) = \varphi(Dp) = \varphi(p') = p'(3). \tag{3}
>\end{gather}
>$$
>Thus step 3 identifies $D'(\varphi)$ as the linear functional evaluating the first derivative at $3$.
>2. **Pullback of Definite Integration:** Let $\varphi \in \mathcal{P}(\mathbb{R})'$ be defined by $\varphi(p) := \int_0^1 p(x)\,dx$. Then for every $p \in \mathcal{P}(\mathbb{R})$, invoking [[Proof of the Newton-Leibniz Formula]] yields:
>$$
>\begin{gather}
>(D'(\varphi))(p) = (\varphi \circ D)(p) = \varphi(Dp) = \varphi(p') = \int_0^1 p'(x)\,dx = p(1) - p(0). \tag{4}
>\end{gather}
>$$
>Thus step 4 identifies $D'(\varphi)$ as the boundary-difference functional $p \mapsto p(1) - p(0)$.

The assignment $T \mapsto T'$ sends every linear map $T \in \mathcal{L}(V, W)$ to a genuine linear map $T' \in \mathcal{L}(W', V')$, respects addition, scalar multiplication, and identities, and reverses the order of operator composition:
$$
\begin{align}
& \textbf{Proposition: Linearity and Algebraic Properties of Dual Maps} \\[5mm]
& \quad \text{Let } U, V, \text{ and } W \text{ be vector spaces over } \mathbb{F}\text{, and let } T \in \mathcal{L}(V, W). \text{ Then:} \\[3.5mm]
& \qquad \text{1. } T' \in \mathcal{L}(W', V'). \\[2mm]
& \qquad \text{2. } (S + T)' = S' + T' \quad \text{for all } S \in \mathcal{L}(V, W). \\[2mm]
& \qquad \text{3. } (\lambda T)' = \lambda T' \quad \text{for all } \lambda \in \mathbb{F}. \\[2mm]
& \qquad \text{4. } (I_V)' = I_{V'}. \\[2mm]
& \qquad \text{5. } (ST)' = T' S' \quad \text{for all } S \in \mathcal{L}(W, U).
\end{align}
$$
(see [[Proof of Algebraic Properties of Dual Maps]])

Notice that items 2 and 3 of *Proposition: Linearity and Algebraic Properties of Dual Maps* establish that $T \mapsto T'$ is itself a linear map from $\mathcal{L}(V, W)$ to $\mathcal{L}(W', V')$. When $V$ and $W$ are finite-dimensional, separating nonzero vectors in $W$ by functionals in $W'$ (*Proposition: Separation of Vectors and Proper Subspaces by Linear Functionals*) renders $T \mapsto T'$ injective—and hence an isomorphism by dimension matching—while pairing invertibility of $T$ directly with invertibility of $T'$:
$$
\begin{align}
& \textbf{Proposition: Dual-Map Isomorphism and Invertibility Correspondence} \\[5mm]
& \quad \text{Let } V \text{ and } W \text{ be vector spaces over } \mathbb{F}\text{, and let } T \in \mathcal{L}(V, W). \\[3.5mm]
& \qquad \text{1. If } W \text{ is finite-dimensional, then } T' = 0_{\mathcal{L}(W', V')} \text{ if and only if } T = 0_{\mathcal{L}(V, W)}. \\[3.5mm]
& \qquad \text{2. If } V \text{ and } W \text{ are finite-dimensional, then } T \text{ is invertible if and only if } T' \in \mathcal{L}(W', V') \\[2mm]
& \qquad \quad \text{is invertible (in which case } (T')^{-1} = (T^{-1})'\text{).} \\[3.5mm]
& \qquad \text{3. If } V \text{ and } W \text{ are finite-dimensional, then the assignment } T \mapsto T' \text{ is an isomorphism} \\[2mm]
& \qquad \quad \text{between } \mathcal{L}(V, W) \text{ and } \mathcal{L}(W', V')\text{:} \\[3.5mm]
& \qquad \qquad \mathcal{L}(V, W) \cong \mathcal{L}(W', V').
\end{align}
$$
(see [[Proof of Dual-Map Isomorphism and Invertibility Correspondence]])

---
# Annihilators and Lattice Duality

### The Annihilator Subspace and Dimension Formula
To describe the null space and range of $T'$ intrinsically in terms of $\operatorname{range} T$ and $\operatorname{null} T$, one collects all linear functionals on $V$ that vanish identically on a given subset $U \subseteq V$:
$$
\begin{align}
& \textbf{Definition: Annihilator of a Subset} \\[5mm]
& \quad \text{For a subset } U \subseteq V\text{, the \textit{annihilator} of } U\text{, denoted by } U^0\text{, is the subset of } V' \text{ defined by} \\[3.5mm]
& \qquad \qquad U^0 := \{\varphi \in V' : \varphi(u) = 0_{\mathbb{F}} \text{ for all } u \in U\} \\[3.5mm]
& \quad \text{(equivalently, } U^0 = \{\varphi \in V' : U \subseteq \operatorname{null} \varphi\}\text{).}
\end{align}
$$
Because $U^0$ is a subset of $V'$, the notation $U^0$ depends implicitly on the ambient vector space $V$ containing $U$; whenever multiple ambient spaces appear simultaneously, context specifies which ambient space is meant.

>[!danger]+ Intuition: Linear Constraints Vanishing on a Subspace
>If $U$ represents a subspace of admissible states or constraint-satisfying configurations inside $V$, then $U^0$ collects every homogeneous linear measurement or conservation law $\varphi \in V'$ that reads zero across all states in $U$. Larger subspaces $U$ impose more vanishing conditions $\varphi(u) = 0_{\mathbb{F}}$ and therefore shrink the space $U^0$ of functionals capable of vanishing on all of $U$.

>[!example]- Example: Annihilators in Polynomial and Coordinate Spaces
>1. **Annihilator Element in $\mathcal{P}(\mathbb{R})'$:** Let $U \subseteq \mathcal{P}(\mathbb{R})$ be the subspace consisting of all polynomial multiples of $x^2$, and define $\varphi \in \mathcal{P}(\mathbb{R})'$ by $\varphi(p) := p'(0)$. Every $p \in U$ has the form $p(x) = x^2 q(x)$, whose derivative $p'(x) = 2x q(x) + x^2 q'(x)$ vanishes at $x = 0$. Hence $\varphi(p) = 0$ for all $p \in U$, placing $\varphi \in U^0$.
>2. **Annihilator of a Two-Dimensional Subspace of $\mathbb{R}^5$:** Let $e_1, \dots, e_5$ be the standard basis of $\mathbb{R}^5$ with dual basis $\varphi_1, \dots, \varphi_5 \in (\mathbb{R}^5)'$ from step 1, and set
>$$
>\begin{gather}
>U := \operatorname{span}(e_1, e_2) = \{(x_1, x_2, 0, 0, 0) \in \mathbb{R}^5 : x_1, x_2 \in \mathbb{R}\}. \tag{5}
>\end{gather}
>$$
>Every $\varphi \in \operatorname{span}(\varphi_3, \varphi_4, \varphi_5)$ writes $\varphi = c_3 \varphi_3 + c_4 \varphi_4 + c_5 \varphi_5$, which vanishes on every $(x_1, x_2, 0, 0, 0) \in U$; hence $\operatorname{span}(\varphi_3, \varphi_4, \varphi_5) \subseteq U^0$. Conversely, any $\varphi \in U^0$ expands by *Proposition: Coordinate Extraction and Dual-Basis Expansion* as $\varphi = \sum_{j=1}^5 \varphi(e_j)\varphi_j$. Since $e_1, e_2 \in U$ force $\varphi(e_1) = \varphi(e_2) = 0$, only the last three terms survive, proving:
>$$
>\begin{gather}
>U^0 = \operatorname{span}(\varphi_3, \varphi_4, \varphi_5). \tag{6}
>\end{gather}
>$$

By *Theorem: Subspace Criterion* in [[Chapter 3 - Subspaces, Sums, and Direct Sums]], checking closure at every $u \in U$ shows that $U^0$ is always a subspace of $V'$:
$$
\begin{gather}
\textbf{Proposition: The Annihilator Is a Subspace} \\[5mm]
\text{Suppose } U \subseteq V. \text{ Then } U^0 \text{ is a subspace of } V'.
\end{gather}
$$
(see [[Proof that the Annihilator Is a Subspace]])

In step 5 and step 6 above, a $2$-dimensional subspace of $\mathbb{R}^5$ produced a $3$-dimensional annihilator in $(\mathbb{R}^5)'$. In full generality, $\dim U$ and $\dim U^0$ sum exactly to $\dim V$:
$$
\begin{gather}
\textbf{Theorem: Dimension of the Annihilator} \\[5mm]
\text{Suppose } V \text{ is finite-dimensional and } U \text{ is a subspace of } V. \text{ Then} \\[3.5mm]
\dim U^0 = \dim V - \dim U.
\end{gather}
$$
(see [[Proof of Dimension of the Annihilator]])

Comparing $\dim U^0$ against $0$ and $\dim V' = \dim V$ via *Corollary: Subspace of Full Dimension Equals the Ambient Space* in [[Chapter 3 - Dimension]] provides sharp boundary criteria characterizing the full space $V$ and the zero subspace $\{0_V\}$:
$$
\begin{align}
& \textbf{Corollary: Boundary Characterizations of the Annihilator} \\[5mm]
& \quad \text{Suppose } V \text{ is finite-dimensional and } U \text{ is a subspace of } V. \text{ Then:} \\[3.5mm]
& \qquad \text{1. } U^0 = \{0_{V'}\} \iff U = V. \\[2mm]
& \qquad \text{2. } U^0 = V' \iff U = \{0_V\}.
\end{align}
$$
(see [[Proof of Boundary Characterizations of the Annihilator]])

### Lattice Duality, Hyperplane Intersections, and Dual Evaluation Maps
In finite dimensions, taking annihilators establishes an exact inclusion-reversing bijection between the lattice of subspaces of $V$ and the lattice of subspaces of $V'$, exchanging subspace sums with subspace intersections:
$$
\begin{align}
& \textbf{Theorem: Lattice Duality and Double-Annihilator Recovery} \\[5mm]
& \quad \text{Suppose } V \text{ is finite-dimensional, } U \text{ and } W \text{ are subspaces of } V\text{, and } \Omega \text{ is a subspace of } V'. \text{ Then:} \\[3.5mm]
& \qquad \text{1. \textit{Double-Annihilator Recovery:}} \quad U = \{v \in V : \varphi(v) = 0_{\mathbb{F}} \text{ for all } \varphi \in U^0\} \\[2mm]
& \qquad \quad \text{and} \quad \Omega = \{v \in V : \varphi(v) = 0_{\mathbb{F}} \text{ for all } \varphi \in \Omega\}^0. \\[3.5mm]
& \qquad \text{2. \textit{Order Reversal:}} \quad W^0 \subseteq U^0 \iff U \subseteq W\text{, and } W^0 = U^0 \iff U = W. \\[3.5mm]
& \qquad \text{3. \textit{Sum–Intersection Duality:}} \quad (U + W)^0 = U^0 \cap W^0 \quad \text{and} \quad (U \cap W)^0 = U^0 + W^0.
\end{align}
$$
(see [[Proof of Lattice Duality and Double-Annihilator Recovery]])

Specializing item 1 of *Theorem: Lattice Duality and Double-Annihilator Recovery* to $\Omega = \operatorname{span}(\varphi_1, \dots, \varphi_m) \subseteq V'$ characterizes every functional in $\operatorname{span}(\varphi_1, \dots, \varphi_m)$ by simultaneous vanishing on $\bigcap_{k=1}^m \operatorname{null} \varphi_k$ and computes the exact dimension of finite intersections of null hyperplanes—complementing *Proposition: Hyperplane-Intersection Representation of Proper Subspaces* in [[Chapter 3 - Dimension]] and *Proposition: Codimension-One Characterization of Hyperplanes* in [[Chapter 5 - Products and Quotients of Vector Spaces]]:
$$
\begin{align}
& \textbf{Proposition: Annihilator and Dimension of a Finite Intersection of Hyperplanes} \\[5mm]
& \quad \text{Suppose } V \text{ is finite-dimensional and } \varphi_1, \dots, \varphi_m \in V'. \text{ Then:} \\[3.5mm]
& \qquad \text{1. } \operatorname{span}(\varphi_1, \dots, \varphi_m) = \left(\bigcap_{k=1}^m \operatorname{null} \varphi_k\right)^{\!0} = \left\{\varphi \in V' : \bigcap_{k=1}^m \operatorname{null} \varphi_k \subseteq \operatorname{null} \varphi\right\}. \\[3.5mm]
& \qquad \text{2. If } \varphi_1, \dots, \varphi_m \text{ is linearly independent in } V'\text{, then} \\[3.5mm]
& \qquad \qquad \dim\!\left(\bigcap_{k=1}^m \operatorname{null} \varphi_k\right) = \dim V - m.
\end{align}
$$
(see [[Proof of Annihilator and Dimension of Finite Intersections of Hyperplanes]])

Dualizing the synthesis-map characterization of spanning and linear independence from [[Chapter 2 - Null Spaces and Ranges]] (*Proposition: Synthesis-Map Characterization of Spanning and Linear Independence*), evaluating a finite list of vectors against all functionals—or evaluating a finite list of functionals against all vectors—converts spanning into injectivity and linear independence into surjectivity:
$$
\begin{align}
& \textbf{Proposition: Dual Evaluation-Map Criteria for Spanning and Linear Independence} \\[5mm]
& \quad \text{Suppose } V \text{ is a finite-dimensional vector space over } \mathbb{F}. \\[3.5mm]
& \qquad \text{1. Given } v_1, \dots, v_m \in V\text{, define } \Gamma_V \in \mathcal{L}(V', \mathbb{F}^m) \text{ by } \Gamma_V(\varphi) := (\varphi(v_1), \dots, \varphi(v_m)). \text{ Then:} \\[2mm]
& \qquad \quad \text{(a) } \Gamma_V \text{ is injective if and only if } v_1, \dots, v_m \text{ spans } V. \\[2mm]
& \qquad \quad \text{(b) } \Gamma_V \text{ is surjective if and only if } v_1, \dots, v_m \text{ is linearly independent in } V. \\[3.5mm]
& \qquad \text{2. Given } \varphi_1, \dots, \varphi_m \in V'\text{, define } \Gamma_{V'} \in \mathcal{L}(V, \mathbb{F}^m) \text{ by } \Gamma_{V'}(v) := (\varphi_1(v), \dots, \varphi_m(v)). \text{ Then:} \\[2mm]
& \qquad \quad \text{(a) } \Gamma_{V'} \text{ is injective if and only if } \varphi_1, \dots, \varphi_m \text{ spans } V'. \\[2mm]
& \qquad \quad \text{(b) } \Gamma_{V'} \text{ is surjective if and only if } \varphi_1, \dots, \varphi_m \text{ is linearly independent in } V'.
\end{align}
$$
(see [[Proof of Dual Evaluation-Map Criteria for Spanning and Linear Independence]])

---
# Null Space, Range, and Matrix of the Dual Map

### Fundamental Subspace Dualities for $\operatorname{null} T'$ and $\operatorname{range} T'$
Because $T'(\varphi) = \varphi \circ T = 0_{V'}$ holds if and only if $\varphi(Tv) = 0_{\mathbb{F}}$ for every $v \in V$, the null space of the dual map $T'$ coincides with the annihilator of the range of $T$ across arbitrary (even infinite-dimensional) vector spaces, and rank–nullity conservation yields its exact dimension in finite dimensions:
$$
\begin{align}
& \textbf{Theorem: Null Space and Nullity of the Dual Map} \\[5mm]
& \quad \text{Let } V \text{ and } W \text{ be vector spaces over } \mathbb{F} \text{ and let } T \in \mathcal{L}(V, W). \text{ Then:} \\[3.5mm]
& \qquad \text{1. } \operatorname{null} T' = (\operatorname{range} T)^0 \quad \text{(for arbitrary } V \text{ and } W\text{).} \\[2mm]
& \qquad \text{2. If } V \text{ and } W \text{ are finite-dimensional, then} \\[3.5mm]
& \qquad \qquad \dim \operatorname{null} T' = \dim \operatorname{null} T + \dim W - \dim V.
\end{align}
$$
(see [[Proof of Null Space and Nullity of the Dual Map]])

Combining item 1 of *Theorem: Null Space and Nullity of the Dual Map* with item 1 of *Corollary: Boundary Characterizations of the Annihilator* and *Theorem: Null-Space Criterion for Injectivity* in [[Chapter 2 - Null Spaces and Ranges]] translates surjectivity of $T$ into injectivity of $T'$:
$$
\begin{gather}
\textbf{Corollary: Duality Between Surjectivity of } T \textbf{ and Injectivity of } T' \\[5mm]
\text{Suppose } V \text{ and } W \text{ are finite-dimensional and } T \in \mathcal{L}(V, W). \text{ Then} \\[3.5mm]
T \text{ is surjective} \iff T' \text{ is injective.}
\end{gather}
$$
(see [[Proof of Duality Between Surjectivity and Dual Injectivity]])

Symmetrically, applying *Theorem: The Fundamental Theorem of Linear Maps* from [[Chapter 2 - Null Spaces and Ranges]] to $T' \in \mathcal{L}(W', V')$ reveals that $T$ and $T'$ share the exact same rank, and identifies $\operatorname{range} T'$ with the annihilator of $\operatorname{null} T$:
$$
\begin{align}
& \textbf{Theorem: Range and Rank of the Dual Map} \\[5mm]
& \quad \text{Suppose } V \text{ and } W \text{ are finite-dimensional and } T \in \mathcal{L}(V, W). \text{ Then:} \\[3.5mm]
& \qquad \text{1. } \dim \operatorname{range} T' = \dim \operatorname{range} T. \\[2mm]
& \qquad \text{2. } \operatorname{range} T' = (\operatorname{null} T)^0.
\end{align}
$$
(see [[Proof of Range and Rank of the Dual Map]])

Combining item 2 of *Theorem: Range and Rank of the Dual Map* with item 2 of *Corollary: Boundary Characterizations of the Annihilator* completes the dual equivalence between injectivity and surjectivity:
$$
\begin{gather}
\textbf{Corollary: Duality Between Injectivity of } T \textbf{ and Surjectivity of } T' \\[5mm]
\text{Suppose } V \text{ and } W \text{ are finite-dimensional and } T \in \mathcal{L}(V, W). \text{ Then} \\[3.5mm]
T \text{ is injective} \iff T' \text{ is surjective.}
\end{gather}
$$
(see [[Proof of Duality Between Injectivity and Dual Surjectivity]])

```easy-tikz
title $\text{Duality Pairing of } (\operatorname{null} T, \operatorname{range} T) \text{ and } (\operatorname{range} T', \operatorname{null} T')$
xlabel $x_1$
ylabel $x_2$
show x from 0.0 to 12.2 and y from 0.0 to 6.8
axes on the edges
equal scale
size 12 x 8
draw a segment from (0.6, 3.8) to (4.5, 3.8) in teal, thick
draw a segment from (4.5, 3.8) to (4.5, 6.1) in teal, thick
draw a segment from (4.5, 6.1) to (0.6, 6.1) in teal, thick
draw a segment from (0.6, 6.1) to (0.6, 3.8) in teal, thick
draw a segment from (0.6, 0.5) to (4.5, 0.5) in orange, thick
draw a segment from (4.5, 0.5) to (4.5, 2.8) in orange, thick
draw a segment from (4.5, 2.8) to (0.6, 2.8) in orange, thick
draw a segment from (0.6, 2.8) to (0.6, 0.5) in orange, thick
draw a segment from (7.7, 3.8) to (11.6, 3.8) in green, thick
draw a segment from (11.6, 3.8) to (11.6, 6.1) in green, thick
draw a segment from (11.6, 6.1) to (7.7, 6.1) in green, thick
draw a segment from (7.7, 6.1) to (7.7, 3.8) in green, thick
draw a segment from (7.7, 0.5) to (11.6, 0.5) in red, thick
draw a segment from (11.6, 0.5) to (11.6, 2.8) in red, thick
draw a segment from (11.6, 2.8) to (7.7, 2.8) in red, thick
draw a segment from (7.7, 2.8) to (7.7, 0.5) in red, thick
draw an arrow from (2.55, 3.7) to (2.55, 2.9) in teal, very thick
draw an arrow from (9.65, 2.9) to (9.65, 3.7) in red, very thick
draw a segment from (4.6, 4.95) to (7.6, 4.95) in purple, dashed
draw a segment from (4.6, 1.65) to (7.6, 1.65) in purple, dashed
write "$V$" at (1.0, 5.75) in teal, above
write "$\\operatorname{null} T \\subseteq V$" at (2.55, 4.75) in teal, above
write "$W$" at (1.0, 2.45) in orange, above
write "$\\operatorname{range} T \\subseteq W$" at (2.55, 1.45) in orange, above
write "$V'$" at (11.2, 5.75) in green, above
write "$(\\operatorname{null} T)^0 = \\operatorname{range} T'$" at (9.65, 4.75) in green, above
write "$W'$" at (11.2, 2.45) in red, above
write "$(\\operatorname{range} T)^0 = \\operatorname{null} T'$" at (9.65, 1.45) in red, above
write "$T$" at (2.25, 3.3) in teal, left
write "$T'$" at (9.95, 3.3) in red, right
write "$\\text{annihilator}$" at (6.1, 5.15) in purple, above
write "$T \\text{ inj.} \\iff T' \\text{ surj.}$" at (6.1, 4.25) in purple, above
write "$\\text{annihilator}$" at (6.1, 1.85) in purple, above
write "$T \\text{ surj.} \\iff T' \\text{ inj.}$" at (6.1, 0.95) in purple, above
```

>[!danger]+ Intuition: Exact Subspace Correspondence Between $T$ and $T'$
>The four fundamental subspaces associated with $T$ and $T'$ organize into two crossed annihilator pairs. Inside the domain pair $(V, V')$, the vectors collapsed by $T$ ($\operatorname{null} T$) are annihilated precisely by the functionals reachable via $T'$ ($\operatorname{range} T'$). Inside the codomain pair $(W, W')$, the vectors reached by $T$ ($\operatorname{range} T$) are annihilated precisely by the functionals collapsed by $T'$ ($\operatorname{null} T'$). Shrinking $\operatorname{null} T$ to $\{0_V\}$ expands $\operatorname{range} T'$ to all of $V'$, while expanding $\operatorname{range} T$ to all of $W$ shrinks $\operatorname{null} T'$ to $\{0_{W'}\}$.

### Matrix Transpose Identity and Duality Proof of Row-Rank Equality
When bases are chosen for $V$ and $W$ and the corresponding dual bases are chosen for $V'$ and $W'$, passing from $T$ to $T'$ corresponds directly to matrix transposition (*Definition: Transpose of a Matrix* in [[Chapter 3 - Matrices]]):
$$
\begin{align}
& \textbf{Theorem: Matrix of the Dual Map Is the Transpose} \\[5mm]
& \quad \text{Suppose } V \text{ and } W \text{ are finite-dimensional vector spaces over } \mathbb{F} \text{ with } \dim V = n \ge 1 \text{ and } \dim W = m \ge 1\text{,} \\[2mm]
& \quad \text{and let } T \in \mathcal{L}(V, W). \text{ Fix a basis } v_1, \dots, v_n \text{ of } V \text{ with dual basis } \varphi_1, \dots, \varphi_n \text{ of } V'\text{,} \\[2mm]
& \quad \text{and a basis } w_1, \dots, w_m \text{ of } W \text{ with dual basis } \psi_1, \dots, \psi_m \text{ of } W'. \\[2mm]
& \quad \text{Computing } \mathcal{M}(T) \text{ with respect to } (v_1, \dots, v_n) \text{ and } (w_1, \dots, w_m)\text{, and computing } \mathcal{M}(T') \\[2mm]
& \quad \text{with respect to } (\psi_1, \dots, \psi_m) \text{ and } (\varphi_1, \dots, \varphi_n)\text{, yields:} \\[3.5mm]
& \qquad \qquad \mathcal{M}(T') = \big(\mathcal{M}(T)\big)^{\mathrm{t}}.
\end{align}
$$
(see [[Proof that the Matrix of the Dual Map Is the Transpose]])

>[!info]+ Remark: Duality Proof of the Equality of Column Rank and Row Rank
>In [[Chapter 3 - Matrices]], *Theorem: Equality of Column Rank and Row Rank* (see [[Proof of Equality of Column Rank and Row Rank]]) was derived from *Theorem: Column–Row Factorization*. Duality yields an immediate second proof of that exact theorem for any $A \in \mathbb{F}^{m, n}$. Defining $T \in \mathcal{L}(\mathbb{F}^{n, 1}, \mathbb{F}^{m, 1})$ by $Tx := Ax$ gives $\mathcal{M}(T) = A$ with respect to the standard bases of $\mathbb{F}^{n, 1}$ and $\mathbb{F}^{m, 1}$. Applying *Theorem: Equality of Range Dimension and Matrix Rank* from [[Chapter 4 - Invertibility and Isomorphisms]], item 1 of *Theorem: Range and Rank of the Dual Map*, and *Theorem: Matrix of the Dual Map Is the Transpose* produces:
>$$
>\begin{align}
>\text{column rank of } A &= \text{column rank of } \mathcal{M}(T) = \dim \operatorname{range} T = \dim \operatorname{range} T' \\[2mm]
>&= \text{column rank of } \mathcal{M}(T') = \text{column rank of } A^{\mathrm{t}} = \text{row rank of } A, \tag{7}
>\end{align}
>$$
>recovering *Theorem: Equality of Column Rank and Row Rank* directly from $\dim \operatorname{range} T = \dim \operatorname{range} T'$ in step 7.

---
# Canonical Dual Isomorphisms and the Double Dual

### Natural Isomorphisms for Subspace Duals and Quotient Duals
Dualizing the canonical inclusion $i : U \to V$ and the canonical quotient map $\pi : V \to V/U$ of [[Chapter 5 - Products and Quotients of Vector Spaces]] identifies the dual space $U'$ of a subspace and the dual space $(V/U)'$ of a quotient space canonically—without choosing any basis or complement:
$$
\begin{align}
& \textbf{Theorem: Natural Isomorphisms for Subspace Duals and Quotient Duals} \\[5mm]
& \quad \text{Let } V \text{ be a vector space over } \mathbb{F} \text{ and let } U \text{ be a subspace of } V. \\[3.5mm]
& \qquad \text{1. \textit{Subspace Duals:}} \text{ Let } i \in \mathcal{L}(U, V) \text{ be the inclusion map defined by } i(u) := u \text{ for all } u \in U\text{,} \\[2mm]
& \qquad \quad \text{so that } i' \in \mathcal{L}(V', U') \text{ acts by restriction } i'(\varphi) = \varphi|_U. \text{ Then } \operatorname{null} i' = U^0. \\[2mm]
& \qquad \quad \text{Furthermore, if } V \text{ is finite-dimensional, then } \operatorname{range} i' = U' \text{ and the induced map} \\[2mm]
& \qquad \quad \widetilde{i'} : V'/U^0 \to U' \text{ from } \textbf{Theorem: The First Isomorphism Theorem for Vector Spaces} \\[2mm]
& \qquad \quad \text{is a natural isomorphism} \\[3.5mm]
& \qquad \qquad V'/U^0 \cong U'. \\[3.5mm]
& \qquad \text{2. \textit{Quotient Duals:}} \text{ Let } \pi \in \mathcal{L}(V, V/U) \text{ be the canonical quotient map } \pi(v) := v + U \\[2mm]
& \qquad \quad \text{(without assuming } V \text{ is finite-dimensional). Then } \pi' \in \mathcal{L}((V/U)', V') \text{ is injective with} \\[2mm]
& \qquad \quad \operatorname{range} \pi' = U^0\text{, establishing a natural isomorphism} \\[3.5mm]
& \qquad \qquad (V/U)' \cong U^0.
\end{align}
$$
(see [[Proof of Natural Isomorphisms for Subspace and Quotient Duals]])

### The Double Dual Space and Natural Evaluation Isomorphism
Repeating the dual-space construction on $V'$ yields the *double dual space* $V''$. Because pairing a vector $v \in V$ with a functional $\varphi \in V'$ produces a scalar $\varphi(v) \in \mathbb{F}$, fixing $v \in V$ and varying $\varphi \in V'$ defines a linear functional on $V'$—that is, an element of $V''$:
$$
\begin{align}
& \textbf{Definition: Double Dual Space and Natural Evaluation Map} \\[5mm]
& \quad \text{Let } V \text{ be a vector space over } \mathbb{F}. \\[3.5mm]
& \qquad \text{1. The \textit{double dual space} of } V\text{, denoted by } V''\text{, is the dual space of } V'\text{:} \\[3.5mm]
& \qquad \qquad V'' := (V')' = \mathcal{L}(V', \mathbb{F}). \\[3.5mm]
& \qquad \text{2. The \textit{natural evaluation map} } \Lambda : V \to V'' \text{ is defined for each } v \in V \text{ and each } \varphi \in V' \text{ by} \\[3.5mm]
& \qquad \qquad (\Lambda v)(\varphi) := \varphi(v).
\end{align}
$$

Evaluating $(\Lambda v)(\varphi) = \varphi(v)$ requires no basis choice whatsoever, commutes with the double dual $T'' := (T')'$ of every linear operator $T \in \mathcal{L}(V)$, and establishes a canonical isomorphism $V \cong V''$ whenever $V$ is finite-dimensional:
$$
\begin{align}
& \textbf{Theorem: Natural Isomorphism Between a Finite-Dimensional Space and Its Double Dual} \\[5mm]
& \quad \text{Let } V \text{ be a vector space over } \mathbb{F} \text{ and let } \Lambda : V \to V'' \text{ be the natural evaluation map.} \\[3.5mm]
& \qquad \text{1. \textit{Linearity:}} \quad \Lambda \in \mathcal{L}(V, V''). \\[2mm]
& \qquad \text{2. \textit{Naturality:}} \quad \text{For every } T \in \mathcal{L}(V)\text{, } T'' \circ \Lambda = \Lambda \circ T\text{, where } T'' := (T')' \in \mathcal{L}(V''). \\[2mm]
& \qquad \text{3. \textit{Canonical Isomorphism in Finite Dimensions:}} \quad \text{If } V \text{ is finite-dimensional, then } \Lambda : V \to V'' \\[2mm]
& \qquad \quad \text{is an isomorphism, establishing canonically that } V \cong V''.
\end{align}
$$
(see [[Proof of Natural Isomorphism with the Double Dual Space]])

>[!info]+ Remark: Basis-Free Natural Isomorphisms Versus Basis-Dependent Dual Isomorphisms
>A sharp structural distinction separates $V \cong V'$ from the three canonical isomorphisms established in this section:
>1. **Basis-Dependent Isomorphism ($V \cong V'$):** Whenever $V$ is finite-dimensional, $\dim V' = \dim V$ (*Proposition: Dichotomy of Linear Functionals and Dimension of the Dual Space*) guarantees $V \cong V'$ by *Theorem: Dimensional Classification of Finite-Dimensional Vector Spaces up to Isomorphism* in [[Chapter 4 - Invertibility and Isomorphisms]]. However, constructing an explicit isomorphism $V \to V'$ requires choosing an arbitrary basis $v_1, \dots, v_n$ of $V$ and sending each $v_k$ to its dual basis element $\varphi_k$. Changing the basis changes the resulting isomorphism, and no canonical identification exists without additional structure.
>2. **Basis-Free Natural Isomorphisms ($V \cong V''$, $V'/U^0 \cong U'$, and $(V/U)' \cong U^0$):** By contrast, the maps $\Lambda : V \to V''$, $\widetilde{i'} : V'/U^0 \to U'$, and $\pi' : (V/U)' \to U^0$ are defined *intrinsically* without choosing any basis of $V$, $U$, or $V'$. Moreover, $\Lambda$ obeys the naturality square $T'' \circ \Lambda = \Lambda \circ T$ for all $T \in \mathcal{L}(V)$, and the quotient dual isomorphism $(V/U)' \cong U^0$ holds even for infinite-dimensional vector spaces.

---
# Applied Examples

>[!example]- Example: Lagrange Dual Basis and Exact Quadrature on $\mathcal{P}_2(\mathbb{R})$ (Numerical Analysis)
>
>**Premise:**
>In polynomial numerical integration over the normalized interval $[0, 1]$, a function $p \in \mathcal{P}_2(\mathbb{R})$ is sampled at the three equispaced nodes $x_0 := 0$, $x_1 := \tfrac{1}{2}$, and $x_2 := 1$. Define the three Lagrange basis polynomials in $\mathcal{P}_2(\mathbb{R})$:
>$$
>\begin{align}
>\ell_0(x) &:= 2(x - \tfrac{1}{2})(x - 1) = 2x^2 - 3x + 1, \\[2mm]
>\ell_1(x) &:= -4x(x - 1) = -4x^2 + 4x, \\[2mm]
>\ell_2(x) &:= 2x(x - \tfrac{1}{2}) = 2x^2 - x, \tag{8}
>\end{align}
>$$
>and define the three point-evaluation functionals $\varphi_0, \varphi_1, \varphi_2 \in (\mathcal{P}_2(\mathbb{R}))'$ and the definite-integral functional $\psi \in (\mathcal{P}_2(\mathbb{R}))'$ by:
>$$
>\begin{gather}
>\varphi_j(p) := p(x_j) \quad (j \in \{0, 1, 2\}), \qquad \psi(p) := \int_0^1 p(x)\,dx. \tag{9}
>\end{gather}
>$$
>
>**Problem Statement:**
>1. Verify that $\ell_0, \ell_1, \ell_2$ in step 8 is a basis of $\mathcal{P}_2(\mathbb{R})$, and prove that $\varphi_0, \varphi_1, \varphi_2$ in step 9 is its dual basis in $(\mathcal{P}_2(\mathbb{R}))'$.
>2. Apply *Proposition: Coordinate Extraction and Dual-Basis Expansion* to reconstruct the Lagrange interpolation formula for an arbitrary $p \in \mathcal{P}_2(\mathbb{R})$ and to expand $\psi$ in the dual basis $\varphi_0, \varphi_1, \varphi_2$, thereby deriving Simpson's quadrature rule on $[0, 1]$.
>3. Verify the resulting dual-basis quadrature expansion explicitly on $p(x) := 3x^2 - 2x + 5$.
>
>**Solution:**
>
>**Step 1: Basis Verification and Dual Basis Identification:**
>Direct evaluation of step 8 at $x_0 = 0$, $x_1 = \tfrac{1}{2}$, and $x_2 = 1$ yields:
>$$
>\begin{gather}
>\varphi_j(\ell_k) = \ell_k(x_j) = \begin{cases} 1 & \text{if } j = k, \\ 0 & \text{if } j \neq k \end{cases} \qquad (0 \le j, k \le 2). \tag{10}
>\end{gather}
>$$
>Suppose $c_0 \ell_0 + c_1 \ell_1 + c_2 \ell_2 = 0_{\mathcal{P}_2(\mathbb{R})}$ for scalars $c_0, c_1, c_2 \in \mathbb{R}$. Applying $\varphi_j$ to both sides and using step 10 isolates $c_j = 0$ for each $j \in \{0, 1, 2\}$. Because $\dim \mathcal{P}_2(\mathbb{R}) = 3$, *Theorem: Linearly Independent List of Full Dimension Is a Basis* in [[Chapter 3 - Dimension]] certifies that $\ell_0, \ell_1, \ell_2$ is a basis of $\mathcal{P}_2(\mathbb{R})$. Consequently, step 10 matches *Definition: Dual Basis*, proving that $\varphi_0, \varphi_1, \varphi_2$ is the dual basis of $\ell_0, \ell_1, \ell_2$ (and hence a basis of $(\mathcal{P}_2(\mathbb{R}))'$ by *Theorem: The Dual Basis Is a Basis of the Dual Space*).
>
>**Step 2: Lagrange Interpolation and Dual-Basis Derivation of Simpson's Rule:**
>Applying item 1 of *Proposition: Coordinate Extraction and Dual-Basis Expansion* to any $p \in \mathcal{P}_2(\mathbb{R})$ gives the Lagrange interpolation identity:
>$$
>\begin{gather}
>p = \varphi_0(p)\ell_0 + \varphi_1(p)\ell_1 + \varphi_2(p)\ell_2 = p(0)\ell_0 + p(\tfrac{1}{2})\ell_1 + p(1)\ell_2. \tag{11}
>\end{gather}
>$$
>Applying item 2 of *Proposition: Coordinate Extraction and Dual-Basis Expansion* to the integral functional $\psi \in (\mathcal{P}_2(\mathbb{R}))'$ gives:
>$$
>\begin{gather}
>\psi = \psi(\ell_0)\varphi_0 + \psi(\ell_1)\varphi_1 + \psi(\ell_2)\varphi_2. \tag{12}
>\end{gather}
>$$
>Integrating the polynomials in step 8 over $[0, 1]$ computes the three dual-basis coordinates:
>$$
>\begin{align}
>\psi(\ell_0) &= \int_0^1 (2x^2 - 3x + 1)\,dx = \left[\frac{2}{3}x^3 - \frac{3}{2}x^2 + x\right]_0^1 = \frac{1}{6}, \\[2mm]
>\psi(\ell_1) &= \int_0^1 (-4x^2 + 4x)\,dx = \left[-\frac{4}{3}x^3 + 2x^2\right]_0^1 = \frac{2}{3} = \frac{4}{6}, \\[2mm]
>\psi(\ell_2) &= \int_0^1 (2x^2 - x)\,dx = \left[\frac{2}{3}x^3 - \frac{1}{2}x^2\right]_0^1 = \frac{1}{6}. \tag{13}
>\end{align}
>$$
>Substituting step 13 into step 12 produces $\psi = \frac{1}{6}\varphi_0 + \frac{4}{6}\varphi_1 + \frac{1}{6}\varphi_2$; evaluating both sides on any $p \in \mathcal{P}_2(\mathbb{R})$ yields Simpson's quadrature rule:
>$$
>\begin{gather}
>\int_0^1 p(x)\,dx = \frac{1}{6}\Big(p(0) + 4p(\tfrac{1}{2}) + p(1)\Big). \tag{14}
>\end{gather}
>$$
>
>**Step 3: Explicit Verification on $p(x) = 3x^2 - 2x + 5$:**
>Evaluating $\psi(p)$ directly gives $\int_0^1 (3x^2 - 2x + 5)\,dx = [x^3 - x^2 + 5x]_0^1 = 5$. Evaluating the nodal samples $p(0) = 5$, $p(\tfrac{1}{2}) = \frac{3}{4} - 1 + 5 = \frac{19}{4}$, and $p(1) = 6$ in step 14 gives $\frac{1}{6}\big(5 + 4(\tfrac{19}{4}) + 6\big) = \frac{30}{6} = 5$, matching step 11 and step 14 identically.
>
>---

>[!example]- Example: Virtual Work, Generalized Forces, and Constraint Annihilators (Classical Mechanics)
>
>**Premise:**
>In analytical mechanics of a constrained four-coordinate linkage, instantaneous virtual displacements live in $V := \mathbb{R}^4$, written $\delta q = (\delta q_1, \delta q_2, \delta q_3, \delta q_4) \in \mathbb{R}^4$. Generalized forces act as linear functionals $F \in V'$ returning the virtual work $\delta W = F(\delta q)$. Let $\varphi_1, \varphi_2, \varphi_3, \varphi_4 \in V'$ denote the dual basis of the standard basis $e_1, e_2, e_3, e_4$ of $\mathbb{R}^4$. Rigid mechanical couplings restrict admissible virtual displacements to the subspace $U \subseteq \mathbb{R}^4$ defined by two linear constraints:
>$$
>\begin{gather}
>U := \big\{\delta q \in \mathbb{R}^4 : \delta q_1 + 2\delta q_2 - \delta q_3 = 0 \text{ and } \delta q_2 + \delta q_3 - 2\delta q_4 = 0\big\}. \tag{15}
>\end{gather}
>$$
>By the Principle of Virtual Work, ideal constraint forces $F_c \in V'$ perform zero virtual work on every admissible virtual displacement—that is, $F_c \in U^0$. Consider two candidate generalized force functionals in $V'$:
>$$
>\begin{gather}
>F_1 := 2\varphi_1 + 3\varphi_2 - 3\varphi_3 + 2\varphi_4, \qquad F_2 := 3\varphi_1 + 5\varphi_2 - 2\varphi_3 + 4\varphi_4. \tag{16}
>\end{gather}
>$$
>
>**Problem Statement:**
>1. Find an explicit basis and dimension of $U$ in step 15, and invoke *Theorem: Dimension of the Annihilator* to determine $\dim U^0$.
>2. Exhibit an explicit basis of $U^0$ in terms of $\varphi_1, \varphi_2, \varphi_3, \varphi_4$, and confirm agreement with item 1 of *Proposition: Annihilator and Dimension of a Finite Intersection of Hyperplanes*.
>3. Determine which of $F_1$ and $F_2$ in step 16 belongs to $U^0$ (and can therefore be balanced in static equilibrium by an ideal constraint force $F_c = -F \in U^0$).
>
>**Solution:**
>
>**Step 1: Basis and Dimension of $U$ and $\dim U^0$:**
>Solving the two constraint equations in step 15 for $\delta q_2$ and $\delta q_1$ in terms of free parameters $\delta q_3, \delta q_4 \in \mathbb{R}$ gives $\delta q_2 = -\delta q_3 + 2\delta q_4$ and $\delta q_1 = -2\delta q_2 + \delta q_3 = 3\delta q_3 - 4\delta q_4$. Hence every $\delta q \in U$ expands uniquely as:
>$$
>\begin{gather}
>\delta q = \delta q_3 (3, -1, 1, 0) + \delta q_4 (-4, 2, 0, 1). \tag{17}
>\end{gather}
>$$
>Setting $u_1 := (3, -1, 1, 0)$ and $u_2 := (-4, 2, 0, 1)$, step 17 shows that $u_1, u_2$ spans $U$, and examining the third and fourth coordinates shows that $a_1 u_1 + a_2 u_2 = 0_{\mathbb{R}^4}$ forces $a_1 = a_2 = 0$. Thus $u_1, u_2$ is a basis of $U$ with $\dim U = 2$. By *Theorem: Dimension of the Annihilator*,
>$$
>\begin{gather}
>\dim U^0 = \dim \mathbb{R}^4 - \dim U = 4 - 2 = 2. \tag{18}
>\end{gather}
>$$
>
>**Step 2: Basis of the Annihilator $U^0$:**
>Define the two constraint functionals $\beta_1 := \varphi_1 + 2\varphi_2 - \varphi_3$ and $\beta_2 := \varphi_2 + \varphi_3 - 2\varphi_4$ in $V'$. By step 15, $U = \operatorname{null} \beta_1 \cap \operatorname{null} \beta_2$, so both $\beta_1 \in U^0$ and $\beta_2 \in U^0$. Because $\beta_1$ has coefficient $1$ on $\varphi_1$ while $\beta_2$ has coefficient $0$ on $\varphi_1$ and $-2$ on $\varphi_4$, neither is a scalar multiple of the other, making $\beta_1, \beta_2$ linearly independent in $U^0$. Since $\dim U^0 = 2$ by step 18, *Theorem: Linearly Independent List of Full Dimension Is a Basis* certifies that $\beta_1, \beta_2$ is a basis of $U^0$, matching $U^0 = (\operatorname{null} \beta_1 \cap \operatorname{null} \beta_2)^0 = \operatorname{span}(\beta_1, \beta_2)$ from item 1 of *Proposition: Annihilator and Dimension of a Finite Intersection of Hyperplanes*.
>
>**Step 3: Static Equilibrium Classification of $F_1$ and $F_2$:**
>By step 17, a functional $F \in V'$ belongs to $U^0$ if and only if $F(u_1) = 0$ and $F(u_2) = 0$. Evaluating step 16 on $u_1 = (3, -1, 1, 0)$ and $u_2 = (-4, 2, 0, 1)$ gives:
>$$
>\begin{align}
>F_1(u_1) &= 2(3) + 3(-1) - 3(1) + 2(0) = 0, \qquad F_1(u_2) = 2(-4) + 3(2) - 3(0) + 2(1) = 0, \\[2mm]
>F_2(u_1) &= 3(3) + 5(-1) - 2(1) + 4(0) = 2 \neq 0. \tag{19}
>\end{align}
>$$
>Step 19 shows that $F_1 \in U^0$ (explicitly $F_1 = 2\beta_1 - \beta_2$), so $F_c := -F_1 \in U^0$ holds the linkage in static equilibrium. By contrast, $F_2 \notin U^0$ performs nonzero virtual work along the admissible displacement $u_1$ and cannot be balanced by any ideal constraint force.
>
>---

>[!example]- Example: Pullback of Intensive Measurement Functionals and Matrix Transpose (Continuum Mechanics)
>
>**Premise:**
>In a linearized constitutive model of a solid specimen, $V := \mathbb{R}^3$ parameterizes internal state increments relative to the standard basis $e_1, e_2, e_3$ (with dual basis $\varphi_1, \varphi_2, \varphi_3 \in V'$), and $W := \mathbb{R}^2$ parameterizes macroscopic response increments relative to the symmetric–antisymmetric sensor basis $w_1 := (1, 1)$, $w_2 := (1, -1)$ of $\mathbb{R}^2$. The forward response map $T \in \mathcal{L}(\mathbb{R}^3, \mathbb{R}^2)$ is given in standard coordinates by:
>$$
>\begin{gather}
>T(x_1, x_2, x_3) := (2x_1 + x_2 - x_3,\; 4x_1 - 3x_2 + 5x_3). \tag{20}
>\end{gather}
>$$
>
>**Problem Statement:**
>1. Compute the dual basis $\psi_1, \psi_2 \in W'$ of $(w_1, w_2)$ explicitly as functions of $(y_1, y_2) \in \mathbb{R}^2$, and compute the matrix $\mathcal{M}(T) := \mathcal{M}(T, (e_1, e_2, e_3), (w_1, w_2))$.
>2. Compute the pullback functionals $T'(\psi_1), T'(\psi_2) \in V'$ directly from *Definition: Dual Map*, write $\mathcal{M}(T') := \mathcal{M}(T', (\psi_1, \psi_2), (\varphi_1, \varphi_2, \varphi_3))$, and verify *Theorem: Matrix of the Dual Map Is the Transpose*.
>3. Use *Theorem: Null Space and Nullity of the Dual Map*, *Corollary: Duality Between Surjectivity of $T$ and Injectivity of $T'$*, and *Theorem: Range and Rank of the Dual Map* to determine $\operatorname{null} T'$, $\operatorname{range} T'$, and $\operatorname{null} T$.
>
>**Solution:**
>
>**Step 1: Dual Basis of $(w_1, w_2)$ and Matrix $\mathcal{M}(T)$:**
>Imposing $\psi_j(w_k) = \delta_{j, k}$ on $\psi_j(y_1, y_2) = a_j y_1 + b_j y_2$ yields $a_1 + b_1 = 1$, $a_1 - b_1 = 0$ and $a_2 + b_2 = 0$, $a_2 - b_2 = 1$, giving:
>$$
>\begin{gather}
>\psi_1(y_1, y_2) = \frac{1}{2}(y_1 + y_2), \qquad \psi_2(y_1, y_2) = \frac{1}{2}(y_1 - y_2). \tag{21}
>\end{gather}
>$$
>Applying *Proposition: Coordinate Extraction and Dual-Basis Expansion* with step 21 to the basis images $Te_1 = (2, 4)$, $Te_2 = (1, -3)$, and $Te_3 = (-1, 5)$ from step 20 yields:
>$$
>\begin{align}
>Te_1 &= 3 w_1 - 1 w_2, \qquad Te_2 = -1 w_1 + 2 w_2, \qquad Te_3 = 2 w_1 - 3 w_2, \tag{22}
>\end{align}
>$$
>so recording the coefficients of step 22 into columns gives:
>$$
>\begin{gather}
>\mathcal{M}(T) = \begin{pmatrix} 3 & -1 & 2 \\ -1 & 2 & -3 \end{pmatrix} \in \mathbb{R}^{2, 3}. \tag{23}
>\end{gather}
>$$
>
>**Step 2: Pullback Functionals and Transpose Verification:**
>Using *Definition: Dual Map* ($T'(\psi) = \psi \circ T$) together with step 20 and step 21 produces:
>$$
>\begin{align}
>\big(T'(\psi_1)\big)(x_1, x_2, x_3) &= \frac{1}{2}\big((2x_1 + x_2 - x_3) + (4x_1 - 3x_2 + 5x_3)\big) = 3x_1 - x_2 + 2x_3 = 3\varphi_1 - \varphi_2 + 2\varphi_3, \\[2mm]
>\big(T'(\psi_2)\big)(x_1, x_2, x_3) &= \frac{1}{2}\big((2x_1 + x_2 - x_3) - (4x_1 - 3x_2 + 5x_3)\big) = -x_1 + 2x_2 - 3x_3 = -\varphi_1 + 2\varphi_2 - 3\varphi_3. \tag{24}
>\end{align}
>$$
>Writing the expansions from step 24 as the columns of $\mathcal{M}(T')$ with respect to $(\psi_1, \psi_2)$ and $(\varphi_1, \varphi_2, \varphi_3)$ gives:
>$$
>\begin{gather}
>\mathcal{M}(T') = \begin{pmatrix} 3 & -1 \\ -1 & 2 \\ 2 & -3 \end{pmatrix} = \big(\mathcal{M}(T)\big)^{\mathrm{t}}, \tag{25}
>\end{gather}
>$$
>verifying *Theorem: Matrix of the Dual Map Is the Transpose* between step 23 and step 25.
>
>**Step 3: Dual Subspace Identification:**
>Because the first two columns $(3, -1)^{\mathrm{t}}$ and $(-1, 2)^{\mathrm{t}}$ of step 23 are not scalar multiples of each other, $\dim \operatorname{range} T = 2 = \dim \mathbb{R}^2$, so $T$ is surjective. By *Theorem: Null Space and Nullity of the Dual Map* and *Corollary: Duality Between Surjectivity of $T$ and Injectivity of $T'$*, $T'$ is injective and $\operatorname{null} T' = (\operatorname{range} T)^0 = (\mathbb{R}^2)^0 = \{0_{W'}\}$.
>
>By *Theorem: Range and Rank of the Dual Map*, $\dim \operatorname{range} T' = \dim \operatorname{range} T = 2$ and $\operatorname{range} T' = (\operatorname{null} T)^0 = \operatorname{span}(T'(\psi_1), T'(\psi_2))$, while $\dim \operatorname{null} T = 3 - 2 = 1$. Testing $(x_1, x_2, x_3) = (-1, 7, 5)$ against step 24 gives $3(-1) - 7 + 2(5) = 0$ and $-(-1) + 2(7) - 3(5) = 0$; hence $\operatorname{null} T = \operatorname{span}((-1, 7, 5))$, confirming $\operatorname{range} T' = (\operatorname{null} T)^0$.
>
>---

>[!example]- Example: Annihilator of Unobservable States and Sensor Null Hyperplanes (Control Theory and Observability)
>
>**Premise:**
>In a linear state-space diagnostic system, internal perturbation vectors live in $V := \mathbb{R}^4$. An initial sensor suite deploys three linear measurement functionals $\varphi_1, \varphi_2, \varphi_3 \in V'$ defined for $x = (x_1, x_2, x_3, x_4) \in \mathbb{R}^4$ by:
>$$
>\begin{gather}
>\varphi_1(x) := x_1 + x_2 + x_4, \qquad \varphi_2(x) := 2x_1 - x_2 + x_3, \qquad \varphi_3(x) := 3x_1 + x_3 + x_4. \tag{26}
>\end{gather}
>$$
>An unobservable state is one that reads zero across all deployed sensors, forming the subspace $U_{\text{unobs}} := \operatorname{null} \varphi_1 \cap \operatorname{null} \varphi_2 \cap \operatorname{null} \varphi_3$. Later, an engineer replaces $\varphi_3$ with a fourth sensor $\varphi_4 \in V'$ and introduces a composite health indicator $\beta \in V'$:
>$$
>\begin{gather}
>\varphi_4(x) := x_2 + 2x_3 - x_4, \qquad \beta(x) := 4x_2 + x_3 + x_4. \tag{27}
>\end{gather}
>$$
>
>**Problem Statement:**
>1. Using item 1 of *Proposition: Annihilator and Dimension of a Finite Intersection of Hyperplanes*, determine $(U_{\text{unobs}})^0$ and $\dim(U_{\text{unobs}})^0$ for step 26, deduce $\dim U_{\text{unobs}}$ via *Theorem: Dimension of the Annihilator*, and apply item 2 of *Proposition: Dual Evaluation-Map Criteria for Spanning and Linear Independence* to classify injectivity and surjectivity of $\Gamma_{V'} : \mathbb{R}^4 \to \mathbb{R}^3$ given by $\Gamma_{V'}(x) := (\varphi_1(x), \varphi_2(x), \varphi_3(x))$.
>2. Prove that $\varphi_1, \varphi_2, \varphi_4$ is linearly independent in $V'$, invoke item 2 of *Proposition: Annihilator and Dimension of a Finite Intersection of Hyperplanes* to compute $\dim(\operatorname{null} \varphi_1 \cap \operatorname{null} \varphi_2 \cap \operatorname{null} \varphi_4)$, and use item 1 of that proposition to determine whether $\beta$ in step 27 vanishes on every state in $\operatorname{null} \varphi_1 \cap \operatorname{null} \varphi_2 \cap \operatorname{null} \varphi_4$.
>
>**Solution:**
>
>**Step 1: Unobservable Subspace Dimension and Sensor Evaluation Map for $(\varphi_1, \varphi_2, \varphi_3)$:**
>Inspecting step 26 reveals the linear dependence $\varphi_3 = \varphi_1 + \varphi_2$. By *Lemma: The Linear Dependence Lemma* in [[Chapter 1 - Span and Linear Independence]], $\operatorname{span}(\varphi_1, \varphi_2, \varphi_3) = \operatorname{span}(\varphi_1, \varphi_2)$. Because $\varphi_1$ and $\varphi_2$ are not scalar multiples of each other, $\dim \operatorname{span}(\varphi_1, \varphi_2, \varphi_3) = 2$. Invoking item 1 of *Proposition: Annihilator and Dimension of a Finite Intersection of Hyperplanes* yields:
>$$
>\begin{gather}
>(U_{\text{unobs}})^0 = (\operatorname{null} \varphi_1 \cap \operatorname{null} \varphi_2 \cap \operatorname{null} \varphi_3)^0 = \operatorname{span}(\varphi_1, \varphi_2, \varphi_3) = \operatorname{span}(\varphi_1, \varphi_2), \tag{28}
>\end{gather}
>$$
>so $\dim(U_{\text{unobs}})^0 = 2$. By *Theorem: Dimension of the Annihilator*,
>$$
>\begin{gather}
>\dim U_{\text{unobs}} = \dim \mathbb{R}^4 - \dim(U_{\text{unobs}})^0 = 4 - 2 = 2. \tag{29}
>\end{gather}
>$$
>Because $\varphi_1, \varphi_2, \varphi_3$ neither spans $V'$ ($\dim \operatorname{span}(\varphi_1, \varphi_2, \varphi_3) = 2 < 4 = \dim V'$) nor is linearly independent, item 2 of *Proposition: Dual Evaluation-Map Criteria for Spanning and Linear Independence* certifies that $\Gamma_{V'}$ is neither injective nor surjective—confirming step 29 that a two-dimensional space of internal perturbations escapes detection while redundant measurements prevent arbitrary output tuples in $\mathbb{R}^3$.
>
>**Step 2: Linear Independence of $(\varphi_1, \varphi_2, \varphi_4)$ and Indicator Containment:**
>Suppose scalars $c_1, c_2, c_4 \in \mathbb{R}$ satisfy $c_1 \varphi_1 + c_2 \varphi_2 + c_4 \varphi_4 = 0_{V'}$. Evaluating on $e_1 = (1, 0, 0, 0)$, $e_3 = (0, 0, 1, 0)$, and $e_4 = (0, 0, 0, 1)$ via step 26 and step 27 gives:
>$$
>\begin{gather}
>c_1 + 2c_2 = 0, \qquad c_2 + 2c_4 = 0, \qquad c_1 - c_4 = 0. \tag{30}
>\end{gather}
>$$
>Substituting $c_1 = c_4$ and $c_2 = -2c_4$ into the first equation of step 30 forces $-3c_4 = 0$, whence $c_1 = c_2 = c_4 = 0$. Thus $\varphi_1, \varphi_2, \varphi_4$ is linearly independent in $V'$. By item 2 of *Proposition: Annihilator and Dimension of a Finite Intersection of Hyperplanes*,
>$$
>\begin{gather}
>\dim(\operatorname{null} \varphi_1 \cap \operatorname{null} \varphi_2 \cap \operatorname{null} \varphi_4) = 4 - 3 = 1. \tag{31}
>\end{gather}
>$$
>By item 1 of *Proposition: Annihilator and Dimension of a Finite Intersection of Hyperplanes*, $\operatorname{null} \varphi_1 \cap \operatorname{null} \varphi_2 \cap \operatorname{null} \varphi_4 \subseteq \operatorname{null} \beta$ holds if and only if $\beta \in \operatorname{span}(\varphi_1, \varphi_2, \varphi_4)$. Computing directly from step 26 and step 27 gives:
>$$
>\begin{gather}
>(2\varphi_1 - \varphi_2 + \varphi_4)(x) = 2(x_1 + x_2 + x_4) - (2x_1 - x_2 + x_3) + (x_2 + 2x_3 - x_4) = 4x_2 + x_3 + x_4 = \beta(x). \tag{32}
>\end{gather}
>$$
>Step 32 proves $\beta \in \operatorname{span}(\varphi_1, \varphi_2, \varphi_4)$, guaranteeing that $\beta$ vanishes identically on the one-dimensional unobservable line of step 31 (spanned, for instance, by $(-4, -3, 5, 7)$).
>
>---

>[!example]- Example: Canonical Double-Dual Isomorphism and Naturality on $\mathcal{P}_2(\mathbb{R})$ (Mathematical Physics)
>
>**Premise:**
>Let $V := \mathcal{P}_2(\mathbb{R})$ and define the first-order differential operator $T \in \mathcal{L}(\mathcal{P}_2(\mathbb{R}))$ by:
>$$
>\begin{gather}
>(Tp)(x) := p'(x) + 2p(x). \tag{33}
>\end{gather}
>$$
>Equip the dual space $V'$ with three physical sampling functionals $\varphi_1, \varphi_2, \varphi_3 \in V'$ defined for all $p \in \mathcal{P}_2(\mathbb{R})$ by:
>$$
>\begin{gather}
>\varphi_1(p) := p(0), \qquad \varphi_2(p) := p'(1), \qquad \varphi_3(p) := \int_0^1 p(x)\,dx. \tag{34}
>\end{gather}
>$$
>
>**Problem Statement:**
>1. Prove that $\varphi_1, \varphi_2, \varphi_3$ in step 34 is a basis of $V'$, exhibit its unique pre-dual basis $q_1, q_2, q_3$ of $V$ guaranteed by *Proposition: Existence of a Pre-Dual Basis*, and explain how the natural evaluation isomorphism $\Lambda : V \to V''$ recovers $p \in \mathcal{P}_2(\mathbb{R})$ directly from $(\Lambda p)(\varphi_k)$ ($k \in \{1, 2, 3\}$).
>2. Compute the dual-map functionals $T'(\varphi_1), T'(\varphi_2), T'(\varphi_3) \in V'$ acting on an arbitrary polynomial $p(x) = a_0 + a_1 x + a_2 x^2 \in \mathcal{P}_2(\mathbb{R})$.
>3. Verify the naturality identity $T'' \circ \Lambda = \Lambda \circ T$ from *Theorem: Natural Isomorphism Between a Finite-Dimensional Space and Its Double Dual* explicitly on $\varphi_1, \varphi_2, \varphi_3$ for the test polynomial $p(x) := 1 - 3x + 6x^2$.
>
>**Solution:**
>
>**Step 1: Dual-Space Basis, Pre-Dual Basis, and Double-Dual Recovery:**
>Suppose $c_1 \varphi_1 + c_2 \varphi_2 + c_3 \varphi_3 = 0_{V'}$. Evaluating on $1$, $x$, and $x^2$ using step 34 gives:
>$$
>\begin{gather}
>c_1 + c_3 = 0, \qquad c_2 + \frac{1}{2}c_3 = 0, \qquad 2c_2 + \frac{1}{3}c_3 = 0. \tag{35}
>\end{gather}
>$$
>Substituting $c_2 = -\tfrac{1}{2}c_3$ into the third equation of step 35 yields $-\tfrac{2}{3}c_3 = 0$, forcing $c_3 = c_2 = c_1 = 0$. Because $\dim V' = \dim \mathcal{P}_2(\mathbb{R}) = 3$ (*Proposition: Dichotomy of Linear Functionals and Dimension of the Dual Space*), *Theorem: Linearly Independent List of Full Dimension Is a Basis* in [[Chapter 3 - Dimension]] certifies that $\varphi_1, \varphi_2, \varphi_3$ is a basis of $V'$.
>
>Solving $\varphi_j(q_k) = \delta_{j, k}$ for $q_k(x) = a_0 + a_1 x + a_2 x^2$ produces the unique pre-dual basis guaranteed by *Proposition: Existence of a Pre-Dual Basis*:
>$$
>\begin{gather}
>q_1(x) = 1 - 3x + \frac{3}{2}x^2, \qquad q_2(x) = -\frac{1}{2}x + \frac{3}{4}x^2, \qquad q_3(x) = 3x - \frac{3}{2}x^2. \tag{36}
>\end{gather}
>$$
>Because $\Lambda : V \to V''$ is an isomorphism (*Theorem: Natural Isomorphism Between a Finite-Dimensional Space and Its Double Dual*) and $\varphi_1, \varphi_2, \varphi_3$ spans $V'$, specifying the values $(\Lambda p)(\varphi_k) = \varphi_k(p)$ determines $\Lambda p \in V''$ uniquely and hence recovers $p = \varphi_1(p) q_1 + \varphi_2(p) q_2 + \varphi_3(p) q_3$ via step 36.
>
>**Step 2: Action of $T'$ on the Basis Functionals:**
>For $p(x) = a_0 + a_1 x + a_2 x^2$, step 33 gives $(Tp)(x) = (a_1 + 2a_0) + (2a_2 + 2a_1)x + 2a_2 x^2$. Evaluating $T'(\varphi_k)(p) = \varphi_k(Tp)$ via step 34 yields:
>$$
>\begin{align}
>\big(T'(\varphi_1)\big)(p) &= (Tp)(0) = 2a_0 + a_1, \\[2mm]
>\big(T'(\varphi_2)\big)(p) &= (Tp)'(1) = (2a_2 + 2a_1) + 4a_2 = 2a_1 + 6a_2, \\[2mm]
>\big(T'(\varphi_3)\big)(p) &= \int_0^1 \big(p'(x) + 2p(x)\big)\,dx = p(1) - p(0) + 2\int_0^1 p(x)\,dx = 2a_0 + 2a_1 + \frac{5}{3}a_2. \tag{37}
>\end{align}
>$$
>
>**Step 3: Verification of Naturality $T'' \circ \Lambda = \Lambda \circ T$:**
>For $p(x) = 1 - 3x + 6x^2$ ($a_0 = 1$, $a_1 = -3$, $a_2 = 6$), step 33 gives $(Tp)(x) = (-3 + 12x) + 2(1 - 3x + 6x^2) = -1 + 6x + 12x^2$. By *Definition: Dual Map* applied to $T'$, $\big(T''(\Lambda p)\big)(\varphi_k) = \big((\Lambda p) \circ T'\big)(\varphi_k) = (\Lambda p)(T'(\varphi_k)) = (T'(\varphi_k))(p)$. Using step 37 on the left-hand side and step 34 on $Tp$ on the right-hand side gives:
>$$
>\begin{align}
>\big((T'' \circ \Lambda)(p)\big)(\varphi_1) &= 2(1) + (-3) = -1, \qquad &\big((\Lambda \circ T)(p)\big)(\varphi_1) &= (Tp)(0) = -1, \\[2mm]
>\big((T'' \circ \Lambda)(p)\big)(\varphi_2) &= 2(-3) + 6(6) = 30, \qquad &\big((\Lambda \circ T)(p)\big)(\varphi_2) &= (Tp)'(1) = 6 + 24 = 30, \\[2mm]
>\big((T'' \circ \Lambda)(p)\big)(\varphi_3) &= 2(1) + 2(-3) + \frac{5}{3}(6) = 6, \qquad &\big((\Lambda \circ T)(p)\big)(\varphi_3) &= \int_0^1 (-1 + 6x + 12x^2)\,dx = 6. \tag{38}
>\end{align}
>$$
>Because both $T''(\Lambda p)$ and $\Lambda(Tp)$ agree on the basis $\varphi_1, \varphi_2, \varphi_3$ of $V'$ in step 38, they are identical elements of $V''$, confirming $(T'' \circ \Lambda)(p) = (\Lambda \circ T)(p)$.
