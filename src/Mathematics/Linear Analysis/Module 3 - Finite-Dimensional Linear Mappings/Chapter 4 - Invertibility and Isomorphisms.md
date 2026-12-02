---
dg-publish: true
---
# Invertibility and Isomorphisms
In [[Chapter 1 - Vector Space of Linear Maps]], [[Chapter 2 - Null Spaces and Ranges]], and [[Chapter 3 - Matrices]], linear maps $T \in \mathcal{L}(V, W)$ were characterized by basis prescription, constrained by the conservation identity $\dim V = \dim \operatorname{null} T + \dim \operatorname{range} T$, and encoded into rectangular arrays $\mathcal{M}(T) \in \mathbb{F}^{m, n}$ once bases were chosen for $V$ and $W$. That correspondence reveals a deeper structural question: when does a linear map $T \in \mathcal{L}(V, W)$ admit an exact linear reversal that recovers every input vector uniquely from its output, and when do two seemingly distinct vector spaces share the exact same linear algebraic structure?

Throughout this chapter, $\mathbb{F}$ denotes either $\mathbb{R}$ or $\mathbb{C}$ in the sense of [[Chapter 1 - Scalar Fields and Coordinate Spaces]], and $U$, $V$, and $W$ denote vector spaces over $\mathbb{F}$. Developing the theory of *invertible linear maps* and *isomorphisms* connects bijectivity directly to equidimensionality, classifies all finite-dimensional vector spaces over $\mathbb{F}$ up to isomorphism by their dimension, transforms abstract operator actions into matrix-vector multiplication on $\mathbb{F}^{n, 1}$, and derives the *Change-of-Basis Formula* $A = C^{-1}BC$ governing how matrix representations shift across bases.

---
# Invertible Linear Maps

### Definition, Uniqueness, and Algebraic Laws
Recall from *Definition: Space of Linear Maps, Zero Map, and Identity Operator* in [[Chapter 1 - Vector Space of Linear Maps]] that $I_V \in \mathcal{L}(V)$ denotes the identity operator on $V$ (abbreviated $I$ when unambiguous). A linear map $T \in \mathcal{L}(V, W)$ is *invertible* when there exists a linear map going in the reverse direction whose compositions with $T$ on both sides yield the respective identity operators:
$$
\begin{align}
& \textbf{Definition: Invertible Linear Map and Inverse} \\[5mm]
& \quad \text{Let } T \in \mathcal{L}(V, W). \\[3.5mm]
& \qquad \text{1. The linear map } T \text{ is called \textit{invertible} if there exists a linear map } S \in \mathcal{L}(W, V) \text{ such that} \\[3.5mm]
& \qquad \qquad S T = I_V \qquad \text{and} \qquad T S = I_W. \\[3.5mm]
& \qquad \text{2. Any linear map } S \in \mathcal{L}(W, V) \text{ satisfying } ST = I_V \text{ and } TS = I_W \text{ is called an \textit{inverse} of } T. \\[2mm]
& \qquad \text{3. When } T \text{ is invertible, its unique inverse is denoted by } T^{-1} \in \mathcal{L}(W, V).
\end{align}
$$

>[!danger]+ Intuition: Two-Sided Linear Reversal
>Requiring both $ST = I_V$ and $TS = I_W$ ensures that $S$ undoes $T$ completely from either side. The equation $ST = I_V$ guarantees that applying $S$ after $T$ recovers every original input $v \in V$ without loss of information, while $TS = I_W$ guarantees that every target state $w \in W$ is reached by $T$ from the reconstructed preimage $Sw \in V$.

>[!example]- Example: Inverse of a Linear Operator on $\mathbb{R}^3$
>Define $T \in \mathcal{L}(\mathbb{R}^3)$ by:
>$$
>\begin{gather}
>T(x, y, z) := (-y,\, x,\, 4z). \tag{1}
>\end{gather}
>$$
>Geometrically, $T$ performs a counterclockwise rotation by $90^\circ$ in the $xy$-plane together with a scaling by factor $4$ along the $z$-axis. Reversing both actions defines $S \in \mathcal{L}(\mathbb{R}^3)$ by:
>$$
>\begin{gather}
>S(x, y, z) := \left(y,\, -x,\, \frac{1}{4}z\right). \tag{2}
>\end{gather}
>$$
>Evaluating both compositions on arbitrary $(x, y, z) \in \mathbb{R}^3$ gives $(ST)(x, y, z) = S(-y, x, 4z) = (x, y, z)$ and $(TS)(x, y, z) = T\!\left(y, -x, \frac{1}{4}z\right) = (x, y, z)$, so $ST = I_{\mathbb{R}^3}$ and $TS = I_{\mathbb{R}^3}$. Hence $T$ is invertible with inverse $T^{-1} = S$ in step 2.

Although *Definition: Invertible Linear Map and Inverse* initially asks for *an* inverse $S$, associativity of composition (*Proposition: Linearity and Algebraic Properties of Products of Linear Maps* in [[Chapter 1 - Vector Space of Linear Maps]]) forces at most one such map to exist, justifying the notation $T^{-1}$ together with the involution and order-reversal laws:
$$
\begin{align}
& \textbf{Proposition: Uniqueness and Algebraic Laws of Operator Inverses} \\[5mm]
& \quad \text{1. \textit{Uniqueness:}} \text{ Every invertible linear map } T \in \mathcal{L}(V, W) \text{ has a unique inverse } T^{-1} \in \mathcal{L}(W, V). \\[3.5mm]
& \quad \text{2. \textit{Involution:}} \text{ If } T \in \mathcal{L}(V, W) \text{ is invertible, then } T^{-1} \in \mathcal{L}(W, V) \text{ is invertible and} \\[3.5mm]
& \qquad \qquad (T^{-1})^{-1} = T. \\[3.5mm]
& \quad \text{3. \textit{Order Reversal on Products:}} \text{ If } T \in \mathcal{L}(U, V) \text{ and } S \in \mathcal{L}(V, W) \text{ are invertible, then} \\[2mm]
& \qquad \text{the product } ST \in \mathcal{L}(U, W) \text{ is invertible and} \\[3.5mm]
& \qquad \qquad (ST)^{-1} = T^{-1} S^{-1}.
\end{align}
$$
(see [[Proof of Uniqueness and Algebraic Laws of Operator Inverses]])

### Bijectivity and Finite-Dimensional Equidimensional Equivalences
For arbitrary sets, *Definition: Bijection (One-to-One Correspondence)* and *Definition: Inverse Mapping* in [[Chapter 4 - Functions and Cardinality]] establish that a function $f : X \to Y$ has a two-sided set-theoretic inverse if and only if $f$ is both injective and surjective. For a linear map $T \in \mathcal{L}(V, W)$, the set-theoretic inverse of any linear bijection automatically inherits additivity and homogeneity:
$$
\begin{gather}
\textbf{Theorem: Equivalence of Invertibility and Bijectivity for Linear Maps} \\[5mm]
\text{A linear map } T \in \mathcal{L}(V, W) \text{ is invertible if and only if } T \text{ is both injective and surjective.}
\end{gather}
$$
(see [[Proof of Equivalence of Invertibility and Bijectivity for Linear Maps]])

>[!warning]+ Warning: Infinite-Dimensional Failure of One-Sided Invertibility Implications
>In an infinite-dimensional vector space $V$, an operator $T \in \mathcal{L}(V)$ can be injective without being invertible, or surjective without being invertible:
>1. **Injective but Not Surjective:** On the polynomial space $\mathcal{P}(\mathbb{R})$ of [[Chapter 1 - Span and Linear Independence]], the multiplication-by-$x^2$ operator $T \in \mathcal{L}(\mathcal{P}(\mathbb{R}))$ defined by $(Tp)(x) := x^2 p(x)$ satisfies $\operatorname{null} T = \{0_{\mathcal{P}(\mathbb{R})}\}$ and is therefore injective by *Theorem: Null-Space Criterion for Injectivity* in [[Chapter 2 - Null Spaces and Ranges]]. Yet the constant polynomial $1$ does not lie in $\operatorname{range} T$, so $T$ fails surjectivity and is not invertible.
>2. **Surjective but Not Injective:** On the sequence space $\mathbb{F}^\infty$ of [[Chapter 2 - Axiomatic Vector Spaces and Elementary Properties]], the backward shift $T \in \mathcal{L}(\mathbb{F}^\infty)$ defined by $T(x_1, x_2, x_3, \dots) := (x_2, x_3, \dots)$ is surjective because every sequence $(y_1, y_2, \dots) \in \mathbb{F}^\infty$ equals $T(0, y_1, y_2, \dots)$. Yet $(1, 0, 0, \dots) \in \operatorname{null} T$, so $T$ fails injectivity and is not invertible.

When both $V$ and $W$ are finite-dimensional and share the exact same dimension, *Theorem: The Fundamental Theorem of Linear Maps* in [[Chapter 2 - Null Spaces and Ranges]] eliminates the gap illustrated above: forcing $\dim \operatorname{null} T = 0$ forces $\dim \operatorname{range} T = \dim W$, and conversely:
$$
\begin{align}
& \textbf{Theorem: Equivalence of Invertibility, Injectivity, and Surjectivity on Equidimensional Spaces} \\[5mm]
& \quad \text{Suppose } V \text{ and } W \text{ are finite-dimensional vector spaces with } \dim V = \dim W\text{, and let } T \in \mathcal{L}(V, W). \text{ Then:} \\[3.5mm]
& \qquad \qquad T \text{ is invertible} \iff T \text{ is injective} \iff T \text{ is surjective.}
\end{align}
$$
(see [[Proof of Equivalence of Invertibility Injectivity and Surjectivity on Equidimensional Spaces]])

In particular, the equidimensional hypothesis $\dim V = \dim W$ holds automatically whenever $V$ is finite-dimensional and $T \in \mathcal{L}(V)$ is a linear operator mapping $V$ to itself.

>[!example]- Example: Solving $((x^2 + 5x + 7)p)'' = q$ by Finite-Dimensional Restriction
>Consider the linear map $p \mapsto ((x^2 + 5x + 7)p)''$ on the infinite-dimensional polynomial space $\mathcal{P}(\mathbb{R})$. Although this map is injective, *Theorem: Equivalence of Invertibility, Injectivity, and Surjectivity on Equidimensional Spaces* cannot be applied directly to $\mathcal{P}(\mathbb{R})$.
>
>To establish surjectivity onto $\mathcal{P}(\mathbb{R})$, fix an arbitrary target polynomial $q \in \mathcal{P}(\mathbb{R})$ and choose a nonnegative integer $m$ such that $q \in \mathcal{P}_m(\mathbb{R})$. Multiplying any nonzero polynomial by $x^2 + 5x + 7$ increases its degree by $2$, and differentiating twice decreases its degree by $2$, so restricting the mapping yields a well-defined operator $T \in \mathcal{L}(\mathcal{P}_m(\mathbb{R}))$:
>$$
>\begin{gather}
>Tp := \big((x^2 + 5x + 7)p\big)''. \tag{3}
>\end{gather}
>$$
>If $Tp = 0$, then $(x^2 + 5x + 7)p(x) = ax + b$ for some $a, b \in \mathbb{R}$. Because $x^2 + 5x + 7$ has degree $2$, a nonzero polynomial $p$ would force $(x^2 + 5x + 7)p$ to have degree at least $2$, contradicting $\deg(ax + b) \le 1$. Thus $\operatorname{null} T = \{0_{\mathcal{P}_m(\mathbb{R})}\}$, so $T$ is injective. Since $\mathcal{P}_m(\mathbb{R})$ is finite-dimensional, *Theorem: Equivalence of Invertibility, Injectivity, and Surjectivity on Equidimensional Spaces* implies that $T$ is surjective, guaranteeing a polynomial $p \in \mathcal{P}_m(\mathbb{R})$ solving step 3 for $Tp = q$.

Specializing *Theorem: Equivalence of Invertibility, Injectivity, and Surjectivity on Equidimensional Spaces* to the linear map $T \in \mathcal{L}(\mathbb{F}^n)$ associated with an $n$-by-$n$ system of scalar equations resolves the fundamental dichotomy between unique homogeneous solvability and universal inhomogeneous solvability:
$$
\begin{align}
& \textbf{Corollary: Equivalence of Unique Homogeneous Solution and Universal Solvability for Square Linear Systems} \\[5mm]
& \quad \text{Let } n \text{ be a positive integer and let } A_{j, k} \in \mathbb{F} \text{ for all } 1 \le j, k \le n. \text{ The following two statements are equivalent:} \\[3.5mm]
& \qquad \text{(a) The zero tuple } x_1 = \cdots = x_n = 0 \text{ is the unique solution in } \mathbb{F}^n \text{ to the homogeneous system} \\[3.5mm]
& \qquad \qquad \sum_{k=1}^n A_{1, k} x_k = 0, \quad \dots, \quad \sum_{k=1}^n A_{n, k} x_k = 0. \\[3.5mm]
& \qquad \text{(b) For every choice of right-hand scalars } c_1, \dots, c_n \in \mathbb{F}\text{, there exists a (necessarily unique) solution} \\[2mm]
& \qquad \quad (x_1, \dots, x_n) \in \mathbb{F}^n \text{ to the inhomogeneous system} \\[3.5mm]
& \qquad \qquad \sum_{k=1}^n A_{1, k} x_k = c_1, \quad \dots, \quad \sum_{k=1}^n A_{n, k} x_k = c_n.
\end{align}
$$
(see [[Proof of Square Linear System Solvability Equivalence]])

### One-Sided Inverses, Operator Products, Extensions, and Equivalence
In general, *Theorem: Left-Inverse and Right-Inverse Characterizations of Injectivity and Surjectivity* in [[Chapter 2 - Null Spaces and Ranges]] separates left inverses (injectivity) from right inverses (surjectivity). On finite-dimensional spaces of equal dimension, satisfying a one-sided inverse identity on one side forces the reverse identity on the other:
$$
\begin{align}
& \textbf{Proposition: Equivalence of Left and Right Inverses on Equidimensional Spaces} \\[5mm]
& \quad \text{Suppose } V \text{ and } W \text{ are finite-dimensional vector spaces with } \dim V = \dim W\text{,} \\[2mm]
& \quad S \in \mathcal{L}(V, W)\text{, and } T \in \mathcal{L}(W, V). \text{ Then:} \\[3.5mm]
& \qquad \qquad ST = I_W \iff TS = I_V.
\end{align}
$$
(see [[Proof of Equivalence of Left and Right Inverses on Equidimensional Spaces]])

As a consequence, a finite-dimensional operator product $ST$ cannot be invertible unless both individual factors are invertible, and a three-factor identity $STU = I_V$ forces the middle operator $T$ to be invertible as well:
$$
\begin{align}
& \textbf{Proposition: Invertibility of Products of Operators} \\[5mm]
& \quad \text{Suppose } V \text{ is finite-dimensional.} \\[3.5mm]
& \qquad \text{1. If } S, T \in \mathcal{L}(V)\text{, then } ST \text{ is invertible if and only if both } S \text{ and } T \text{ are invertible.} \\[2mm]
& \qquad \text{2. If } S, T, U \in \mathcal{L}(V) \text{ satisfy } STU = I_V\text{, then } T \text{ is invertible and } T^{-1} = US.
\end{align}
$$
(see [[Proof of Invertibility of Products of Operators]])

>[!warning]+ Warning: Infinite-Dimensional Breakdown of Product Invertibility and Non-Subspace Structure
>Two pitfalls accompany operator invertibility when either finite-dimensionality or linearity is pressed too far:
>1. **Failure of $STU = I$ in Infinite Dimensions:** On the infinite-dimensional sequence space $\mathbb{F}^\infty$, define the forward shift $U \in \mathcal{L}(\mathbb{F}^\infty)$ by $U(x_1, x_2, \dots) := (0, x_1, x_2, \dots)$, the backward shift $T \in \mathcal{L}(\mathbb{F}^\infty)$ by $T(x_1, x_2, \dots) := (x_2, x_3, \dots)$, and set $S := I_{\mathbb{F}^\infty}$. Then $(STU)(x_1, x_2, \dots) = T(0, x_1, x_2, \dots) = (x_1, x_2, \dots)$, so $STU = I_{\mathbb{F}^\infty}$, yet $T$ is not invertible because $(1, 0, 0, \dots) \in \operatorname{null} T$. Thus item 2 of *Proposition: Invertibility of Products of Operators* fails without finite-dimensionality.
>2. **Non-Invertible Operators Do Not Form a Subspace When $\dim V > 1$:** If $V$ is finite-dimensional with $\dim V = n > 1$ and $v_1, \dots, v_n$ is a basis of $V$, *Lemma: The Linear Map Lemma* from [[Chapter 1 - Vector Space of Linear Maps]] defines operators $T_1, T_2 \in \mathcal{L}(V)$ by $T_1 v_1 := v_1$, $T_1 v_k := 0_V$ ($k \ge 2$), and $T_2 v_1 := 0_V$, $T_2 v_k := v_k$ ($k \ge 2$). Both $T_1$ and $T_2$ have nontrivial null spaces and are non-invertible, yet their sum $T_1 + T_2 = I_V$ is invertible. Hence the set of non-invertible operators in $\mathcal{L}(V)$ is not closed under addition and fails to be a subspace of $\mathcal{L}(V)$.

Because injectivity and spanning on a finite-dimensional space $V$ merge into invertibility, *Proposition: Image Preservation of Linear Independence and Spanning Lists* in [[Chapter 2 - Null Spaces and Ranges]] sharpens into a basis-mapping criterion for invertible operators:
$$
\begin{align}
& \textbf{Proposition: Basis-Mapping Characterization of Invertible Operators} \\[5mm]
& \quad \text{Suppose } V \text{ is finite-dimensional with } \dim V = n \ge 1 \text{ and } T \in \mathcal{L}(V). \text{ The following three} \\[2mm]
& \quad \text{conditions are equivalent:} \\[3.5mm]
& \qquad \text{(a) } T \text{ is invertible.} \\[2mm]
& \qquad \text{(b) For every basis } v_1, \dots, v_n \text{ of } V\text{, the image list } Tv_1, \dots, Tv_n \text{ is a basis of } V. \\[2mm]
& \qquad \text{(c) There exists some basis } v_1, \dots, v_n \text{ of } V \text{ such that } Tv_1, \dots, Tv_n \text{ is a basis of } V.
\end{align}
$$
(see [[Proof of Basis-Mapping Characterization of Invertible Operators]])

Combining *Theorem: Extension of a Linearly Independent List to a Basis* from [[Chapter 2 - Bases]] with *Proposition: Basis-Mapping Characterization of Invertible Operators* determines precisely when a linear map defined on a subspace $U \subseteq V$ can be extended to an invertible operator on the entire space $V$:
$$
\begin{align}
& \textbf{Proposition: Invertible Extension Criterion for Injective Maps on Subspaces} \\[5mm]
& \quad \text{Suppose } V \text{ is finite-dimensional, } U \text{ is a subspace of } V\text{, and } S \in \mathcal{L}(U, V). \text{ Then there exists} \\[2mm]
& \quad \text{an invertible operator } T \in \mathcal{L}(V) \text{ such that } Tu = Su \text{ for every } u \in U \text{ if and only if } S \text{ is injective.}
\end{align}
$$
(see [[Proof of Invertible Extension Criterion for Injective Maps on Subspaces]])

Whereas *Theorem: Factorization Criteria via Null-Space and Range Inclusions* in [[Chapter 2 - Null Spaces and Ranges]] characterized one-sided factorizations $S = ET$ and $S = TE$ via subspace inclusions $\operatorname{null} T \subseteq \operatorname{null} S$ and $\operatorname{range} S \subseteq \operatorname{range} T$, upgrading the inclusions to exact equalities makes the factoring operators invertible. Moreover, two-sided equivalence $S = E_2 T E_1$ holds if and only if $S$ and $T$ share the exact same nullity (and hence, by *Theorem: The Fundamental Theorem of Linear Maps*, the exact same rank):
$$
\begin{align}
& \textbf{Theorem: Equivalence of Linear Maps under Left, Right, and Two-Sided Invertible Operators} \\[5mm]
& \quad \text{Let } S, T \in \mathcal{L}(V, W). \\[3.5mm]
& \qquad \text{1. If } W \text{ is finite-dimensional, then } \operatorname{null} S = \operatorname{null} T \text{ if and only if there exists an invertible operator} \\[2mm]
& \qquad \quad E \in \mathcal{L}(W) \text{ such that } S = ET. \\[3.5mm]
& \qquad \text{2. If } V \text{ is finite-dimensional, then } \operatorname{range} S = \operatorname{range} T \text{ if and only if there exists an invertible operator} \\[2mm]
& \qquad \quad E \in \mathcal{L}(V) \text{ such that } S = TE. \\[3.5mm]
& \qquad \text{3. If both } V \text{ and } W \text{ are finite-dimensional, then there exist invertible operators } E_1 \in \mathcal{L}(V) \text{ and} \\[2mm]
& \qquad \quad E_2 \in \mathcal{L}(W) \text{ such that } S = E_2 T E_1 \text{ if and only if } \dim \operatorname{null} S = \dim \operatorname{null} T.
\end{align}
$$
(see [[Proof of Equivalence of Linear Maps under Invertible Operators]])

---
# Isomorphic Vector Spaces and Operator Spaces

### Isomorphisms and Dimensional Classification
When an invertible linear map links two vector spaces $V$ and $W$, it functions as a structure-preserving relabeling of vectors in $V$ as vectors in $W$. Emphasizing this structural equivalence motivates the terminology of *isomorphism*:
$$
\begin{align}
& \textbf{Definition: Isomorphism and Isomorphic Vector Spaces} \\[5mm]
& \quad \text{1. An \textit{isomorphism} is an invertible linear map.} \\[2mm]
& \quad \text{2. Two vector spaces } V \text{ and } W \text{ over } \mathbb{F} \text{ are called \textit{isomorphic}, denoted } V \cong W\text{, if there exists} \\[2mm]
& \qquad \text{an isomorphism } T \in \mathcal{L}(V, W) \text{ from } V \text{ onto } W.
\end{align}
$$

>[!danger]+ Intuition: Isomorphism as Linear Relabeling
>The terms "isomorphism" and "invertible linear map" refer to the identical mathematical object. One writes "invertible linear map" when emphasizing solving $Tv = w$ or reversing an operation, and "isomorphism" when emphasizing that $V$ and $W$ are indistinguishable as vector spaces over $\mathbb{F}$, differing only in how their elements are named.

For finite-dimensional vector spaces, a single nonnegative integer—the dimension defined in [[Chapter 3 - Dimension]]—completely classifies vector spaces up to isomorphism:
$$
\begin{gather}
\textbf{Theorem: Dimensional Classification of Finite-Dimensional Vector Spaces up to Isomorphism} \\[5mm]
\text{Two finite-dimensional vector spaces over } \mathbb{F} \text{ are isomorphic if and only if they have the same dimension.}
\end{gather}
$$
(see [[Proof of Dimensional Classification of Finite-Dimensional Vector Spaces]])

In particular, every $n$-dimensional vector space $V$ over $\mathbb{F}$ is isomorphic to $\mathbb{F}^n$; for example, for every nonnegative integer $m$, the polynomial space $\mathcal{P}_m(\mathbb{F})$ has dimension $m + 1$ and satisfies $\mathcal{P}_m(\mathbb{F}) \cong \mathbb{F}^{m+1}$.

>[!info]+ Remark: Non-Canonical Isomorphisms and the Role of Abstract Vector Spaces
>Although *Theorem: Dimensional Classification of Finite-Dimensional Vector Spaces up to Isomorphism* guarantees that every $n$-dimensional vector space $V$ over $\mathbb{F}$ satisfies $V \cong \mathbb{F}^n$, that isomorphism is *non-canonical* (basis-dependent): constructing an explicit map $V \to \mathbb{F}^n$ requires choosing an arbitrary basis $v_1, \dots, v_n$ of $V$, and different basis choices yield different isomorphisms.
>
>Moreover, investigating $\mathbb{F}^n$ immediately generates auxiliary vector spaces such as $\operatorname{null} T$, $\operatorname{range} T$, subspaces of polynomials, and spaces of linear maps $\mathcal{L}(V, W)$. Forcing these naturally occurring spaces into coordinates of $\mathbb{F}^m$ via an arbitrary basis obscures intrinsic properties—such as polynomial degree or operator composition—whereas working directly in the abstract space preserves its natural structure.

When $T \in \mathcal{L}(V, W)$ is surjective from a finite-dimensional space $V$ onto $W$ without necessarily being injective, restricting $T$ to a complementary subspace $U \subseteq V$ of $\operatorname{null} T$ carves out a subspace inside $V$ that is isomorphic to $W$:
$$
\begin{align}
& \textbf{Proposition: Isomorphic Section of a Surjective Linear Map} \\[5mm]
& \quad \text{Suppose } V \text{ is finite-dimensional and } T \in \mathcal{L}(V, W) \text{ is surjective. Then there exists a subspace} \\[2mm]
& \quad U \subseteq V \text{ such that the restriction } T|_U \in \mathcal{L}(U, W)\text{, defined by } T|_U(u) := Tu \text{ for all } u \in U\text{,} \\[2mm]
& \quad \text{is an isomorphism from } U \text{ onto } W.
\end{align}
$$
(see [[Proof of Isomorphic Section of a Surjective Linear Map]])

### Matrix Isomorphism and Dimensions of Linear-Map Subspaces
Once bases $v_1, \dots, v_n$ of $V$ and $w_1, \dots, w_m$ of $W$ are fixed, *Proposition: Linearity of Matrix Representation* in [[Chapter 3 - Matrices]] showed that the matrix assignment $T \mapsto \mathcal{M}(T)$ is a linear map from $\mathcal{L}(V, W)$ to the matrix space $\mathbb{F}^{m, n}$. Combining *Lemma: The Linear Map Lemma* with *Theorem: Unique Representation Criterion for a Basis* demonstrates that $\mathcal{M}$ is both injective and surjective, establishing an isomorphism between operator space and matrix space:
$$
\begin{align}
& \textbf{Theorem: Matrix-Representation Isomorphism between } \mathcal{L}(V, W) \textbf{ and } \mathbb{F}^{m, n} \\[5mm]
& \quad \text{Suppose } v_1, \dots, v_n \text{ is a basis of } V \text{ and } w_1, \dots, w_m \text{ is a basis of } W \text{ (with } m, n \ge 1\text{).} \\[2mm]
& \quad \text{Then the matrix-representation map } \mathcal{M} : \mathcal{L}(V, W) \to \mathbb{F}^{m, n} \text{ defined with respect to these bases} \\[2mm]
& \quad \text{is an isomorphism between } \mathcal{L}(V, W) \text{ and } \mathbb{F}^{m, n}.
\end{align}
$$
(see [[Proof of Matrix-Representation Isomorphism]])

Combining *Theorem: Matrix-Representation Isomorphism between $\mathcal{L}(V, W)$ and $\mathbb{F}^{m, n}$* with *Theorem: Dimensional Classification of Finite-Dimensional Vector Spaces up to Isomorphism* and *Proposition: Vector Space Structure and Dimension of $\mathbb{F}^{m, n}$* from [[Chapter 3 - Matrices]] yields the exact dimension of $\mathcal{L}(V, W)$ (extending directly to the degenerate zero-space cases $\dim V = 0$ or $\dim W = 0$, where $\mathcal{L}(V, W) = \{0_{\mathcal{L}(V, W)}\}$):
$$
\begin{align}
& \textbf{Corollary: Dimension of the Space of Linear Maps} \\[5mm]
& \quad \text{Suppose } V \text{ and } W \text{ are finite-dimensional vector spaces over } \mathbb{F}. \text{ Then } \mathcal{L}(V, W) \text{ is finite-dimensional and} \\[3.5mm]
& \qquad \qquad \dim \mathcal{L}(V, W) = (\dim V)(\dim W).
\end{align}
$$
(see [[Proof of Dimension of the Space of Linear Maps]])

Whereas *Theorem: Dimensional Classification of Finite-Dimensional Vector Spaces up to Isomorphism* produces basis-dependent isomorphisms, the correspondence between an arbitrary vector space $V$ and the space of linear maps $\mathcal{L}(\mathbb{F}, V)$ from the scalar field $\mathbb{F}$ into $V$ is *canonical*—requiring no choice of basis and holding in infinite dimensions as well:
$$
\begin{align}
& \textbf{Proposition: Canonical Isomorphism between } V \textbf{ and } \mathcal{L}(\mathbb{F}, V) \\[5mm]
& \quad \text{For every vector space } V \text{ over } \mathbb{F}\text{, the spaces } V \text{ and } \mathcal{L}(\mathbb{F}, V) \text{ are canonically isomorphic via the} \\[2mm]
& \quad \text{isomorphism } \Psi \in \mathcal{L}(V, \mathcal{L}(\mathbb{F}, V)) \text{ defined for } v \in V \text{ and } \lambda \in \mathbb{F} \text{ by } \big(\Psi(v)\big)(\lambda) := \lambda v\text{,} \\[2mm]
& \quad \text{with inverse } \Psi^{-1}(T) = T(1) \text{ for } T \in \mathcal{L}(\mathbb{F}, V).
\end{align}
$$
(see [[Proof of Canonical Isomorphism between a Vector Space and Linear Maps from the Scalar Field]])

Applying *Theorem: The Fundamental Theorem of Linear Maps* and *Corollary: Dimension of the Space of Linear Maps* to the restriction map $\Phi : \mathcal{L}(V, W) \to \mathcal{L}(U, W)$ given by $\Phi(T) := T|_U$ computes the exact dimension of the subspace of linear maps that annihilate a prescribed subspace $U \subseteq V$:
$$
\begin{align}
& \textbf{Proposition: Dimension of the Subspace of Linear Maps Vanishing on a Subspace} \\[5mm]
& \quad \text{Suppose } V \text{ and } W \text{ are finite-dimensional vector spaces over } \mathbb{F} \text{ and } U \text{ is a subspace of } V. \\[2mm]
& \quad \text{Define} \\[3.5mm]
& \qquad \qquad \mathcal{E} := \{T \in \mathcal{L}(V, W) : U \subseteq \operatorname{null} T\}. \\[3.5mm]
& \quad \text{Then } \mathcal{E} \text{ is a subspace of } \mathcal{L}(V, W) \text{ with dimension} \\[3.5mm]
& \qquad \qquad \dim \mathcal{E} = (\dim V - \dim U)(\dim W).
\end{align}
$$
(see [[Proof of Dimension of Linear Maps Vanishing on a Subspace]])

Similarly, analyzing left-multiplication by a fixed operator $S \in \mathcal{L}(V)$ as a higher-order linear operator acting on $\mathcal{L}(V)$ itself expresses its nullity and rank directly as multiples of $\dim V$:
$$
\begin{align}
& \textbf{Proposition: Nullity and Rank of the Left-Multiplication Operator on } \mathcal{L}(V) \\[5mm]
& \quad \text{Suppose } V \text{ is finite-dimensional and } S \in \mathcal{L}(V). \text{ Define } \mathcal{A} \in \mathcal{L}(\mathcal{L}(V)) \text{ by } \mathcal{A}(T) := ST \\[2mm]
& \quad \text{for every } T \in \mathcal{L}(V). \text{ Then:} \\[3.5mm]
& \qquad \text{1. } \dim \operatorname{null} \mathcal{A} = (\dim V)(\dim \operatorname{null} S). \\[2mm]
& \qquad \text{2. } \dim \operatorname{range} \mathcal{A} = (\dim V)(\dim \operatorname{range} S).
\end{align}
$$
(see [[Proof of Nullity and Rank of Left-Multiplication on Operator Spaces]])

---
# Coordinate Matrices and Matrix Multiplication Action

### Coordinate Matrices of Vectors and Matrix-Multiplication Action
To translate the application $Tv$ of an abstract linear map $T \in \mathcal{L}(V, W)$ into matrix multiplication, one encodes individual vectors as column matrices with respect to a chosen basis:
$$
\begin{align}
& \textbf{Definition: Coordinate Matrix of a Vector} \\[5mm]
& \quad \text{Suppose } v \in V \text{ and } v_1, \dots, v_n \text{ is a basis of } V. \text{ The \textit{coordinate matrix} (or \textit{matrix}) of } v \\[2mm]
& \quad \text{with respect to this basis is the } n\text{-by-}1 \text{ matrix} \\[3.5mm]
& \qquad \qquad \mathcal{M}(v) := \begin{pmatrix} b_1 \\ \vdots \\ b_n \end{pmatrix} \in \mathbb{F}^{n, 1}, \\[3.5mm]
& \quad \text{where } b_1, \dots, b_n \in \mathbb{F} \text{ are the unique scalars such that } v = b_1 v_1 + \cdots + b_n v_n.
\end{align}
$$
Just as with $\mathcal{M}(T)$, the coordinate matrix $\mathcal{M}(v)$ depends on the chosen basis $v_1, \dots, v_n$ of $V$, which is suppressed from the notation whenever clear from context. Once a basis $v_1, \dots, v_n$ is fixed, the assignment $v \mapsto \mathcal{M}(v)$ is an isomorphism from $V$ onto the column space $\mathbb{F}^{n, 1}$.

>[!example]- Example: Coordinate Matrices in Polynomial and Coordinate Spaces
>1. **Polynomial Space $\mathcal{P}_4(\mathbb{R})$:** With respect to the standard monomial basis $1, x, x^2, x^3, x^4$ of $\mathcal{P}_4(\mathbb{R})$, the polynomial $p(x) := 2 - 7x + 5x^3 + x^4$ has coordinate matrix:
>$$
>\begin{gather}
>\mathcal{M}(p) = \begin{pmatrix} 2 \\ -7 \\ 0 \\ 5 \\ 1 \end{pmatrix} \in \mathbb{R}^{5, 1}. \tag{4}
>\end{gather}
>$$
>2. **Coordinate Space $\mathbb{F}^n$:** With respect to the standard basis $e_1, \dots, e_n$ of $\mathbb{F}^n$, the coordinate matrix of a tuple $x = (x_1, \dots, x_n) \in \mathbb{F}^n$ simply arranges its coordinates vertically into an $n$-by-$1$ column matrix:
>$$
>\begin{gather}
>\mathcal{M}(x) = \begin{pmatrix} x_1 \\ \vdots \\ x_n \end{pmatrix} \in \mathbb{F}^{n, 1}. \tag{5}
>\end{gather}
>$$

Using the column-slice notation $A_{\cdot, k}$ from *Definition: Row and Column Slices of a Matrix* in [[Chapter 3 - Matrices]], the $k$-th column of $\mathcal{M}(T)$ is precisely the coordinate matrix of $T v_k$ with respect to the codomain basis $w_1, \dots, w_m$:
$$
\begin{align}
& \textbf{Proposition: Columns of } \mathcal{M}(T) \textbf{ as Coordinate Matrices of Basis Images} \\[5mm]
& \quad \text{Suppose } T \in \mathcal{L}(V, W)\text{, } v_1, \dots, v_n \text{ is a basis of } V\text{, and } w_1, \dots, w_m \text{ is a basis of } W. \\[2mm]
& \quad \text{Then for each } k \in \{1, \dots, n\}\text{, the } k\text{-th column of } \mathcal{M}(T) \text{ equals the coordinate matrix of } Tv_k \\[2mm]
& \quad \text{with respect to } w_1, \dots, w_m\text{:} \\[3.5mm]
& \qquad \qquad \mathcal{M}(T)_{\cdot, k} = \mathcal{M}(Tv_k).
\end{align}
$$
(see [[Proof of Columns of Matrix of a Linear Map as Basis Image Coordinates]])

Combining *Proposition: Columns of $\mathcal{M}(T)$ as Coordinate Matrices of Basis Images* with *Proposition: Matrix-Vector Products as Linear Combinations of Columns and Rows* from [[Chapter 3 - Matrices]] establishes the fundamental bridge between abstract operator evaluation and matrix multiplication:
$$
\begin{align}
& \textbf{Theorem: Action of a Linear Map via Matrix Multiplication} \\[5mm]
& \quad \text{Suppose } T \in \mathcal{L}(V, W)\text{, } v \in V\text{, } v_1, \dots, v_n \text{ is a basis of } V\text{, and } w_1, \dots, w_m \text{ is a basis of } W. \\[2mm]
& \quad \text{Then:} \\[3.5mm]
& \qquad \qquad \mathcal{M}(Tv) = \mathcal{M}(T)\mathcal{M}(v).
\end{align}
$$
(see [[Proof of Action of a Linear Map via Matrix Multiplication]])

```easy-tikz
title $\text{Commutative Diagram for } \mathcal{M}(Tv) = \mathcal{M}(T)\mathcal{M}(v)$
xlabel $x_1$
ylabel $x_2$
show x from 0.0 to 11.4 and y from 0.0 to 6.8
axes on the edges
equal scale
size 12 x 8
draw an arrow from (3.1, 5.2) to (8.2, 5.2) in teal, very thick
draw an arrow from (2.2, 4.4) to (2.2, 2.0) in orange, very thick
draw an arrow from (9.2, 4.4) to (9.2, 2.0) in orange, very thick
draw an arrow from (3.4, 1.3) to (7.9, 1.3) in green, very thick
draw a segment from (4.2, 3.2) to (7.2, 3.2) in red, dashed
mark (2.2, 5.2), in teal, large
mark (9.2, 5.2), in teal, large
mark (2.2, 1.3), in green, large
mark (9.2, 1.3), in green, large
write "$V$" at (1.8, 5.2) in teal, left
write "$v \\in V$" at (2.2, 5.65) in black, above
write "$W$" at (9.6, 5.2) in teal, right
write "$Tv \\in W$" at (9.2, 5.65) in black, above
write "$T$" at (5.65, 5.45) in teal, above
write "$\\mathcal{M}$" at (1.95, 3.2) in orange, left
write "$\\mathcal{M}$" at (9.45, 3.2) in orange, right
write "$\\mathbb{F}^{n, 1}$" at (1.75, 1.3) in green, left
write "$\\mathcal{M}(v)$" at (2.2, 0.85) in black, below
write "$\\mathbb{F}^{m, 1}$" at (9.65, 1.3) in green, right
write "$\\mathcal{M}(Tv) = \\mathcal{M}(T)\\mathcal{M}(v)$" at (9.2, 0.85) in black, below
write "$\\text{multiply by } \\mathcal{M}(T)$" at (5.65, 1.05) in green, below
write "$\\text{commutes}$" at (5.7, 3.45) in red, above
```

>[!danger]+ Intuition: Abstract Linear Maps as Matrix Multiplications After Relabeling
>The commutative diagram above shows that once bases are chosen, every finite-dimensional linear map $T \in \mathcal{L}(V, W)$ behaves identically to left-multiplication by $\mathcal{M}(T)$ on column vectors. Passing from $V$ to $\mathbb{F}^{n, 1}$ via the coordinate isomorphism $\mathcal{M}$, multiplying on the left by $\mathcal{M}(T)$, and decoding back into $W$ produces the exact same vector $Tv \in W$ as evaluating $T$ directly.

Applying *Theorem: Action of a Linear Map via Matrix Multiplication* with the standard bases on the column spaces $\mathbb{F}^{n, 1}$ and $\mathbb{F}^{m, 1}$ shows conversely that every linear map from $\mathbb{F}^{n, 1}$ to $\mathbb{F}^{m, 1}$ is given by left-multiplication by a matrix:
$$
\begin{align}
& \textbf{Proposition: Matrix-Multiplication Representation of Linear Maps on Column Spaces} \\[5mm]
& \quad \text{Suppose } m \text{ and } n \text{ are positive integers and } T \in \mathcal{L}(\mathbb{F}^{n, 1}, \mathbb{F}^{m, 1}). \text{ Then there exists} \\[2mm]
& \quad \text{a unique matrix } A \in \mathbb{F}^{m, n} \text{ such that} \\[3.5mm]
& \qquad \qquad Tx = Ax \qquad \text{for every } x \in \mathbb{F}^{n, 1}.
\end{align}
$$
(see [[Proof of Matrix-Multiplication Representation of Linear Maps on Column Spaces]])

Because the coordinate-matrix map $w \mapsto \mathcal{M}(w)$ restricts to an isomorphism from $\operatorname{range} T = \operatorname{span}(Tv_1, \dots, Tv_n)$ onto the column span $\operatorname{span}(\mathcal{M}(T)_{\cdot, 1}, \dots, \mathcal{M}(T)_{\cdot, n})$ inside $\mathbb{F}^{m, 1}$, the coordinate-free dimension of $\operatorname{range} T$ matches the matrix rank defined in [[Chapter 3 - Matrices]] regardless of which bases are chosen:
$$
\begin{align}
& \textbf{Theorem: Equality of Range Dimension and Matrix Rank} \\[5mm]
& \quad \text{Suppose } V \text{ and } W \text{ are finite-dimensional vector spaces with } \dim V \ge 1 \text{ and } \dim W \ge 1\text{,} \\[2mm]
& \quad \text{and let } T \in \mathcal{L}(V, W). \text{ Then for every choice of bases of } V \text{ and } W\text{,} \\[3.5mm]
& \qquad \qquad \dim \operatorname{range} T = \operatorname{rank} \mathcal{M}(T) = \text{the column rank of } \mathcal{M}(T).
\end{align}
$$
(see [[Proof of Equality of Range Dimension and Matrix Rank]])

---
# Invertible Matrices and Change of Basis

### Identity Matrix, Invertible Square Matrices, and Change-of-Basis Matrices
When $T \in \mathcal{L}(V)$ maps a finite-dimensional space $V$ to itself, one ordinarily selects the same basis $v_1, \dots, v_n$ for both the domain and the codomain. Writing the basis only once defines the shorthand:
$$
\begin{gather}
\mathcal{M}\big(T, (v_1, \dots, v_n)\big) := \mathcal{M}\big(T, (v_1, \dots, v_n), (v_1, \dots, v_n)\big). \tag{6}
\end{gather}
$$
With respect to any basis $(v_1, \dots, v_n)$ of $V$, the matrix $\mathcal{M}(I_V, (v_1, \dots, v_n))$ has $1$ on the main diagonal and $0$ elsewhere, motivating the definitions of the identity matrix and invertible square matrices:
$$
\begin{align}
& \textbf{Definition: Identity Matrix and Invertible Square Matrix} \\[5mm]
& \quad \text{Let } n \text{ be a positive integer.} \\[3.5mm]
& \qquad \text{1. The } n\text{-by-}n \text{ \textit{identity matrix}}, \text{ denoted } I_n \text{ (or } I \text{ when its size is clear from context), is the matrix} \\[3.5mm]
& \qquad \qquad I_n := \begin{pmatrix} 1 & & 0 \\ & \ddots & \\ 0 & & 1 \end{pmatrix} \in \mathbb{F}^{n, n} \\[3.5mm]
& \qquad \quad \text{whose diagonal entries } (I_n)_{j, j} \text{ equal } 1 \text{ and whose off-diagonal entries } (I_n)_{j, k} \text{ (} j \neq k \text{) equal } 0. \\[3.5mm]
& \qquad \text{2. A square matrix } A \in \mathbb{F}^{n, n} \text{ is called \textit{invertible} (or \textit{nonsingular}) if there exists a square matrix} \\[2mm]
& \qquad \quad B \in \mathbb{F}^{n, n} \text{ such that } AB = BA = I_n\text{; otherwise } A \text{ is called \textit{non-invertible} (or \textit{singular}).} \\[3.5mm]
& \qquad \text{3. When } A \in \mathbb{F}^{n, n} \text{ is invertible, its unique inverse is denoted by } A^{-1} \in \mathbb{F}^{n, n}.
\end{align}
$$
Notice that for every square matrix $A \in \mathbb{F}^{n, n}$, direct multiplication yields $A I_n = I_n A = A$, and with respect to any basis $(v_1, \dots, v_n)$ of an $n$-dimensional space $V$, $\mathcal{M}(I_V, (v_1, \dots, v_n)) = I_n$.

Mirroring *Proposition: Uniqueness and Algebraic Laws of Operator Inverses* and *Proposition: Equivalence of Left and Right Inverses on Equidimensional Spaces* via *Theorem: Matrix of a Product of Linear Maps* in [[Chapter 3 - Matrices]] yields the algebraic laws of matrix inverses, the equivalence between operator invertibility and matrix invertibility, and one-sided invertibility for square matrices:
$$
\begin{align}
& \textbf{Proposition: Algebraic Laws and One-Sided Invertibility of Square Matrices} \\[5mm]
& \quad \text{1. \textit{Uniqueness:}} \text{ Every invertible matrix } A \in \mathbb{F}^{n, n} \text{ has a unique inverse } A^{-1} \in \mathbb{F}^{n, n}. \\[2mm]
& \quad \text{2. \textit{Involution:}} \text{ If } A \in \mathbb{F}^{n, n} \text{ is invertible, then } A^{-1} \text{ is invertible and } (A^{-1})^{-1} = A. \\[2mm]
& \quad \text{3. \textit{Order Reversal on Products:}} \text{ If } A, C \in \mathbb{F}^{n, n} \text{ are invertible, then } AC \text{ is invertible and } (AC)^{-1} = C^{-1} A^{-1}. \\[3.5mm]
& \quad \text{4. \textit{Operator–Matrix Invertibility Correspondence:}} \text{ If } V \text{ is finite-dimensional with basis } v_1, \dots, v_n \\[2mm]
& \qquad \text{and } T \in \mathcal{L}(V)\text{, then } \mathcal{M}\big(T, (v_1, \dots, v_n)\big) \text{ is invertible if and only if } T \text{ is invertible.} \\[3.5mm]
& \quad \text{5. \textit{One-Sided Invertibility:}} \text{ If } A, B \in \mathbb{F}^{n, n} \text{ satisfy } AB = I_n\text{, then } BA = I_n \text{ (so both } A \text{ and } B \text{ are invertible} \\[2mm]
& \qquad \text{with } B = A^{-1}\text{).}
\end{align}
$$
(see [[Proof of Algebraic Laws and One-Sided Invertibility of Square Matrices]])

Consider next the matrix of the identity operator $I_V \in \mathcal{L}(V)$ with respect to *two different bases* $u_1, \dots, u_n$ and $v_1, \dots, v_n$ of $V$. By *Definition: Matrix of a Linear Map* in [[Chapter 3 - Matrices]], the $k$-th column of $\mathcal{M}(I_V, (u_1, \dots, u_n), (v_1, \dots, v_n))$ consists of the scalars expressing $I_V u_k = u_k$ as a linear combination of $v_1, \dots, v_n$. Applying *Theorem: Matrix of a Product of Linear Maps* to $I_V \circ I_V = I_V$ across the two bases shows that reversing the bases inverts the change-of-basis matrix:
$$
\begin{align}
& \textbf{Proposition: Invertibility of Change-of-Basis Matrices} \\[5mm]
& \quad \text{Suppose } u_1, \dots, u_n \text{ and } v_1, \dots, v_n \text{ are bases of } V \text{ (with } n \ge 1\text{). Then the change-of-basis matrices} \\[3.5mm]
& \qquad \qquad \mathcal{M}\big(I_V, (u_1, \dots, u_n), (v_1, \dots, v_n)\big) \qquad \text{and} \qquad \mathcal{M}\big(I_V, (v_1, \dots, v_n), (u_1, \dots, u_n)\big) \\[3.5mm]
& \quad \text{are both invertible, and each is the inverse of the other:} \\[3.5mm]
& \qquad \qquad \Big(\mathcal{M}\big(I_V, (u_1, \dots, u_n), (v_1, \dots, v_n)\big)\Big)^{-1} = \mathcal{M}\big(I_V, (v_1, \dots, v_n), (u_1, \dots, u_n)\big).
\end{align}
$$
(see [[Proof of Invertibility of Change-of-Basis Matrices]])

>[!example]- Example: Change-of-Basis Matrices on $\mathbb{F}^2$
>Consider the two bases $\big((4, 2), (5, 3)\big)$ and $\big((1, 0), (0, 1)\big)$ of $\mathbb{F}^2$. Because $I_{\mathbb{F}^2}(4, 2) = 4(1, 0) + 2(0, 1)$ and $I_{\mathbb{F}^2}(5, 3) = 5(1, 0) + 3(0, 1)$:
>$$
>\begin{gather}
>\mathcal{M}\big(I_{\mathbb{F}^2}, ((4, 2), (5, 3)), ((1, 0), (0, 1))\big) = \begin{pmatrix} 4 & 5 \\ 2 & 3 \end{pmatrix}. \tag{7}
>\end{gather}
>$$
>Multiplying step 7 on the left or right by $\begin{pmatrix} \frac{3}{2} & -\frac{5}{2} \\ -1 & 2 \end{pmatrix}$ yields $I_2$:
>$$
>\begin{gather}
>\begin{pmatrix} 4 & 5 \\ 2 & 3 \end{pmatrix} \begin{pmatrix} \frac{3}{2} & -\frac{5}{2} \\ -1 & 2 \end{pmatrix} = \begin{pmatrix} 6 - 5 & -10 + 10 \\ 3 - 3 & -5 + 6 \end{pmatrix} = \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}. \tag{8}
>\end{gather}
>$$
>By item 5 of *Proposition: Algebraic Laws and One-Sided Invertibility of Square Matrices* and *Proposition: Invertibility of Change-of-Basis Matrices*, step 8 yields the reversed change-of-basis matrix directly:
>$$
>\begin{gather}
>\mathcal{M}\big(I_{\mathbb{F}^2}, ((1, 0), (0, 1)), ((4, 2), (5, 3))\big) = \begin{pmatrix} \frac{3}{2} & -\frac{5}{2} \\ -1 & 2 \end{pmatrix}. \tag{9}
>\end{gather}
>$$
>One verifies step 9 directly by checking $(1, 0) = \frac{3}{2}(4, 2) - 1(5, 3)$ and $(0, 1) = -\frac{5}{2}(4, 2) + 2(5, 3)$.

### Change-of-Basis Formula, Matrix Similarity, and Basis Invariance
Using *Theorem: Matrix of a Product of Linear Maps* to factor $T = I_V \circ T \circ I_V$ across two bases $(u_1, \dots, u_n)$ and $(v_1, \dots, v_n)$ of $V$ relates the two matrix representations of $T$ by conjugation with the change-of-basis matrix:
$$
\begin{align}
& \textbf{Theorem: Change-of-Basis Formula} \\[5mm]
& \quad \text{Suppose } T \in \mathcal{L}(V)\text{, and let } u_1, \dots, u_n \text{ and } v_1, \dots, v_n \text{ be bases of } V \text{ (with } n \ge 1\text{). Let} \\[3.5mm]
& \qquad \qquad A := \mathcal{M}\big(T, (u_1, \dots, u_n)\big), \qquad B := \mathcal{M}\big(T, (v_1, \dots, v_n)\big), \\[2mm]
& \qquad \qquad C := \mathcal{M}\big(I_V, (u_1, \dots, u_n), (v_1, \dots, v_n)\big). \\[3.5mm]
& \quad \text{Then:} \\[3.5mm]
& \qquad \qquad A = C^{-1} B C.
\end{align}
$$
(see [[Proof of the Change-of-Basis Formula]])

```easy-tikz
title $\text{Commutative Change-of-Basis Diagram for } A = C^{-1}BC$
xlabel $x_1$
ylabel $x_2$
show x from 0.0 to 12.0 and y from 0.0 to 7.0
axes on the edges
equal scale
size 12 x 8
draw an arrow from (3.5, 5.4) to (8.5, 5.4) in teal, very thick
draw an arrow from (2.1, 4.6) to (2.1, 2.0) in orange, very thick
draw an arrow from (3.5, 1.2) to (8.5, 1.2) in green, very thick
draw an arrow from (9.9, 2.0) to (9.9, 4.6) in red, very thick
draw a segment from (4.2, 3.3) to (7.8, 3.3) in purple, dashed
mark (2.1, 5.4), in teal, large
mark (9.9, 5.4), in teal, large
mark (2.1, 1.2), in green, large
mark (9.9, 1.2), in green, large
write "$\\mathbb{F}^{n,1}$" at (2.1, 5.4) in teal, left
write "$\\text{basis } (u_1, \\dots, u_n)$" at (2.1, 5.95) in black, above
write "$\\mathbb{F}^{n,1}$" at (9.9, 5.4) in teal, right
write "$\\text{basis } (u_1, \\dots, u_n)$" at (9.9, 5.95) in black, above
write "$A = \\mathcal{M}(T, (u_1, \\dots, u_n))$" at (6.0, 5.65) in teal, above
write "$C$" at (1.8, 3.3) in orange, left
write "$C^{-1}$" at (10.2, 3.3) in red, right
write "$\\mathbb{F}^{n,1}$" at (2.1, 1.2) in green, left
write "$\\text{basis } (v_1, \\dots, v_n)$" at (2.1, 0.65) in black, below
write "$\\mathbb{F}^{n,1}$" at (9.9, 1.2) in green, right
write "$\\text{basis } (v_1, \\dots, v_n)$" at (9.9, 0.65) in black, below
write "$B = \\mathcal{M}(T, (v_1, \\dots, v_n))$" at (6.0, 0.95) in green, below
write "$A = C^{-1}BC$" at (6.0, 3.55) in purple, above
```

>[!info]+ Remark: Matrix Similarity as an Equivalence Relation on $\mathbb{F}^{n, n}$
>Two square matrices $A, B \in \mathbb{F}^{n, n}$ are called *similar*, written $A \sim B$, if there exists an invertible matrix $C \in \mathbb{F}^{n, n}$ such that $A = C^{-1} B C$. Verifying the three properties of *Definition: Equivalence Relation* in [[Chapter 3 - Cartesian Products and Relations]] shows that $\sim$ is an equivalence relation on $\mathbb{F}^{n, n}$:
>1. **Reflexivity:** Taking $C = I_n$ gives $A = I_n^{-1} A I_n$, so $A \sim A$.
>2. **Symmetry:** If $A = C^{-1} B C$, then multiplying on the left by $C$ and on the right by $C^{-1}$ yields $B = C A C^{-1} = (C^{-1})^{-1} A (C^{-1})$, so $B \sim A$.
>3. **Transitivity:** If $A = C_1^{-1} B C_1$ and $B = C_2^{-1} D C_2$, then $A = C_1^{-1} C_2^{-1} D C_2 C_1 = (C_2 C_1)^{-1} D (C_2 C_1)$ by item 3 of *Proposition: Algebraic Laws and One-Sided Invertibility of Square Matrices*, so $A \sim D$.
>
>By *Theorem: Change-of-Basis Formula*, two square matrices $A, B \in \mathbb{F}^{n, n}$ are similar if and only if they represent the exact same linear operator $T \in \mathcal{L}(V)$ with respect to possibly different bases of an $n$-dimensional space $V$.

When an operator $T \in \mathcal{L}(V)$ is invertible and a single basis $(v_1, \dots, v_n)$ of $V$ is fixed, passing to matrices converts the operator inverse $T^{-1}$ directly into the matrix inverse of $\mathcal{M}(T)$:
$$
\begin{align}
& \textbf{Proposition: Matrix of an Inverse Operator} \\[5mm]
& \quad \text{Suppose } V \text{ is finite-dimensional with basis } v_1, \dots, v_n \text{ (} n \ge 1 \text{) and } T \in \mathcal{L}(V) \text{ is invertible.} \\[2mm]
& \quad \text{Then with respect to the basis } v_1, \dots, v_n\text{,} \\[3.5mm]
& \qquad \qquad \mathcal{M}(T^{-1}) = \big(\mathcal{M}(T)\big)^{-1}.
\end{align}
$$
(see [[Proof of Matrix of an Inverse Operator]])

Finally, *Theorem: Change-of-Basis Formula* together with *Theorem: Center of the Operator Algebra $\mathcal{L}(V)$* in [[Chapter 1 - Vector Space of Linear Maps]] shows that scalar multiples of the identity operator are the *only* operators whose matrix representation remains completely invariant across every choice of basis of $V$:
$$
\begin{align}
& \textbf{Proposition: Basis-Invariance Characterization of Scalar Operators} \\[5mm]
& \quad \text{Suppose } V \text{ is finite-dimensional with } \dim V = n \ge 1 \text{ and } T \in \mathcal{L}(V). \text{ Then the matrix} \\[2mm]
& \quad \mathcal{M}\big(T, (u_1, \dots, u_n)\big) \text{ is identical for every basis } u_1, \dots, u_n \text{ of } V \text{ if and only if there exists} \\[2mm]
& \quad \lambda \in \mathbb{F} \text{ such that } T = \lambda I_V.
\end{align}
$$
(see [[Proof of Basis-Invariance Characterization of Scalar Operators]])

---
# Applications of Invertibility and Isomorphisms

>[!example]- Example: Change-of-Basis Transformation of a Planar Strain-Rate Operator (Solid Mechanics)
>
>**Premise:**
>In linearized continuum mechanics of a fiber-reinforced composite sheet, the planar velocity-gradient (strain-rate) operator $T \in \mathcal{L}(\mathbb{R}^2)$ maps velocity vectors $w \in \mathbb{R}^2$ (in $\text{m}\cdot\text{s}^{-1}$) to strain-rate vectors $Tw \in \mathbb{R}^2$. Let $(v_1, v_2) := \big((1, 0),\, (0, 1)\big)$ denote the standard global laboratory axes of $\mathbb{R}^2$, and let $(u_1, u_2) := \big((2, 1),\, (1, 1)\big)$ denote the oblique material fiber axes embedded in the composite sheet. With respect to the global laboratory basis $(v_1, v_2)$, optical velocimetry determines the matrix of $T$ to be:
>$$
>\begin{gather}
>B := \mathcal{M}\big(T, (v_1, v_2)\big) = \begin{pmatrix} 3 & 2 \\ -1 & 4 \end{pmatrix} \in \mathbb{R}^{2, 2}. \tag{10}
>\end{gather}
>$$
>
>**Problem Statement:**
>1. Verify that $(u_1, u_2)$ is a basis of $\mathbb{R}^2$, compute the change-of-basis matrix $C := \mathcal{M}\big(I_{\mathbb{R}^2}, (u_1, u_2), (v_1, v_2)\big)$, and determine $C^{-1}$ via *Proposition: Invertibility of Change-of-Basis Matrices*.
>2. Apply *Theorem: Change-of-Basis Formula* to transform the global strain-rate matrix $B$ in step 10 into the material fiber-axis matrix $A := \mathcal{M}\big(T, (u_1, u_2)\big) = C^{-1} B C$, and verify the result directly by evaluating $T u_1$ and $T u_2$.
>3. For a fiber-aligned velocity field $w = 3 u_1 - u_2$, compute the coordinate matrix $\mathcal{M}(Tw)$ in the fiber basis $(u_1, u_2)$ using *Theorem: Action of a Linear Map via Matrix Multiplication* and confirm consistency with global laboratory coordinates.
>
>**Solution:**
>
>**Step 1: Basis Verification and Change-of-Basis Matrices $C$ and $C^{-1}$:**
>Suppose $c_1 u_1 + c_2 u_2 = (0, 0)$. Substituting $u_1 = (2, 1)$ and $u_2 = (1, 1)$ gives $(2c_1 + c_2,\, c_1 + c_2) = (0, 0)$, whence subtracting the second component from the first forces $c_1 = 0$, and then $c_2 = 0$. Because $\dim \mathbb{R}^2 = 2$, *Theorem: Linearly Independent List of Full Dimension Is a Basis* in [[Chapter 3 - Dimension]] certifies that $(u_1, u_2)$ is a basis of $\mathbb{R}^2$.
>
>Because $I_{\mathbb{R}^2} u_1 = 2v_1 + 1v_2$ and $I_{\mathbb{R}^2} u_2 = 1v_1 + 1v_2$, *Definition: Matrix of a Linear Map* in [[Chapter 3 - Matrices]] gives:
>$$
>\begin{gather}
>C = \mathcal{M}\big(I_{\mathbb{R}^2}, (u_1, u_2), (v_1, v_2)\big) = \begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix}. \tag{11}
>\end{gather}
>$$
>Expressing the global basis vectors in $(u_1, u_2)$ yields $v_1 = (1, 0) = 1u_1 - 1u_2$ and $v_2 = (0, 1) = -1u_1 + 2u_2$. By *Proposition: Invertibility of Change-of-Basis Matrices*:
>$$
>\begin{gather}
>C^{-1} = \mathcal{M}\big(I_{\mathbb{R}^2}, (v_1, v_2), (u_1, u_2)\big) = \begin{pmatrix} 1 & -1 \\ -1 & 2 \end{pmatrix}. \tag{12}
>\end{gather}
>$$
>Multiplying step 11 and step 12 confirms $\begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix} \begin{pmatrix} 1 & -1 \\ -1 & 2 \end{pmatrix} = \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix} = I_2$.
>
>**Step 2: Application of the Change-of-Basis Formula $A = C^{-1}BC$:**
>Applying *Theorem: Change-of-Basis Formula* with step 10, step 11, and step 12 produces:
>$$
>\begin{gather}
>BC = \begin{pmatrix} 3 & 2 \\ -1 & 4 \end{pmatrix} \begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix} = \begin{pmatrix} 8 & 5 \\ 2 & 3 \end{pmatrix}, \tag{13}
>\end{gather}
>$$
>and hence:
>$$
>\begin{gather}
>A = C^{-1}(BC) = \begin{pmatrix} 1 & -1 \\ -1 & 2 \end{pmatrix} \begin{pmatrix} 8 & 5 \\ 2 & 3 \end{pmatrix} = \begin{pmatrix} 6 & 2 \\ -4 & 1 \end{pmatrix}. \tag{14}
>\end{gather}
>$$
>Cross-checking step 14 directly in the laboratory coordinates via $B$ gives $Tu_1 = (3\cdot 2 + 2\cdot 1,\, -1\cdot 2 + 4\cdot 1) = (8, 2) = 6u_1 - 4u_2$ and $Tu_2 = (3\cdot 1 + 2\cdot 1,\, -1\cdot 1 + 4\cdot 1) = (5, 3) = 2u_1 + 1u_2$, matching both columns of $A$ in step 14.
>
>**Step 3: Strain-Rate Action in Fiber and Laboratory Coordinates:**
>For $w = 3u_1 - u_2$, the coordinate matrix with respect to $(u_1, u_2)$ is $\mathcal{M}_u(w) = \begin{pmatrix} 3 \\ -1 \end{pmatrix}$. By *Theorem: Action of a Linear Map via Matrix Multiplication* applied to step 14:
>$$
>\begin{gather}
>\mathcal{M}_u(Tw) = A\,\mathcal{M}_u(w) = \begin{pmatrix} 6 & 2 \\ -4 & 1 \end{pmatrix} \begin{pmatrix} 3 \\ -1 \end{pmatrix} = \begin{pmatrix} 16 \\ -13 \end{pmatrix}. \tag{15}
>\end{gather}
>$$
>In global laboratory coordinates, $w = 3(2, 1) - (1, 1) = (5, 2)$ and step 15 translates to $Tw = 16(2, 1) - 13(1, 1) = (19, 3)$, matching global matrix multiplication $B \begin{pmatrix} 5 \\ 2 \end{pmatrix} = \begin{pmatrix} 15 + 4 \\ -5 + 8 \end{pmatrix} = \begin{pmatrix} 19 \\ 3 \end{pmatrix}$.
>
>---

>[!example]- Example: Invertible Lagrange Evaluation Isomorphism from $\mathcal{P}_3(\mathbb{R})$ to $\mathbb{R}^4$ (Communication Engineering)
>
>**Premise:**
>In digital baseband pulse shaping, a cubic polynomial waveform $p \in \mathcal{P}_3(\mathbb{R})$ over normalized symbol time $x \in [-1, 2]$ is sampled at four distinct strobe instants $x_0 = -1$, $x_1 = 0$, $x_2 = 1$, and $x_3 = 2$. Define the sampling linear map $T \in \mathcal{L}(\mathcal{P}_3(\mathbb{R}), \mathbb{R}^4)$ by:
>$$
>\begin{gather}
>T(p) := \big(p(-1),\, p(0),\, p(1),\, p(2)\big). \tag{16}
>\end{gather}
>$$
>
>**Problem Statement:**
>1. Prove that $\operatorname{null} T = \{0_{\mathcal{P}_3(\mathbb{R})}\}$ and invoke *Theorem: Equivalence of Invertibility, Injectivity, and Surjectivity on Equidimensional Spaces* and *Definition: Isomorphism and Isomorphic Vector Spaces* to conclude that $T$ is an isomorphism $\mathcal{P}_3(\mathbb{R}) \cong \mathbb{R}^4$.
>2. Compute the four Lagrange interpolation polynomials $L_k := T^{-1}(e_{k+1}) \in \mathcal{P}_3(\mathbb{R})$ ($k \in \{0, 1, 2, 3\}$) corresponding to the standard basis $e_1, e_2, e_3, e_4$ of $\mathbb{R}^4$, and write the explicit formula for $T^{-1}(y_0, y_1, y_2, y_3)$.
>3. Reconstruct the unique pulse $p = T^{-1}(2, 1, 2, 17)$, and verify that the matrices $\mathcal{M}\big(T, (1, x, x^2, x^3), (e_1, e_2, e_3, e_4)\big)$ and $\mathcal{M}\big(T^{-1}, (e_1, e_2, e_3, e_4), (1, x, x^2, x^3)\big)$ are inverses of each other.
>
>**Solution:**
>
>**Step 1: Null Space and Isomorphism Verification:**
>Suppose $p(x) = a_0 + a_1 x + a_2 x^2 + a_3 x^3 \in \operatorname{null} T$. By step 16, $p(0) = 0$ forces $a_0 = 0$. The remaining three sampling conditions yield:
>$$
>\begin{gather}
>-a_1 + a_2 - a_3 = 0, \qquad a_1 + a_2 + a_3 = 0, \qquad 2a_1 + 4a_2 + 8a_3 = 0. \tag{17}
>\end{gather}
>$$
>Adding the first two equations of step 17 yields $2a_2 = 0$, so $a_2 = 0$ and $a_3 = -a_1$. Substituting into the third equation gives $2a_1 - 8a_1 = -6a_1 = 0$, forcing $a_1 = 0$ and hence $a_3 = 0$. Thus $\operatorname{null} T = \{0_{\mathcal{P}_3(\mathbb{R})}\}$, so $T$ is injective by *Theorem: Null-Space Criterion for Injectivity* in [[Chapter 2 - Null Spaces and Ranges]]. Because $\dim \mathcal{P}_3(\mathbb{R}) = 4 = \dim \mathbb{R}^4$, *Theorem: Equivalence of Invertibility, Injectivity, and Surjectivity on Equidimensional Spaces* certifies that $T$ is invertible; by *Definition: Isomorphism and Isomorphic Vector Spaces*, $T$ is an isomorphism $\mathcal{P}_3(\mathbb{R}) \cong \mathbb{R}^4$.
>
>**Step 2: Explicit Inverse $T^{-1}$ via Lagrange Basis Polynomials:**
>By *Proposition: Uniqueness and Algebraic Laws of Operator Inverses*, $T^{-1} \in \mathcal{L}(\mathbb{R}^4, \mathcal{P}_3(\mathbb{R}))$ is uniquely determined by its action $L_k := T^{-1}(e_{k+1})$ on the standard basis of $\mathbb{R}^4$. Requiring $L_0$ to vanish at $0, 1, 2$ and satisfy $L_0(-1) = 1$, and analogously for $L_1, L_2, L_3$, produces:
>$$
>\begin{align}
>L_0(x) &= -\frac{1}{6} x(x - 1)(x - 2) = -\frac{1}{3} x + \frac{1}{2} x^2 - \frac{1}{6} x^3, \\[2mm]
>L_1(x) &= \frac{1}{2}(x + 1)(x - 1)(x - 2) = 1 - \frac{1}{2} x - x^2 + \frac{1}{2} x^3, \\[2mm]
>L_2(x) &= -\frac{1}{2}(x + 1)x(x - 2) = x + \frac{1}{2} x^2 - \frac{1}{2} x^3, \\[2mm]
>L_3(x) &= \frac{1}{6}(x + 1)x(x - 1) = -\frac{1}{6} x + \frac{1}{6} x^3. \tag{18}
>\end{align}
>$$
>Direct substitution confirms $T(L_k) = e_{k+1}$ for each $k \in \{0, 1, 2, 3\}$. By linearity (*Proposition: Preservation of Additive Identity, Inverses, and Finite Linear Combinations* in [[Chapter 1 - Vector Space of Linear Maps]]):
>$$
>\begin{gather}
>T^{-1}(y_0, y_1, y_2, y_3) = y_0 L_0 + y_1 L_1 + y_2 L_2 + y_3 L_3. \tag{19}
>\end{gather}
>$$
>
>**Step 3: Pulse Reconstruction and Inverse Matrix Verification:**
>Substituting $(y_0, y_1, y_2, y_3) = (2, 1, 2, 17)$ into step 19 using step 18 yields:
>$$
>\begin{align}
>p(x) &= 2 L_0(x) + L_1(x) + 2 L_2(x) + 17 L_3(x) \\[2mm]
>&= 1 + \left(-\frac{2}{3} - \frac{1}{2} + 2 - \frac{17}{6}\right)x + \left(1 - 1 + 1\right)x^2 + \left(-\frac{1}{3} + \frac{1}{2} - 1 + \frac{17}{6}\right)x^3 \\[2mm]
>&= 1 - 2x + x^2 + 2x^3. \tag{20}
>\end{align}
>$$
>Evaluating step 20 confirms $T(p) = (1 + 2 + 1 - 2,\, 1,\, 1 - 2 + 1 + 2,\, 1 - 4 + 4 + 16) = (2, 1, 2, 17)$.
>
>Recording $T(1), T(x), T(x^2), T(x^3)$ as columns and $L_0, L_1, L_2, L_3$ from step 18 as columns in the standard monomial basis $(1, x, x^2, x^3)$ gives:
>$$
>\begin{gather}
>M := \mathcal{M}(T) = \begin{pmatrix} 1 & -1 & 1 & -1 \\ 1 & 0 & 0 & 0 \\ 1 & 1 & 1 & 1 \\ 1 & 2 & 4 & 8 \end{pmatrix}, \qquad N := \mathcal{M}(T^{-1}) = \begin{pmatrix} 0 & 1 & 0 & 0 \\ -\frac{1}{3} & -\frac{1}{2} & 1 & -\frac{1}{6} \\ \frac{1}{2} & -1 & \frac{1}{2} & 0 \\ -\frac{1}{6} & \frac{1}{2} & -\frac{1}{2} & \frac{1}{6} \end{pmatrix}. \tag{21}
>\end{gather}
>$$
>Multiplying the matrices in step 21 yields $M N = I_4$; by item 5 of *Proposition: Algebraic Laws and One-Sided Invertibility of Square Matrices*, $N M = I_4$ as well, confirming $N = M^{-1}$.
>
>---

>[!example]- Example: Nodal-Conductance Square Linear System in $\mathbb{R}^3$ (Electrical Network Analysis)
>
>**Premise:**
>In a three-node passive DC resistive ladder network connected to a grounded reference node, the nodal voltage vector $v = (v_1, v_2, v_3) \in \mathbb{R}^3$ (in $\text{V}$) and the externally injected nodal current vector $c = (c_1, c_2, c_3) \in \mathbb{R}^3$ (in $\text{A}$) are related by the $3$-by-$3$ nodal-conductance system $\sum_{k=1}^3 G_{j, k} v_k = c_j$ ($j \in \{1, 2, 3\}$), where the grounded conductance matrix $G \in \mathbb{R}^{3, 3}$ (in $\text{S}$) is:
>$$
>\begin{gather}
>G := \begin{pmatrix} 3 & -1 & 0 \\ -1 & 4 & -1 \\ 0 & -1 & 3 \end{pmatrix}. \tag{22}
>\end{gather}
>$$
>If both external ground-shunt resistors at nodes $1$ and $3$ fail open-circuit, the network degenerates into an ungrounded floating conductance matrix:
>$$
>\begin{gather}
>G_{\text{float}} := \begin{pmatrix} 1 & -1 & 0 \\ -1 & 2 & -1 \\ 0 & -1 & 1 \end{pmatrix}. \tag{23}
>\end{gather}
>$$
>
>**Problem Statement:**
>1. Show that the homogeneous system $G v = 0_{3, 1}$ associated with step 22 admits only the zero solution $v_1 = v_2 = v_3 = 0$, and apply *Corollary: Equivalence of Unique Homogeneous Solution and Universal Solvability for Square Linear Systems* to deduce that every current injection $(c_1, c_2, c_3) \in \mathbb{R}^3$ induces a unique nodal voltage vector.
>2. Construct a right inverse $B \in \mathbb{R}^{3, 3}$ satisfying $GB = I_3$, apply item 5 of *Proposition: Algebraic Laws and One-Sided Invertibility of Square Matrices* to conclude $BG = I_3$ and $B = G^{-1}$, and solve for $v$ when $c = (2, 11, 5)$.
>3. Exhibit a nontrivial solution to the homogeneous floating system for $G_{\text{float}}$ in step 23, and apply *Corollary: Equivalence of Unique Homogeneous Solution and Universal Solvability for Square Linear Systems* to demonstrate an inconsistent current injection $(c_1, c_2, c_3) \in \mathbb{R}^3$.
>
>**Solution:**
>
>**Step 1: Uniqueness of the Homogeneous Solution and Universal Solvability for $G$:**
>Consider the homogeneous system associated with step 22:
>$$
>\begin{gather}
>3v_1 - v_2 = 0, \qquad -v_1 + 4v_2 - v_3 = 0, \qquad -v_2 + 3v_3 = 0. \tag{24}
>\end{gather}
>$$
>The first equation in step 24 gives $v_2 = 3v_1$, and substituting into the second gives $v_3 = 4v_2 - v_1 = 11v_1$. Substituting both into the third equation yields $-3v_1 + 33v_1 = 30 v_1 = 0$, forcing $v_1 = 0$, whence $v_2 = 0$ and $v_3 = 0$. Because the zero solution is the unique solution to step 24, *Corollary: Equivalence of Unique Homogeneous Solution and Universal Solvability for Square Linear Systems* implies that for every $(c_1, c_2, c_3) \in \mathbb{R}^3$, the system $\sum_{k=1}^3 G_{j, k} v_k = c_j$ ($j = 1, 2, 3$) possesses a unique solution.
>
>**Step 2: Explicit Matrix Inverse via One-Sided Invertibility and Voltage Solution:**
>Solving $3v_1 - v_2 = c_1$, $-v_1 + 4v_2 - v_3 = c_2$, and $-v_2 + 3v_3 = c_3$ by forward elimination yields $v_2 = 3v_1 - c_1$, $v_3 = 11v_1 - 4c_1 - c_2$, and $30 v_1 = 11c_1 + 3c_2 + c_3$, leading to:
>$$
>\begin{gather}
>B := \frac{1}{30} \begin{pmatrix} 11 & 3 & 1 \\ 3 & 9 & 3 \\ 1 & 3 & 11 \end{pmatrix} \in \mathbb{R}^{3, 3}. \tag{25}
>\end{gather}
>$$
>Direct multiplication of step 22 and step 25 gives:
>$$
>\begin{gather}
>GB = \frac{1}{30} \begin{pmatrix} 33 - 3 & 9 - 9 & 3 - 3 \\ -11 + 12 - 1 & -3 + 36 - 3 & -1 + 12 - 11 \\ -3 + 3 & -9 + 9 & -3 + 33 \end{pmatrix} = \begin{pmatrix} 1 & 0 & 0 \\ 0 & 1 & 0 \\ 0 & 0 & 1 \end{pmatrix} = I_3. \tag{26}
>\end{gather}
>$$
>By item 5 of *Proposition: Algebraic Laws and One-Sided Invertibility of Square Matrices*, step 26 forces $BG = I_3$, so $G$ is invertible with $G^{-1} = B$. For the current injection $c = (2, 11, 5)$:
>$$
>\begin{gather}
>\begin{pmatrix} v_1 \\ v_2 \\ v_3 \end{pmatrix} = G^{-1} \begin{pmatrix} 2 \\ 11 \\ 5 \end{pmatrix} = \frac{1}{30} \begin{pmatrix} 22 + 33 + 5 \\ 6 + 99 + 15 \\ 2 + 33 + 55 \end{pmatrix} = \frac{1}{30} \begin{pmatrix} 60 \\ 120 \\ 90 \end{pmatrix} = \begin{pmatrix} 2 \\ 4 \\ 3 \end{pmatrix}. \tag{27}
>\end{gather}
>$$
>Checking step 27 in step 22 confirms $(3\cdot 2 - 4,\, -2 + 4\cdot 4 - 3,\, -4 + 3\cdot 3) = (2, 11, 5)$.
>
>**Step 3: Homogeneous Floating Mode and Inconsistent Current Injection:**
>For the floating matrix $G_{\text{float}}$ in step 23, the uniform potential $(v_1, v_2, v_3) = (1, 1, 1) \neq (0, 0, 0)$ satisfies $1 - 1 = 0$, $-1 + 2 - 1 = 0$, and $-1 + 1 = 0$. Because the homogeneous system has a nontrivial solution, the contrapositive of *Corollary: Equivalence of Unique Homogeneous Solution and Universal Solvability for Square Linear Systems* guarantees the existence of unsolvable inhomogeneous systems. Indeed, summing the three equations of $G_{\text{float}} v = c$ yields:
>$$
>\begin{gather}
>(v_1 - v_2) + (-v_1 + 2v_2 - v_3) + (-v_2 + v_3) = 0 = c_1 + c_2 + c_3, \tag{28}
>\end{gather}
>$$
>so any imbalanced current injection with $c_1 + c_2 + c_3 \neq 0$ (such as $c = (1, 0, 0)$) admits no voltage solution in $\mathbb{R}^3$.
>
>---

>[!example]- Example: Inverting a Coupled Linearized Three-Axis Attitude Sensor Calibration Operator (Aerospace Navigation)
>
>**Premise:**
>During pre-flight calibration of a three-axis spacecraft inertial measurement unit, cross-axis mounting misalignment and scale-factor coupling relate the true body angular-rate vector $\omega = (\omega_1, \omega_2, \omega_3) \in \mathbb{R}^3$ (in $\text{rad}\cdot\text{s}^{-1}$) to the raw gyroscope readout $y = T\omega \in \mathbb{R}^3$ via the linear calibration operator $T \in \mathcal{L}(\mathbb{R}^3)$ defined with respect to the standard body basis $(e_1, e_2, e_3)$ by:
>$$
>\begin{gather}
>T(\omega_1, \omega_2, \omega_3) := (3\omega_1 + 2\omega_2,\; \omega_1 + 7\omega_2 + 3\omega_3,\; 2\omega_2 + \omega_3). \tag{29}
>\end{gather}
>$$
>
>**Problem Statement:**
>1. Compute the standard-basis matrix $\mathcal{M}(T) \in \mathbb{R}^{3, 3}$ of $T$ in step 29, prove that $T$ is invertible via *Theorem: Equivalence of Invertibility, Injectivity, and Surjectivity on Equidimensional Spaces*, and verify item 4 of *Proposition: Algebraic Laws and One-Sided Invertibility of Square Matrices*.
>2. Derive the explicit inverse operator $T^{-1} \in \mathcal{L}(\mathbb{R}^3)$, compute $\mathcal{M}(T^{-1})$, and verify directly that $\mathcal{M}(T^{-1}) = (\mathcal{M}(T))^{-1}$ in accordance with *Proposition: Matrix of an Inverse Operator*.
>3. Use *Theorem: Action of a Linear Map via Matrix Multiplication* on $\mathcal{M}(T^{-1})$ to recover the true angular rate $\omega = T^{-1} y$ from a raw sensor readout $y = (0.4, 0.3, 0.1)\,\text{rad}\cdot\text{s}^{-1}$.
>
>**Solution:**
>
>**Step 1: Matrix Representation and Invertibility of $T$:**
>Evaluating step 29 on the standard basis $e_1, e_2, e_3$ yields $Te_1 = (3, 1, 0)$, $Te_2 = (2, 7, 2)$, and $Te_3 = (0, 3, 1)$, so:
>$$
>\begin{gather}
>\mathcal{M}(T) = \begin{pmatrix} 3 & 2 & 0 \\ 1 & 7 & 3 \\ 0 & 2 & 1 \end{pmatrix} \in \mathbb{R}^{3, 3}. \tag{30}
>\end{gather}
>$$
>Suppose $\omega \in \operatorname{null} T$, so $3\omega_1 + 2\omega_2 = 0$, $\omega_1 + 7\omega_2 + 3\omega_3 = 0$, and $2\omega_2 + \omega_3 = 0$. Substituting $\omega_3 = -2\omega_2$ into the second equation gives $\omega_1 + \omega_2 = 0$, whence $\omega_1 = -\omega_2$. Substituting into the first equation yields $-3\omega_2 + 2\omega_2 = -\omega_2 = 0$, forcing $\omega_2 = 0$, $\omega_1 = 0$, and $\omega_3 = 0$. Thus $\operatorname{null} T = \{0_{\mathbb{R}^3}\}$, so $T$ is injective. Since $\mathbb{R}^3$ is finite-dimensional, *Theorem: Equivalence of Invertibility, Injectivity, and Surjectivity on Equidimensional Spaces* establishes that $T$ is invertible, and item 4 of *Proposition: Algebraic Laws and One-Sided Invertibility of Square Matrices* guarantees that $\mathcal{M}(T)$ in step 30 is an invertible matrix.
>
>**Step 2: Explicit Inverse Operator $T^{-1}$ and Verification of $\mathcal{M}(T^{-1}) = (\mathcal{M}(T))^{-1}$:**
>To solve $T(\omega_1, \omega_2, \omega_3) = (y_1, y_2, y_3)$ for arbitrary $(y_1, y_2, y_3) \in \mathbb{R}^3$, isolate $\omega_3 = y_3 - 2\omega_2$ from the third component of step 29 and substitute into the second component:
>$$
>\begin{gather}
>\omega_1 + 7\omega_2 + 3(y_3 - 2\omega_2) = y_2 \implies \omega_1 + \omega_2 = y_2 - 3y_3. \tag{31}
>\end{gather}
>$$
>Subtracting $2(\omega_1 + \omega_2) = 2y_2 - 6y_3$ from the first component $3\omega_1 + 2\omega_2 = y_1$ yields $\omega_1 = y_1 - 2y_2 + 6y_3$. Back-substituting into step 31 gives $\omega_2 = -y_1 + 3y_2 - 9y_3$, and then $\omega_3 = y_3 - 2\omega_2 = 2y_1 - 6y_2 + 19y_3$. Thus the inverse calibration operator $T^{-1} \in \mathcal{L}(\mathbb{R}^3)$ is:
>$$
>\begin{gather}
>T^{-1}(y_1, y_2, y_3) = (y_1 - 2y_2 + 6y_3,\; -y_1 + 3y_2 - 9y_3,\; 2y_1 - 6y_2 + 19y_3). \tag{32}
>\end{gather}
>$$
>Reading the images of $e_1, e_2, e_3$ from step 32 produces $\mathcal{M}(T^{-1})$:
>$$
>\begin{gather}
>\mathcal{M}(T^{-1}) = \begin{pmatrix} 1 & -2 & 6 \\ -1 & 3 & -9 \\ 2 & -6 & 19 \end{pmatrix}. \tag{33}
>\end{gather}
>$$
>Multiplying step 30 and step 33 directly gives:
>$$
>\begin{gather}
>\mathcal{M}(T)\mathcal{M}(T^{-1}) = \begin{pmatrix} 3 - 2 & -6 + 6 & 18 - 18 \\ 1 - 7 + 6 & -2 + 21 - 18 & 6 - 63 + 57 \\ -2 + 2 & 6 - 6 & -18 + 19 \end{pmatrix} = \begin{pmatrix} 1 & 0 & 0 \\ 0 & 1 & 0 \\ 0 & 0 & 1 \end{pmatrix} = I_3. \tag{34}
>\end{gather}
>$$
>By item 5 of *Proposition: Algebraic Laws and One-Sided Invertibility of Square Matrices*, step 34 confirms $\mathcal{M}(T^{-1}) = (\mathcal{M}(T))^{-1}$, verifying *Proposition: Matrix of an Inverse Operator*.
>
>**Step 3: Angular-Rate Recovery via Matrix Multiplication:**
>For the raw gyroscope readout $y = (0.4, 0.3, 0.1)$, its coordinate matrix is $\mathcal{M}(y) = \begin{pmatrix} 0.4 \\ 0.3 \\ 0.1 \end{pmatrix}$. Applying *Theorem: Action of a Linear Map via Matrix Multiplication* with step 33 gives:
>$$
>\begin{gather}
>\mathcal{M}(T^{-1}y) = \mathcal{M}(T^{-1})\mathcal{M}(y) = \begin{pmatrix} 1 & -2 & 6 \\ -1 & 3 & -9 \\ 2 & -6 & 19 \end{pmatrix} \begin{pmatrix} 0.4 \\ 0.3 \\ 0.1 \end{pmatrix} = \begin{pmatrix} 0.4 - 0.6 + 0.6 \\ -0.4 + 0.9 - 0.9 \\ 0.8 - 1.8 + 1.9 \end{pmatrix} = \begin{pmatrix} 0.4 \\ -0.4 \\ 0.9 \end{pmatrix}. \tag{35}
>\end{gather}
>$$
>Hence $\omega = (0.4, -0.4, 0.9)\,\text{rad}\cdot\text{s}^{-1}$. Substituting back into step 29 yields $(1.2 - 0.8,\, 0.4 - 2.8 + 2.7,\, -0.8 + 0.9) = (0.4, 0.3, 0.1)$, confirming step 35.
>
>---

>[!example]- Example: Matrix-Representation Isomorphism and Left-Multiplication Superoperator (Statistical Mechanics and Polymer Physics)
>
>**Premise:**
>In a coarse-grained Rouse polymer chain model over the dimensionless arc-length parameter $x \in [0, 1]$, local chain-contour conformations are modeled by quadratic polynomials $p \in \mathcal{P}_2(\mathbb{R})$. Consider the macroscopic chain-observable mapping $T \in \mathcal{L}(\mathcal{P}_2(\mathbb{R}), \mathbb{R}^2)$ returning the end-to-end contour displacement and the integrated mean position:
>$$
>\begin{gather}
>T(p) := \left(p(1) - p(0),\; \int_0^1 p(x)\,dx\right). \tag{36}
>\end{gather}
>$$
>Separately, the spatial differentiation operator $D \in \mathcal{L}(\mathcal{P}_2(\mathbb{R}))$ defined by $Dp := p'$ induces a left-multiplication superoperator $\mathcal{A} \in \mathcal{L}\big(\mathcal{L}(\mathcal{P}_2(\mathbb{R}))\big)$ acting on all linear conformational endomorphisms $R \in \mathcal{L}(\mathcal{P}_2(\mathbb{R}))$ via:
>$$
>\begin{gather}
>\mathcal{A}(R) := DR. \tag{37}
>\end{gather}
>$$
>
>**Problem Statement:**
>1. State the isomorphism between $\mathcal{L}(\mathcal{P}_2(\mathbb{R}), \mathbb{R}^2)$ and $\mathbb{R}^{2, 3}$ guaranteed by *Theorem: Matrix-Representation Isomorphism between $\mathcal{L}(V, W)$ and $\mathbb{F}^{m, n}$*, compute $\dim \mathcal{L}(\mathcal{P}_2(\mathbb{R}), \mathbb{R}^2)$ via *Corollary: Dimension of the Space of Linear Maps*, and determine $\mathcal{M}(T)$ with respect to the standard bases $(1, x, x^2)$ and $\big((1, 0), (0, 1)\big)$.
>2. Apply *Theorem: Equality of Range Dimension and Matrix Rank* to compute $\dim \operatorname{range} T$ from $\mathcal{M}(T)$ and determine whether $T$ is surjective.
>3. For the superoperator $\mathcal{A}$ in step 37, apply *Proposition: Nullity and Rank of the Left-Multiplication Operator on $\mathcal{L}(V)$* to compute $\dim \operatorname{null} \mathcal{A}$ and $\dim \operatorname{range} \mathcal{A}$, and exhibit an explicit basis of $\operatorname{null} \mathcal{A}$.
>
>**Solution:**
>
>**Step 1: Matrix-Representation Isomorphism and Dimension of $\mathcal{L}(\mathcal{P}_2(\mathbb{R}), \mathbb{R}^2)$:**
>Since $\dim \mathcal{P}_2(\mathbb{R}) = 3$ (standard basis $1, x, x^2$) and $\dim \mathbb{R}^2 = 2$ (standard basis $e_1, e_2$), *Theorem: Matrix-Representation Isomorphism between $\mathcal{L}(V, W)$ and $\mathbb{F}^{m, n}$* establishes that $\mathcal{M} : \mathcal{L}(\mathcal{P}_2(\mathbb{R}), \mathbb{R}^2) \to \mathbb{R}^{2, 3}$ is an isomorphism, so $\mathcal{L}(\mathcal{P}_2(\mathbb{R}), \mathbb{R}^2) \cong \mathbb{R}^{2, 3}$. By *Corollary: Dimension of the Space of Linear Maps*:
>$$
>\begin{gather}
>\dim \mathcal{L}\big(\mathcal{P}_2(\mathbb{R}), \mathbb{R}^2\big) = \big(\dim \mathcal{P}_2(\mathbb{R})\big)\big(\dim \mathbb{R}^2\big) = 3 \cdot 2 = 6. \tag{38}
>\end{gather}
>$$
>Evaluating step 36 on the standard basis $1, x, x^2$ of $\mathcal{P}_2(\mathbb{R})$ gives $T(1) = (0, 1)$, $T(x) = \left(1, \frac{1}{2}\right)$, and $T(x^2) = \left(1, \frac{1}{3}\right)$. Assembling these outputs into columns yields:
>$$
>\begin{gather}
>\mathcal{M}(T) = \begin{pmatrix} 0 & 1 & 1 \\ 1 & \frac{1}{2} & \frac{1}{3} \end{pmatrix} \in \mathbb{R}^{2, 3}. \tag{39}
>\end{gather}
>$$
>
>**Step 2: Range Dimension via Matrix Rank:**
>In step 39, the first two columns $\begin{pmatrix} 0 \\ 1 \end{pmatrix}$ and $\begin{pmatrix} 1 \\ \frac{1}{2} \end{pmatrix}$ are linearly independent in $\mathbb{R}^{2, 1}$ because neither is a scalar multiple of the other. Because $\dim \mathbb{R}^{2, 1} = 2$, the column rank of $\mathcal{M}(T)$ equals $2$. By *Theorem: Equality of Range Dimension and Matrix Rank*:
>$$
>\begin{gather}
>\dim \operatorname{range} T = \operatorname{rank} \mathcal{M}(T) = 2 = \dim \mathbb{R}^2, \tag{40}
>\end{gather}
>$$
>whence *Corollary: Subspace of Full Dimension Equals the Ambient Space* in [[Chapter 3 - Dimension]] implies $\operatorname{range} T = \mathbb{R}^2$, proving that every prescribed macroscopic observable pair in $\mathbb{R}^2$ is realized by a quadratic chain profile.
>
>**Step 3: Nullity, Rank, and Basis of the Superoperator Null Space:**
>For $D \in \mathcal{L}(\mathcal{P}_2(\mathbb{R}))$ given by $Dp = p'$, $\operatorname{null} D = \operatorname{span}(1)$ has dimension $\dim \operatorname{null} D = 1$, and $\operatorname{range} D = \mathcal{P}_1(\mathbb{R}) = \operatorname{span}(1, x)$ has dimension $\dim \operatorname{range} D = 2$. Applying *Proposition: Nullity and Rank of the Left-Multiplication Operator on $\mathcal{L}(V)$* with $V = \mathcal{P}_2(\mathbb{R})$ ($\dim V = 3$) and $S = D$ to step 37 yields:
>$$
>\begin{align}
>\dim \operatorname{null} \mathcal{A} &= \big(\dim \mathcal{P}_2(\mathbb{R})\big)(\dim \operatorname{null} D) = 3 \cdot 1 = 3, \\[2mm]
>\dim \operatorname{range} \mathcal{A} &= \big(\dim \mathcal{P}_2(\mathbb{R})\big)(\dim \operatorname{range} D) = 3 \cdot 2 = 6. \tag{41}
>\end{align}
>$$
>Adding the two values in step 41 confirms $\dim \operatorname{null} \mathcal{A} + \dim \operatorname{range} \mathcal{A} = 3 + 6 = 9 = 3^2 = \dim \mathcal{L}(\mathcal{P}_2(\mathbb{R}))$, matching *Theorem: The Fundamental Theorem of Linear Maps* in [[Chapter 2 - Null Spaces and Ranges]].
>
>An operator $R \in \mathcal{L}(\mathcal{P}_2(\mathbb{R}))$ satisfies $\mathcal{A}(R) = DR = 0$ if and only if $\operatorname{range} R \subseteq \operatorname{null} D = \operatorname{span}(1)$. Defining three rank-one operators $R_0, R_1, R_2 \in \mathcal{L}(\mathcal{P}_2(\mathbb{R}))$ on the basis $1, x, x^2$ by:
>$$
>\begin{gather}
>R_k(a_0 + a_1 x + a_2 x^2) := a_k \cdot 1 \qquad (k \in \{0, 1, 2\}), \tag{42}
>\end{gather}
>$$
>gives $\mathcal{A}(R_k) = D R_k = 0$ for each $k$. If $c_0 R_0 + c_1 R_1 + c_2 R_2 = 0$, evaluating on $1, x, x^2$ forces $c_0 = c_1 = c_2 = 0$. Because $R_0, R_1, R_2$ is a linearly independent list of length $3 = \dim \operatorname{null} \mathcal{A}$ inside $\operatorname{null} \mathcal{A}$, *Theorem: Linearly Independent List of Full Dimension Is a Basis* in [[Chapter 3 - Dimension]] certifies that $R_0, R_1, R_2$ in step 42 forms a basis of $\operatorname{null} \mathcal{A}$.
