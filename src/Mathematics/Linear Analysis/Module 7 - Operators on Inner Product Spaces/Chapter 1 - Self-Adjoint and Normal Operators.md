---
dg-publish: true
---
# Self-Adjoint and Normal Operators
[[Chapter 1 - Inner Products and Norms]], [[Chapter 2 - Orthonormal Bases]], and [[Chapter 3 - Orthogonal Complements and Minimization Problems]] equipped finite-dimensional vector spaces over $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ with inner products $\langle \cdot, \cdot \rangle$, induced norms $\|\cdot\|$, orthonormal bases, orthogonal complements $U^\perp$, and the Riesz representation theorem. Those tools describe vectors and subspaces within inner product spaces, yet linear maps $T \in \mathcal{L}(V, W)$ and operators $T \in \mathcal{L}(V)$ interact with inner-product geometry through a canonical dual construction: the *adjoint* $T^* \in \mathcal{L}(W, V)$. Just as complex conjugation structures $\mathbb{C}$ by isolating real numbers ($z = \overline{z}$) and organizing polar symmetry, the adjoint operation $T \mapsto T^*$ on $\mathcal{L}(V)$ isolates *self-adjoint* operators ($T = T^*$) and *normal* operators ($TT^* = T^*T$), laying the foundation for orthogonal eigenspace decompositions and spectral theory.

Throughout this chapter, $\mathbb{F}$ denotes either $\mathbb{R}$ or $\mathbb{C}$ in the sense of [[Chapter 1 - Scalar Fields and Coordinate Spaces]], and $V$, $W$, and $U$ denote nonzero finite-dimensional inner product spaces over $\mathbb{F}$ unless explicitly stated otherwise, with inner products $\langle \cdot, \cdot \rangle$ and induced norms $\|\cdot\|$ as defined in [[Chapter 1 - Inner Products and Norms]]. Building upon [[Chapter 3 - Subspaces, Sums, and Direct Sums]], [[Chapter 1 - Vector Space of Linear Maps]], [[Chapter 2 - Null Spaces and Ranges]], [[Chapter 3 - Matrices]], [[Chapter 4 - Invertibility and Isomorphisms]], [[Chapter 6 - Duality]], [[Chapter 1 - Invariant Subspaces]], [[Chapter 2 - The Minimal Polynomial]], [[Chapter 1 - Inner Products and Norms]], [[Chapter 2 - Orthonormal Bases]], and [[Chapter 3 - Orthogonal Complements and Minimization Problems]], this chapter develops the adjoint of a linear map and its subspace duality, matrix representations via conjugate transposes, self-adjoint and skew-adjoint operators with their reality and quadratic-form characterizations, and normal operators with their norm-equality, eigenspace-orthogonality, and Cartesian decomposition characterizations.

---
# The Adjoint of a Linear Map

### Definition, Existence, and Algebraic Structure of the Adjoint
Given $T \in \mathcal{L}(V, W)$ and a fixed vector $w \in W$, the assignment $v \mapsto \langle Tv, w \rangle$ defines a linear functional on $V$ because $T$ is linear and the inner product is linear in the first slot. By the Riesz representation theorem ([[Chapter 2 - Orthonormal Bases]] and [[Chapter 3 - Orthogonal Complements and Minimization Problems]]), there exists a unique vector in $V$—denoted $T^* w$—such that $\langle Tv, w \rangle = \langle v, T^* w \rangle$ for all $v \in V$. Varying $w \in W$ produces a well-defined map $T^* : W \to V$:
$$
\begin{align}
& \textbf{Definition: Adjoint of a Linear Map} \\[5mm]
& \quad \text{Let } V \text{ and } W \text{ be finite-dimensional inner product spaces over } \mathbb{F}\text{, and let } T \in \mathcal{L}(V, W). \\[2mm]
& \quad \text{The \textit{adjoint} of } T \text{ is the unique function } T^* : W \to V \text{ satisfying:} \\[3.5mm]
& \qquad \qquad \langle Tv, w \rangle = \langle v, T^* w \rangle \qquad \text{for every } v \in V \text{ and every } w \in W.
\end{align}
$$
In the defining identity above, the inner product on the left-hand side is evaluated in $W$, whereas the inner product on the right-hand side is evaluated in $V$; the shared notation $\langle \cdot, \cdot \rangle$ is disambiguated by the ambient spaces of its arguments.

>[!danger]+ Intuition: Inner-Product Mirroring Across Spaces
>Think of an inner product $\langle \cdot, \cdot \rangle$ as a measurement pairing between states and probes. Applying $T$ to a state $v \in V$ before probing with $w \in W$ yields $\langle Tv, w \rangle$. The adjoint $T^*$ transfers the action from the state in $V$ to the probe in $W$: probing the transformed state $Tv$ with $w$ produces the exact same scalar as probing the original state $v$ with the pulled-back probe $T^* w$.

>[!warning]+ Warning: Unrelated Usage of "Adjoint" and Infinite-Dimensional Existence
>Two distinct cautions govern the term *adjoint*:
>1. **Classical Matrix Adjugate:** Elsewhere in linear algebra, the word *adjoint* (or *classical adjoint*) occasionally refers to the adjugate matrix formed from cofactors. That matrix construction is completely unrelated to the inner-product adjoint $T^*$ defined here.
>2. **Infinite-Dimensional Obstruction:** If $V$ and $W$ are infinite-dimensional inner product spaces that are not complete (not Hilbert spaces), the Riesz representation theorem can fail, and a linear map $T \in \mathcal{L}(V, W)$ need not possess an adjoint $T^*$ defined everywhere on $W$. Finite-dimensionality of $V$ and $W$ guarantees that $T^*$ always exists.

##### Canonical Examples of Adjoints (Axler 7.2 and 7.3)
- **Linear Map from $\mathbb{R}^3$ to $\mathbb{R}^2$ (Axler 7.2):** Define $T \in \mathcal{L}(\mathbb{R}^3, \mathbb{R}^2)$ under the standard Euclidean inner products by $T(x_1, x_2, x_3) := (x_2 + 3x_3, \, 2x_1)$. For any $(x_1, x_2, x_3) \in \mathbb{R}^3$ and $(y_1, y_2) \in \mathbb{R}^2$, manipulating the inner product to isolate $(x_1, x_2, x_3)$ in the first slot yields
$$
\begin{gather}
\langle T(x_1, x_2, x_3), (y_1, y_2) \rangle = (x_2 + 3x_3)y_1 + 2x_1 y_2 = \langle (x_1, x_2, x_3), (2y_2, y_1, 3y_1) \rangle. \tag{1}
\end{gather}
$$
  By uniqueness in *Definition: Adjoint of a Linear Map*, $T^*(y_1, y_2) = (2y_2, y_1, 3y_1)$.
- **Rank-At-Most-One Map (Axler 7.3):** Fix $u \in V$ and $x \in W$, and define $T \in \mathcal{L}(V, W)$ by $Tv := \langle v, u \rangle x$ for each $v \in V$. For every $v \in V$ and $w \in W$, conjugate symmetry and linearity give
$$
\begin{gather}
\langle Tv, w \rangle = \langle \langle v, u \rangle x, w \rangle = \langle v, u \rangle \langle x, w \rangle = \langle v, \overline{\langle x, w \rangle} u \rangle = \langle v, \langle w, x \rangle u \rangle. \tag{2}
\end{gather}
$$
  Hence $T^* w = \langle w, x \rangle u$ for all $w \in W$.

Although *Definition: Adjoint of a Linear Map* initially specifies $T^*$ merely as a function $W \to V$, additivity and conjugate homogeneity of the inner product force $T^*$ to be a linear map:
$$
\begin{align}
& \textbf{Proposition: Linearity of the Adjoint Map} \\[5mm]
& \quad \text{Let } V \text{ and } W \text{ be finite-dimensional inner product spaces over } \mathbb{F}\text{, and let } T \in \mathcal{L}(V, W). \\[2mm]
& \quad \text{Then the adjoint } T^* \text{ is a linear map from } W \text{ to } V\text{; that is, } T^* \in \mathcal{L}(W, V).
\end{align}
$$
(see [[Proof of Linearity of the Adjoint Map]])

Taking adjoints respects vector-space operations on $\mathcal{L}(V, W)$, reverses operator composition, acts as an involution, and preserves invertibility—behaving as a noncommutative analogue of complex conjugation:
$$
\begin{align}
& \textbf{Theorem: Algebraic Properties of the Adjoint} \\[5mm]
& \quad \text{Let } U, V, W \text{ be finite-dimensional inner product spaces over } \mathbb{F}\text{, and let } T \in \mathcal{L}(V, W). \text{ Then:} \\[3.5mm]
& \qquad \text{(a) } (S + T)^* = S^* + T^* \text{ for all } S \in \mathcal{L}(V, W). \\[2mm]
& \qquad \text{(b) } (\lambda T)^* = \overline{\lambda} T^* \text{ for all } \lambda \in \mathbb{F}. \\[2mm]
& \qquad \text{(c) } (T^*)^* = T. \\[2mm]
& \qquad \text{(d) } (ST)^* = T^* S^* \text{ for all } S \in \mathcal{L}(W, U). \\[2mm]
& \qquad \text{(e) } I^* = I\text{, where } I \text{ denotes the identity operator on } V. \\[2mm]
& \qquad \text{(f) If } T \text{ is invertible, then } T^* \text{ is invertible and } (T^*)^{-1} = (T^{-1})^*.
\end{align}
$$
(see [[Proof of Algebraic Properties of the Adjoint]])

>[!info]+ Remark: Real Linearity vs. Conjugate Linearity of $T \mapsto T^*$
>When $\mathbb{F} = \mathbb{R}$, parts (a) and (b) of *Theorem: Algebraic Properties of the Adjoint* show that the assignment $T \mapsto T^*$ is a linear isomorphism from $\mathcal{L}(V, W)$ onto $\mathcal{L}(W, V)$. When $\mathbb{F} = \mathbb{C}$, however, the complex conjugate $\overline{\lambda}$ in part (b) prevents $T \mapsto T^*$ from being $\mathbb{C}$-linear; instead, it is *conjugate-linear* (antilinear).

For any linear map $T \in \mathcal{L}(V, W)$, the compositions $T^*T \in \mathcal{L}(V)$ and $TT^* \in \mathcal{L}(W)$ act as self-adjoint Gram-type operators whose vanishing detects whether $T$ itself is the zero map:
$$
\begin{align}
& \textbf{Proposition: Zero-Operator Equivalence for the Adjoint and Gram Products} \\[5mm]
& \quad \text{Let } V \text{ and } W \text{ be finite-dimensional inner product spaces over } \mathbb{F}\text{, and let } T \in \mathcal{L}(V, W). \\[2mm]
& \quad \text{Then the following four statements are equivalent:} \\[3.5mm]
& \qquad \text{(a) } T = 0. \qquad \text{(b) } T^* = 0. \qquad \text{(c) } T^* T = 0. \qquad \text{(d) } T T^* = 0.
\end{align}
$$
(see [[Proof of Zero-Operator Equivalence for the Adjoint and Gram Products]])

### Fundamental Subspace Duality and Invariance
In [[Chapter 2 - Null Spaces and Ranges]], $\operatorname{null} T \subseteq V$ and $\operatorname{range} T \subseteq W$ captured the kernel and image of $T \in \mathcal{L}(V, W)$. Combining the adjoint with orthogonal complements ([[Chapter 3 - Orthogonal Complements and Minimization Problems]]) reveals a symmetric four-way duality linking the null spaces and ranges of $T$ and $T^*$:
$$
\begin{align}
& \textbf{Theorem: Four Fundamental Subspace Relations for the Adjoint} \\[5mm]
& \quad \text{Let } V \text{ and } W \text{ be finite-dimensional inner product spaces over } \mathbb{F}\text{, and let } T \in \mathcal{L}(V, W). \text{ Then:} \\[3.5mm]
& \qquad \text{(a) } \operatorname{null} T^* = (\operatorname{range} T)^\perp. \\[2mm]
& \qquad \text{(b) } \operatorname{range} T^* = (\operatorname{null} T)^\perp. \\[2mm]
& \qquad \text{(c) } \operatorname{null} T = (\operatorname{range} T^*)^\perp. \\[2mm]
& \qquad \text{(d) } \operatorname{range} T = (\operatorname{null} T^*)^\perp.
\end{align}
$$
(see [[Proof of Four Fundamental Subspace Relations for the Adjoint]])

```tikz
\begin{document}
\begin{tikzpicture}[scale=1.0, >=stealth, thick]
  % Centered Top Title
  \node[font=\bfseries] at (4.5, 4.6) {Adjoint Fundamental Subspace Duality};

  % Domain V (Left Box)
  \draw[teal, fill=teal!6, rounded corners=4pt] (0, 0) rectangle (3.4, 3.8);
  \node[teal, font=\bfseries] at (1.7, 3.45) {Domain $V$};

  % Subspaces in V
  \draw[orange, fill=orange!12, rounded corners=3pt] (0.35, 2.05) rectangle (3.05, 3.05);
  \node[orange, font=\bfseries] at (1.7, 2.55) {$\operatorname{range} T^* = (\operatorname{null} T)^\perp$};

  \draw[purple, fill=purple!12, rounded corners=3pt] (0.35, 0.35) rectangle (3.05, 1.35);
  \node[purple, font=\bfseries] at (1.7, 0.85) {$\operatorname{null} T = (\operatorname{range} T^*)^\perp$};

  % Orthogonality symbol in V
  \node[teal, font=\bfseries] at (1.7, 1.7) {$\perp \quad (\oplus)$};

  % Codomain W (Right Box)
  \draw[teal, fill=teal!6, rounded corners=4pt] (5.6, 0) rectangle (9.0, 3.8);
  \node[teal, font=\bfseries] at (7.3, 3.45) {Codomain $W$};

  % Subspaces in W
  \draw[green!60!black, fill=green!12, rounded corners=3pt] (5.95, 2.05) rectangle (8.65, 3.05);
  \node[green!60!black, font=\bfseries] at (7.3, 2.55) {$\operatorname{range} T = (\operatorname{null} T^*)^\perp$};

  \draw[red, fill=red!12, rounded corners=3pt] (5.95, 0.35) rectangle (8.65, 1.35);
  \node[red, font=\bfseries] at (7.3, 0.85) {$\operatorname{null} T^* = (\operatorname{range} T)^\perp$};

  % Orthogonality symbol in W
  \node[teal, font=\bfseries] at (7.3, 1.7) {$\perp \quad (\oplus)$};

  % Forward map T
  \draw[->, orange, line width=1.2pt] (3.15, 2.75) -- (5.85, 2.75);
  \node[orange, font=\bfseries] at (4.5, 3.05) {$T$};

  % Backward map T*
  \draw[->, green!60!black, line width=1.2pt] (5.85, 2.35) -- (3.15, 2.35);
  \node[green!60!black, font=\bfseries] at (4.5, 2.05) {$T^*$};

  % Zero mappings
  \draw[->, purple, dashed] (3.15, 0.85) -- (5.85, 2.15);
  \node[purple, font=\bfseries] at (4.5, 1.2) {$T(\operatorname{null} T) = \{0_W\}$};

  \draw[->, red, dashed] (5.85, 0.85) -- (3.15, 2.15);
  \node[red, font=\bfseries] at (4.5, 0.45) {$T^*(\operatorname{null} T^*) = \{0_V\}$};
\end{tikzpicture}
\end{document}
```

>[!danger]+ Intuition: Orthogonal Splitting of Domain and Codomain
>Because $V = \operatorname{null} T \oplus (\operatorname{null} T)^\perp$ and $W = \operatorname{range} T \oplus (\operatorname{range} T)^\perp$ by [[Chapter 3 - Orthogonal Complements and Minimization Problems]], *Theorem: Four Fundamental Subspace Relations for the Adjoint* splits both spaces into orthogonal pairs: $V = \operatorname{null} T \oplus \operatorname{range} T^*$ and $W = \operatorname{range} T \oplus \operatorname{null} T^*$. Every vector in $\operatorname{null} T$ is annihilated by $T$, while $T$ maps $\operatorname{range} T^*$ injectively onto $\operatorname{range} T$; symmetrically, $T^*$ annihilates $\operatorname{null} T^*$ and maps $\operatorname{range} T$ injectively onto $\operatorname{range} T^*$.

Combining *Theorem: Four Fundamental Subspace Relations for the Adjoint* with the Fundamental Theorem of Linear Maps ([[Chapter 2 - Null Spaces and Ranges]]) and the dimension formula for orthogonal complements ([[Chapter 3 - Orthogonal Complements and Minimization Problems]]) yields immediate duality laws for injectivity, surjectivity, and dimension:
$$
\begin{align}
& \textbf{Corollary: Injectivity, Surjectivity, and Rank–Nullity Duality of the Adjoint} \\[5mm]
& \quad \text{Let } V \text{ and } W \text{ be finite-dimensional inner product spaces over } \mathbb{F}\text{, and let } T \in \mathcal{L}(V, W). \text{ Then:} \\[3.5mm]
& \qquad \text{(a) } T \text{ is injective} \iff T^* \text{ is surjective.} \\[2mm]
& \qquad \text{(b) } T \text{ is surjective} \iff T^* \text{ is injective.} \\[2mm]
& \qquad \text{(c) } \dim \operatorname{null} T^* = \dim \operatorname{null} T + \dim W - \dim V. \\[2mm]
& \qquad \text{(d) } \dim \operatorname{range} T^* = \dim \operatorname{range} T.
\end{align}
$$
(see [[Proof of Injectivity, Surjectivity, and Rank-Nullity Duality of the Adjoint]])

When $T \in \mathcal{L}(V)$ is an operator on a single inner product space, invariant subspaces ([[Chapter 1 - Invariant Subspaces]]) pass to orthogonal complements under the adjoint:
$$
\begin{align}
& \textbf{Proposition: Invariant Subspace Complementarity under the Adjoint} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional inner product space over } \mathbb{F}\text{, let } T \in \mathcal{L}(V)\text{, and let } U \text{ be a subspace of } V. \\[2mm]
& \quad \text{Then:} \\[3.5mm]
& \qquad \qquad U \text{ is invariant under } T \quad \Longleftrightarrow \quad U^\perp \text{ is invariant under } T^*.
\end{align}
$$
(see [[Proof of Invariant Subspace Complementarity under the Adjoint]])

### Matrix Representation, Dual Correspondence, and Spectral Conjugation
In [[Chapter 3 - Matrices]], a linear map $T \in \mathcal{L}(V, W)$ was represented by a matrix $\mathcal{M}(T)$ relative to chosen bases. To translate the adjoint $T^*$ into matrix algebra, rows and columns are interchanged and entries are complex-conjugated:
$$
\begin{align}
& \textbf{Definition: Conjugate Transpose of a Matrix} \\[5mm]
& \quad \text{Let } A \in \mathbb{F}^{m, n} \text{ be an } m\text{-by-}n \text{ matrix with entries } A_{k, j} \in \mathbb{F}. \\[2mm]
& \quad \text{The \textit{conjugate transpose} of } A \text{ is the } n\text{-by-}m \text{ matrix } A^* \in \mathbb{F}^{n, m} \text{ whose entries are defined by:} \\[3.5mm]
& \qquad \qquad (A^*)_{j, k} := \overline{A_{k, j}} \qquad \text{for all } j \in \{1, \dots, n\} \text{ and } k \in \{1, \dots, m\}.
\end{align}
$$
If $A$ has exclusively real entries, then $\overline{A_{k, j}} = A_{k, j}$, so the conjugate transpose reduces to the ordinary transpose: $A^* = A^{\mathrm{t}}$ ([[Chapter 3 - Matrices]]). For a complex matrix (Axler 7.8),
$$
\begin{gather}
A = \begin{pmatrix} 2 & 3 + 4i & 7 \\ 6 & 5 & 8i \end{pmatrix} \quad \Longrightarrow \quad A^* = \begin{pmatrix} 2 & 6 \\ 3 - 4i & 5 \\ 7 & -8i \end{pmatrix}. \tag{3}
\end{gather}
$$

When $V$ and $W$ are equipped with orthonormal bases, the matrix of $T^*$ is precisely the conjugate transpose of the matrix of $T$:
$$
\begin{align}
& \textbf{Theorem: Matrix Representation of the Adjoint in Orthonormal Bases} \\[5mm]
& \quad \text{Let } V \text{ and } W \text{ be finite-dimensional inner product spaces over } \mathbb{F}\text{, and let } T \in \mathcal{L}(V, W). \\[2mm]
& \quad \text{Suppose } (e_1, \dots, e_n) \text{ is an orthonormal basis of } V \text{ and } (f_1, \dots, f_m) \text{ is an orthonormal basis of } W. \\[2mm]
& \quad \text{Then } \mathcal{M}\big(T^*, (f_1, \dots, f_m), (e_1, \dots, e_n)\big) \text{ is the conjugate transpose of } \mathcal{M}\big(T, (e_1, \dots, e_n), (f_1, \dots, f_m)\big)\text{:} \\[3.5mm]
& \qquad \qquad \mathcal{M}\big(T^*, (f_1, \dots, f_m), (e_1, \dots, e_n)\big) = \Big(\mathcal{M}\big(T, (e_1, \dots, e_n), (f_1, \dots, f_m)\big)\Big)^*.
\end{align}
$$
(see [[Proof of Matrix Representation of the Adjoint in Orthonormal Bases]])

>[!warning]+ Warning: Failure of $\mathcal{M}(T^*) = \mathcal{M}(T)^*$ in Non-Orthonormal Bases (Axler Ex. 7A.14)
>Orthonormality of both bases in *Theorem: Matrix Representation of the Adjoint in Orthonormal Bases* is indispensable. Consider $V = \mathcal{P}_2(\mathbb{R})$ with the $L^2$ inner product $\langle p, q \rangle := \int_0^1 p(x)q(x)\,dx$, and define $T \in \mathcal{L}(\mathcal{P}_2(\mathbb{R}))$ by $T(ax^2 + bx + c) := bx$. With respect to the non-orthonormal basis $(1, x, x^2)$, the matrix of $T$ is
>$$
>\begin{gather}
>\mathcal{M}(T) = \begin{pmatrix} 0 & 0 & 0 \\ 0 & 1 & 0 \\ 0 & 0 & 0 \end{pmatrix}, \notag
>\end{gather}
>$$
>which equals its own transpose. Nevertheless, $T$ is not self-adjoint: $\langle T(1), x \rangle = \langle 0, x \rangle = 0$, whereas $\langle 1, Tx \rangle = \int_0^1 x\,dx = \frac{1}{2} \neq 0$, so $T \neq T^*$ and $\mathcal{M}(T^*) \neq \mathcal{M}(T)^*$.

In [[Chapter 6 - Duality]], a linear map $T \in \mathcal{L}(V, W)$ induced a dual map $T' \in \mathcal{L}(W', V')$ on dual spaces, and in [[Chapter 3 - Orthogonal Complements and Minimization Problems]], the Riesz representation theorem identified $V$ with $V'$ via the map $v \mapsto \varphi_v$ (where $\varphi_v(u) := \langle u, v \rangle$). Under this identification, the adjoint $T^*$ is the inner-product realization of the dual map $T'$:
$$
\begin{align}
& \textbf{Proposition: Correspondence Between the Adjoint and the Dual Map} \\[5mm]
& \quad \text{Let } V \text{ and } W \text{ be finite-dimensional inner product spaces over } \mathbb{F}\text{, and let } T \in \mathcal{L}(V, W). \\[2mm]
& \quad \text{For } v \in V \text{ and } w \in W\text{, let } \varphi_v \in V' \text{ and } \varphi_w \in W' \text{ denote their Riesz-representing functionals} \\[2mm]
& \quad \varphi_v(u) := \langle u, v \rangle \text{ and } \varphi_w(y) := \langle y, w \rangle\text{, and let } T' \in \mathcal{L}(W', V') \text{ be the dual map of } T. \text{ Then:} \\[3.5mm]
& \qquad \qquad T'(\varphi_w) = \varphi_{T^* w} \qquad \text{for every } w \in W.
\end{align}
$$
(see [[Proof of Correspondence Between the Adjoint and the Dual Map]])

Through *Proposition: Correspondence Between the Adjoint and the Dual Map*, the duality identities for $\operatorname{null} T'$ and $\operatorname{range} T'$ in [[Chapter 6 - Duality]] translate directly into *Theorem: Four Fundamental Subspace Relations for the Adjoint*, while *Corollary: Injectivity, Surjectivity, and Rank–Nullity Duality of the Adjoint*(d) yields a short inner-product proof that the row rank of any matrix $A \in \mathbb{F}^{m, n}$ equals its column rank.

Finally, for an operator $T \in \mathcal{L}(V)$, taking the adjoint conjugates the coefficients of its minimal polynomial ([[Chapter 2 - The Minimal Polynomial]]) and conjugates its eigenvalues ([[Chapter 1 - Invariant Subspaces]]):
$$
\begin{align}
& \textbf{Proposition: Minimal Polynomial and Eigenvalue Conjugation of the Adjoint} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional inner product space over } \mathbb{F}\text{, and let } T \in \mathcal{L}(V). \text{ Then:} \\[3.5mm]
& \qquad \text{(a) If } p(z) = a_0 + a_1 z + \dots + a_{m-1} z^{m-1} + z^m \text{ is the minimal polynomial of } T\text{, then} \\[2mm]
& \qquad \quad \text{the minimal polynomial of } T^* \text{ is } \overline{p}(z) := \overline{a_0} + \overline{a_1} z + \dots + \overline{a_{m-1}} z^{m-1} + z^m. \\[2mm]
& \qquad \text{(b) For any } \lambda \in \mathbb{F}\text{, } \lambda \text{ is an eigenvalue of } T \text{ if and only if } \overline{\lambda} \text{ is an eigenvalue of } T^*.
\end{align}
$$
(see [[Proof of Minimal Polynomial and Eigenvalue Conjugation of the Adjoint]])

---
# Self-Adjoint and Skew-Adjoint Operators

### Definitions and Reality of Eigenvalues
Focusing now on operators $T \in \mathcal{L}(V)$, two distinguished classes arise by analogy with real numbers ($z = \overline{z}$) and purely imaginary numbers ($z = -\overline{z}$) in $\mathbb{C}$:
$$
\begin{align}
& \textbf{Definition: Self-Adjoint and Skew-Adjoint Operators} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional inner product space over } \mathbb{F}\text{, and let } T \in \mathcal{L}(V). \\[3.5mm]
& \qquad \text{(a) } T \text{ is called \textit{self-adjoint} (or \textit{Hermitian} when } \mathbb{F} = \mathbb{C}\text{) if } T = T^*. \\[2mm]
& \qquad \text{(b) } T \text{ is called \textit{skew-adjoint} (or \textit{skew}) if } T^* = -T.
\end{align}
$$
Equivalently, $T \in \mathcal{L}(V)$ is self-adjoint if and only if $\langle Tv, w \rangle = \langle v, Tw \rangle$ for all $v, w \in V$, and skew-adjoint if and only if $\langle Tv, w \rangle = -\langle v, Tw \rangle$ for all $v, w \in V$. By *Theorem: Matrix Representation of the Adjoint in Orthonormal Bases*, an operator $T \in \mathcal{L}(V)$ is self-adjoint if and only if its matrix $\mathcal{M}(T)$ with respect to any orthonormal basis satisfies $\mathcal{M}(T) = \mathcal{M}(T)^*$.

##### Canonical Matrix Criterion for Self-Adjointness (Axler 7.11)
Let $c \in \mathbb{F}$ and let $T \in \mathcal{L}(\mathbb{F}^2)$ be the operator whose matrix with respect to the standard orthonormal basis is
$$
\begin{gather}
\mathcal{M}(T) = \begin{pmatrix} 2 & c \\ 3 & 7 \end{pmatrix}, \qquad \text{so that} \qquad \mathcal{M}(T^*) = \mathcal{M}(T)^* = \begin{pmatrix} 2 & 3 \\ \overline{c} & 7 \end{pmatrix}. \tag{4}
\end{gather}
$$
Comparing entries shows that $\mathcal{M}(T) = \mathcal{M}(T^*)$ if and only if $c = 3$. In particular, when $\mathbb{F} = \mathbb{C}$, the diagonal entries of any self-adjoint matrix in an orthonormal basis must be real ($a_{jj} = \overline{a_{jj}}$).

Just as real numbers satisfy $z = \overline{z}$, every eigenvalue of a self-adjoint operator must lie in $\mathbb{R}$, even when the underlying vector space is complex:
$$
\begin{align}
& \textbf{Theorem: Reality of Eigenvalues of Self-Adjoint Operators} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional inner product space over } \mathbb{F}\text{, and let } T \in \mathcal{L}(V) \text{ be self-adjoint.} \\[2mm]
& \quad \text{Then every eigenvalue of } T \text{ is real.}
\end{align}
$$
(see [[Proof of Reality of Eigenvalues of Self-Adjoint Operators]])

>[!example]- Example: Hermitian Momentum-Coupled Two-Level Hamiltonian on $\mathbb{C}^2$ (Quantum Mechanics)
>In quantum mechanics, a two-level spin or qubit system is modeled on the Hilbert space $\mathcal{H} := \mathbb{C}^2$ equipped with the standard complex inner product $\langle u, v \rangle := u_1 \overline{v_1} + u_2 \overline{v_2}$. Consider the Hamiltonian operator $H \in \mathcal{L}(\mathbb{C}^2)$ whose matrix with respect to the standard orthonormal basis $(e_1, e_2)$ is
>$$
>\begin{gather}
>\mathcal{M}(H) = \begin{pmatrix} 3 & 1 - 2i \\ 1 + 2i & 3 \end{pmatrix}. \tag{5}
>\end{gather}
>$$
>
>**Step 1 (Verify Self-Adjointness):**
>Taking the conjugate transpose of $\mathcal{M}(H)$ gives
>$$
>\begin{gather}
>\mathcal{M}(H^*) = \mathcal{M}(H)^* = \begin{pmatrix} \overline{3} & \overline{1 + 2i} \\ \overline{1 - 2i} & \overline{3} \end{pmatrix} = \begin{pmatrix} 3 & 1 - 2i \\ 1 + 2i & 3 \end{pmatrix} = \mathcal{M}(H). \tag{6}
>\end{gather}
>$$
>By *Theorem: Matrix Representation of the Adjoint in Orthonormal Bases*, $H^* = H$, so $H$ is self-adjoint (Hermitian).
>
>**Step 2 (Verify Real Energy Expectation Values):**
>For any normalized quantum state $\psi = (\psi_1, \psi_2) \in \mathbb{C}^2$ with $\|\psi\|^2 = |\psi_1|^2 + |\psi_2|^2 = 1$, the quadratic form $\langle H\psi, \psi \rangle$ evaluates to
>$$
>\begin{aligned}
>\langle H\psi, \psi \rangle &= \big(3\psi_1 + (1 - 2i)\psi_2\big)\overline{\psi_1} + \big((1 + 2i)\psi_1 + 3\psi_2\big)\overline{\psi_2} \\
>&= 3(|\psi_1|^2 + |\psi_2|^2) + \overline{(1 + 2i)\psi_1\overline{\psi_2}} + (1 + 2i)\psi_1\overline{\psi_2} \\
>&= 3 + 2\operatorname{Re}\big((1 + 2i)\psi_1 \overline{\psi_2}\big) \in \mathbb{R},
>\end{aligned}
>$$
>confirming that every energy expectation value is real despite complex off-diagonal couplings.
>
>**Step 3 (Compute Real Eigenvalues and Orthogonal Stationary States):**
>Suppose $H\psi = \lambda \psi$ for a nonzero vector $\psi = (\psi_1, \psi_2) \in \mathbb{C}^2$ and $\lambda \in \mathbb{C}$. The eigenvalue system reads
>$$
>\begin{gather}
>(3 - \lambda)\psi_1 + (1 - 2i)\psi_2 = 0, \qquad (1 + 2i)\psi_1 + (3 - \lambda)\psi_2 = 0. \tag{7}
>\end{gather}
>$$
>If $\lambda = 3$, the first equation forces $\psi_2 = 0$ and the second forces $\psi_1 = 0$, contradicting $\psi \neq 0$. Thus $\lambda \neq 3$, so $\psi_1 = -\frac{1 - 2i}{3 - \lambda}\psi_2$. Substituting into the second equation gives
>$$
>\begin{gather}
>\left(-\frac{(1 + 2i)(1 - 2i)}{3 - \lambda} + (3 - \lambda)\right)\psi_2 = 0 \quad \Longrightarrow \quad (3 - \lambda)^2 = 1^2 + 2^2 = 5, \tag{8}
>\end{gather}
>$$
>because $\psi_2 = 0$ would again force $\psi_1 = 0$. Therefore, the energy eigenvalues are $\lambda_1 = 3 + \sqrt{5}$ and $\lambda_2 = 3 - \sqrt{5}$, both strictly real in accordance with *Theorem: Reality of Eigenvalues of Self-Adjoint Operators*.
>
>Substituting $\lambda_1 = 3 + \sqrt{5}$ into $\psi_1 = -\frac{1 - 2i}{3 - \lambda}\psi_2$ yields $\psi_1 = \frac{1 - 2i}{\sqrt{5}}\psi_2$; choosing $\psi_2 = \sqrt{5}$ gives the eigenvector $v_1 := (1 - 2i, \sqrt{5})$. Similarly, $\lambda_2 = 3 - \sqrt{5}$ yields $\psi_1 = -\frac{1 - 2i}{\sqrt{5}}\psi_2$; choosing $\psi_2 = \sqrt{5}$ gives $v_2 := (-1 + 2i, \sqrt{5})$. Their inner product is
>$$
>\begin{gather}
>\langle v_1, v_2 \rangle = (1 - 2i)\overline{(-1 + 2i)} + \sqrt{5}\cdot\sqrt{5} = (1 - 2i)(-1 - 2i) + 5 = -(1 + 4) + 5 = 0, \tag{9}
>\end{gather}
>$$
>confirming that the two energy eigenstates are orthogonal.

### Quadratic-Form Characterizations and Algebraic Closure
The scalar quantity $\langle Tv, v \rangle$—known as the *quadratic form* (or Rayleigh-type form) associated with $T \in \mathcal{L}(V)$—exhibits a sharp dichotomy between real and complex inner product spaces. Over $\mathbb{C}$, polarization reconstructs $\langle Tu, w \rangle$ from values $\langle Tv, v \rangle$, so vanishing of the quadratic form on all vectors forces $T$ itself to vanish:
$$
\begin{align}
& \textbf{Lemma: Complex Quadratic-Form Vanishing Criterion} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional complex inner product space (}\mathbb{F} = \mathbb{C}\text{), and let } T \in \mathcal{L}(V). \text{ Then:} \\[3.5mm]
& \qquad \qquad \langle Tv, v \rangle = 0 \text{ for every } v \in V \quad \Longleftrightarrow \quad T = 0.
\end{align}
$$
(see [[Proof of Complex Quadratic-Form Vanishing Criterion]])

Applying *Lemma: Complex Quadratic-Form Vanishing Criterion* to the difference $T - T^*$ yields a complete characterization of Hermitian operators via the reality of their quadratic forms:
$$
\begin{align}
& \textbf{Theorem: Complex Quadratic-Form Characterization of Self-Adjointness} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional complex inner product space (}\mathbb{F} = \mathbb{C}\text{), and let } T \in \mathcal{L}(V). \text{ Then:} \\[3.5mm]
& \qquad \qquad T \text{ is self-adjoint} \quad \Longleftrightarrow \quad \langle Tv, v \rangle \in \mathbb{R} \text{ for every } v \in V.
\end{align}
$$
(see [[Proof of Complex Quadratic-Form Characterization of Self-Adjointness]])

>[!warning]+ Warning: Failure of Quadratic-Form Criteria for General Operators over $\mathbb{R}$
>Both *Lemma: Complex Quadratic-Form Vanishing Criterion* and *Theorem: Complex Quadratic-Form Characterization of Self-Adjointness* fail on real inner product spaces ($\mathbb{F} = \mathbb{R}$):
>1. Let $R \in \mathcal{L}(\mathbb{R}^2)$ be counterclockwise rotation by $90^\circ$, defined by $R(x, y) := (-y, x)$. Then $\langle R(x, y), (x, y) \rangle = -yx + xy = 0$ for every $(x, y) \in \mathbb{R}^2$, yet $R \neq 0$.
>2. Every operator $T \in \mathcal{L}(V)$ on a real inner product space automatically satisfies $\langle Tv, v \rangle \in \mathbb{R}$ for all $v \in V$, regardless of whether $T$ is self-adjoint.

If $T$ is already assumed to be self-adjoint, however, real polarization recovers $\langle Tu, w \rangle$ from $\langle Tv, v \rangle$ over both $\mathbb{R}$ and $\mathbb{C}$:
$$
\begin{align}
& \textbf{Proposition: Real and Complex Quadratic-Form Vanishing for Self-Adjoint Operators} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional inner product space over } \mathbb{F}\text{, and let } T \in \mathcal{L}(V) \text{ be self-adjoint.} \\[2mm]
& \quad \text{Then:} \\[3.5mm]
& \qquad \qquad \langle Tv, v \rangle = 0 \text{ for every } v \in V \quad \Longleftrightarrow \quad T = 0.
\end{align}
$$
(see [[Proof of Real and Complex Quadratic-Form Vanishing for Self-Adjoint Operators]])

Self-adjoint operators are closed under real linear combinations and inversion, while products of self-adjoint operators remain self-adjoint precisely when the factors commute:
$$
\begin{align}
& \textbf{Proposition: Algebraic Closure, Commutativity of Products, and Inversion of Self-Adjoint Operators} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional inner product space over } \mathbb{F}\text{, and let } S, T \in \mathcal{L}(V) \text{ be self-adjoint.} \\[2mm]
& \quad \text{Then:} \\[3.5mm]
& \qquad \text{(a) If } \mathbb{F} = \mathbb{R}\text{, the set of self-adjoint operators on } V \text{ is a subspace of } \mathcal{L}(V) \text{ of dimension } \frac{n(n+1)}{2}\text{,} \\[2mm]
& \qquad \quad \text{where } n := \dim V\text{; if } \mathbb{F} = \mathbb{C}\text{, the set of self-adjoint operators on } V \text{ is not a subspace of } \mathcal{L}(V). \\[2mm]
& \qquad \text{(b) } ST \text{ is self-adjoint} \iff ST = TS. \\[2mm]
& \qquad \text{(c) If } T \text{ is invertible, then } T \text{ is self-adjoint} \iff T^{-1} \text{ is self-adjoint.}
\end{align}
$$
(see [[Proof of Algebraic Closure, Commutativity of Products, and Inversion of Self-Adjoint Operators]])

>[!info]+ Remark: Real Subspace vs. Complex Non-Subspace (Axler Ex. 7A.16–17)
>When $\mathbb{F} = \mathbb{C}$, the identity operator $I \in \mathcal{L}(V)$ is self-adjoint, yet $(iI)^* = -iI \neq iI$. Because the set of self-adjoint operators fails closure under complex scalar multiplication, it is not a complex subspace of $\mathcal{L}(V)$ (though it is a real vector space over $\mathbb{R}$).

---
# Normal Operators

### Definition, Norm-Equality, and Subspace Structure
Relaxing the condition $T = T^*$ to commutativity between $T$ and $T^*$ defines the broader class of *normal* operators:
$$
\begin{align}
& \textbf{Definition: Normal Operator} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional inner product space over } \mathbb{F}. \\[2mm]
& \quad \text{An operator } T \in \mathcal{L}(V) \text{ is called \textit{normal} if it commutes with its adjoint:} \\[3.5mm]
& \qquad \qquad T T^* = T^* T.
\end{align}
$$
Every self-adjoint operator is normal (since $T^* = T$ implies $TT^* = T^2 = T^*T$), and every skew-adjoint operator is normal (since $T^* = -T$ implies $TT^* = -T^2 = T^*T$).

##### Canonical Example of a Normal, Non-Self-Adjoint Operator (Axler 7.19)
Let $T \in \mathcal{L}(\mathbb{F}^2)$ be defined by $T(w, z) := (2w - 3z, \, 3w + 2z)$. Relative to the standard orthonormal basis,
$$
\begin{gather}
\mathcal{M}(T) = \begin{pmatrix} 2 & -3 \\ 3 & 2 \end{pmatrix}, \qquad \mathcal{M}(T^*) = \begin{pmatrix} 2 & 3 \\ -3 & 2 \end{pmatrix}. \tag{10}
\end{gather}
$$
Because $\mathcal{M}(T) \neq \mathcal{M}(T^*)$, $T$ is not self-adjoint. Nevertheless, multiplying the matrices in either order yields
$$
\begin{gather}
\mathcal{M}(TT^*) = \begin{pmatrix} 2 & -3 \\ 3 & 2 \end{pmatrix}\begin{pmatrix} 2 & 3 \\ -3 & 2 \end{pmatrix} = \begin{pmatrix} 13 & 0 \\ 0 & 13 \end{pmatrix} = \begin{pmatrix} 2 & 3 \\ -3 & 2 \end{pmatrix}\begin{pmatrix} 2 & -3 \\ 3 & 2 \end{pmatrix} = \mathcal{M}(T^*T), \tag{11}
\end{gather}
$$
so $TT^* = T^*T$ and $T$ is normal.

```tikz
\begin{document}
\begin{tikzpicture}[scale=1.0, thick]
  % Centered Top Title
  \node[font=\bfseries] at (4.5, 5.2) {Operator-Class Inclusion Hierarchy in $\mathcal{L}(V)$ ($\mathbb{F} = \mathbb{C}$)};

  % Outer set L(V)
  \draw[brown, fill=brown!6, rounded corners=8pt] (0, 0) rectangle (9.0, 4.6);
  \node[brown, font=\bfseries] at (4.5, 4.25) {All Linear Operators $\mathcal{L}(V)$};

  % Normal Operators
  \draw[teal, fill=teal!8, rounded corners=6pt] (0.55, 0.4) rectangle (8.45, 3.85);
  \node[teal, font=\bfseries] at (4.5, 3.45) {Normal Operators ($T T^* = T^* T$)};

  % Self-Adjoint Operators
  \draw[orange, fill=orange!12, rounded corners=5pt] (1.0, 0.8) rectangle (4.2, 2.9);
  \node[orange, font=\bfseries] at (2.6, 2.35) {Self-Adjoint};
  \node[orange] at (2.6, 1.85) {$T^* = T$};
  \node[orange, font=\small] at (2.6, 1.25) {Real eigenvalues};

  % Skew-Adjoint Operators
  \draw[purple, fill=purple!12, rounded corners=5pt] (4.8, 0.8) rectangle (8.0, 2.9);
  \node[purple, font=\bfseries] at (6.4, 2.35) {Skew-Adjoint};
  \node[purple] at (6.4, 1.85) {$T^* = -T$};
  \node[purple, font=\small] at (6.4, 1.25) {Imaginary eigenvalues};

  % Zero Operator note at intersection
  \node[red, font=\bfseries] at (4.5, 0.58) {Intersection: $\{0\}$};
\end{tikzpicture}
\end{document}
```

>[!warning]+ Warning: The Set of Normal Operators Is Not a Subspace (Axler Ex. 7A.18)
>Whenever $\dim V \ge 2$, the set of normal operators on $V$ is not closed under addition and therefore is not a subspace of $\mathcal{L}(V)$. In an orthonormal basis containing two vectors $e_1, e_2$, the operators with upper-left $2 \times 2$ blocks $A = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$ and $B = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ (extended by zero) are normal—$A$ is self-adjoint and $B$ is skew-adjoint—yet $A + B$ has block $\begin{pmatrix} 1 & 1 \\ -1 & 0 \end{pmatrix}$, for which $(A+B)(A+B)^* = \begin{pmatrix} 2 & -1 \\ -1 & 1 \end{pmatrix} \neq \begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix} = (A+B)^*(A+B)$.

Applying *Proposition: Real and Complex Quadratic-Form Vanishing for Self-Adjoint Operators* to the self-adjoint commutator $T^*T - TT^*$ reveals that normality is completely equivalent to $T$ and $T^*$ having equal action norms on every vector:
$$
\begin{align}
& \textbf{Theorem: Norm-Equality Characterization of Normal Operators} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional inner product space over } \mathbb{F}\text{, and let } T \in \mathcal{L}(V). \text{ Then:} \\[3.5mm]
& \qquad \qquad T \text{ is normal} \quad \Longleftrightarrow \quad \|Tv\| = \|T^* v\| \text{ for every } v \in V.
\end{align}
$$
(see [[Proof of Norm-Equality Characterization of Normal Operators]])

>[!danger]+ Intuition: Symmetry of Stretching Under $T$ and $T^*$
>An arbitrary operator $T$ can stretch a vector $v$ while $T^*$ contracts it, or vice versa. *Theorem: Norm-Equality Characterization of Normal Operators* states that an operator is normal precisely when $T$ and its adjoint $T^*$ preserve the exact same length $\|Tv\| = \|T^*v\|$ on every vector $v \in V$. In particular, $Tv = 0_V$ if and only if $T^*v = 0_V$.

From *Theorem: Norm-Equality Characterization of Normal Operators* and *Theorem: Four Fundamental Subspace Relations for the Adjoint*, normal operators inherit matching null spaces, matching ranges, orthogonal direct-sum splitting of $V$, and shared eigenvectors with conjugate eigenvalues:
$$
\begin{align}
& \textbf{Theorem: Null Space, Range, Shift, and Eigenvector Properties of Normal Operators} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional inner product space over } \mathbb{F}\text{, and let } T \in \mathcal{L}(V) \text{ be normal. Then:} \\[3.5mm]
& \qquad \text{(a) } \operatorname{null} T = \operatorname{null} T^*. \\[2mm]
& \qquad \text{(b) } \operatorname{range} T = \operatorname{range} T^*. \\[2mm]
& \qquad \text{(c) } V = \operatorname{null} T \oplus \operatorname{range} T. \\[2mm]
& \qquad \text{(d) } T - \lambda I \text{ is normal for every } \lambda \in \mathbb{F}. \\[2mm]
& \qquad \text{(e) For every } v \in V \text{ and } \lambda \in \mathbb{F}\text{, } Tv = \lambda v \iff T^* v = \overline{\lambda} v.
\end{align}
$$
(see [[Proof of Null Space, Range, Shift, and Eigenvector Properties of Normal Operators]])

>[!info]+ Remark: One-Sided Inequality (Hyponormal Operators) in Finite Dimensions (Axler Ex. 7A.19)
>In finite dimensions, even the one-sided inequality $\|T^* v\| \le \|Tv\|$ for all $v \in V$ forces $T$ to be normal (by taking norms over an orthonormal basis or analyzing the non-negative self-adjoint operator $T^*T - TT^*$). In infinite-dimensional Hilbert spaces, this implication fails, giving rise to *hyponormal operators* such as the unilateral shift.

Part (e) of *Theorem: Null Space, Range, Shift, and Eigenvector Properties of Normal Operators* immediately forces eigenvectors corresponding to distinct eigenvalues of a normal (and hence of any self-adjoint) operator to be orthogonal:
$$
\begin{align}
& \textbf{Theorem: Orthogonality of Eigenvectors for Distinct Eigenvalues of Normal Operators} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional inner product space over } \mathbb{F}\text{, and let } T \in \mathcal{L}(V) \text{ be normal.} \\[2mm]
& \quad \text{Then eigenvectors of } T \text{ corresponding to distinct eigenvalues are orthogonal.}
\end{align}
$$
(see [[Proof of Orthogonality of Eigenvectors for Distinct Eigenvalues of Normal Operators]])

>[!example]- Example: Circulant Discrete Convolution Operator on $\mathbb{C}^3$ (Electrical Engineering / Signal Processing)
>In discrete-time signal processing, a 3-point periodic signal $z = (z_1, z_2, z_3) \in \mathbb{C}^3$ (with the standard complex inner product) is passed through a circular finite-impulse-response filter $T \in \mathcal{L}(\mathbb{C}^3)$ with impulse response $(2, 1, 0)$:
>$$
>\begin{gather}
>T(z_1, z_2, z_3) := (2z_1 + z_3, \; 2z_2 + z_1, \; 2z_3 + z_2). \tag{12}
>\end{gather}
>$$
>
>**Step 1 (Compute the Adjoint and Verify Normality):**
>With respect to the standard orthonormal basis of $\mathbb{C}^3$, the matrix of $T$ and its conjugate transpose are
>$$
>\begin{gather}
>\mathcal{M}(T) = \begin{pmatrix} 2 & 0 & 1 \\ 1 & 2 & 0 \\ 0 & 1 & 2 \end{pmatrix}, \qquad \mathcal{M}(T^*) = \begin{pmatrix} 2 & 1 & 0 \\ 0 & 2 & 1 \\ 1 & 0 & 2 \end{pmatrix}. \tag{13}
>\end{gather}
>$$
>Thus $T^*(z_1, z_2, z_3) = (2z_1 + z_2, \; 2z_2 + z_3, \; 2z_3 + z_1)$, which represents the time-reversed matched filter. Since $\mathcal{M}(T) \neq \mathcal{M}(T^*)$, $T$ is not self-adjoint. Direct matrix multiplication gives
>$$
>\begin{gather}
>\mathcal{M}(TT^*) = \begin{pmatrix} 5 & 2 & 2 \\ 2 & 5 & 2 \\ 2 & 2 & 5 \end{pmatrix} = \mathcal{M}(T^*T), \tag{14}
>\end{gather}
>$$
>so $TT^* = T^*T$ and $T$ is normal.
>
>**Step 2 (Verify Norm Equality on a Test Signal):**
>For the signal $z = (1, 0, -1)$, $Tz = (1, 1, -2)$ and $T^*z = (2, -1, -1)$. Their norms satisfy
>$$
>\begin{gather}
>\|Tz\|^2 = 1^2 + 1^2 + (-2)^2 = 6 = 2^2 + (-1)^2 + (-1)^2 = \|T^*z\|^2, \tag{15}
>\end{gather}
>$$
>illustrating *Theorem: Norm-Equality Characterization of Normal Operators*.
>
>**Step 3 (Diagonalize via Discrete Fourier Modes and Verify Shared Eigenvectors):**
>Let $\omega := e^{2\pi i / 3} = -\frac{1}{2} + i\frac{\sqrt{3}}{2}$, so that $\omega^3 = 1$, $1 + \omega + \omega^2 = 0$, and $\overline{\omega} = \omega^2$. Define the three discrete Fourier basis vectors $f_0 := (1, 1, 1)$, $f_1 := (1, \omega, \omega^2)$, and $f_2 := (1, \omega^2, \omega)$. Evaluating $T$ and $T^*$ on each mode gives:
>- $T f_0 = (3, 3, 3) = 3 f_0$ and $T^* f_0 = (3, 3, 3) = \overline{3} f_0$.
>- $T f_1 = (2 + \omega^2, \, 2\omega + 1, \, 2\omega^2 + \omega) = (2 + \omega^2)(1, \omega, \omega^2) = \lambda_1 f_1$, where $\lambda_1 := 2 + \omega^2 = \frac{3}{2} - i\frac{\sqrt{3}}{2}$, and $T^* f_1 = (2 + \omega, \, 2\omega + \omega^2, \, 2\omega^2 + 1) = (2 + \omega) f_1 = \overline{\lambda_1} f_1$.
>- $T f_2 = (2 + \omega, \, 2\omega^2 + 1, \, 2\omega + \omega^2) = (2 + \omega) f_2 = \lambda_2 f_2$, where $\lambda_2 := 2 + \omega = \frac{3}{2} + i\frac{\sqrt{3}}{2}$, and $T^* f_2 = (2 + \omega^2) f_2 = \overline{\lambda_2} f_2$.
>
>All three modes satisfy *Theorem: Null Space, Range, Shift, and Eigenvector Properties of Normal Operators*(e). Moreover, because $3, \lambda_1, \lambda_2$ are distinct, *Theorem: Orthogonality of Eigenvectors for Distinct Eigenvalues of Normal Operators* guarantees mutual orthogonality, verified directly by $\langle f_0, f_1 \rangle = 1 + \overline{\omega} + \overline{\omega^2} = 1 + \omega^2 + \omega = 0$ and $\langle f_1, f_2 \rangle = 1 + \omega\overline{\omega^2} + \omega^2\overline{\omega} = 1 + \omega^2 + \omega = 0$.

### Cartesian Decomposition and Orthogonal Projections
Every complex number $z \in \mathbb{C}$ decomposes uniquely as $z = a + ib$ with real and imaginary parts $a = \frac{1}{2}(z + \overline{z})$ and $b = \frac{1}{2i}(z - \overline{z})$. On a complex inner product space, every operator $T \in \mathcal{L}(V)$ admits the same Cartesian decomposition $T = A + iB$ into self-adjoint parts, and $T$ is normal precisely when those parts commute:
$$
\begin{align}
& \textbf{Theorem: Cartesian Decomposition Characterization of Normal Operators} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional complex inner product space (}\mathbb{F} = \mathbb{C}\text{), and let } T \in \mathcal{L}(V). \\[2mm]
& \quad \text{Then } T \text{ is normal if and only if there exist commuting self-adjoint operators } A, B \in \mathcal{L}(V) \text{ such that:} \\[3.5mm]
& \qquad \qquad T = A + iB \qquad \text{(specifically, } A = \frac{T + T^*}{2} \text{ and } B = \frac{T - T^*}{2i}\text{).}
\end{align}
$$
(see [[Proof of Cartesian Decomposition Characterization of Normal Operators]])

>[!info]+ Remark: Real Cartesian Decomposition via Self-Adjoint and Skew-Adjoint Parts (Axler Ex. 7A.12)
>Over either $\mathbb{F} = \mathbb{R}$ or $\mathbb{F} = \mathbb{C}$, an operator $T \in \mathcal{L}(V)$ always decomposes uniquely as $T = A + B$ where $A := \frac{1}{2}(T + T^*)$ is self-adjoint and $B := \frac{1}{2}(T - T^*)$ is skew-adjoint. A direct calculation shows $AB - BA = \frac{1}{2}(T^*T - TT^*)$, so $T$ is normal if and only if $A$ and $B$ commute.

>[!example]- Example: Velocity-Gradient Tensor Decomposition ($L = A + B$) on $\mathbb{R}^3$ (Fluid Mechanics / Continuum Mechanics)
>In continuum fluid mechanics, the local kinematics of a velocity field around a fluid parcel are governed by the velocity-gradient operator $L \in \mathcal{L}(\mathbb{R}^3)$ (with the standard Euclidean inner product), given in the standard orthonormal basis by
>$$
>\begin{gather}
>\mathcal{M}(L) = \begin{pmatrix} 2 & 4 & -2 \\ 0 & -1 & 5 \\ 2 & 1 & -1 \end{pmatrix}. \tag{16}
>\end{gather}
>$$
>
>**Step 1 (Decompose into Rate-of-Strain $A$ and Spin/Vorticity $B$):**
>Taking the transpose gives $\mathcal{M}(L^*) = \mathcal{M}(L)^{\mathrm{t}}$. Forming the self-adjoint part $A := \frac{1}{2}(L + L^*)$ and the skew-adjoint part $B := \frac{1}{2}(L - L^*)$ yields
>$$
>\begin{gather}
>\mathcal{M}(A) = \begin{pmatrix} 2 & 2 & 0 \\ 2 & -1 & 3 \\ 0 & 3 & -1 \end{pmatrix}, \qquad \mathcal{M}(B) = \begin{pmatrix} 0 & 2 & -2 \\ -2 & 0 & 2 \\ 2 & -2 & 0 \end{pmatrix}. \tag{17}
>\end{gather}
>$$
>By inspection, $A^* = A$, $B^* = -B$, and $L = A + B$.
>
>**Step 2 (Show Zero Power Contribution from the Spin Tensor $B$):**
>For every $v \in \mathbb{R}^3$, skew-adjointness implies $\langle Bv, v \rangle = \langle v, B^*v \rangle = -\langle v, Bv \rangle = -\langle Bv, v \rangle$, so $\langle Bv, v \rangle = 0$. Consequently, the stretching rate along $v$ depends solely on the self-adjoint strain-rate tensor $A$:
>$$
>\begin{gather}
>\langle Lv, v \rangle = \langle Av, v \rangle + \langle Bv, v \rangle = \langle Av, v \rangle. \tag{18}
>\end{gather}
>$$
>
>**Step 3 (Test Normality via the Commutator $AB - BA$):**
>Computing the matrix products $\mathcal{M}(AB)$ and $\mathcal{M}(BA)$ gives
>$$
>\begin{gather}
>\mathcal{M}(AB) = \begin{pmatrix} -4 & 4 & 0 \\ 8 & -2 & -6 \\ -8 & 2 & 6 \end{pmatrix}, \qquad \mathcal{M}(BA) = \begin{pmatrix} 4 & -8 & 8 \\ -4 & 2 & -2 \\ 0 & 6 & -6 \end{pmatrix}. \tag{19}
>\end{gather}
>$$
>Because $AB \neq BA$, the strain-rate and spin operators do not commute, so $L$ is not normal. Indeed, for $e_1 = (1, 0, 0)$, $Le_1 = (2, 0, 2)$ satisfies $\|Le_1\|^2 = 8$, whereas $L^* e_1 = (2, 4, -2)$ satisfies $\|L^* e_1\|^2 = 24 \neq 8$, violating *Theorem: Norm-Equality Characterization of Normal Operators*.

In [[Chapter 3 - Orthogonal Complements and Minimization Problems]], an orthogonal projection $P_U$ onto a subspace $U \subseteq V$ was shown to be an idempotent ($P_U^2 = P_U$) that is self-adjoint. Conversely, self-adjointness and normality each single out orthogonal projections among all idempotent operators on $V$:
$$
\begin{align}
& \textbf{Proposition: Characterization of Orthogonal Projections via Self-Adjoint and Normal Idempotents} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional inner product space over } \mathbb{F}\text{, and let } P \in \mathcal{L}(V) \text{ satisfy } P^2 = P. \\[2mm]
& \quad \text{Then the following three statements are equivalent:} \\[3.5mm]
& \qquad \text{(a) } P \text{ is self-adjoint.} \\[2mm]
& \qquad \text{(b) } P \text{ is normal.} \\[2mm]
& \qquad \text{(c) There exists a subspace } U \text{ of } V \text{ such that } P = P_U \text{ (the orthogonal projection of } V \text{ onto } U\text{).}
\end{align}
$$
(see [[Proof of Characterization of Orthogonal Projections via Self-Adjoint and Normal Idempotents]])

---
# Cross-Disciplinary Worked Applications

>[!example]- Example: Adjoint of the First-Order Periodic Finite-Difference Operator on $\mathbb{R}^4$ (Structural Engineering / PDE Discretization)
>In finite-difference discretizations of one-dimensional periodic structural rings or advection-diffusion equations, nodal displacements are represented on $\mathbb{R}^4$ with the standard Euclidean inner product. Define the forward finite-difference operator $D_+ \in \mathcal{L}(\mathbb{R}^4)$ (with unit grid spacing) by
>$$
>\begin{gather}
>D_+(x_1, x_2, x_3, x_4) := (x_2 - x_1, \; x_3 - x_2, \; x_4 - x_3, \; x_1 - x_4). \tag{20}
>\end{gather}
>$$
>
>**Step 1 (Derive $D_+^*$ via Discrete Integration by Parts):**
>For arbitrary $x = (x_1, x_2, x_3, x_4) \in \mathbb{R}^4$ and $y = (y_1, y_2, y_3, y_4) \in \mathbb{R}^4$, regrouping terms in the inner product yields
>$$
>\begin{aligned}
>\langle D_+ x, y \rangle &= (x_2 - x_1)y_1 + (x_3 - x_2)y_2 + (x_4 - x_3)y_3 + (x_1 - x_4)y_4 \\
>&= x_1(y_4 - y_1) + x_2(y_1 - y_2) + x_3(y_2 - y_3) + x_4(y_3 - y_4) \\
>&= \langle x, (y_4 - y_1, \, y_1 - y_2, \, y_2 - y_3, \, y_3 - y_4) \rangle.
>\end{aligned}
>$$
>Thus $D_+^*(y_1, y_2, y_3, y_4) = (y_4 - y_1, \, y_1 - y_2, \, y_2 - y_3, \, y_3 - y_4) = -D_- y$, where $D_-$ is the backward finite-difference operator.
>
>**Step 2 (Apply the Four Fundamental Subspace Relations):**
>Setting $D_+ x = 0$ gives $x_1 = x_2 = x_3 = x_4$, so $\operatorname{null} D_+ = \operatorname{span}\big((1, 1, 1, 1)\big)$ (rigid-body translations, $\dim \operatorname{null} D_+ = 1$). Similarly, $D_+^* y = 0$ gives $y_1 = y_2 = y_3 = y_4$, so $\operatorname{null} D_+^* = \operatorname{span}\big((1, 1, 1, 1)\big)$ ($\dim \operatorname{null} D_+^* = 1$). By *Theorem: Four Fundamental Subspace Relations for the Adjoint*(d),
>$$
>\begin{gather}
>\operatorname{range} D_+ = (\operatorname{null} D_+^*)^\perp = \{(z_1, z_2, z_3, z_4) \in \mathbb{R}^4 : z_1 + z_2 + z_3 + z_4 = 0\}, \tag{21}
>\end{gather}
>$$
>which characterizes the $3$-dimensional subspace of self-equilibrated (zero-net-force) loads. In accordance with *Corollary: Injectivity, Surjectivity, and Rank–Nullity Duality of the Adjoint*, $\dim \operatorname{range} D_+ = 3 = \dim \operatorname{range} D_+^*$.
>
>**Step 3 (Verify Normality of $D_+$ and Self-Adjointness of the Discrete Laplacian):**
>Writing $D_+ = S - I$ where $S(x_1, x_2, x_3, x_4) := (x_2, x_3, x_4, x_1)$ satisfies $S^* = S^{-1}$, one obtains
>$$
>\begin{gather}
>D_+^* D_+ = (S^{-1} - I)(S - I) = 2I - S - S^{-1} = (S - I)(S^{-1} - I) = D_+ D_+^*, \tag{22}
>\end{gather}
>$$
>showing that $D_+$ is normal. Furthermore, the discrete periodic Laplacian $L := D_+^* D_+ = -D_- D_+$ is self-adjoint by *Theorem: Algebraic Properties of the Adjoint*(c)–(d): $L^* = (D_+^* D_+)^* = D_+^* (D_+^*)^* = D_+^* D_+ = L$.

>[!example]- Example: Symmetric vs. Asymmetric Cross-Impact Liquidity Operator on $\mathbb{R}^3$ (Quantitative Finance)
>In optimal execution modeling across three correlated assets over $\mathbb{R}^3$ with the standard Euclidean inner product, a trade-rate vector $q = (q_1, q_2, q_3) \in \mathbb{R}^3$ generates instantaneous price impact $Tq \in \mathbb{R}^3$ via a linear market-impact operator $T \in \mathcal{L}(\mathbb{R}^3)$.
>
>**Step 1 (Symmetric, No-Arbitrage Impact Operator):**
>Consider first the operator $T_1 \in \mathcal{L}(\mathbb{R}^3)$ whose matrix in the standard orthonormal basis is
>$$
>\begin{gather}
>\mathcal{M}(T_1) = \begin{pmatrix} 4 & 1 & -1 \\ 1 & 5 & 2 \\ -1 & 2 & 3 \end{pmatrix}. \tag{23}
>\end{gather}
>$$
>Because $\mathcal{M}(T_1)^* = \mathcal{M}(T_1)^{\mathrm{t}} = \mathcal{M}(T_1)$, $T_1$ is self-adjoint. Consequently, cross-impact is reciprocal ($\langle T_1 e_j, e_k \rangle = \langle e_j, T_1 e_k \rangle$), and the instantaneous execution cost $\langle T_1 q, q \rangle$ captures the entire bilinear interaction structure.
>
>**Step 2 (Asymmetric Cross-Impact Operator and Skew-Adjoint Discrepancy):**
>Now introduce an asymmetric lead-lag cross-impact term in $T_2 \in \mathcal{L}(\mathbb{R}^3)$:
>$$
>\begin{gather}
>\mathcal{M}(T_2) = \begin{pmatrix} 4 & 3 & -1 \\ -1 & 5 & 2 \\ -1 & 2 & 3 \end{pmatrix}, \qquad \mathcal{M}(T_2^*) = \begin{pmatrix} 4 & -1 & -1 \\ 3 & 5 & 2 \\ -1 & 2 & 3 \end{pmatrix}. \tag{24}
>\end{gather}
>$$
>Decomposing $T_2 = A + B$ into its self-adjoint part $A := \frac{1}{2}(T_2 + T_2^*) = T_1$ and its skew-adjoint part $B := \frac{1}{2}(T_2 - T_2^*)$ gives
>$$
>\begin{gather}
>\mathcal{M}(B) = \begin{pmatrix} 0 & 2 & 0 \\ -2 & 0 & 0 \\ 0 & 0 & 0 \end{pmatrix}. \tag{25}
>\end{gather}
>$$
>For any single portfolio trade $q \in \mathbb{R}^3$, $\langle Bq, q \rangle = 0$ because $B$ is skew-adjoint, so the single-period quadratic impact cost $\langle T_2 q, q \rangle = \langle Aq, q \rangle$ hides the asymmetry completely. Across two sequential trades $q^{(1)} = (1, 0, 0)$ and $q^{(2)} = (0, 1, 0)$, however, the bilinear cross-impact discrepancy is nonzero:
>$$
>\begin{gather}
>\langle T_2 q^{(1)}, q^{(2)} \rangle - \langle T_2 q^{(2)}, q^{(1)} \rangle = 2\langle B q^{(1)}, q^{(2)} \rangle = 2(-2) = -4 \neq 0, \tag{26}
>\end{gather}
>$$
>reflecting path-dependent round-trip cost asymmetry (price manipulation vulnerability).
>
>**Step 3 (Verify Non-Normality via Norm Inequality):**
>Evaluating $T_2$ and $T_2^*$ on $e_1 = (1, 0, 0)$ yields $T_2 e_1 = (4, -1, -1)$ and $T_2^* e_1 = (4, 3, -1)$, whence
>$$
>\begin{gather}
>\|T_2 e_1\|^2 = 4^2 + (-1)^2 + (-1)^2 = 18 \neq 26 = 4^2 + 3^2 + (-1)^2 = \|T_2^* e_1\|^2. \tag{27}
>\end{gather}
>$$
>By *Theorem: Norm-Equality Characterization of Normal Operators*, $T_2$ is not normal.

---
# Synthesis and Key Takeaways
- **Basis-Free Adjoint Duality:** Every $T \in \mathcal{L}(V, W)$ between finite-dimensional inner product spaces has a unique linear adjoint $T^* \in \mathcal{L}(W, V)$ satisfying $\langle Tv, w \rangle = \langle v, T^*w \rangle$, which reduces to the conjugate transpose $\mathcal{M}(T)^*$ in orthonormal bases and pairs orthogonal complements via $\operatorname{null} T^* = (\operatorname{range} T)^\perp$ and $\operatorname{range} T^* = (\operatorname{null} T)^\perp$.
- **Self-Adjoint Operators Mirror Real Numbers:** Self-adjoint operators ($T = T^*$) possess exclusively real eigenvalues, satisfy $\langle Tv, v \rangle = 0 \iff T = 0$ over both $\mathbb{R}$ and $\mathbb{C}$, and over $\mathbb{C}$ are completely characterized by having real quadratic forms $\langle Tv, v \rangle \in \mathbb{R}$.
- **Normal Operators Govern Orthogonal Eigenspaces:** Normal operators ($TT^* = T^*T$) preserve action norms under adjoints ($\|Tv\| = \|T^*v\|$), share null spaces, ranges, and eigenvectors (with conjugate eigenvalues) with $T^*$, have orthogonal eigenvectors for distinct eigenvalues, and decompose into commuting self-adjoint real and imaginary parts over $\mathbb{C}$.
- **Projection Bridge:** Among idempotent operators ($P^2 = P$), self-adjointness and normality are both equivalent to being an orthogonal projection $P_U$.
