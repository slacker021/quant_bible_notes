---
dg-publish: true
---
# Singular Value Decomposition
[[Chapter 2 - The Spectral Theorem]] established that every self-adjoint operator on a real inner product space and every normal operator on a complex inner product space admits an orthonormal basis of eigenvectors, reducing the operator to a diagonal matrix with respect to a single orthonormal basis. Arbitrary linear maps $T \in \mathcal{L}(V, W)$ between distinct finite-dimensional inner product spaces, however, need not be normal, need not map $V$ to itself, and may possess no eigenvalues at all when $\mathbb{F} = \mathbb{R}$. The *singular value decomposition* (SVD) resolves this limitation completely: by allowing distinct orthonormal bases in the domain $V$ and the codomain $W$, every linear map $T \in \mathcal{L}(V, W)$ is represented by a nonnegative rectangular diagonal matrix whose diagonal entries are the *singular values* of $T$.

Throughout this chapter, $\mathbb{F}$ denotes either $\mathbb{R}$ or $\mathbb{C}$ in the sense of [[Chapter 1 - Scalar Fields and Coordinate Spaces]], and $V, W$ denote nonzero finite-dimensional inner product spaces over $\mathbb{F}$ with inner products $\langle \cdot, \cdot \rangle$ and induced norms $\|\cdot\|$ as defined in [[Chapter 1 - Inner Products and Norms]]. Building upon [[Chapter 3 - Matrices]], [[Chapter 4 - Invertibility and Isomorphisms]], [[Chapter 2 - Orthonormal Bases]], [[Chapter 3 - Orthogonal Complements and Minimization Problems]], [[Chapter 1 - Self-Adjoint and Normal Operators]], [[Chapter 2 - The Spectral Theorem]], [[Chapter 3 - Positive Operators]], and [[Chapter 4 - Isometries, Unitary Operators, and Matrix Factorization]], this chapter develops the Gram operator $T^*T$, singular values and Schmidt pairs, the singular value decomposition for linear maps and for the adjoint and pseudoinverse, reduced and full matrix SVDs, norm and eigenvalue containment bounds, the Hilbert–Schmidt norm, and the unitary equivalence criterion.

---
# Singular Values and the Gram Operator

### The Gram Operator $T^*T$
Given any linear map $T \in \mathcal{L}(V, W)$, its adjoint $T^* \in \mathcal{L}(W, V)$ ([[Chapter 1 - Self-Adjoint and Normal Operators]]) composes with $T$ to form the operator $T^*T \in \mathcal{L}(V)$, known as the *Gram operator* of $T$. Even when $T$ maps between different spaces and lacks any symmetry, $T^*T$ is always a positive operator on $V$ ([[Chapter 3 - Positive Operators]]) whose null space and range encode the fundamental subspaces of $T$:
$$
\begin{align}
& \textbf{Theorem: Structural Properties of the Gram Operator } T^*T \\[5mm]
& \quad \text{Let } V \text{ and } W \text{ be finite-dimensional inner product spaces over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}, \text{ and let } T \in \mathcal{L}(V, W). \\[2mm]
& \quad \text{Then the following four statements hold:} \\[3.5mm]
& \qquad \text{(a) } T^*T \text{ is a positive operator on } V. \\[2mm]
& \qquad \text{(b) } \operatorname{null}(T^*T) = \operatorname{null} T. \\[2mm]
& \qquad \text{(c) } \operatorname{range}(T^*T) = \operatorname{range} T^*. \\[2mm]
& \qquad \text{(d) } \dim \operatorname{range} T = \dim \operatorname{range} T^* = \dim \operatorname{range}(T^*T).
\end{align}
$$
(see [[Proof of Structural Properties of the Gram Operator]])

>[!danger]+ Intuition: Symmetrizing an Arbitrary Linear Map
>For every $v \in V$, the quadratic form of $T^*T$ satisfies $\langle T^*T v, v \rangle = \langle Tv, Tv \rangle = \|Tv\|^2 \ge 0$. This single identity explains both positivity (a) and the kernel equality (b): $T^*Tv = 0$ forces $\|Tv\|^2 = 0$, so $Tv = 0$. Passing to orthogonal complements via [[Chapter 1 - Self-Adjoint and Normal Operators]] immediately identifies $\operatorname{range}(T^*T) = (\operatorname{null}(T^*T))^\perp = (\operatorname{null} T)^\perp = \operatorname{range} T^*$, preserving the rank of $T$.

### Singular Values of a Linear Map
Because $T^*T \in \mathcal{L}(V)$ is positive, [[Chapter 2 - The Spectral Theorem]] and [[Chapter 3 - Positive Operators]] guarantee that $T^*T$ is diagonalizable with respect to an orthonormal basis of $V$ and that all eigenvalues of $T^*T$ are nonnegative real numbers. Taking nonnegative square roots of these eigenvalues yields the singular values of $T$:
$$
\begin{align}
& \textbf{Definition: Singular Values of a Linear Map} \\[5mm]
& \quad \text{Let } V \text{ and } W \text{ be finite-dimensional inner product spaces over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}, \text{ and let } T \in \mathcal{L}(V, W). \\[2mm]
& \quad \text{The \textit{singular values} of } T \text{ are the nonnegative square roots of the eigenvalues of } T^*T, \\[2mm]
& \quad \text{listed in decreasing order, with each square root included as many times as the dimension} \\[2mm]
& \quad \text{of the corresponding eigenspace of } T^*T.
\end{align}
$$

>[!danger]+ Intuition: Directional Stretching Factors
>If $v \in V$ is a unit eigenvector of $T^*T$ with eigenvalue $\lambda = s^2 \ge 0$, then $\|Tv\|^2 = \langle T^*Tv, v \rangle = s^2 \|v\|^2 = s^2$, so $\|Tv\| = s$. Thus the singular values of $T$ measure the principal stretching factors of $T$ along an orthonormal set of directions in $V$. Because $\sum_\lambda \dim E(\lambda, T^*T) = \dim V$, the list of singular values of $T$ always has length $n = \dim V$, regardless of whether $\mathbb{F} = \mathbb{R}$ or $\mathbb{F} = \mathbb{C}$ and regardless of $\dim W$.

##### Illustrative Example: Singular Values of an Operator on $\mathbb{F}^4$ (Axler 7.66)
Define $T \in \mathcal{L}(\mathbb{F}^4)$ by $T(z_1, z_2, z_3, z_4) = (0, 3z_1, 2z_2, -3z_4)$. With respect to the standard inner product on $\mathbb{F}^4$, the adjoint is $T^*(w_1, w_2, w_3, w_4) = (3w_2, 2w_3, 0, -3w_4)$, so
$$
\begin{gather}
T^*T(z_1, z_2, z_3, z_4) = (9z_1, 4z_2, 0, 9z_4). \tag{1}
\end{gather}
$$
The standard basis of $\mathbb{F}^4$ diagonalizes $T^*T$, revealing eigenvalues $9, 4, 0$ with eigenspace dimensions $\dim E(9, T^*T) = 2$, $\dim E(4, T^*T) = 1$, and $\dim E(0, T^*T) = 1$. Taking nonnegative square roots gives the singular values $3, 3, 2, 0$. By contrast, the only eigenvalues of $T$ itself are $-3$ and $0$: the eigenvalues fail to detect the stretching factor $2$ in the second coordinate, whereas the singular values capture it.

##### Illustrative Example: Singular Values of a Map from $\mathbb{F}^4$ to $\mathbb{F}^3$ (Axler 7.67)
Let $T \in \mathcal{L}(\mathbb{F}^4, \mathbb{F}^3)$ have matrix with respect to the standard bases
$$
\begin{gather}
\mathcal{M}(T) = \begin{pmatrix} 0 & 0 & 0 & -5 \\ 0 & 0 & 0 & 0 \\ 1 & 1 & 0 & 0 \end{pmatrix}. \tag{2}
\end{gather}
$$
Then the matrix of $T^*T$ with respect to the standard basis of $\mathbb{F}^4$ is
$$
\begin{gather}
\mathcal{M}(T^*T) = \mathcal{M}(T)^* \mathcal{M}(T) = \begin{pmatrix} 1 & 1 & 0 & 0 \\ 1 & 1 & 0 & 0 \\ 0 & 0 & 0 & 0 \\ 0 & 0 & 0 & 25 \end{pmatrix}. \tag{3}
\end{gather}
$$
The eigenvalues of $T^*T$ are $25, 2, 0$ with $\dim E(25, T^*T) = 1$, $\dim E(2, T^*T) = 1$, and $\dim E(0, T^*T) = 2$. Consequently, the singular values of $T$ are $5, \sqrt{2}, 0, 0$.

### Rank, Injectivity, Surjectivity, and Isometries
The positive singular values of $T$ determine its rank and characterize both injectivity and surjectivity:
$$
\begin{align}
& \textbf{Theorem: Rank, Injectivity, and Surjectivity via Positive Singular Values} \\[5mm]
& \quad \text{Let } V \text{ and } W \text{ be finite-dimensional inner product spaces over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}, \text{ and let } T \in \mathcal{L}(V, W). \\[2mm]
& \quad \text{Then the following three statements hold:} \\[3.5mm]
& \qquad \text{(a) } T \text{ is injective if and only if } 0 \text{ is not a singular value of } T. \\[2mm]
& \qquad \text{(b) The number of positive singular values of } T \text{ equals } \dim \operatorname{range} T. \\[2mm]
& \qquad \text{(c) } T \text{ is surjective if and only if the number of positive singular values of } T \text{ equals } \dim W.
\end{align}
$$
(see [[Proof of Rank, Injectivity, and Surjectivity via Positive Singular Values]])

>[!danger]+ Intuition: Counting Nonzero Stretching Directions
>By the structural properties of $T^*T$, $\operatorname{null} T = \operatorname{null}(T^*T)$, so $T$ fails to be injective precisely when $0$ is an eigenvalue of $T^*T$. Similarly, the spectral theorem applied to $T^*T$ shows that $\dim \operatorname{range}(T^*T)$ equals the number of positive eigenvalues of $T^*T$ counted with multiplicity, which equals $\dim \operatorname{range} T$.

The comparison between eigenvalues and singular values highlights why singular values generalize spectral information to arbitrary linear maps:

| Feature | List of Eigenvalues of $T$ | List of Singular Values of $T$ |
| :--- | :--- | :--- |
| **Ambient context** | Vector spaces | Inner product spaces |
| **Domain and codomain** | Defined only for operators $T \in \mathcal{L}(V)$ | Defined for any linear map $T \in \mathcal{L}(V, W)$ |
| **Permitted values** | Arbitrary elements of $\mathbb{R}$ (if $\mathbb{F} = \mathbb{R}$) or $\mathbb{C}$ (if $\mathbb{F} = \mathbb{C}$) | Nonnegative real numbers |
| **Length of list** | Can be empty when $\mathbb{F} = \mathbb{R}$ | Always equals $\dim V$ |
| **Condition for $0$** | Includes $0 \iff T$ is not invertible | Includes $0 \iff T$ is not injective |
| **Canonical ordering** | No standard order, especially when $\mathbb{F} = \mathbb{C}$ | Always listed in decreasing order |

Positive singular values also admit a symmetric coupling characterization between $T$ and $T^*$, introduced by Erhard Schmidt in 1907:
$$
\begin{align}
& \textbf{Proposition: Schmidt-Pair Characterization of Positive Singular Values} \\[5mm]
& \quad \text{Let } V \text{ and } W \text{ be finite-dimensional inner product spaces over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}, \\[2mm]
& \quad \text{let } T \in \mathcal{L}(V, W), \text{ and let } s > 0. \\[2mm]
& \quad \text{Then } s \text{ is a singular value of } T \text{ if and only if there exist nonzero vectors } v \in V \text{ and } w \in W \text{ such that} \\[3.5mm]
& \qquad \qquad Tv = sw \qquad \text{and} \qquad T^*w = sv.
\end{align}
$$
(see [[Proof of Schmidt-Pair Characterization of Positive Singular Values]])

>[!danger]+ Intuition: Coupled Action of $T$ and $T^*$
>A pair $(v, w)$ satisfying $Tv = sw$ and $T^*w = sv$ is called a *Schmidt pair*. Substituting the first equation into the second gives $T^*Tv = s T^*w = s^2 v$, so $v$ is an eigenvector of $T^*T$ with eigenvalue $s^2$; symmetrically, $TT^*w = s^2 w$.

Isometries ([[Chapter 4 - Isometries, Unitary Operators, and Matrix Factorization]]) are characterized among all linear maps by having every singular value equal to $1$:
$$
\begin{align}
& \textbf{Theorem: Characterization of Isometries via Unit Singular Values} \\[5mm]
& \quad \text{Let } V \text{ and } W \text{ be finite-dimensional inner product spaces over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}, \text{ and let } S \in \mathcal{L}(V, W). \\[2mm]
& \quad \text{Then } S \text{ is an isometry if and only if all singular values of } S \text{ equal } 1.
\end{align}
$$
(see [[Proof of Characterization of Isometries via Unit Singular Values]])

>[!danger]+ Intuition: Rigid Maps Have Unit Stretching Factors
>By [[Chapter 4 - Isometries, Unitary Operators, and Matrix Factorization]], $S$ is an isometry if and only if $S^*S = I_V$. Since $S^*S$ is self-adjoint, $S^*S = I_V$ holds if and only if $1$ is the sole eigenvalue of $S^*S$, which is equivalent to all singular values of $S$ being $1$.

---
# Singular Value Decomposition for Linear Maps

### Existence of the Singular Value Decomposition
Every linear map $T \in \mathcal{L}(V, W)$ decomposes into a sum of rank-one maps formed from orthonormal lists in $V$ and $W$ weighted by the positive singular values of $T$:
$$
\begin{align}
& \textbf{Theorem: Singular Value Decomposition for Linear Maps} \\[5mm]
& \quad \text{Let } V \text{ and } W \text{ be finite-dimensional inner product spaces over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}, \\[2mm]
& \quad \text{and let } T \in \mathcal{L}(V, W) \text{ have positive singular values } s_1, \dots, s_m. \\[2mm]
& \quad \text{Then there exist orthonormal lists } (e_1, \dots, e_m) \text{ in } V \text{ and } (f_1, \dots, f_m) \text{ in } W \text{ such that} \\[3.5mm]
& \qquad \qquad Tv = s_1 \langle v, e_1 \rangle f_1 + \cdots + s_m \langle v, e_m \rangle f_m \\[3.5mm]
& \quad \text{for every } v \in V.
\end{align}
$$
(see [[Proof of Singular Value Decomposition for Linear Maps]])

>[!danger]+ Intuition: Orthogonal Rotation, Coordinatewise Scaling, and Orthogonal Embedding
>The expansion $Tv = \sum_{k=1}^m s_k \langle v, e_k \rangle f_k$ shows that any linear map $T$ acts in three elementary stages: first, project $v$ onto the orthonormal input directions $(e_1, \dots, e_m)$ in $V$ (discarding components in $\operatorname{null} T$); second, scale the $k$-th coordinate by the nonnegative factor $s_k$; third, map the scaled coordinates onto the orthonormal output directions $(f_1, \dots, f_m)$ in $W$. Geometrically, the image under $T$ of the unit sphere in $V$ is a hyperellipse (possibly degenerate) in $W$ whose semi-axes have lengths $s_1, \dots, s_m$ aligned with $f_1, \dots, f_m$.

```tikz
\begin{document}
\begin{tikzpicture}[scale=1.0, >=stealth, thick]
  % Centered Top Title
  \node[font=\bfseries] at (6.0, 4.9) {Geometric Pipeline of the Singular Value Decomposition};

  % Panel 1: Unit circle in V
  \draw[teal, fill=teal!5, rounded corners=4pt] (0, 0.3) rectangle (3.4, 4.3);
  \node[teal, font=\bfseries] at (1.7, 4.0) {Domain $V$ ($\dim V = 2$)};
  \draw[teal!50, thin, ->] (0.3, 2.1) -- (3.1, 2.1);
  \draw[teal!50, thin, ->] (1.7, 0.7) -- (1.7, 3.5);
  \draw[teal, line width=1.1pt] (1.7, 2.1) circle (1.05);
  \draw[->, orange, line width=1.3pt] (1.7, 2.1) -- (2.44, 2.84) node[above right, font=\small] {$e_1$};
  \draw[->, purple, line width=1.3pt] (1.7, 2.1) -- (0.96, 2.84) node[above left, font=\small] {$e_2$};
  \node[teal, font=\small] at (1.7, 0.55) {Unit circle $\|v\| = 1$};

  % Arrow 1
  \draw[->, brown, line width=1.3pt] (3.55, 2.3) -- (4.45, 2.3) node[midway, above, font=\small] {$\langle v, e_k \rangle$};

  % Panel 2: Axis scaling by s_1, s_2
  \draw[orange, fill=orange!5, rounded corners=4pt] (4.6, 0.3) rectangle (7.8, 4.3);
  \node[orange, font=\bfseries] at (6.2, 4.0) {Scaling by $s_1, s_2$};
  \draw[orange!50, thin, ->] (4.9, 2.1) -- (7.5, 2.1);
  \draw[orange!50, thin, ->] (6.2, 0.7) -- (6.2, 3.5);
  \draw[orange, line width=1.1pt] (6.2, 2.1) ellipse (1.15 and 0.55);
  \draw[->, orange, line width=1.3pt] (6.2, 2.1) -- (7.35, 2.1) node[above, font=\small] {$s_1$};
  \draw[->, purple, line width=1.3pt] (6.2, 2.1) -- (6.2, 2.65) node[right, font=\small] {$s_2$};
  \node[orange, font=\small] at (6.2, 0.55) {Semi-axes $s_1 \ge s_2$};

  % Arrow 2
  \draw[->, brown, line width=1.3pt] (7.95, 2.3) -- (8.85, 2.3) node[midway, above, font=\small] {$\sum s_k \langle v, e_k \rangle f_k$};

  % Panel 3: Rotated ellipse in W
  \draw[green, fill=green!5, rounded corners=4pt] (9.0, 0.3) rectangle (12.4, 4.3);
  \node[green, font=\bfseries] at (10.7, 4.0) {Codomain $W$};
  \draw[green!50, thin, ->] (9.3, 2.1) -- (12.1, 2.1);
  \draw[green!50, thin, ->] (10.7, 0.7) -- (10.7, 3.5);
  \begin{scope}[shift={(10.7, 2.1)}, rotate=-25]
    \draw[green, line width=1.1pt] (0, 0) ellipse (1.15 and 0.55);
    \draw[->, orange, line width=1.3pt] (0, 0) -- (1.15, 0) node[right, font=\small] {$s_1 f_1$};
    \draw[->, purple, line width=1.3pt] (0, 0) -- (0, 0.55) node[above, font=\small] {$s_2 f_2$};
  \end{scope}
  \node[green, font=\small] at (10.7, 0.55) {Image ellipse $T(S_V)$};
\end{tikzpicture}
\end{document}
```

Extending $(e_1, \dots, e_m)$ to an orthonormal basis $(e_1, \dots, e_n)$ of $V$ and $(f_1, \dots, f_m)$ to an orthonormal basis $(f_1, \dots, f_M)$ of $W$ ([[Chapter 2 - Orthonormal Bases]]), the SVD formula yields $Te_k = s_k f_k$ for $1 \le k \le m$ and $Te_k = 0$ for $m < k \le n$. Thus the matrix of $T$ with respect to these orthonormal bases has entries
$$
\begin{gather}
\mathcal{M}(T, (e_1, \dots, e_n), (f_1, \dots, f_M))_{j, k} = \begin{cases} s_k & \text{if } 1 \le j = k \le m, \\ 0 & \text{otherwise.} \end{cases} \tag{4}
\end{gather}
$$
To state this diagonalization result cleanly for maps between spaces of possibly different dimensions, the notion of a diagonal matrix is extended to rectangular matrices:
$$
\begin{align}
& \textbf{Definition: Rectangular Diagonal Matrix} \\[5mm]
& \quad \text{An } M\text{-by-}N \text{ matrix } A \text{ is called a \textit{diagonal matrix} if } A_{j, k} = 0 \\[2mm]
& \quad \text{for all } j \in \{1, \dots, M\} \text{ and } k \in \{1, \dots, N\} \text{ with } j \neq k; \text{ that is, all entries are } 0 \\[2mm]
& \quad \text{except possibly } A_{k, k} \text{ for } k = 1, \dots, \min\{M, N\}.
\end{align}
$$

With this definition, every linear map $T \in \mathcal{L}(V, W)$ has a rectangular diagonal matrix with respect to suitable orthonormal bases of $V$ and $W$. The table below contrasts the spectral theorem ([[Chapter 2 - The Spectral Theorem]]) with the singular value decomposition:

| Aspect | Spectral Theorem | Singular Value Decomposition |
| :--- | :--- | :--- |
| **Scope of linear maps** | Applies only to self-adjoint operators (when $\mathbb{F} = \mathbb{R}$) or normal operators (when $\mathbb{F} = \mathbb{C}$) | Applies to arbitrary linear maps $T \in \mathcal{L}(V, W)$ between possibly different inner product spaces |
| **Orthonormal bases** | Produces a single orthonormal basis of $V$ | Produces two orthonormal lists (one in $V$, one in $W$), which need not coincide even when $W = V$ |
| **Proof dependence on $\mathbb{F}$** | Requires separate arguments for $\mathbb{F} = \mathbb{R}$ and $\mathbb{F} = \mathbb{C}$ | Uses the same argument regardless of whether $\mathbb{F} = \mathbb{R}$ or $\mathbb{F} = \mathbb{C}$ |

### Uniqueness of Singular Values and Fundamental Subspaces
An SVD representation of $T$ is not merely a convenient factorization: its orthonormal lists automatically furnish orthonormal bases for $\operatorname{range} T$ and $(\operatorname{null} T)^\perp$, and its coefficients are uniquely forced to be the positive singular values of $T$:
$$
\begin{align}
& \textbf{Proposition: Fundamental Subspace Bases and Uniqueness of Singular Values from an SVD} \\[5mm]
& \quad \text{Let } V \text{ and } W \text{ be finite-dimensional inner product spaces over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}, \text{ and let } T \in \mathcal{L}(V, W). \\[2mm]
& \quad \text{Suppose } s_1 \ge s_2 \ge \cdots \ge s_m > 0, \text{ } (e_1, \dots, e_m) \text{ is an orthonormal list in } V, \\[2mm]
& \quad \text{and } (f_1, \dots, f_m) \text{ is an orthonormal list in } W \text{ such that} \\[3.5mm]
& \qquad \qquad Tv = s_1 \langle v, e_1 \rangle f_1 + \cdots + s_m \langle v, e_m \rangle f_m \\[3.5mm]
& \quad \text{for every } v \in V. \text{ Then the following five statements hold:} \\[3.5mm]
& \qquad \text{(a) } (f_1, \dots, f_m) \text{ is an orthonormal basis of } \operatorname{range} T. \\[2mm]
& \qquad \text{(b) } (e_1, \dots, e_m) \text{ is an orthonormal basis of } (\operatorname{null} T)^\perp = \operatorname{range} T^*. \\[2mm]
& \qquad \text{(c) } s_1, \dots, s_m \text{ are the positive singular values of } T. \\[2mm]
& \qquad \text{(d) For each } k \in \{1, \dots, m\}, \text{ } e_k \text{ is an eigenvector of } T^*T \text{ with eigenvalue } s_k^2. \\[2mm]
& \qquad \text{(e) } TT^*w = s_1^2 \langle w, f_1 \rangle f_1 + \cdots + s_m^2 \langle w, f_m \rangle f_m \text{ for every } w \in W.
\end{align}
$$
(see [[Proof of Fundamental Subspace Bases and Uniqueness of Singular Values from an SVD]])

>[!danger]+ Intuition: Uniqueness of Singular Values vs. Non-Uniqueness of Singular Vectors
>While the orthonormal lists $(e_1, \dots, e_m)$ and $(f_1, \dots, f_m)$ are not unique—any repeated singular value permits an arbitrary unitary change of basis within the corresponding eigenspace of $T^*T$, and when $\mathbb{F} = \mathbb{C}$ any single $e_k$ may be multiplied by $e^{i\theta}$ provided $f_k$ is multiplied by the same phase—the positive numbers $s_1, \dots, s_m$ are uniquely determined as the square roots of the positive eigenvalues of $T^*T$. Simultaneously, completing $(e_1, \dots, e_m)$ and $(f_1, \dots, f_m)$ to orthonormal bases of $V$ and $W$ yields explicit orthonormal bases for all four fundamental subspaces: $\operatorname{range} T$, $(\operatorname{range} T)^\perp = \operatorname{null} T^*$, $(\operatorname{null} T)^\perp = \operatorname{range} T^*$, and $\operatorname{null} T$.

##### Illustrative Example: Constructing an SVD from $\mathbb{F}^4$ to $\mathbb{F}^3$ (Axler 7.79)
Consider $T \in \mathcal{L}(\mathbb{F}^4, \mathbb{F}^3)$ defined by $T(x_1, x_2, x_3, x_4) = (-5x_4, 0, x_1 + x_2)$, whose matrix $\mathcal{M}(T)$ and Gram matrix $\mathcal{M}(T^*T)$ were computed in Axler 7.67 above. The positive eigenvalues of $T^*T$ are $25$ and $2$, each with multiplicity $1$, so the positive singular values of $T$ are $s_1 = 5$ and $s_2 = \sqrt{2}$. An orthonormal basis of $E(25, T^*T)$ is $e_1 = (0, 0, 0, 1)$, and an orthonormal basis of $E(2, T^*T)$ is $e_2 = (\tfrac{1}{\sqrt{2}}, \tfrac{1}{\sqrt{2}}, 0, 0)$. Setting $f_k = \frac{Te_k}{s_k}$ gives
$$
\begin{gather}
f_1 = \frac{Te_1}{5} = (-1, 0, 0), \qquad f_2 = \frac{Te_2}{\sqrt{2}} = (0, 0, 1). \tag{5}
\end{gather}
$$
Both $(e_1, e_2)$ in $\mathbb{F}^4$ and $(f_1, f_2)$ in $\mathbb{F}^3$ are orthonormal lists, and for every $v \in \mathbb{F}^4$,
$$
\begin{gather}
Tv = 5 \langle v, e_1 \rangle f_1 + \sqrt{2} \langle v, e_2 \rangle f_2. \tag{6}
\end{gather}
$$

### SVD of the Adjoint and the Pseudoinverse
Recall from [[Chapter 3 - Orthogonal Complements and Minimization Problems]] that the *pseudoinverse* $T^\dagger \in \mathcal{L}(W, V)$ of $T \in \mathcal{L}(V, W)$ maps $w \in W$ to the unique vector $v \in (\operatorname{null} T)^\perp$ such that $Tv = P_{\operatorname{range} T} w$, and that $T^\dagger = T^{-1}$ whenever $T$ is invertible. An SVD of $T$ immediately yields SVDs for both $T^*$ and $T^\dagger$:
$$
\begin{align}
& \textbf{Theorem: Singular Value Decomposition of the Adjoint and the Pseudoinverse} \\[5mm]
& \quad \text{Let } V \text{ and } W \text{ be finite-dimensional inner product spaces over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}, \\[2mm]
& \quad \text{and let } T \in \mathcal{L}(V, W) \text{ have positive singular values } s_1, \dots, s_m. \\[2mm]
& \quad \text{Suppose } (e_1, \dots, e_m) \text{ in } V \text{ and } (f_1, \dots, f_m) \text{ in } W \text{ are orthonormal lists such that} \\[3.5mm]
& \qquad \qquad Tv = s_1 \langle v, e_1 \rangle f_1 + \cdots + s_m \langle v, e_m \rangle f_m \\[3.5mm]
& \quad \text{for every } v \in V. \text{ Then for every } w \in W, \\[3.5mm]
& \qquad \qquad T^*w = s_1 \langle w, f_1 \rangle e_1 + \cdots + s_m \langle w, f_m \rangle e_m \\[2mm]
& \quad \text{and} \\[2mm]
& \qquad \qquad T^\dagger w = \frac{\langle w, f_1 \rangle}{s_1} e_1 + \cdots + \frac{\langle w, f_m \rangle}{s_m} e_m.
\end{align}
$$
(see [[Proof of Singular Value Decomposition of the Adjoint and the Pseudoinverse]])

>[!danger]+ Intuition: Reversing Roles and Inverting Positive Gains
>Passing from $T$ to $T^*$ simply swaps the input list $(e_1, \dots, e_m)$ and output list $(f_1, \dots, f_m)$ while keeping the same stretching factors $s_k$. Passing from $T$ to $T^\dagger$ likewise swaps $(e_k)$ and $(f_k)$, but replaces each positive singular value $s_k$ with its reciprocal $1/s_k$ while annihilating $(\operatorname{range} T)^\perp$. Consequently, small positive singular values $s_m \ll 1$ produce large amplification factors $1/s_m \gg 1$ in $T^\dagger$.

From the SVD expansions of $T^*$, $T^{-1}$, and normal operators ([[Chapter 1 - Self-Adjoint and Normal Operators]]), the singular values of these derived maps follow directly:
$$
\begin{align}
& \textbf{Proposition: Singular Values of Adjoints, Inverses, and Normal Operators} \\[5mm]
& \quad \text{Let } V \text{ and } W \text{ be finite-dimensional inner product spaces over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}. \\[3.5mm]
& \qquad \text{(a) For any } T \in \mathcal{L}(V, W), \text{ } T \text{ and } T^* \text{ have the same positive singular values.} \\[2mm]
& \qquad \text{(b) If } T \in \mathcal{L}(V, W) \text{ is invertible with singular values } s_1 \ge \cdots \ge s_n > 0, \\[2mm]
& \qquad \quad \text{then } T^{-1} \in \mathcal{L}(W, V) \text{ has singular values } \frac{1}{s_n} \ge \cdots \ge \frac{1}{s_1}. \\[2mm]
& \qquad \text{(c) If } T \in \mathcal{L}(V) \text{ is self-adjoint (when } \mathbb{F} = \mathbb{R}\text{) or normal (when } \mathbb{F} = \mathbb{C}\text{)} \\[2mm]
& \qquad \quad \text{with eigenvalues } \lambda_1, \dots, \lambda_n \text{ (each repeated according to } \dim E(\lambda, T)\text{),} \\[2mm]
& \qquad \quad \text{then the singular values of } T \text{ are } |\lambda_1|, \dots, |\lambda_n| \text{ sorted in decreasing order.}
\end{align}
$$
(see [[Proof of Singular Values of Adjoints, Inverses, and Normal Operators]])

>[!danger]+ Intuition: Symmetry Under Adjoints, Inverses, and Normality
>Because $T^*$ has the same nonzero singular values as $T$, the nonzero spectra of $T^*T$ and $TT^*$ coincide (only their zero-eigenvalue multiplicities can differ when $\dim V \neq \dim W$). When $T$ is normal, $T^*T = TT^*$ shares an orthonormal eigenbasis with $T$, so the eigenvalues of $T^*T$ are simply $|\lambda_k|^2$.

---
# Matrix Singular Value Decomposition

### Reduced and Full Matrix Factorizations
Translating the SVD of a linear map $T \in \mathcal{L}(\mathbb{F}^n, \mathbb{F}^M)$ into matrix multiplication with respect to the standard bases ([[Chapter 3 - Matrices]]) yields both the *reduced* (thin) matrix SVD and the *full* matrix SVD:
$$
\begin{align}
& \textbf{Theorem: Reduced and Full Matrix Singular Value Decomposition} \\[5mm]
& \quad \text{Let } A \text{ be an } M\text{-by-}n \text{ matrix over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\} \text{ of rank } m \ge 1, \\[2mm]
& \quad \text{with positive singular values } s_1 \ge \cdots \ge s_m > 0. \text{ Then:} \\[3.5mm]
& \qquad \text{(a) (Reduced SVD) There exist an } M\text{-by-}m \text{ matrix } B \text{ with orthonormal columns,} \\[2mm]
& \qquad \quad \text{an } m\text{-by-}m \text{ diagonal matrix } D \text{ with diagonal entries } s_1, \dots, s_m, \\[2mm]
& \qquad \quad \text{and an } n\text{-by-}m \text{ matrix } C \text{ with orthonormal columns such that} \\[3.5mm]
& \qquad \qquad \qquad A = B D C^*. \\[3.5mm]
& \qquad \text{(b) (Full SVD) There exist an } M\text{-by-}M \text{ unitary matrix } U, \\[2mm]
& \qquad \quad \text{an } M\text{-by-}n \text{ rectangular diagonal matrix } \Sigma \text{ with } \Sigma_{k, k} = s_k \text{ for } 1 \le k \le m \text{ and } 0 \text{ elsewhere,} \\[2mm]
& \qquad \quad \text{and an } n\text{-by-}n \text{ unitary matrix } V \text{ such that} \\[3.5mm]
& \qquad \qquad \qquad A = U \Sigma V^*.
\end{align}
$$
(see [[Proof of Reduced and Full Matrix Singular Value Decomposition]])

>[!danger]+ Intuition: Column-Space Compression vs. Unitary Equivalence
>In the reduced SVD $A = BDC^*$, the columns of $B$ form an orthonormal basis of $\operatorname{range} A \subseteq \mathbb{F}^M$ and the columns of $C$ form an orthonormal basis of $(\operatorname{null} A)^\perp \subseteq \mathbb{F}^n$, discarding all zero singular directions. In the full SVD $A = U\Sigma V^*$, $B$ and $C$ are padded with orthonormal bases of $\operatorname{null} A^*$ and $\operatorname{null} A$ respectively to form square unitary matrices $U$ and $V$ ([[Chapter 4 - Isometries, Unitary Operators, and Matrix Factorization]]), while $\Sigma$ is padded with zeros to size $M \times n$.

```tikz
\begin{document}
\begin{tikzpicture}[scale=1.0, >=stealth, thick]
  % Centered Top Title
  \node[font=\bfseries] at (6.0, 5.6) {Reduced ($BDC^*$) vs. Full ($U\Sigma V^*$) Matrix SVD Block Anatomy};

  % Top Row: Reduced SVD A = B D C*
  \node[teal, font=\bfseries, anchor=west] at (0.1, 4.85) {Reduced SVD ($m = \operatorname{rank} A \le \min\{M, n\}$):};

  % A (M x n)
  \draw[teal, fill=teal!8] (0.2, 3.2) rectangle (1.6, 4.4);
  \node[teal, font=\bfseries] at (0.9, 3.8) {$A$};
  \node[teal, font=\small] at (0.9, 2.95) {$M \times n$};

  \node[font=\bfseries] at (1.95, 3.8) {$=$};

  % B (M x m)
  \draw[orange, fill=orange!10] (2.3, 3.2) rectangle (3.1, 4.4);
  \node[orange, font=\bfseries] at (2.7, 3.8) {$B$};
  \node[orange, font=\small] at (2.7, 2.95) {$M \times m$};

  % D (m x m)
  \draw[green, fill=green!10] (3.35, 3.6) rectangle (4.15, 4.4);
  \draw[green, line width=1.4pt] (3.4, 4.35) -- (4.1, 3.65);
  \node[green, font=\bfseries] at (3.75, 4.0) {$D$};
  \node[green, font=\small] at (3.75, 3.35) {$m \times m$};

  % C* (m x n)
  \draw[purple, fill=purple!10] (4.4, 3.6) rectangle (5.8, 4.4);
  \node[purple, font=\bfseries] at (5.1, 4.0) {$C^*$};
  \node[purple, font=\small] at (5.1, 3.35) {$m \times n$};

  % Storage note on top right
  \draw[brown, fill=brown!6, rounded corners=3pt] (6.3, 3.15) rectangle (11.9, 4.45);
  \node[brown, font=\bfseries] at (9.1, 4.1) {Low-Rank Compression};
  \node[font=\small] at (9.1, 3.7) {Full matrix $A$: $Mn$ entries};
  \node[font=\small] at (9.1, 3.38) {Reduced $B, D, C$: $m(M + m + n)$ entries};

  % Bottom Row: Full SVD A = U Sigma V*
  \node[teal, font=\bfseries, anchor=west] at (0.1, 2.3) {Full SVD (Unitary $U$ and $V$):};

  % A (M x n)
  \draw[teal, fill=teal!8] (0.2, 0.5) rectangle (1.6, 1.7);
  \node[teal, font=\bfseries] at (0.9, 1.1) {$A$};
  \node[teal, font=\small] at (0.9, 0.25) {$M \times n$};

  \node[font=\bfseries] at (1.95, 1.1) {$=$};

  % U = [B | B_perp] (M x M)
  \draw[orange, fill=orange!10] (2.3, 0.5) rectangle (3.1, 1.7);
  \draw[orange, fill=orange!3, dashed] (3.1, 0.5) rectangle (3.5, 1.7);
  \node[orange, font=\bfseries] at (2.7, 1.1) {$B$};
  \node[orange, font=\small] at (3.3, 1.1) {$B_\perp$};
  \node[orange, font=\small] at (2.9, 0.25) {$U$ ($M \times M$)};

  % Sigma (M x n)
  \draw[green, fill=green!10] (3.75, 0.9) rectangle (4.55, 1.7);
  \draw[green, line width=1.4pt] (3.8, 1.65) -- (4.5, 0.95);
  \draw[green, fill=green!3, dashed] (4.55, 0.9) rectangle (5.15, 1.7);
  \draw[green, fill=green!3, dashed] (3.75, 0.5) rectangle (5.15, 0.9);
  \node[green, font=\bfseries] at (4.15, 1.3) {$D$};
  \node[green, font=\small] at (4.85, 1.3) {$0$};
  \node[green, font=\small] at (4.45, 0.7) {$0$};
  \node[green, font=\small] at (4.45, 0.25) {$\Sigma$ ($M \times n$)};

  % V* = [C* ; C_perp*] (n x n)
  \draw[purple, fill=purple!10] (5.4, 0.9) rectangle (6.8, 1.7);
  \draw[purple, fill=purple!3, dashed] (5.4, 0.3) rectangle (6.8, 0.9);
  \node[purple, font=\bfseries] at (6.1, 1.3) {$C^*$};
  \node[purple, font=\small] at (6.1, 0.6) {$C_\perp^*$};
  \node[purple, font=\small] at (6.1, 0.05) {$V^*$ ($n \times n$)};

  % Legend
  \draw[brown, fill=brown!6, rounded corners=3pt] (7.2, 0.35) rectangle (11.9, 1.8);
  \node[brown, font=\bfseries] at (9.55, 1.5) {Subspace Roles};
  \node[font=\small] at (9.55, 1.15) {$\operatorname{col}(B) = \operatorname{range} A$, $\operatorname{col}(B_\perp) = \operatorname{null} A^*$};
  \node[font=\small] at (9.55, 0.8) {$\operatorname{col}(C) = (\operatorname{null} A)^\perp$, $\operatorname{col}(C_\perp) = \operatorname{null} A$};
  \node[font=\small] at (9.55, 0.48) {Note: $B$ and $C$ need not be square.};
\end{tikzpicture}
\end{document}
```

>[!info]+ Remark: Storage Efficiency of the Reduced SVD
>An $M$-by-$n$ matrix $A$ contains $Mn$ scalar entries. In the reduced SVD $A = BDC^*$, the matrices $B$ ($M \times m$), $D$ ($m \times m$, or merely $m$ diagonal entries), and $C$ ($n \times m$) contain at most $m(M + m + n)$ entries in total (and $m(M + n + 1)$ if only the diagonal of $D$ is stored). When $M$ and $n$ are large and the rank $m$ is much smaller than $\min\{M, n\}$, storing $B, D, C$ requires substantially less memory than storing $A$ directly, and the truncated SVD obtained by retaining only the largest $k < m$ singular values provides optimal low-rank data compression.

---
# Norm Bounds, Hilbert–Schmidt Invariance, and Unitary Equivalence

### Extremal Norm Bounds, Eigenvalue Containment, and Hilbert–Schmidt Norm
The largest and smallest singular values $s_1 \ge \cdots \ge s_n$ of $T \in \mathcal{L}(V, W)$ bound $\|Tv\|$ uniformly over all vectors $v \in V$ and trap the modulus of every eigenvalue when $W = V$. Moreover, the sum of squares of the norms $\|Te_k\|$ over any orthonormal basis $(e_1, \dots, e_n)$ of $V$ is basis-independent and equals $\sum_{k=1}^n s_k^2$.

Define the *Hilbert–Schmidt norm* (also called the *Frobenius norm* for matrices) of $T \in \mathcal{L}(V, W)$ with respect to an orthonormal basis $(e_1, \dots, e_n)$ of $V$ by
$$
\begin{gather}
\|T\|_{\mathrm{HS}} := \left( \sum_{k=1}^n \|Te_k\|^2 \right)^{1/2}. \tag{7}
\end{gather}
$$
The proposition below establishes that $\|T\|_{\mathrm{HS}}$ is independent of the choice of orthonormal basis $(e_1, \dots, e_n)$ of $V$ and equals $\big(\sum_{k=1}^n s_k^2\big)^{1/2}$:
$$
\begin{align}
& \textbf{Proposition: Extremal Norm Bounds, Eigenvalue Containment, and Hilbert–Schmidt Invariance} \\[5mm]
& \quad \text{Let } V \text{ and } W \text{ be finite-dimensional inner product spaces over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\} \text{ with } \dim V = n, \\[2mm]
& \quad \text{and let } T \in \mathcal{L}(V, W) \text{ have singular values } s_1 \ge s_2 \ge \cdots \ge s_n \ge 0. \\[2mm]
& \quad \text{Then the following four statements hold:} \\[3.5mm]
& \qquad \text{(a) For every } v \in V, \text{ } s_n \|v\| \le \|Tv\| \le s_1 \|v\|, \text{ and} \\[2mm]
& \qquad \qquad \big\{ \|Tv\| : v \in V \text{ and } \|v\| = 1 \big\} = [s_n, s_1]. \\[2mm]
& \qquad \text{(b) If } W = V \text{ and } \lambda \in \mathbb{F} \text{ is an eigenvalue of } T, \text{ then } s_n \le |\lambda| \le s_1. \\[2mm]
& \qquad \text{(c) For every orthonormal basis } (v_1, \dots, v_n) \text{ of } V, \\[2mm]
& \qquad \qquad \|T\|_{\mathrm{HS}}^2 = \sum_{k=1}^n \|Tv_k\|^2 = \sum_{k=1}^n s_k^2. \\[2mm]
& \qquad \text{(d) If } W = V \text{ and } T \text{ is a positive operator, then for every orthonormal basis } (v_1, \dots, v_n) \text{ of } V, \\[2mm]
& \qquad \qquad \sum_{k=1}^n \langle Tv_k, v_k \rangle = \sum_{k=1}^n s_k.
\end{align}
$$
(see [[Proof of Extremal Norm Bounds, Eigenvalue Containment, and Hilbert-Schmidt Invariance]])

>[!danger]+ Intuition: Minimax Bounds and Basis-Independent Total Energy
>By expanding any unit vector $v \in V$ in an orthonormal eigenbasis $(e_1, \dots, e_n)$ of $T^*T$, $\|Tv\|^2 = \sum_{k=1}^n s_k^2 |\langle v, e_k \rangle|^2$ is a convex combination of $s_1^2, \dots, s_n^2$, which immediately traps $\|Tv\|$ in $[s_n, s_1]$ and yields $s_n \le |\lambda| \le s_1$ for any unit eigenvector $v$ of $T$. For any orthonormal basis $(v_1, \dots, v_n)$, Parseval's identity in $V$ gives $\sum_{k=1}^n \|Tv_k\|^2 = \sum_{j=1}^n \sum_{k=1}^n |\langle v_k, e_j \rangle|^2 s_j^2 = \sum_{j=1}^n s_j^2$, proving that $\|T\|_{\mathrm{HS}}$ is an intrinsic invariant of $T$.

>[!warning]+ Warning: Singular Values of $T^2$ vs. Squares of Singular Values of $T$
>Although singular values satisfy $|\lambda| \in [s_n, s_1]$ and coincide with $|\lambda_k|$ for normal operators, the singular values of $T^2$ need not equal $s_1^2, \dots, s_n^2$ when $T$ is non-normal. For example, if $T \in \mathcal{L}(\mathbb{C}^2)$ is the nilpotent shift $T(z_1, z_2) = (z_2, 0)$, then $T$ has singular values $1, 0$, whereas $T^2 = 0$ has singular values $0, 0$. Only when $T$ is normal do the singular values of $T^2$ always equal the squares of the singular values of $T$.

### Unitary Equivalence Criterion
Two operators on $V$ have identical singular values if and only if they differ by pre- and post-composition with unitary operators ([[Chapter 4 - Isometries, Unitary Operators, and Matrix Factorization]]):
$$
\begin{align}
& \textbf{Proposition: Unitary Equivalence Criterion via Singular Values} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional inner product space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}, \\[2mm]
& \quad \text{and let } T_1, T_2 \in \mathcal{L}(V). \\[2mm]
& \quad \text{Then } T_1 \text{ and } T_2 \text{ have the same singular values if and only if there exist unitary operators } S_1, S_2 \in \mathcal{L}(V) \\[2mm]
& \quad \text{such that } T_1 = S_1 T_2 S_2.
\end{align}
$$
(see [[Proof of Unitary Equivalence Criterion via Singular Values]])

>[!danger]+ Intuition: Complete Invariant Under Two-Sided Unitary Transformations
>Right multiplication $T_2 S_2$ unitarily rotates the input orthonormal basis, and left multiplication $S_1 T_2$ unitarily rotates the output orthonormal basis, leaving all stretching factors unchanged. Conversely, if $T_1$ and $T_2$ share the same singular values, the unitary operators mapping the singular bases of $T_2$ to those of $T_1$ intertwine $T_2$ and $T_1$.

---
# Worked Examples and Applications

>[!example]- Example: Medical Imaging / Computed Tomography — SVD of a Rank-Deficient X-Ray Projection Operator on $\mathbb{R}^4 \to \mathbb{R}^3$
>In a simplified $2 \times 2$ computed tomography (CT) slice, let $v = (x_1, x_2, x_3, x_4) \in \mathbb{R}^4$ represent the attenuation coefficients of four voxels, and let $T \in \mathcal{L}(\mathbb{R}^4, \mathbb{R}^3)$ record three X-ray line integrals:
>$$
>\begin{gather}
>T(x_1, x_2, x_3, x_4) = (x_1 + x_2,\; x_3 + x_4,\; x_1 + x_2 + x_3 + x_4).
>\end{gather}
>$$
>The third detector measures the total attenuation, which is the sum of the two row measurements. Find the singular values of $T$, construct an SVD of $T$, and identify orthonormal bases for $\operatorname{range} T$ and $\operatorname{null} T$.
>
>**Step 1: Compute the matrices of $T$ and $T^*T$.**
>With respect to the standard bases of $\mathbb{R}^4$ and $\mathbb{R}^3$,
>$$
>\begin{gather}
>A = \mathcal{M}(T) = \begin{pmatrix} 1 & 1 & 0 & 0 \\ 0 & 0 & 1 & 1 \\ 1 & 1 & 1 & 1 \end{pmatrix}, \qquad A^*A = \begin{pmatrix} 2 & 2 & 1 & 1 \\ 2 & 2 & 1 & 1 \\ 1 & 1 & 2 & 2 \\ 1 & 1 & 2 & 2 \end{pmatrix}.
>\end{gather}
>$$
>
>**Step 2: Find the eigenvalues and orthonormal eigenvectors of $T^*T$.**
>Direct action of $A^*A$ on orthogonal test vectors in $\mathbb{R}^4$ yields:
>- For $e_1 = \tfrac{1}{2}(1, 1, 1, 1)$: $A^*A e_1 = \tfrac{1}{2}(6, 6, 6, 6) = 6 e_1$, so $\lambda_1 = 6$.
>- For $e_2 = \tfrac{1}{2}(1, 1, -1, -1)$: $A^*A e_2 = \tfrac{1}{2}(2, 2, -2, -2) = 2 e_2$, so $\lambda_2 = 2$.
>- For $e_3 = \tfrac{1}{\sqrt{2}}(1, -1, 0, 0)$ and $e_4 = \tfrac{1}{\sqrt{2}}(0, 0, 1, -1)$: $A^*A e_3 = 0$ and $A^*A e_4 = 0$, so $\lambda_3 = \lambda_4 = 0$.
>
>Since $(e_1, e_2, e_3, e_4)$ is an orthonormal basis of $\mathbb{R}^4$, the singular values of $T$ are
>$$
>\begin{gather}
>s_1 = \sqrt{6}, \qquad s_2 = \sqrt{2}, \qquad s_3 = 0, \qquad s_4 = 0.
>\end{gather}
>$$
>Hence $\dim \operatorname{range} T = 2 < 3$ (not surjective) and $0$ is a singular value (not injective).
>
>**Step 3: Construct the left singular vectors $f_1, f_2 \in \mathbb{R}^3$.**
>Using $f_k = \frac{Te_k}{s_k}$ for $k = 1, 2$:
>$$
>\begin{gather}
>f_1 = \frac{1}{\sqrt{6}} T\Big(\frac{1}{2}, \frac{1}{2}, \frac{1}{2}, \frac{1}{2}\Big) = \frac{1}{\sqrt{6}}(1, 1, 2), \qquad f_2 = \frac{1}{\sqrt{2}} T\Big(\frac{1}{2}, \frac{1}{2}, -\frac{1}{2}, -\frac{1}{2}\Big) = \frac{1}{\sqrt{2}}(1, -1, 0).
>\end{gather}
>$$
>Direct computation confirms $\|f_1\| = \|f_2\| = 1$ and $\langle f_1, f_2 \rangle = 0$.
>
>**Step 4: State the SVD and fundamental subspaces.**
>For every $v \in \mathbb{R}^4$,
>$$
>\begin{gather}
>Tv = \sqrt{6}\langle v, e_1 \rangle f_1 + \sqrt{2}\langle v, e_2 \rangle f_2.
>\end{gather}
>$$
>Moreover, $(f_1, f_2)$ is an orthonormal basis of $\operatorname{range} T$ (all consistent detector triples satisfy $w_3 = w_1 + w_2$), and $(e_3, e_4)$ is an orthonormal basis of $\operatorname{null} T$ (the invisible voxel contrasts within each row).

>[!example]- Example: Robotics / Kinematics — Manipulator Jacobian and Minimum-Norm Joint Velocities via the SVD Pseudoinverse on $\mathbb{R}^3 \to \mathbb{R}^2$
>A three-joint planar robotic arm has instantaneous Jacobian $J \in \mathcal{L}(\mathbb{R}^3, \mathbb{R}^2)$ mapping joint velocities $\dot{\theta} = (\dot{\theta}_1, \dot{\theta}_2, \dot{\theta}_3) \in \mathbb{R}^3$ to end-effector velocity $w = (w_x, w_y) \in \mathbb{R}^2$:
>$$
>\begin{gather}
>J(\dot{\theta}_1, \dot{\theta}_2, \dot{\theta}_3) = (2\dot{\theta}_1 + \dot{\theta}_2 + \dot{\theta}_3,\; \dot{\theta}_1 + 2\dot{\theta}_2 - \dot{\theta}_3).
>\end{gather}
>$$
>Find the SVD of $J$ and compute the minimum-norm joint velocity $\dot{\theta}^* = J^\dagger w$ that achieves the target end-effector velocity $w = (3, 0)$.
>
>**Step 1: Compute $J J^*$ on $\mathbb{R}^2$ to obtain $s_1, s_2$ and $f_1, f_2$.**
>With respect to the standard bases,
>$$
>\begin{gather}
>\mathcal{M}(J) = \begin{pmatrix} 2 & 1 & 1 \\ 1 & 2 & -1 \end{pmatrix}, \qquad \mathcal{M}(J J^*) = \begin{pmatrix} 6 & 3 \\ 3 & 6 \end{pmatrix}.
>\end{gather}
>$$
>The eigenvalues of $J J^*$ are $6 + 3 = 9$ and $6 - 3 = 3$, with corresponding orthonormal eigenvectors
>$$
>\begin{gather}
>f_1 = \frac{1}{\sqrt{2}}(1, 1), \qquad f_2 = \frac{1}{\sqrt{2}}(1, -1).
>\end{gather}
>$$
>Hence the positive singular values of $J$ are $s_1 = 3$ and $s_2 = \sqrt{3}$ (with $s_3 = 0$).
>
>**Step 2: Recover $e_1, e_2 \in \mathbb{R}^3$ via the Schmidt-pair relation $e_k = \frac{J^* f_k}{s_k}$.**
>Computing $J^*(y_1, y_2) = (2y_1 + y_2,\; y_1 + 2y_2,\; y_1 - y_2)$ gives
>$$
>\begin{gather}
>e_1 = \frac{J^* f_1}{3} = \frac{1}{3\sqrt{2}}(3, 3, 0) = \frac{1}{\sqrt{2}}(1, 1, 0), \qquad e_2 = \frac{J^* f_2}{\sqrt{3}} = \frac{1}{\sqrt{6}}(1, -1, 2).
>\end{gather}
>$$
>Direct evaluation confirms $J e_1 = 3 f_1$, $J e_2 = \sqrt{3} f_2$, and $\langle e_1, e_2 \rangle = 0$. Thus for every $\dot{\theta} \in \mathbb{R}^3$,
>$$
>\begin{gather}
>J\dot{\theta} = 3\langle \dot{\theta}, e_1 \rangle f_1 + \sqrt{3}\langle \dot{\theta}, e_2 \rangle f_2.
>\end{gather}
>$$
>
>**Step 3: Compute the minimum-norm joint velocity $\dot{\theta}^* = J^\dagger w$ for $w = (3, 0)$.**
>By the SVD formula for the pseudoinverse,
>$$
>\begin{gather}
>\dot{\theta}^* = J^\dagger w = \frac{\langle w, f_1 \rangle}{3} e_1 + \frac{\langle w, f_2 \rangle}{\sqrt{3}} e_2.
>\end{gather}
>$$
>Here $\langle w, f_1 \rangle = \frac{3}{\sqrt{2}}$ and $\langle w, f_2 \rangle = \frac{3}{\sqrt{2}}$, so
>$$
>\begin{gather}
>\dot{\theta}^* = \frac{3/\sqrt{2}}{3} \cdot \frac{1}{\sqrt{2}}(1, 1, 0) + \frac{3/\sqrt{2}}{\sqrt{3}} \cdot \frac{1}{\sqrt{6}}(1, -1, 2) = \frac{1}{2}(1, 1, 0) + \frac{1}{2}(1, -1, 2) = (1, 0, 1).
>\end{gather}
>$$
>Verification: $J(1, 0, 1) = (2 + 0 + 1, 1 + 0 - 1) = (3, 0) = w$. Because $\operatorname{null} J = \operatorname{span}(e_3)$ where $e_3 = \frac{1}{\sqrt{3}}(1, -1, -1)$ is orthogonal to $\dot{\theta}^*$, every other solution $\dot{\theta}^* + c e_3$ has squared norm $2 + c^2 \ge 2$, confirming that $(1, 0, 1)$ is the unique minimum-norm joint velocity.

>[!example]- Example: Atmospheric Science / Oceanography — Empirical Orthogonal Functions (Reduced and Full Matrix SVDs)
>In climate diagnostics, let $A \in \mathbb{R}^{3 \times 2}$ record sea-surface temperature anomalies at $M = 3$ buoy stations across $n = 2$ observation periods:
>$$
>\begin{gather}
>A = \begin{pmatrix} 2 & 2 \\ 1 & -1 \\ 1 & -1 \end{pmatrix}.
>\end{gather}
>$$
>Compute both the reduced SVD $A = B D C^*$ and the full SVD $A = U \Sigma V^*$ to extract the empirical orthogonal functions (spatial modes) and principal component time series.
>
>**Step 1: Compute $A^* A$ and its eigenvalues and eigenvectors.**
>$$
>\begin{gather}
>A^* A = \begin{pmatrix} 2 & 1 & 1 \\ 2 & -1 & -1 \end{pmatrix} \begin{pmatrix} 2 & 2 \\ 1 & -1 \\ 1 & -1 \end{pmatrix} = \begin{pmatrix} 6 & 2 \\ 2 & 6 \end{pmatrix}.
>\end{gather}
>$$
>The eigenvalues of $A^* A$ are $\lambda_1 = 8$ and $\lambda_2 = 4$, giving positive singular values $s_1 = 2\sqrt{2}$ and $s_2 = 2$, and rank $m = 2$. Orthonormal eigenvectors in $\mathbb{R}^2$ are
>$$
>\begin{gather}
>e_1 = \frac{1}{\sqrt{2}} \begin{pmatrix} 1 \\ 1 \end{pmatrix}, \qquad e_2 = \frac{1}{\sqrt{2}} \begin{pmatrix} 1 \\ -1 \end{pmatrix}.
>\end{gather}
>$$
>
>**Step 2: Compute the spatial modes $f_1, f_2 \in \mathbb{R}^3$ and complete to an orthonormal basis.**
>Applying $f_k = \frac{A e_k}{s_k}$ gives
>$$
>\begin{gather}
>f_1 = \frac{1}{2\sqrt{2}} \cdot \frac{1}{\sqrt{2}} \begin{pmatrix} 4 \\ 0 \\ 0 \end{pmatrix} = \begin{pmatrix} 1 \\ 0 \\ 0 \end{pmatrix}, \qquad f_2 = \frac{1}{2} \cdot \frac{1}{\sqrt{2}} \begin{pmatrix} 0 \\ 2 \\ 2 \end{pmatrix} = \frac{1}{\sqrt{2}} \begin{pmatrix} 0 \\ 1 \\ 1 \end{pmatrix}.
>\end{gather}
>$$
>An orthonormal vector completing $(f_1, f_2)$ to an orthonormal basis of $\mathbb{R}^3$ is $f_3 = \frac{1}{\sqrt{2}}(0, 1, -1)^T$.
>
>**Step 3: Assemble the reduced SVD $A = B D C^*$ and the full SVD $A = U \Sigma V^*$.**
>The reduced SVD is
>$$
>\begin{gather}
>A = \underbrace{\begin{pmatrix} 1 & 0 \\ 0 & 1/\sqrt{2} \\ 0 & 1/\sqrt{2} \end{pmatrix}}_{B} \underbrace{\begin{pmatrix} 2\sqrt{2} & 0 \\ 0 & 2 \end{pmatrix}}_{D} \underbrace{\frac{1}{\sqrt{2}}\begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}}_{C^*},
>\end{gather}
>$$
>and the full SVD is
>$$
>\begin{gather}
>A = \underbrace{\begin{pmatrix} 1 & 0 & 0 \\ 0 & 1/\sqrt{2} & 1/\sqrt{2} \\ 0 & 1/\sqrt{2} & -1/\sqrt{2} \end{pmatrix}}_{U} \underbrace{\begin{pmatrix} 2\sqrt{2} & 0 \\ 0 & 2 \\ 0 & 0 \end{pmatrix}}_{\Sigma} \underbrace{\frac{1}{\sqrt{2}}\begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}}_{V^*}.
>\end{gather}
>$$
>Multiplying $B D C^*$ verifies $B D C^* = \begin{pmatrix} 2\sqrt{2} & 0 \\ 0 & \sqrt{2} \\ 0 & \sqrt{2} \end{pmatrix} \frac{1}{\sqrt{2}} \begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix} = \begin{pmatrix} 2 & 2 \\ 1 & -1 \\ 1 & -1 \end{pmatrix} = A$.

>[!example]- Example: Acoustics / Array Processing — Non-Normal Channel Gain vs. Eigenvalues on $\mathbb{C}^2$
>Consider a two-channel acoustic coupling operator $T \in \mathcal{L}(\mathbb{C}^2)$ defined by
>$$
>\begin{gather}
>T(z_1, z_2) = (2z_1 + 3i z_2,\; 2z_2).
>\end{gather}
>$$
>Compare the eigenvalues of $T$ with its singular values $s_1 \ge s_2$, verify the containment bound $s_2 \le |\lambda| \le s_1$, find unit input signals achieving the extremal gains $s_1$ and $s_2$, and compute $\|T\|_{\mathrm{HS}}$.
>
>**Step 1: Determine the eigenvalues and test normality.**
>The matrix of $T$ in the standard basis is upper triangular:
>$$
>\begin{gather}
>A = \begin{pmatrix} 2 & 3i \\ 0 & 2 \end{pmatrix}.
>\end{gather}
>$$
>Thus the only eigenvalue of $T$ is $\lambda = 2$, with $|\lambda| = 2$. Because
>$$
>\begin{gather}
>A^* A = \begin{pmatrix} 2 & 0 \\ -3i & 2 \end{pmatrix} \begin{pmatrix} 2 & 3i \\ 0 & 2 \end{pmatrix} = \begin{pmatrix} 4 & 6i \\ -6i & 13 \end{pmatrix} \neq \begin{pmatrix} 13 & 6i \\ -6i & 4 \end{pmatrix} = A A^*,
>\end{gather}
>$$
>$T$ is not normal.
>
>**Step 2: Find the singular values of $T$ and extremal unit vectors.**
>Seeking $\mu \in \mathbb{R}$ and nonzero $v = (z_1, z_2) \in \mathbb{C}^2$ with $A^*A v = \mu v$ yields the system $(4 - \mu)z_1 + 6i z_2 = 0$ and $-6i z_1 + (13 - \mu)z_2 = 0$. Eliminating $z_1, z_2$ gives $(4 - \mu)(13 - \mu) - 36 = \mu^2 - 17\mu + 16 = (\mu - 16)(\mu - 1) = 0$, so the eigenvalues of $T^*T$ are $\mu_1 = 16$ and $\mu_2 = 1$. Hence the singular values of $T$ are
>$$
>\begin{gather}
>s_1 = 4, \qquad s_2 = 1.
>\end{gather}
>$$
>Notice that $s_2 = 1 < |\lambda| = 2 < 4 = s_1$: the eigenvalue modulus strictly underestimates the maximum channel gain $s_1 = 4$ and strictly overestimates the minimum channel gain $s_2 = 1$.
>
>Solving $(A^*A - 16I)v = 0$ and $(A^*A - I)v = 0$ gives the unit singular vectors
>$$
>\begin{gather}
>v_1 = \frac{1}{\sqrt{5}}(1, -2i), \qquad v_2 = \frac{1}{\sqrt{5}}(2, i).
>\end{gather}
>$$
>Indeed, $Tv_1 = \frac{1}{\sqrt{5}}(8, -4i)$ has norm $\|Tv_1\| = \sqrt{\frac{64 + 16}{5}} = 4 = s_1$, and $Tv_2 = \frac{1}{\sqrt{5}}(1, 2i)$ has norm $\|Tv_2\| = \sqrt{\frac{1 + 4}{5}} = 1 = s_2$.
>
>**Step 3: Verify the Hilbert–Schmidt norm.**
>Using the standard basis $(u_1, u_2)$ of $\mathbb{C}^2$,
>$$
>\begin{gather}
>\|T\|_{\mathrm{HS}}^2 = \|Tu_1\|^2 + \|Tu_2\|^2 = \|(2, 0)\|^2 + \|(3i, 2)\|^2 = 4 + 13 = 17,
>\end{gather}
>$$
>which equals $s_1^2 + s_2^2 = 16 + 1 = 17$, whereas the sum of squared eigenvalue moduli is only $2^2 + 2^2 = 8$.

>[!example]- Example: Econometrics / Quantitative Finance — Collinear Factor-Loading Matrix and Pseudoinverse Conditioning on $\mathbb{R}^3 \to \mathbb{R}^2$
>Suppose a linear factor-exposure map $T \in \mathcal{L}(\mathbb{R}^3, \mathbb{R}^2)$ maps portfolio weights $x = (x_1, x_2, x_3) \in \mathbb{R}^3$ to two factor exposures via
>$$
>\begin{gather}
>T(x_1, x_2, x_3) = (x_1 + x_2 + 0.02 x_3,\; x_1 + x_2 - 0.02 x_3).
>\end{gather}
>$$
>Because the first two assets have identical loadings $(1, 1)$ on both factors and the third asset introduces only a small $0.02$ spread, the two factor rows are nearly collinear. Compute the singular values and SVD of $T$, and quantify the amplification of a small target-exposure perturbation under $T^\dagger$.
>
>**Step 1: Compute $T T^*$ on $\mathbb{R}^2$ to find the singular values and left singular vectors.**
>The matrix of $T$ is
>$$
>\begin{gather}
>A = \begin{pmatrix} 1 & 1 & 0.02 \\ 1 & 1 & -0.02 \end{pmatrix}, \qquad A A^* = \begin{pmatrix} 2.0004 & 1.9996 \\ 1.9996 & 2.0004 \end{pmatrix}.
>\end{gather}
>$$
>The eigenvalues of $A A^*$ are $2.0004 + 1.9996 = 4$ and $2.0004 - 1.9996 = 0.0008 = \frac{2}{2500}$, with orthonormal eigenvectors
>$$
>\begin{gather}
>f_1 = \frac{1}{\sqrt{2}}(1, 1), \qquad f_2 = \frac{1}{\sqrt{2}}(1, -1).
>\end{gather}
>$$
>Taking square roots yields the positive singular values
>$$
>\begin{gather}
>s_1 = 2, \qquad s_2 = \frac{\sqrt{2}}{50} \approx 0.02828,
>\end{gather}
>$$
>and $s_3 = 0$. The condition ratio of the active subspace is $\frac{s_1}{s_2} = 50\sqrt{2} \approx 70.71$.
>
>**Step 2: Compute the right singular vectors $e_1, e_2 \in \mathbb{R}^3$.**
>Using $e_k = \frac{T^* f_k}{s_k}$ gives
>$$
>\begin{gather}
>e_1 = \frac{1}{2\sqrt{2}}(2, 2, 0) = \frac{1}{\sqrt{2}}(1, 1, 0), \qquad e_2 = \frac{50}{\sqrt{2}} \cdot \frac{1}{\sqrt{2}}(0, 0, 0.04) = (0, 0, 1).
>\end{gather}
>$$
>Thus $Tx = 2\langle x, e_1 \rangle f_1 + \frac{\sqrt{2}}{50} \langle x, e_2 \rangle f_2$, and $\operatorname{null} T = \operatorname{span}\big(\tfrac{1}{\sqrt{2}}(1, -1, 0)\big)$.
>
>**Step 3: Analyze pseudoinverse conditioning.**
>For the aligned target exposure $w = (1, 1) = \sqrt{2} f_1$, the minimum-norm portfolio is
>$$
>\begin{gather}
>T^\dagger w = \frac{\sqrt{2}}{2} e_1 = (0.5, 0.5, 0), \qquad \|T^\dagger w\| = \frac{1}{\sqrt{2}} \approx 0.7071.
>\end{gather}
>$$
>If measurement noise introduces a small perturbation $\delta w = (0.02, -0.02) = 0.02\sqrt{2} f_2$ of norm $\|\delta w\| = 0.02\sqrt{2} \approx 0.02828$, the pseudoinverse maps $\delta w$ to
>$$
>\begin{gather}
>T^\dagger(\delta w) = \frac{0.02\sqrt{2}}{\sqrt{2}/50} e_2 = (0, 0, 1), \qquad \|T^\dagger(\delta w)\| = 1.
>\end{gather}
>$$
>The small perturbation along $f_2$ is amplified by $\frac{1}{s_2} = \frac{50}{\sqrt{2}} \approx 35.36$, swinging the weight on the third asset from $0$ to $1$ and demonstrating why near-collinear factor loadings require singular-value truncation or regularization.
