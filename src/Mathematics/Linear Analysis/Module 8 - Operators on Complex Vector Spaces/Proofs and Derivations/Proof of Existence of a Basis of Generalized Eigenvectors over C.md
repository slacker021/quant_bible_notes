---
dg-publish: true
---
Let $V$ be a finite-dimensional vector space over the complex field $\mathbb{C}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]) with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and dimension $n := \dim V \ge 0$ ([[Chapter 3 - Dimension]]), and let $T \in \mathcal{L}(V)$ be a linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]). Taking $V = \mathbb{C}^2$ ($n = 2$) over $\mathbb{C}$ ([[Proof of Algebraic Properties of Fn]]) with $T(x_1, x_2) := (x_1 + x_2, x_2)$—where $\lambda_1 = 1$ is the unique eigenvalue, $G(1, T) = \mathbb{C}^2$, and the standard basis $((1, 0), (0, 1))$ consists of generalized eigenvectors of $T$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

First consider the boundary case $n = 0$, so $V = \{0_V\}$ ([[Chapter 3 - Dimension]]). The empty list $()$ is a basis of $\{0_V\}$ ([[Chapter 2 - Bases]]), and every vector in the empty list vacuously satisfies the condition of being a generalized eigenvector of $T$.

Assume now that $n \ge 1$. By [[Proof of Existence of Eigenvalues on Finite-Dimensional Complex Vector Spaces]] and [[Proof of Finite-Dimensional Upper Bound on Distinct Eigenvalues]], $T$ possesses finitely many distinct eigenvalues $\lambda_1, \dots, \lambda_m \in \mathbb{C}$ with $m \ge 1$. Applying [[Proof of Generalized Eigenspace Decomposition on Complex Vector Spaces]] yields the direct-sum decomposition
$$
\begin{gather}
V = G(\lambda_1, T) \oplus \cdots \oplus G(\lambda_m, T). \tag{1}
\end{gather}
$$
For each $j \in \{1, \dots, m\}$, $G(\lambda_j, T)$ is a subspace of the finite-dimensional space $V$ (Part 1 of [[Proof of Invariance, Stabilization, and Maximal-Exponent Characterization of Generalized Eigenspaces]]), and is therefore finite-dimensional ([[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional]]). Moreover, because $\lambda_j$ is an eigenvalue of $T$, Part 3 of [[Proof of Invariance, Stabilization, and Maximal-Exponent Characterization of Generalized Eigenspaces]] implies $G(\lambda_j, T) \neq \{0_V\}$, so $d_j := \dim G(\lambda_j, T) \ge 1$.

By [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces]], for each $j \in \{1, \dots, m\}$ there exists a basis $\mathcal{B}_j = (v_{j,1}, \dots, v_{j, d_j})$ of $G(\lambda_j, T)$. Applying [[Proof of Concatenation of Bases for Direct Sums]] to the direct-sum decomposition in step 1 shows that the concatenated list
$$
\begin{gather}
\mathcal{B} := (v_{1,1}, \dots, v_{1, d_1}, \dots, v_{m,1}, \dots, v_{m, d_m}) \tag{2}
\end{gather}
$$
is a basis of $V$. For every $j \in \{1, \dots, m\}$ and every $k \in \{1, \dots, d_j\}$, the vector $v_{j,k}$ belongs to the basis $\mathcal{B}_j$ of $G(\lambda_j, T)$ and is therefore nonzero by [[Proof of Elementary Characterizations of Linear Independence]]. Because $v_{j,k} \in G(\lambda_j, T) \setminus \{0_V\}$, each vector in $\mathcal{B}$ is a generalized eigenvector of $T$, establishing that $V$ admits a basis consisting of generalized eigenvectors of $T$.
$$\textbf{Q.E.D.}$$
