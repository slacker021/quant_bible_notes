---
dg-publish: true
---
Let $V$ be a finite-dimensional vector space over the complex field $\mathbb{C}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]) with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and dimension $n := \dim V \ge 0$ ([[Chapter 3 - Dimension]]), let $T \in \mathcal{L}(V)$ be a linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]), and let $\lambda_1, \dots, \lambda_m \in \mathbb{C}$ be the distinct eigenvalues of $T$ (with $m = 0$ if $n = 0$), with algebraic multiplicities $d_j := \dim G(\lambda_j, T)$ for $j \in \{1, \dots, m\}$. Taking $V = \mathbb{C}^3$ ($n = 3$) over $\mathbb{C}$ ([[Proof of Algebraic Properties of Fn]]) with $T(x_1, x_2, x_3) := (x_1 + x_2, x_2, 2x_3)$—where $\lambda_1 = 1$, $\lambda_2 = 2$, $G(1, T) = \operatorname{span}((1, 0, 0), (0, 1, 0))$ ($d_1 = 2$), $G(2, T) = \operatorname{span}((0, 0, 1))$ ($d_2 = 1$), and $d_1 + d_2 = 3 = \dim \mathbb{C}^3$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

First consider the boundary case $n = 0$, so $V = \{0_V\}$ ([[Chapter 3 - Dimension]]). Because $V$ contains no nonzero vectors, $T$ has no eigenvalues ($m = 0$), and the empty sum equals $0 = \dim V$.

Assume now that $n \ge 1$. By [[Proof of Existence of Eigenvalues on Finite-Dimensional Complex Vector Spaces]] and [[Proof of Finite-Dimensional Upper Bound on Distinct Eigenvalues]], $m \ge 1$ is finite. By [[Proof of Generalized Eigenspace Decomposition on Complex Vector Spaces]],
$$
\begin{gather}
V = G(\lambda_1, T) \oplus \cdots \oplus G(\lambda_m, T). \tag{1}
\end{gather}
$$
For each $j \in \{1, \dots, m\}$, $G(\lambda_j, T)$ is a subspace of the finite-dimensional space $V$ (Part 1 of [[Proof of Invariance, Stabilization, and Maximal-Exponent Characterization of Generalized Eigenspaces]]), hence finite-dimensional ([[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional]]) with dimension $d_j = \dim G(\lambda_j, T) \ge 1$ (Part 3 of [[Proof of Invariance, Stabilization, and Maximal-Exponent Characterization of Generalized Eigenspaces]]). By [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces]], each $G(\lambda_j, T)$ has a basis $\mathcal{B}_j$ of length $d_j$.

By [[Proof of Concatenation of Bases for Direct Sums]] applied to step 1, concatenating the bases $\mathcal{B}_1, \dots, \mathcal{B}_m$ produces a basis $\mathcal{B}$ of $V$ whose length is
$$
\begin{gather}
\sum_{j=1}^m d_j. \tag{2}
\end{gather}
$$
By [[Proof of Invariance of Basis Length]] ([[Chapter 3 - Dimension]]), every basis of $V$ has length equal to $\dim V$. Comparing this with step 2 establishes
$$
\begin{gather}
\sum_{j=1}^m d_j = \dim V. \tag{3}
\end{gather}
$$
$$\textbf{Q.E.D.}$$
