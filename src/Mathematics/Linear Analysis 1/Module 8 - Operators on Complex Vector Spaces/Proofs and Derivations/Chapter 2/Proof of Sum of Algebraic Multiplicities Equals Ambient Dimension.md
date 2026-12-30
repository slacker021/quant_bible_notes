---
dg-publish: true
---
Let $V$ be a finite-dimensional vector space over the complex field $\mathbb{C}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]) with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and dimension $n := \dim V \ge 0$ ([[Chapter 3 - Dimension]]), let $T \in \mathcal{L}(V)$ be a linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]), and let $\lambda_1, \dots, \lambda_m \in \mathbb{C}$ ($m \ge 0$) be the distinct eigenvalues of $T$ (with $m = 0$ if $n = 0$). For each $j \in \{1, \dots, m\}$, recall the algebraic multiplicity $d_j := m_a(\lambda_j, T) = \dim G(\lambda_j, T)$ and the geometric multiplicity $m_g(\lambda_j, T) = \dim E(\lambda_j, T)$ ([[Chapter 2 - Generalized Eigenspace Decomposition]]). Taking $V = \mathbb{C}^3$ ($n = 3$) over $\mathbb{C}$ ([[Proof of Algebraic Properties of Fn]]) with $T(x_1, x_2, x_3) := (x_1 + x_2, x_2, 2x_3)$—where $\lambda_1 = 1$ has $E(1, T) = \operatorname{span}((1, 0, 0))$ ($m_g(1, T) = 1$) and $G(1, T) = \operatorname{span}((1, 0, 0), (0, 1, 0))$ ($m_a(1, T) = d_1 = 2$), $\lambda_2 = 2$ has $E(2, T) = G(2, T) = \operatorname{span}((0, 0, 1))$ ($m_g(2, T) = m_a(2, T) = d_2 = 1$), $d_1 + d_2 = 3 = \dim \mathbb{C}^3$, and the strict gap $m_g(1, T) < m_a(1, T)$ reflects non-diagonalizability—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
# Part 1
First consider the boundary case $n = 0$, so $V = \{0_V\}$ ([[Chapter 3 - Dimension]]). Because $V$ contains no nonzero vectors, $T$ has no eigenvalues ($m = 0$), and the empty sums satisfy $\sum_{j=1}^0 m_a(\lambda_j, T) = \sum_{j=1}^0 \dim G(\lambda_j, T) = 0 = \dim V$.

Assume now that $n \ge 1$. By [[Proof of Existence of Eigenvalues on Finite-Dimensional Complex Vector Spaces]] and [[Proof of Finite-Dimensional Upper Bound on Distinct Eigenvalues]], $m \ge 1$ is finite. By [[Proof of Generalized Eigenspace Decomposition on Complex Vector Spaces]],
$$
\begin{gather}
V = G(\lambda_1, T) \oplus \cdots \oplus G(\lambda_m, T). \tag{1}
\end{gather}
$$
For each $j \in \{1, \dots, m\}$, $G(\lambda_j, T)$ is a subspace of the finite-dimensional space $V$ (Part 2 of [[Proof of Invariance, Stabilization, and Maximal-Exponent Characterization of Generalized Eigenspaces]]), hence finite-dimensional ([[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional]]) with dimension $d_j = \dim G(\lambda_j, T) \ge 1$ (Part 3 of [[Proof of Invariance, Stabilization, and Maximal-Exponent Characterization of Generalized Eigenspaces]]). By [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces]], each $G(\lambda_j, T)$ admits a basis $\mathcal{B}_j$ of length $d_j$.

By Proposition 2 of [[Proof of Concatenation of Bases for Direct Sums]] applied to step 1 (since $m \ge 1$), concatenating the bases $\mathcal{B}_1, \dots, \mathcal{B}_m$ produces a basis $\mathcal{B}$ of $V$ whose length is
$$
\begin{gather}
\sum_{j=1}^m d_j. \tag{2}
\end{gather}
$$
By [[Proof of Invariance of Basis Length]], every basis of $V$ has length equal to $\dim V$. Comparing this with step 2 and substituting $d_j = m_a(\lambda_j, T) = \dim G(\lambda_j, T)$ establishes
$$
\begin{gather}
\sum_{j=1}^m m_a(\lambda_j, T) = \sum_{j=1}^m \dim G(\lambda_j, T) = \dim V. \tag{3}
\end{gather}
$$

---
# Part 2
First consider the boundary case $n = 0$, so $V = \{0_V\}$ and $m = 0$. Here $T = 0_{\mathcal{L}(\{0_V\})}$ is vacuously diagonalizable ([[Chapter 4 - Diagonalizable Operators]]), while the condition $m_g(\lambda_j, T) = m_a(\lambda_j, T)$ for every $j \in \emptyset$ holds vacuously. Thus the equivalence holds when $n = 0$.

Assume now that $n \ge 1$, so $m \ge 1$ as in Part 1. For each $j \in \{1, \dots, m\}$, $E(\lambda_j, T) = \operatorname{null}(T - \lambda_j I_V)$ is a subspace of $V$ ([[Proof that the Null Space Is a Subspace]]) satisfying $E(\lambda_j, T) \subseteq G(\lambda_j, T)$ (Part 2 of [[Proof of Invariance, Stabilization, and Maximal-Exponent Characterization of Generalized Eigenspaces]]). Because $G(\lambda_j, T)$ is finite-dimensional (established in Part 1), [[Proof of Monotonicity of Subspace Dimension]] yields $m_g(\lambda_j, T) = \dim E(\lambda_j, T) \le \dim G(\lambda_j, T) = m_a(\lambda_j, T)$, so $m_a(\lambda_j, T) - m_g(\lambda_j, T) \ge 0$ for every $j \in \{1, \dots, m\}$.

Subtracting $\sum_{j=1}^m m_g(\lambda_j, T)$ from step 3 gives
$$
\begin{gather}
\dim V - \sum_{j=1}^m m_g(\lambda_j, T) = \sum_{j=1}^m \big(m_a(\lambda_j, T) - m_g(\lambda_j, T)\big). \tag{4}
\end{gather}
$$
Because every summand $m_a(\lambda_j, T) - m_g(\lambda_j, T)$ is a nonnegative integer, the finite sum in step 4 vanishes if and only if every summand vanishes (if some index $k \in \{1, \dots, m\}$ satisfied $m_a(\lambda_k, T) - m_g(\lambda_k, T) \ge 1$, then the sum would be at least $1$, whereas if every summand is $0$, then the sum is $0$). Consequently,
$$
\begin{gather}
\sum_{j=1}^m \dim E(\lambda_j, T) = \dim V \iff m_g(\lambda_j, T) = m_a(\lambda_j, T) \quad \text{for every } j \in \{1, \dots, m\}. \tag{5}
\end{gather}
$$
By the equivalence of conditions (a) and (d) in [[Proof of Equivalent Geometric Characterizations of Diagonalizability]], $T$ is diagonalizable if and only if $\sum_{j=1}^m \dim E(\lambda_j, T) = \dim V$. Combining this with step 5 establishes that $T$ is diagonalizable if and only if $m_g(\lambda_j, T) = m_a(\lambda_j, T)$ for every $j \in \{1, \dots, m\}$.
$$\textbf{Q.E.D.}$$
