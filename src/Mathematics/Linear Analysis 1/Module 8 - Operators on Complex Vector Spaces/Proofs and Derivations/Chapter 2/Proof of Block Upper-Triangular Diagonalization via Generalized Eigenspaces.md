---
dg-publish: true
---
Let $V$ be a finite-dimensional nonzero vector space over $\mathbb{C}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]) with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and dimension $n := \dim V \ge 1$ ([[Chapter 3 - Dimension]]), and let $T \in \mathcal{L}(V)$ be a complex-linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]). Taking $V = \mathbb{C}^3$ ($n = 3$) over $\mathbb{C}$ ([[Proof of Algebraic Properties of Fn]]) with $T(z_1, z_2, z_3) := (z_1 + z_2, z_2, 2z_3)$—where $\lambda_1 = 1_{\mathbb{C}}$, $d_1 = 2$, $\lambda_2 = 2_{\mathbb{C}}$, $d_2 = 1$, and $\mathcal{M}\big(T, (e_1, e_2, e_3)\big)$ in the standard basis $(e_1, e_2, e_3)$ is $\operatorname{diag}\!\left(\begin{pmatrix} 1_{\mathbb{C}} & 1_{\mathbb{C}} \\ 0_{\mathbb{C}} & 1_{\mathbb{C}} \end{pmatrix}, (2_{\mathbb{C}})\right)$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

Because $V \neq \{0_V\}$, [[Proof of Existence of Eigenvalues on Finite-Dimensional Complex Vector Spaces]] and [[Proof of Finite-Dimensional Upper Bound on Distinct Eigenvalues]] guarantee that $T$ has finitely many distinct eigenvalues $\lambda_1, \dots, \lambda_m \in \mathbb{C}$ with $m \ge 1$. For each $j \in \{1, \dots, m\}$, $\lambda_j \in \sigma(T)$ implies $G(\lambda_j, T) \neq \{0_V\}$ by Part 3 of [[Proof of Invariance, Stabilization, and Maximal-Exponent Characterization of Generalized Eigenspaces]], so $d_j := \dim G(\lambda_j, T) \ge 1$. By [[Proof of Generalized Eigenspace Decomposition on Complex Vector Spaces]],
$$
\begin{gather}
V = G(\lambda_1, T) \oplus \cdots \oplus G(\lambda_m, T). \tag{1}
\end{gather}
$$
Fix $j \in \{1, \dots, m\}$. By Part 2 of [[Proof of Invariance, Stabilization, and Maximal-Exponent Characterization of Generalized Eigenspaces]], $G(\lambda_j, T)$ is a $T$-invariant subspace of $V$, so the restriction $T_j := T|_{G(\lambda_j, T)} \in \mathcal{L}\big(G(\lambda_j, T)\big)$ is well-defined. By Part 1 of [[Proof of Restriction of Shifted Operators to Generalized Eigenspaces]], the shifted restriction
$$
\begin{gather}
N_j := (T - \lambda_j I_V)|_{G(\lambda_j, T)} = T_j - \lambda_j I_{G(\lambda_j, T)} \in \mathcal{L}\big(G(\lambda_j, T)\big) \tag{2}
\end{gather}
$$
is nilpotent on the nonzero finite-dimensional space $G(\lambda_j, T)$ ([[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional]], with $d_j \ge 1$). Applying [[Proof of Strictly Upper-Triangular Matrix Representation of a Nilpotent Operator]] to $N_j \in \mathcal{L}\big(G(\lambda_j, T)\big)$ yields a basis $\mathcal{B}_j := (v_{j,1}, \dots, v_{j,d_j})$ of $G(\lambda_j, T)$ such that the matrix $\mathcal{M}(N_j, \mathcal{B}_j) \in \mathbb{C}^{d_j, d_j}$ is strictly upper triangular; that is, $\big(\mathcal{M}(N_j, \mathcal{B}_j)\big)_{r,k} = 0_{\mathbb{C}}$ whenever $r \ge k$.

Because $T_j = \lambda_j I_{G(\lambda_j, T)} + N_j$ by step 2, [[Proof of Linearity of Matrix Representation|linearity of the matrix representation]] and the identity-matrix representation $\mathcal{M}(I_{G(\lambda_j, T)}, \mathcal{B}_j) = I_{d_j}$ ([[Chapter 4 - Invertibility and Isomorphisms]]) give
$$
\begin{gather}
A_j := \mathcal{M}(T_j, \mathcal{B}_j) = \lambda_j \mathcal{M}(I_{G(\lambda_j, T)}, \mathcal{B}_j) + \mathcal{M}(N_j, \mathcal{B}_j) = \lambda_j I_{d_j} + \mathcal{M}(N_j, \mathcal{B}_j), \tag{3}
\end{gather}
$$
where $I_{d_j} \in \mathbb{C}^{d_j, d_j}$ denotes the $d_j$-by-$d_j$ identity matrix. Because $\lambda_j I_{d_j}$ is diagonal with entries $\lambda_j$ and $\mathcal{M}(N_j, \mathcal{B}_j)$ is strictly upper triangular, step 3 implies that $A_j$ is an upper-triangular $d_j$-by-$d_j$ matrix whose diagonal entries all equal $\lambda_j$:
$$
\begin{gather}
(A_j)_{r,k} = 0_{\mathbb{C}} \text{ for } r > k, \qquad (A_j)_{k,k} = \lambda_j \text{ for } k \in \{1, \dots, d_j\}. \tag{4}
\end{gather}
$$

Concatenate the bases $\mathcal{B}_1, \dots, \mathcal{B}_m$ into the list
$$
\begin{gather}
\mathcal{B} := (v_{1,1}, \dots, v_{1,d_1}, \dots, v_{m,1}, \dots, v_{m,d_m}). \tag{5}
\end{gather}
$$
By step 1 and [[Proof of Concatenation of Bases for Direct Sums]], the concatenated list $\mathcal{B}$ in step 5 is a basis of $V$, whose length satisfies $\sum_{j=1}^m d_j = n$ by [[Proof of Invariance of Basis Length]]. Set $s_0 := 0$ and $s_j := d_1 + \cdots + d_j$ for each $j \in \{1, \dots, m\}$, so $s_m = n$ and each basis vector $v_{j,k}$ ($1 \le k \le d_j$) occupies position $s_{j-1} + k$ in $\mathcal{B}$. For each $j \in \{1, \dots, m\}$ and each $k \in \{1, \dots, d_j\}$, $T$-invariance of $G(\lambda_j, T)$ and the definition of $A_j = \mathcal{M}(T_j, \mathcal{B}_j)$ in step 3 give
$$
\begin{gather}
T v_{j,k} = T_j v_{j,k} = \sum_{r=1}^{d_j} (A_j)_{r,k} v_{j,r}, \tag{6}
\end{gather}
$$
with zero coefficients on all basis vectors $v_{i,r}$ for $i \neq j$ by [[Proof of the Unique Representation Criterion for a Basis]]. By definition of the matrix of a linear operator ([[Chapter 3 - Matrices]]), step 6 places $(A_j)_{r,k}$ in row $s_{j-1} + r$ and column $s_{j-1} + k$ of $\mathcal{M}(T, \mathcal{B})$ for all $1 \le r, k \le d_j$, and places $0_{\mathbb{C}}$ in every entry of column $s_{j-1} + k$ outside rows $s_{j-1} + 1, \dots, s_j$. Together with step 4, $\mathcal{M}(T, \mathcal{B})$ is therefore the block diagonal matrix
$$
\begin{gather}
\mathcal{M}(T, \mathcal{B}) = \begin{pmatrix} A_1 & & 0 \\ & \ddots & \\ 0 & & A_m \end{pmatrix}, \tag{7}
\end{gather}
$$
where each $d_j$-by-$d_j$ diagonal block $A_j$ occupies rows and columns $s_{j-1} + 1, \dots, s_j$ and is upper triangular with every diagonal entry equal to $\lambda_j$.
$$\textbf{Q.E.D.}$$
