---
dg-publish: true
---
Let $V$ be a finite-dimensional nonzero vector space over $\mathbb{C}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]) with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and dimension $n := \dim V \ge 1$ ([[Chapter 3 - Dimension]]), and let $T \in \mathcal{L}(V)$ be a complex-linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]). Taking $V = \mathbb{C}^3$ ($n = 3$) over $\mathbb{C}$ ([[Proof of Algebraic Properties of Fn]]) with $T(z_1, z_2, z_3) := (z_1 + z_2, z_2, 2z_3)$—where $\lambda_1 = 1_{\mathbb{C}}$, $d_1 = 2$, $\lambda_2 = 2_{\mathbb{C}}$, $d_2 = 1$, and $\mathcal{M}(T, \mathcal{B})$ in the standard basis is $\operatorname{diag}\!\left(\begin{pmatrix} 1_{\mathbb{C}} & 1_{\mathbb{C}} \\ 0_{\mathbb{C}} & 1_{\mathbb{C}} \end{pmatrix}, (2_{\mathbb{C}})\right)$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

Because $V \neq \{0_V\}$, [[Proof of Existence of Eigenvalues on Finite-Dimensional Complex Vector Spaces]] guarantees that $T$ has at least one eigenvalue. Let $\lambda_1, \dots, \lambda_m \in \mathbb{C}$ ($m \ge 1$) be the distinct eigenvalues of $T$, and let $d_j := \dim G(\lambda_j, T) \ge 1$ for each $j \in \{1, \dots, m\}$. By [[Proof of Generalized Eigenspace Decomposition on Complex Vector Spaces]],
$$
\begin{gather}
V = G(\lambda_1, T) \oplus \cdots \oplus G(\lambda_m, T). \tag{1}
\end{gather}
$$
Fix $j \in \{1, \dots, m\}$. By [[Proof of Restriction of Shifted Operators to Generalized Eigenspaces]], $G(\lambda_j, T)$ is a $T$-invariant subspace of $V$, so the restriction $T_j := T|_{G(\lambda_j, T)} \in \mathcal{L}(G(\lambda_j, T))$ is well-defined, and the shifted restriction
$$
\begin{gather}
N_j := (T - \lambda_j I_V)|_{G(\lambda_j, T)} = T_j - \lambda_j I_{G(\lambda_j, T)} \in \mathcal{L}(G(\lambda_j, T)) \tag{2}
\end{gather}
$$
is nilpotent on the finite-dimensional space $G(\lambda_j, T)$ ([[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional]]). Applying [[Proof of Strictly Upper-Triangular Matrix Representation of a Nilpotent Operator]] to $N_j \in \mathcal{L}(G(\lambda_j, T))$ yields a basis $\mathcal{B}_j := (v_{j,1}, \dots, v_{j,d_j})$ of $G(\lambda_j, T)$ such that the matrix $\mathcal{M}(N_j, \mathcal{B}_j) \in \mathbb{C}^{d_j \times d_j}$ is strictly upper-triangular; that is, $\big(\mathcal{M}(N_j, \mathcal{B}_j)\big)_{r,k} = 0_{\mathbb{C}}$ whenever $r \ge k$.

Because $T_j = \lambda_j I_{G(\lambda_j, T)} + N_j$ by step 2, linearity of the matrix representation ([[Chapter 3 - Matrices]]) gives
$$
\begin{gather}
A_j := \mathcal{M}(T_j, \mathcal{B}_j) = \lambda_j \mathcal{M}(I_{G(\lambda_j, T)}, \mathcal{B}_j) + \mathcal{M}(N_j, \mathcal{B}_j) = \lambda_j I_{d_j} + \mathcal{M}(N_j, \mathcal{B}_j), \tag{3}
\end{gather}
$$
where $I_{d_j}$ denotes the $d_j \times d_j$ identity matrix. Because $\lambda_j I_{d_j}$ is diagonal with entries $\lambda_j$ and $\mathcal{M}(N_j, \mathcal{B}_j)$ is strictly upper-triangular, step 3 implies that $A_j$ is an upper-triangular $d_j \times d_j$ matrix whose diagonal entries all equal $\lambda_j$:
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
By step 1 and [[Proof of Concatenation of Bases for Direct Sums]], $\mathcal{B}$ is a basis of $V$ of length $\sum_{j=1}^m d_j = n$. For each $j \in \{1, \dots, m\}$ and each $k \in \{1, \dots, d_j\}$, $T$-invariance of $G(\lambda_j, T)$ and the definition of $A_j = \mathcal{M}(T_j, \mathcal{B}_j)$ in step 3 give
$$
\begin{gather}
T v_{j,k} = T_j v_{j,k} = \sum_{r=1}^{d_j} (A_j)_{r,k} v_{j,r}, \tag{6}
\end{gather}
$$
with zero coefficients on all basis vectors $v_{i,r}$ for $i \neq j$ by [[Proof of the Unique Representation Criterion for a Basis]]. By definition of the matrix of a linear operator ([[Chapter 3 - Matrices]]), step 4 and step 6 imply that $\mathcal{M}(T, \mathcal{B})$ is the block-diagonal matrix
$$
\begin{gather}
\mathcal{M}(T, \mathcal{B}) = \begin{pmatrix} A_1 & & 0 \\ & \ddots & \\ 0 & & A_m \end{pmatrix}, \tag{7}
\end{gather}
$$
where each $d_j \times d_j$ diagonal block $A_j$ is upper-triangular with $\lambda_j$ on its main diagonal.
$$\textbf{Q.E.D.}$$
