---
dg-publish: true
---
Let $V$ be a finite-dimensional vector space over $\mathbb{C}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]) with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and dimension $n := \dim V \ge 0$ ([[Chapter 3 - Dimension]]), and let $T \in \mathcal{L}(V)$ be a complex-linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]). Taking $V = \mathbb{C}^2$ ($n = 2$) over $\mathbb{C}$ ([[Proof of Algebraic Properties of Fn]]) with $T(z_1, z_2) := (z_1 + z_2, z_2)$—where $D := I_V$ is diagonalizable, $N(z_1, z_2) := (z_2, 0_{\mathbb{C}})$ is nilpotent, $T = D + N$, and $DN = ND$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

In the boundary case $n = 0$, $V = \{0_V\}$ and $\mathcal{L}(V) = \{0_{\mathcal{L}(V)}\}$, so $D = N = 0_{\mathcal{L}(V)}$ is the unique decomposition satisfying all requirements. Assume henceforth that $n \ge 1$, so $V \neq \{0_V\}$. By [[Proof of Existence of Eigenvalues on Finite-Dimensional Complex Vector Spaces]], $T$ possesses at least one eigenvalue; let $\lambda_1, \dots, \lambda_m \in \mathbb{C}$ ($m \ge 1$) be the distinct eigenvalues of $T$, with $d_j := \dim G(\lambda_j, T) \ge 1$ for $j \in \{1, \dots, m\}$. By [[Proof of Generalized Eigenspace Decomposition on Complex Vector Spaces]],
$$
\begin{gather}
V = G(\lambda_1, T) \oplus \cdots \oplus G(\lambda_m, T). \tag{1}
\end{gather}
$$

---
### Part 1: Existence and Polynomial Representation
For each $v \in V$, step 1 and [[Proof of Zero-Representation Criterion for Direct Sums]] furnish unique vectors $v_j \in G(\lambda_j, T)$ ($j \in \{1, \dots, m\}$) such that $v = \sum_{j=1}^m v_j$. Define $D \in \mathcal{L}(V)$ by
$$
\begin{gather}
D\!\left(\sum_{j=1}^m v_j\right) := \sum_{j=1}^m \lambda_j v_j \qquad \big(v_j \in G(\lambda_j, T)\big), \tag{2}
\end{gather}
$$
and set $N := T - D \in \mathcal{L}(V)$, so that $T = D + N$. Linearity of $D$ follows from the uniqueness of the direct-sum decomposition in step 1 and vector-space linearity ([[Chapter 2 - Axiomatic Vector Spaces and Elementary Properties]]).

1. **Diagonalizability of $D$:** For each $j \in \{1, \dots, m\}$, let $\mathcal{B}_j$ be a basis of $G(\lambda_j, T)$ ([[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces]]). By step 2, every vector $u \in \mathcal{B}_j$ satisfies $Du = \lambda_j u$, so $u$ is an eigenvector of $D$. By step 1 and [[Proof of Concatenation of Bases for Direct Sums]], the concatenation $\mathcal{B} := (\mathcal{B}_1, \dots, \mathcal{B}_m)$ is a basis of $V$ consisting of eigenvectors of $D$. Hence $D$ is diagonalizable ([[Proof of Equivalent Geometric Characterizations of Diagonalizability]] in [[Chapter 4 - Diagonalizable Operators]]).
2. **Nilpotency of $N$:** For each $j \in \{1, \dots, m\}$, $G(\lambda_j, T)$ is $T$-invariant ([[Proof of Restriction of Shifted Operators to Generalized Eigenspaces]]) and $D$-invariant by step 2, hence $N$-invariant with $N|_{G(\lambda_j, T)} = (T - \lambda_j I_V)|_{G(\lambda_j, T)}$. By [[Proof of Restriction of Shifted Operators to Generalized Eigenspaces]] and [[Proof of Dimension Bound on Nilpotency Index]], $(N|_{G(\lambda_j, T)})^{d_j} = 0_{\mathcal{L}(G(\lambda_j, T))}$. Because $d_j \le n$ for every $j \in \{1, \dots, m\}$, $(N|_{G(\lambda_j, T)})^n = 0_{\mathcal{L}(G(\lambda_j, T))}$, so for any $v = \sum_{j=1}^m v_j \in V$ with $v_j \in G(\lambda_j, T)$,
   $$
   \begin{gather}
   N^n v = \sum_{j=1}^m (N|_{G(\lambda_j, T)})^n v_j = 0_V. \tag{3}
   \end{gather}
   $$
   Thus $N^n = 0_{\mathcal{L}(V)}$, proving that $N$ is nilpotent.
3. **Commutativity $DN = ND$:** For each $j \in \{1, \dots, m\}$ and every $v_j \in G(\lambda_j, T)$, $T$-invariance of $G(\lambda_j, T)$ gives $T v_j \in G(\lambda_j, T)$, so step 2 yields $D(T v_j) = \lambda_j (T v_j) = T(\lambda_j v_j) = T(D v_j)$. By linearity over $v = \sum_{j=1}^m v_j$, $DT = TD$. Consequently,
   $$
   \begin{gather}
   DN = D(T - D) = DT - D^2 = TD - D^2 = (T - D)D = ND. \tag{4}
   \end{gather}
   $$
4. **Polynomial Representation:** If $m = 1$, then $D = \lambda_1 I_V = p(T)$ for $p(z) := \lambda_1$. If $m \ge 2$, then for each $j \in \{1, \dots, m\}$ the polynomials $f_j(z) := (z - \lambda_j)^{d_j}$ and $g_j(z) := \prod_{k \neq j} (z - \lambda_k)^{d_k}$ have no common linear factor because $\lambda_1, \dots, \lambda_m$ are distinct ([[Proof of Unique Linear Factorization of Complex Polynomials]]). By [[Proof of Bezout's Identity for Coprime Complex Polynomials]], there exist $a_j, b_j \in \mathcal{P}(\mathbb{C})$ such that $a_j(z) f_j(z) + b_j(z) g_j(z) = 1$. Setting $e_j(z) := b_j(z) g_j(z) \in \mathcal{P}(\mathbb{C})$, [[Proof of Algebraic Properties of Operator Polynomial Evaluation]] gives $e_j(T) = I_V - a_j(T) f_j(T)$. For $v_j \in G(\lambda_j, T)$, $f_j(T) v_j = 0_V$ ([[Proof of Dimension Bound on Nilpotency Index]]), so $e_j(T) v_j = v_j$; for $v_k \in G(\lambda_k, T)$ with $k \neq j$, $(z - \lambda_k)^{d_k}$ divides $g_j(z)$, so $g_j(T) v_k = 0_V$ and $e_j(T) v_k = 0_V$. Defining $p(z) := \sum_{j=1}^m \lambda_j e_j(z) \in \mathcal{P}(\mathbb{C})$ and $q(z) := z - p(z) \in \mathcal{P}(\mathbb{C})$, it follows that $p(T) = D$ and $q(T) = T - D = N$.

---
### Part 2: Uniqueness
Suppose $T = D' + N'$ is another decomposition with $D', N' \in \mathcal{L}(V)$ such that $D'$ is diagonalizable, $N'$ is nilpotent, and $D' N' = N' D'$. Then
$$
\begin{gather}
D' T = D'(D' + N') = (D')^2 + D' N' = (D')^2 + N' D' = (D' + N') D' = T D', \tag{5}
\end{gather}
$$
and similarly $N' T = T N'$. Because $D'$ and $N'$ commute with $T$, [[Proof of Algebraic Properties of Operator Polynomial Evaluation]] implies that $D'$ commutes with $D = p(T)$ and $N'$ commutes with $N = q(T)$. Moreover, $T = D + N = D' + N'$ rearranges to
$$
\begin{gather}
D - D' = N' - N. \tag{6}
\end{gather}
$$
Because $D$ and $D'$ are commuting diagonalizable operators, [[Proof of Simultaneous Diagonalizability of Commuting Families]] in [[Chapter 5 - Commuting Operators]] guarantees that $D$ and $D'$ are simultaneously diagonalizable, so $D - D'$ is diagonalizable. Because $N$ and $N'$ are commuting nilpotent operators, [[Proof of Commuting Nilpotent Operators Form a Subspace Closed Under Products]] guarantees that $N' - N$ is nilpotent. Thus the operator $A := D - D' = N' - N$ is both diagonalizable and nilpotent.

By [[Proof of Minimal Polynomial and Spectral Characterization of Nilpotent Operators]], $p_A(z) = z^k$ for some integer $k \in \{1, \dots, n\}$; by [[Proof of Minimal-Polynomial Characterization of Diagonalizability]] in [[Chapter 4 - Diagonalizable Operators]], $p_A$ has distinct linear factors, forcing $k = 1$ and $p_A(z) = z$. Therefore $A = p_A(A) = 0_{\mathcal{L}(V)}$, which yields $D' = D$ and $N' = N$.
$$\textbf{Q.E.D.}$$
