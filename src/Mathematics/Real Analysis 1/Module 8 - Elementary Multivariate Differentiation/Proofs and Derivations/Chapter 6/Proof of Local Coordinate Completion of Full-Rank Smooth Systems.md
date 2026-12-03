---
dg-publish: true
---
Let $m, k \in \mathbb{N}$ with $1 \le k < m$, let $p \in \mathbb{N} \cup \{\infty\}$ with $p \ge 1$, let $U \subseteq \mathbb{R}^m$ be an open neighborhood of $x_0 \in \mathbb{R}^m$, and let $f = (f^1, \dots, f^k) \in C^p(U, \mathbb{R}^k)$ be a mapping whose Jacobi matrix $J_f(x_0) \in \mathbb{R}^{k, m}$ has full row rank $k$ at $x_0$. Equip $\mathbb{R}^m$ and $\mathbb{R}^k$ with their standard bases and standard Euclidean structures ([[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets]], [[Chapter 1 - The Linear Structure on R^m]]).

Because $U$ is open in $\mathbb{R}^m$ and $f \in C^p(U, \mathbb{R}^k) \subseteq C^1(U, \mathbb{R}^k)$, Part 2 of [[Proof of Continuous Partial Derivatives Imply Differentiability]] guarantees that $f$ is differentiable everywhere on $U$, and [[Proof of Uniqueness and Jacobian Matrix Representation of the Multivariate Differential]] guarantees that $J_f(x_0) = \bigl(\partial_i f^a(x_0)\bigr)_{1 \le a \le k,\, 1 \le i \le m} \in \mathbb{R}^{k, m}$ is well-defined. Moreover, by Part 3 of [[Proof of Coordinate Projection Differentials and 1-Form Expansion]], each scalar differential $df^a(x_0) \in (T_{x_0}\mathbb{R}^m)'$ ($a \in \{1, \dots, k\}$) expands in the dual basis $(dx^1, \dots, dx^m)$ as $df^a(x_0) = \sum_{i=1}^m \partial_i f^a(x_0)\,dx^i$, whose coordinate vector is the $a$-th row of $J_f(x_0)$; hence linear independence of $df^1(x_0), \dots, df^k(x_0)$ in $(T_{x_0}\mathbb{R}^m)'$ is equivalent to linear independence of the $k$ rows of $J_f(x_0)$ in $\mathbb{R}^{1, m}$, that is, $\operatorname{rank} J_f(x_0) = k$.

---
# Part 1: Column-Basis Extraction and Coordinate Completion
Let $v_1, \dots, v_m \in \mathbb{R}^{k, 1}$ denote the $m$ columns of $J_f(x_0)$. Because the row rank of $J_f(x_0)$ equals $k$, [[Proof of Equality of Column Rank and Row Rank]] guarantees that the column space $C := \operatorname{span}(v_1, \dots, v_m) \subseteq \mathbb{R}^{k, 1}$ has dimension $k$. By [[Proof of Vector Space Structure and Dimension of Matrix Spaces]], $\dim \mathbb{R}^{k, 1} = k$, so [[Proof that a Subspace of Full Dimension Equals the Ambient Space]] forces $C = \mathbb{R}^{k, 1}$; hence $v_1, \dots, v_m$ spans $\mathbb{R}^{k, 1}$. Applying [[Proof that Every Spanning List Contains a Basis]] to the spanning list $v_1, \dots, v_m$ of $\mathbb{R}^{k, 1}$ extracts a basis sublist $v_{i_1}, \dots, v_{i_r}$ ($1 \le i_1 < \dots < i_r \le m$) of $\mathbb{R}^{k, 1}$, where $r = \dim \mathbb{R}^{k, 1} = k$ by [[Proof of Invariance of Basis Length]]. Form the $k$-by-$k$ submatrix:
$$
\begin{gather}
A := \bigl(v_{i_1} \;\cdots\; v_{i_k}\bigr) = \bigl(\partial_{i_b} f^a(x_0)\bigr)_{a, b = 1}^k \in \mathbb{R}^{k, k}. \tag{1}
\end{gather}
$$
Because the columns of $A$ in step 1 form a basis of $\mathbb{R}^{k, 1}$, they are linearly independent in $\mathbb{R}^{k, 1}$. Identifying $A$ with its linear operator on $\mathbb{R}^k$ in the standard basis, [[Proof of Square-Matrix Rank and Injectivity Equivalences]], [[Proof of Equality of Operator Determinant and Matrix Determinant]], and [[Proof of Invertibility Criterion and Inverse Determinant Identity]] yield $\det A \neq 0$. Note in particular that when the leading $k$-by-$k$ minor $\det\bigl(\partial_b f^a(x_0)\bigr)_{a, b = 1}^k$ is nonzero, the same theorems imply that the first $k$ columns $v_1, \dots, v_k$ are linearly independent in $\mathbb{R}^{k, 1}$ and hence a basis of $\mathbb{R}^{k, 1}$ by [[Proof that a Linearly Independent List of Full Dimension is a Basis]], permitting the explicit choice $(i_1, \dots, i_k) = (1, \dots, k)$.

Because $1 \le k < m$, the complementary index set $\{1, \dots, m\} \setminus \{i_1, \dots, i_k\}$ contains $m - k \ge 1$ elements; enumerate them in strictly increasing order as:
$$
\begin{gather}
1 \le j_1 < j_2 < \cdots < j_{m-k} \le m. \tag{2}
\end{gather}
$$
(When $(i_1, \dots, i_k) = (1, \dots, k)$, step 2 reduces to $(j_1, \dots, j_{m-k}) = (k + 1, \dots, m)$.) Define the completed mapping $\Phi : U \to \mathbb{R}^m$ by:
$$
\begin{gather}
\Phi(x) := \bigl(f^1(x), \dots, f^k(x),\, x^{j_1}, \dots, x^{j_{m-k}}\bigr) \qquad (x \in U). \tag{3}
\end{gather}
$$
For each $a \in \{1, \dots, k\}$, $f^a \in C^p(U, \mathbb{R})$ by assumption. For each $r \in \{1, \dots, m - k\}$, the $j_r$-th coordinate projection $\pi^{j_r}|_U(x) = x^{j_r}$ is differentiable on $U$ by Part 1 of [[Proof of Coordinate Projection Differentials and 1-Form Expansion]] with constant first partial derivatives $\partial_q \pi^{j_r}(x) = \delta^{j_r}_q$ ($q \in \{1, \dots, m\}$) and vanishing partial derivatives of all orders $\ge 2$, placing $\pi^{j_r}|_U \in C^\infty(U, \mathbb{R}) \subseteq C^p(U, \mathbb{R})$. Therefore $\Phi \in C^p(U, \mathbb{R}^m)$ (`Definition: Higher-Order Partial Derivatives and Smoothness Classes C^k(G, \mathbb{R})` in [[Chapter 4 - The Basic Facts of Differential Calculus of Real-Valued Functions of Several Variables]]).

---
# Part 2: Jacobian Non-Vanishing and Local Diffeomorphism
Because $\Phi \in C^p(U, \mathbb{R}^m) \subseteq C^1(U, \mathbb{R}^m)$ on the open set $U$, Part 2 of [[Proof of Continuous Partial Derivatives Imply Differentiability]] and [[Proof of Uniqueness and Jacobian Matrix Representation of the Multivariate Differential]] establish that $\Phi$ is differentiable at $x_0$ with Jacobi matrix $J_\Phi(x_0) \in \mathbb{R}^{m, m}$ whose columns $w_1, \dots, w_m \in \mathbb{R}^{m, 1}$ are given by:
$$
\begin{gather}
w_q = \begin{pmatrix} \partial_q f^1(x_0) \\ \vdots \\ \partial_q f^k(x_0) \\ \delta^{j_1}_q \\ \vdots \\ \delta^{j_{m-k}}_q \end{pmatrix} \in \mathbb{R}^{m, 1} \qquad \bigl(q \in \{1, \dots, m\}\bigr). \tag{4}
\end{gather}
$$
Because $\{i_1, \dots, i_k\}$ and $\{j_1, \dots, j_{m-k}\}$ partition $\{1, \dots, m\}$ into $k$ and $m - k$ indices, the tuple $(i_1, \dots, i_k, j_1, \dots, j_{m-k})$ belongs to $\operatorname{perm}_m$. Form the column-permuted matrix $M := \bigl(w_{i_1} \;\cdots\; w_{i_k} \; w_{j_1} \;\cdots\; w_{j_{m-k}}\bigr) \in \mathbb{R}^{m, m}$. For every $b \in \{1, \dots, k\}$ and $r \in \{1, \dots, m - k\}$, $i_b \neq j_r$ gives $\delta^{j_r}_{i_b} = 0$, whereas for $s, r \in \{1, \dots, m - k\}$, distinctness of $j_1 < \dots < j_{m-k}$ gives $\delta^{j_r}_{j_s} = \delta_{s, r}$. Together with step 1 and step 4, $M$ takes the $2$-by-$2$ block upper-triangular form:
$$
\begin{gather}
M = \begin{pmatrix} A & B \\ 0_{m-k, k} & I_{m-k} \end{pmatrix}, \qquad B := \bigl(\partial_{j_s} f^a(x_0)\bigr)_{\substack{1 \le a \le k \\ 1 \le s \le m - k}} \in \mathbb{R}^{k, m-k}. \tag{5}
\end{gather}
$$
Because $k \ge 1$ and $m - k \ge 1$, applying the Two-Block Upper-Triangular Lemma and Upper-Triangular Determinant formula of [[Proof of Determinant of Upper-Triangular and Block Upper-Triangular Matrices]] to step 5 yields $\det M = (\det A)(\det I_{m-k}) = \det A \cdot 1 = \det A$. Meanwhile, Column Permutation Scaling in [[Proof of Elementary Row and Column Operations on Determinants]] gives:
$$
\begin{gather}
\det M = \operatorname{sign}(i_1, \dots, i_k, j_1, \dots, j_{m-k})\,\det J_\Phi(x_0). \tag{6}
\end{gather}
$$
Since $\operatorname{sign}(i_1, \dots, i_k, j_1, \dots, j_{m-k}) \in \{-1, +1\}$ and $\det A \neq 0$, step 6 implies:
$$
\begin{gather}
\det J_\Phi(x_0) = \operatorname{sign}(i_1, \dots, i_k, j_1, \dots, j_{m-k})\,\det A \neq 0. \tag{7}
\end{gather}
$$

By step 3 and step 7, $\Phi \in C^p(U, \mathbb{R}^m)$ satisfies all hypotheses of `Theorem: The Inverse Function Theorem in \mathbb{R}^m` ([[Proof of the Inverse Function Theorem in R^m]]) at $x_0 \in U$. Consequently, there exist an open neighborhood $W \subseteq U$ of $x_0$ and an open neighborhood $V \subseteq \mathbb{R}^m$ of $\Phi(x_0)$ such that $\Phi|_W : W \to V$ is a $C^p$-diffeomorphism (whence $V = \Phi(W)$ by surjectivity) and $\det J_\Phi(x) \neq 0$ for every $x \in W$. In particular, when the leading $k$-by-$k$ minor of $J_f(x_0)$ is nonzero, taking $(i_1, \dots, i_k) = (1, \dots, k)$ yields $(j_1, \dots, j_{m-k}) = (k + 1, \dots, m)$.

$$\textbf{Q.E.D.}$$
