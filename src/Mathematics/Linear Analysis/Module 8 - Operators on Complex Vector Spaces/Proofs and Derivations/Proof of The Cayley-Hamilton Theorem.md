---
dg-publish: true
---
Let $V$ be a finite-dimensional vector space over $\mathbb{C}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]) with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and dimension $n := \dim V \ge 0$ ([[Chapter 3 - Dimension]]), and let $T \in \mathcal{L}(V)$ be a complex-linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]). Taking $V = \mathbb{C}^2$ ($n = 2$) over $\mathbb{C}$ ([[Proof of Algebraic Properties of Fn]]) with $T(z_1, z_2) := (z_1 + z_2, z_2)$—where $\sigma(T) = \{1_{\mathbb{C}}\}$, $G(1_{\mathbb{C}}, T) = \mathbb{C}^2$, $d_1 = 2$, $\chi_T(z) = (z - 1_{\mathbb{C}})^2$, and $\chi_T(T) = (T - I_V)^2 = 0_{\mathcal{L}(V)}$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

In the boundary case $n = 0$, $V = \{0_V\}$, $T$ has no eigenvalues, the empty product gives $\chi_T(z) = 1$, and $\chi_T(T) = I_V = 0_{\mathcal{L}(V)}$ holds identically. Assume henceforth that $n \ge 1$, so $V \neq \{0_V\}$. By [[Proof of Existence of Eigenvalues on Finite-Dimensional Complex Vector Spaces]], $T$ possesses at least one eigenvalue; let $\lambda_1, \dots, \lambda_m \in \mathbb{C}$ ($m \ge 1$) denote the distinct eigenvalues of $T$, with generalized eigenspaces $G(\lambda_j, T)$ and algebraic multiplicities $d_j := \dim G(\lambda_j, T) \ge 1$ for $j \in \{1, \dots, m\}$. By [[Proof of Generalized Eigenspace Decomposition on Complex Vector Spaces]],
$$
\begin{gather}
V = G(\lambda_1, T) \oplus \cdots \oplus G(\lambda_m, T), \tag{1}
\end{gather}
$$
and by definition of the characteristic polynomial ([[Chapter 2 - The Minimal Polynomial]]),
$$
\begin{gather}
\chi_T(z) := \prod_{k=1}^m (z - \lambda_k)^{d_k} \in \mathcal{P}(\mathbb{C}). \tag{2}
\end{gather}
$$

Let $v \in V$ be arbitrary. By step 1 and [[Proof of Zero-Representation Criterion for Direct Sums]], there exist unique vectors $v_j \in G(\lambda_j, T)$ for $j \in \{1, \dots, m\}$ such that
$$
\begin{gather}
v = \sum_{j=1}^m v_j. \tag{3}
\end{gather}
$$
Fix $j \in \{1, \dots, m\}$. By [[Proof of Restriction of Shifted Operators to Generalized Eigenspaces]], $G(\lambda_j, T)$ is $T$-invariant and the restricted shifted operator $N_j := (T - \lambda_j I_V)|_{G(\lambda_j, T)} \in \mathcal{L}(G(\lambda_j, T))$ is nilpotent. Because $G(\lambda_j, T)$ is finite-dimensional of dimension $d_j \ge 1$ ([[Proof of Dimension Bound on Nilpotency Index]]), $N_j^{d_j} = 0_{\mathcal{L}(G(\lambda_j, T))}$. Since $v_j \in G(\lambda_j, T)$, it follows that
$$
\begin{gather}
(T - \lambda_j I_V)^{d_j} v_j = N_j^{d_j} v_j = 0_V. \tag{4}
\end{gather}
$$
Define the complementary factor $q_j \in \mathcal{P}(\mathbb{C})$ by $q_j(z) := \prod_{k \neq j} (z - \lambda_k)^{d_k}$ (taking $q_1(z) := 1$ when $m = 1$), so that $\chi_T(z) = q_j(z)(z - \lambda_j)^{d_j}$ by step 2. By [[Proof of Algebraic Properties of Operator Polynomial Evaluation]], operator polynomial evaluation is an algebra homomorphism from $\mathcal{P}(\mathbb{C})$ into $\mathcal{L}(V)$, whence step 4 and [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]] yield
$$
\begin{gather}
\chi_T(T) v_j = q_j(T)\big((T - \lambda_j I_V)^{d_j} v_j\big) = q_j(T)(0_V) = 0_V. \tag{5}
\end{gather}
$$
Because $\chi_T(T) \in \mathcal{L}(V)$ is linear, applying $\chi_T(T)$ to step 3 and substituting step 5 for each $j \in \{1, \dots, m\}$ gives
$$
\begin{gather}
\chi_T(T) v = \chi_T(T)\!\left(\sum_{j=1}^m v_j\right) = \sum_{j=1}^m \chi_T(T) v_j = 0_V. \tag{6}
\end{gather}
$$
Because $v \in V$ was arbitrary, step 6 establishes $\chi_T(T) = 0_{\mathcal{L}(V)}$.
$$\textbf{Q.E.D.}$$
