---
dg-publish: true
---
Let $V$ be a finite-dimensional vector space over the complex field $\mathbb{C}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]) with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and dimension $n := \dim V \ge 0$ ([[Chapter 3 - Dimension]]), let $T \in \mathcal{L}(V)$ be an invertible linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]], [[Chapter 4 - Invertibility and Isomorphisms]]), and let $k \in \mathbb{Z}_{\ge 1}$ be a positive integer. Taking $V = \mathbb{C}^2$ ($n = 2$) over $\mathbb{C}$ ([[Proof of Algebraic Properties of Fn]]) with $k = 3$ and $T(z_1, z_2) := (8z_1 + z_2, 8z_2)$—where $T$ is invertible with unique eigenvalue $8 \neq 0_{\mathbb{C}}$, and $S(z_1, z_2) := (2z_1 + \frac{1}{12}z_2, 2z_2)$ satisfies $S^3 = T$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Cases ($n = 0$ or $k = 1$)
If $n = 0$, then $V = \{0_V\}$ ([[Chapter 3 - Dimension]]) and $\mathcal{L}(V) = \{0_{\mathcal{L}(V)}\}$ with $T = I_V = 0_{\mathcal{L}(V)}$, so $S := I_V$ satisfies $S^k = I_V = T$. If $k = 1$, then $S := T \in \mathcal{L}(V)$ satisfies $S^1 = T$. Assume henceforth that $n \ge 1$ and $k \ge 2$.

---
### Generalized Binomial $k$-th Roots of Unipotent Perturbations
Let $W$ be any finite-dimensional complex vector space with $\dim W = d \ge 1$, and let $M \in \mathcal{L}(W)$ be a nilpotent operator on $W$, so $M^d = 0_{\mathcal{L}(W)}$ by [[Proof of Dimension Bound on Nilpotency Index]]. Define $M^0 := I_W$, and define the generalized binomial coefficients $c_r^{(k)} \in \mathbb{Q} \subseteq \mathbb{C}$ for $r \ge 0$ by
$$
\begin{gather}
c_0^{(k)} := 1, \qquad c_r^{(k)} := \frac{\frac{1}{k}\left(\frac{1}{k} - 1\right)\cdots\left(\frac{1}{k} - r + 1\right)}{r!} \quad (r \ge 1). \tag{1}
\end{gather}
$$
Define the polynomial $p_{k,d} \in \mathcal{P}(\mathbb{C})$ ([[Chapter 1 - Polynomials and Factorization]]) by
$$
\begin{gather}
p_{k,d}(z) := \sum_{r=0}^{d-1} c_r^{(k)} z^r. \tag{2}
\end{gather}
$$
Expanding the $k$-th power $p_{k,d}(z)^k$ yields
$$
\begin{gather}
p_{k,d}(z)^k = \sum_{r=0}^{k(d-1)} a_r z^r, \qquad a_r := \sum_{\substack{j_1 + \cdots + j_k = r \\ 0 \le j_1, \dots, j_k \le d-1}} c_{j_1}^{(k)} \cdots c_{j_k}^{(k)}. \tag{3}
\end{gather}
$$
For $0 \le r \le d - 1$, every $k$-tuple $(j_1, \dots, j_k) \in \mathbb{Z}_{\ge 0}^k$ satisfying $j_1 + \cdots + j_k = r$ automatically satisfies $0 \le j_i \le r \le d - 1$ for every $i \in \{1, \dots, k\}$.

For each integer $r \ge 0$, define the auxiliary polynomial $Q_r \in \mathcal{P}(\mathbb{C})$ by
$$
\begin{gather}
Q_r(x) := \sum_{\substack{j_1 + \cdots + j_k = r \\ j_1, \dots, j_k \ge 0}} \binom{x}{j_1} \cdots \binom{x}{j_k} - \binom{kx}{r}, \tag{4}
\end{gather}
$$
where $\binom{x}{0} := 1$ and $\binom{x}{j} := \frac{x(x-1)\cdots(x-j+1)}{j!}$ for $j \ge 1$. For every integer $m \ge r$, comparing the coefficient of $z^r$ in $\big((1 + z)^m\big)^k = (1 + z)^{km}$ gives the $k$-fold Vandermonde identity $Q_r(m) = 0_{\mathbb{C}}$. Because $\deg Q_r \le r$ and $Q_r$ has infinitely many zeros, [[Chapter 1 - Polynomials and Factorization]] forces $Q_r$ to be the zero polynomial. Evaluating $Q_r$ at $x = \frac{1}{k}$ yields
$$
\begin{gather}
a_r = \binom{1}{r} = \begin{cases} 1 & \text{if } r \in \{0, 1\}, \\ 0 & \text{if } 2 \le r \le d - 1. \end{cases} \tag{5}
\end{gather}
$$
By steps 3 and 5, there exists a polynomial $q \in \mathcal{P}(\mathbb{C})$ such that $p_{k,d}(z)^k = 1 + z + z^d q(z)$. Evaluating at $M$ via [[Proof of Algebraic Properties of Operator Polynomial Evaluation]] and using $M^d = 0_{\mathcal{L}(W)}$ gives
$$
\begin{gather}
\big(p_{k,d}(M)\big)^k = I_W + M + M^d q(M) = I_W + M. \tag{6}
\end{gather}
$$

---
### Generalized Eigenspace Decomposition and Global Assembly
By [[Proof of Existence of Eigenvalues on Finite-Dimensional Complex Vector Spaces]] and [[Proof of Finite-Dimensional Upper Bound on Distinct Eigenvalues]], $T$ possesses finitely many distinct eigenvalues $\lambda_1, \dots, \lambda_m \in \mathbb{C}$ ($m \ge 1$). Because $T$ is invertible, $\ker T = \{0_V\}$ ([[Chapter 4 - Invertibility and Isomorphisms]], [[Chapter 2 - Null Spaces and Ranges]]), so $\lambda_j \neq 0_{\mathbb{C}}$ for every $j \in \{1, \dots, m\}$. By [[Proof of Generalized Eigenspace Decomposition on Complex Vector Spaces]],
$$
\begin{gather}
V = G(\lambda_1, T) \oplus \cdots \oplus G(\lambda_m, T), \tag{7}
\end{gather}
$$
with $d_j := \dim G(\lambda_j, T) \ge 1$ (Part 3 of [[Proof of Invariance, Stabilization, and Maximal-Exponent Characterization of Generalized Eigenspaces]]).

For each $j \in \{1, \dots, m\}$, $G(\lambda_j, T)$ is $T$-invariant (Part 2 of [[Proof of Invariance, Stabilization, and Maximal-Exponent Characterization of Generalized Eigenspaces]]), so $T_j := T|_{G(\lambda_j, T)} \in \mathcal{L}(G(\lambda_j, T))$ is well-defined ([[Chapter 1 - Invariant Subspaces]]). Set $N_j := T_j - \lambda_j I_{G(\lambda_j, T)} \in \mathcal{L}(G(\lambda_j, T))$. By [[Proof of Restriction of Shifted Operators to Generalized Eigenspaces]] and [[Proof of Dimension Bound on Nilpotency Index]], $N_j$ is nilpotent on $G(\lambda_j, T)$ with $N_j^{d_j} = 0_{\mathcal{L}(G(\lambda_j, T))}$. Because $\lambda_j \neq 0_{\mathbb{C}}$, the operator $M_j := \lambda_j^{-1} N_j \in \mathcal{L}(G(\lambda_j, T))$ is also nilpotent, and
$$
\begin{gather}
T_j = \lambda_j \left(I_{G(\lambda_j, T)} + M_j\right). \tag{8}
\end{gather}
$$
Applying step 6 with $W := G(\lambda_j, T)$, $d := d_j$, and $M := M_j$ yields $U_j := p_{k, d_j}(M_j) \in \mathcal{L}(G(\lambda_j, T))$ satisfying $U_j^k = I_{G(\lambda_j, T)} + M_j$. By [[Chapter 5 - Complex Numbers and Elementary Functions]], every nonzero complex number admits a $k$-th root in $\mathbb{C}$; choose $\mu_j \in \mathbb{C}$ such that $\mu_j^k = \lambda_j$, and define $S_j := \mu_j U_j \in \mathcal{L}(G(\lambda_j, T))$. By step 8,
$$
\begin{gather}
S_j^k = \mu_j^k U_j^k = \lambda_j \left(I_{G(\lambda_j, T)} + M_j\right) = T_j. \tag{9}
\end{gather}
$$

By step 7 and [[Proof of Zero-Representation Criterion for Direct Sums]], every $v \in V$ has a unique representation $v = \sum_{j=1}^m v_j$ with $v_j \in G(\lambda_j, T)$. Define $S : V \to V$ by
$$
\begin{gather}
S\!\left(\sum_{j=1}^m v_j\right) := \sum_{j=1}^m S_j(v_j) \qquad \big(v_j \in G(\lambda_j, T)\big). \tag{10}
\end{gather}
By uniqueness of the direct-sum decomposition and linearity of each $S_j$ ([[Chapter 2 - Axiomatic Vector Spaces and Elementary Properties]]), $S \in \mathcal{L}(V)$. Because $S_j(v_j) \in G(\lambda_j, T)$ for every $j \in \{1, \dots, m\}$, iterating step 10 $k$ times and applying step 9 yields, for every $v = \sum_{j=1}^m v_j \in V$,
$$
\begin{gather}
S^k(v) = \sum_{j=1}^m S_j^k(v_j) = \sum_{j=1}^m T_j(v_j) = \sum_{j=1}^m T(v_j) = T(v). \tag{11}
\end{gather}
$$
Thus $S^k = T$, establishing the existence of a $k$-th root of $T$ in $\mathcal{L}(V)$.
$$\textbf{Q.E.D.}$$
