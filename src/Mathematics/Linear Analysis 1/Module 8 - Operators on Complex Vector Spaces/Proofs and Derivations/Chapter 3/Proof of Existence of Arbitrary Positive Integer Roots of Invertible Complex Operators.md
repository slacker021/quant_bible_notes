---
dg-publish: true
---
Let $V$ be a finite-dimensional vector space over the complex field $\mathbb{C}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]) with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and dimension $n := \dim V \ge 0$ ([[Chapter 3 - Dimension]]), let $T \in \mathcal{L}(V)$ be an invertible linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]], [[Chapter 4 - Invertibility and Isomorphisms]]), and let $k \in \mathbb{Z}_{\ge 1}$ be a positive integer. Taking $V = \mathbb{C}^2$ ($n = 2$) over $\mathbb{C}$ ([[Proof of Algebraic Properties of Fn]]) with $k = 3$ and $T(z_1, z_2) := (8z_1 + z_2, 8z_2)$—where $T$ is invertible with unique eigenvalue $8 \neq 0_{\mathbb{C}}$, and $S(z_1, z_2) := (2z_1 + \frac{1}{12}z_2, 2z_2)$ satisfies $S^3 = T$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
# Part 1
If $n = 0$, then $V = \{0_V\}$ ([[Chapter 3 - Dimension]]) and $\mathcal{L}(V) = \{0_{\mathcal{L}(V)}\}$ with $T = I_V = 0_{\mathcal{L}(V)}$, so $S := I_V$ is invertible (with $S^{-1} = I_V$) and satisfies $S^k = I_V = T$. If $k = 1$, then $S := T \in \mathcal{L}(V)$ is invertible by hypothesis and satisfies $S^1 = T$. Assume henceforth that $n \ge 1$ and $k \ge 2$.

---
# Part 2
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
where $\binom{x}{0} := 1$ and $\binom{x}{j} := \frac{x(x-1)\cdots(x-j+1)}{j!}$ for $j \ge 1$. For every integer $m \ge r$, comparing the coefficient of $z^r$ in $\big((1 + z)^m\big)^k = (1 + z)^{km}$ (where $0 \le r \le m$ makes $j_i \le m$ automatic on the left and $km \ge r$ ensures the $z^r$ term appears on the right) gives the $k$-fold Vandermonde identity $Q_r(m) = 0_{\mathbb{C}}$. By [[Proof of Degree Arithmetic and Integral-Domain Property of Polynomials]], each product $\binom{x}{j_1}\cdots\binom{x}{j_k}$ has degree $j_1 + \cdots + j_k = r$ and $\binom{kx}{r}$ has degree $r$, so $\deg Q_r \le r$. If $r = 0$, then $Q_0(x) = 1 - 1 = 0_{\mathcal{P}(\mathbb{C})}$ immediately; if $r \ge 1$, then $Q_r$ cannot be a nonzero constant (since $Q_r(r) = 0_{\mathbb{C}}$) and cannot have degree $1 \le \deg Q_r \le r$ (since $Q_r$ vanishes at the $r + 1$ distinct integers $r, r + 1, \dots, 2r$, contradicting [[Proof of Degree Upper Bound on Polynomial Zeros]]). Hence $Q_r = 0_{\mathcal{P}(\mathbb{C})}$ in all cases. Evaluating $Q_r$ at $x = \frac{1}{k}$ yields
$$
\begin{gather}
a_r = \binom{1}{r} = \begin{cases} 1 & \text{if } r \in \{0, 1\}, \\ 0 & \text{if } 2 \le r \le d - 1. \end{cases} \tag{5}
\end{gather}
$$
If $d = 1$, then $M^1 = 0_{\mathcal{L}(W)}$ and $p_{k,1}(z) = 1$, so $p_{k,1}(z)^k = 1 = 1 + z + z^1(-1)$ (taking $q(z) := -1$) and directly $\big(p_{k,1}(M)\big)^k = I_W^k = I_W = I_W + M$. If $d \ge 2$, then steps 3 and 5 give $a_0 = 1$, $a_1 = 1$, and $a_r = 0$ for $2 \le r \le d - 1$, so defining $q(z) := \sum_{r=d}^{k(d-1)} a_r z^{r-d} \in \mathcal{P}(\mathbb{C})$ yields $p_{k,d}(z)^k = 1 + z + z^d q(z)$. In both cases, evaluating at $M$ via [[Proof of Algebraic Properties of Operator Polynomial Evaluation]] and using $M^d = 0_{\mathcal{L}(W)}$ gives
$$
\begin{gather}
\big(p_{k,d}(M)\big)^k = I_W + M + M^d q(M) = I_W + M. \tag{6}
\end{gather}
$$

---
# Part 3
By [[Proof of Existence of Eigenvalues on Finite-Dimensional Complex Vector Spaces]] and [[Proof of Finite-Dimensional Upper Bound on Distinct Eigenvalues]], $T$ possesses finitely many distinct eigenvalues $\lambda_1, \dots, \lambda_m \in \mathbb{C}$ ($m \ge 1$). Because $T$ is invertible, $\operatorname{null} T = \{0_V\}$ ([[Chapter 4 - Invertibility and Isomorphisms]], [[Proof of Null-Space Criterion for Injectivity]]), so $0_{\mathbb{C}} \notin \sigma(T)$ by [[Proof of Equivalent Conditions for Eigenvalues on Finite-Dimensional Spaces]], giving $\lambda_j \neq 0_{\mathbb{C}}$ for every $j \in \{1, \dots, m\}$. By [[Proof of Generalized Eigenspace Decomposition on Complex Vector Spaces]],
$$
\begin{gather}
V = G(\lambda_1, T) \oplus \cdots \oplus G(\lambda_m, T), \tag{7}
\end{gather}
$$
with $d_j := \dim G(\lambda_j, T) \ge 1$ (Part 3 of [[Proof of Invariance, Stabilization, and Maximal-Exponent Characterization of Generalized Eigenspaces]]).

For each $j \in \{1, \dots, m\}$, $G(\lambda_j, T)$ is $T$-invariant (Part 2 of [[Proof of Invariance, Stabilization, and Maximal-Exponent Characterization of Generalized Eigenspaces]]), so $T_j := T|_{G(\lambda_j, T)} \in \mathcal{L}(G(\lambda_j, T))$ is well-defined ([[Chapter 1 - Invariant Subspaces]]). Set $N_j := T_j - \lambda_j I_{G(\lambda_j, T)} \in \mathcal{L}(G(\lambda_j, T))$. By [[Proof of Restriction of Shifted Operators to Generalized Eigenspaces]] and [[Proof of Dimension Bound on Nilpotency Index]], $N_j$ is nilpotent on $G(\lambda_j, T)$ with some index of nilpotency $r_j$ satisfying $1 \le r_j \le d_j$ and $N_j^{d_j} = 0_{\mathcal{L}(G(\lambda_j, T))}$. Because $\lambda_j \neq 0_{\mathbb{C}}$, the operator $M_j := \lambda_j^{-1} N_j \in \mathcal{L}(G(\lambda_j, T))$ satisfies $M_j^r = \lambda_j^{-r} N_j^r = 0_{\mathcal{L}(G(\lambda_j, T))}$ for every integer $r \ge r_j$ (in particular, $M_j$ is nilpotent with $M_j^{d_j} = 0_{\mathcal{L}(G(\lambda_j, T))}$), and
$$
\begin{gather}
T_j = \lambda_j \left(I_{G(\lambda_j, T)} + M_j\right). \tag{8}
\end{gather}
$$
Applying step 6 with $W := G(\lambda_j, T)$, $d := d_j$, and $M := M_j$ yields $U_j := p_{k, d_j}(M_j) \in \mathcal{L}(G(\lambda_j, T))$ satisfying $U_j^k = I_{G(\lambda_j, T)} + M_j$. Because $r_j \le d_j$ and $M_j^r = 0_{\mathcal{L}(G(\lambda_j, T))}$ for all $r$ with $r_j \le r \le d_j - 1$, truncating at $r_j - 1$ produces the identical operator:
$$
\begin{gather}
U_j = \sum_{r=0}^{d_j - 1} c_r^{(k)} M_j^r = \sum_{r=0}^{r_j - 1} c_r^{(k)} \lambda_j^{-r} N_j^r. \tag{9}
\end{gather}
$$
By [[Proof of Unique Linear Factorization of Complex Polynomials]] applied to the degree-$k$ polynomial $z^k - \lambda_j \in \mathcal{P}(\mathbb{C})$, there exists at least one scalar $\mu_j \in \mathbb{C}$ satisfying $\mu_j^k = \lambda_j$. For any choice of $\mu_j \in \mathbb{C}$ with $\mu_j^k = \lambda_j$, define $S_j := \mu_j U_j \in \mathcal{L}(G(\lambda_j, T))$. By step 8 and scalar compatibility of operator composition,
$$
\begin{gather}
S_j^k = \mu_j^k U_j^k = \lambda_j \left(I_{G(\lambda_j, T)} + M_j\right) = T_j. \tag{10}
\end{gather}
$$

By step 7 and [[Proof of Zero-Representation Criterion for Direct Sums]], every $v \in V$ has a unique representation $v = \sum_{j=1}^m v_j$ with $v_j \in G(\lambda_j, T)$. Define $S : V \to V$ by
$$
\begin{gather}
S\!\left(\sum_{j=1}^m v_j\right) := \sum_{j=1}^m S_j(v_j) \qquad \big(v_j \in G(\lambda_j, T)\big). \tag{11}
\end{gather}
Uniqueness of the direct-sum representation ensures that $S$ is well-defined; for any $u = \sum_{j=1}^m u_j$, $w = \sum_{j=1}^m w_j \in V$ ($u_j, w_j \in G(\lambda_j, T)$) and $\alpha \in \mathbb{C}$, uniqueness gives $u + w = \sum_{j=1}^m (u_j + w_j)$ and $\alpha u = \sum_{j=1}^m (\alpha u_j)$, so linearity of each $S_j$ yields $S(u + w) = S(u) + S(w)$ and $S(\alpha u) = \alpha S(u)$, establishing $S \in \mathcal{L}(V)$. Because $S_j(v_j) \in G(\lambda_j, T)$ for every $j \in \{1, \dots, m\}$, induction on $\ell \ge 1$ using step 11 shows that $S^\ell\big(\sum_{j=1}^m v_j\big) = \sum_{j=1}^m S_j^\ell(v_j)$. Taking $\ell = k$ and applying step 10 yields, for every $v = \sum_{j=1}^m v_j \in V$,
$$
\begin{gather}
S^k(v) = \sum_{j=1}^m S_j^k(v_j) = \sum_{j=1}^m T_j(v_j) = \sum_{j=1}^m T(v_j) = T(v). \tag{12}
\end{gather}
$$
Thus $S^k = T$. Moreover, because $S|_{G(\lambda_j, T)} = S_j = \mu_j U_j$, step 9 matches the prescribed blockwise binomial expansion truncated at $r_j - 1$. Finally, to verify that $S$ is invertible in $\mathcal{L}(V)$, use [[Proof of Exponent Laws for Linear Operators]] to note that $ST = S \cdot S^k = S^{k+1} = S^k \cdot S = TS$. Multiplying on both sides by $T^{-1}$ gives $T^{-1} S = T^{-1}(ST)T^{-1} = T^{-1}(TS)T^{-1} = S T^{-1}$. Setting $B := S^{k-1} T^{-1} \in \mathcal{L}(V)$ (with $k - 1 \ge 1$), one obtains
$$
\begin{gather}
SB = S^k T^{-1} = T T^{-1} = I_V, \qquad BS = S^{k-1}(T^{-1} S) = S^{k-1}(S T^{-1}) = S^k T^{-1} = T T^{-1} = I_V, \tag{13}
\end{gather}
$$
so $S$ is invertible in $\mathcal{L}(V)$ with $S^{-1} = S^{k-1} T^{-1}$, establishing the existence of an invertible $k$-th root of $T$ in $\mathcal{L}(V)$.
$$\textbf{Q.E.D.}$$
