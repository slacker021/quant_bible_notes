---
dg-publish: true
---
Let $V$ be a finite-dimensional vector space over the complex field $\mathbb{C}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]) with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and dimension $n := \dim V \ge 0$ ([[Chapter 3 - Dimension]]), and let $T \in \mathcal{L}(V)$ be a linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]). On the finite-dimensional space $V$, invertibility of $T$ ([[Chapter 4 - Invertibility and Isomorphisms]]) is equivalent to injectivity, hence to $\operatorname{null}(T - 0_{\mathbb{C}} I_V) = \operatorname{null} T = \{0_V\}$ ([[Chapter 2 - Null Spaces and Ranges]]), and therefore to $0_{\mathbb{C}} \notin \sigma(T)$ by [[Proof of Equivalent Conditions for Eigenvalues on Finite-Dimensional Spaces]]. Taking $V = \mathbb{C}^2$ ($n = 2$) over $\mathbb{C}$ ([[Proof of Algebraic Properties of Fn]]) with the upper-triangular operator $T(z_1, z_2) := (4z_1 + z_2, 4z_2)$—whose sole eigenvalue is $4 \neq 0_{\mathbb{C}}$, so $T$ is invertible—and $R(z_1, z_2) := \big(2z_1 + \frac{1}{4}z_2, 2z_2\big)$—for which $R^2(z_1, z_2) = R\big(2z_1 + \frac{1}{4}z_2, 2z_2\big) = \big(4z_1 + \frac{1}{2}z_2 + \frac{1}{2}z_2, 4z_2\big) = T(z_1, z_2)$ and $R$ is invertible—supplies an explicit non-degenerate, non-diagonalizable witness satisfying all hypotheses simultaneously.

---
# Case 1
If $n = 0$, then $V = \{0_V\}$ ([[Chapter 3 - Dimension]]) and $\mathcal{L}(V) = \{0_{\mathcal{L}(V)}\}$ with $T = I_V = 0_{\mathcal{L}(V)}$. The operator $T$ has no eigenvalues ($s = 0$, so the direct-sum decomposition is empty), and setting $R := I_V \in \mathcal{L}(V)$ yields an invertible operator ($R^{-1} = I_V$) satisfying $R^2 = I_V = T$.

---
# Case 2
Assume henceforth that $n \ge 1$, so $V \neq \{0_V\}$. By [[Proof of Existence of Eigenvalues on Finite-Dimensional Complex Vector Spaces]] and [[Proof of Finite-Dimensional Upper Bound on Distinct Eigenvalues]], $T$ possesses finitely many distinct eigenvalues $\lambda_1, \dots, \lambda_s \in \mathbb{C}$ with $s \ge 1$. Because $0_{\mathbb{C}} \notin \sigma(T)$, every eigenvalue satisfies $\lambda_j \neq 0_{\mathbb{C}}$ ($j \in \{1, \dots, s\}$).

By [[Proof of Generalized Eigenspace Decomposition on Complex Vector Spaces]],
$$
\begin{gather}
V = G(\lambda_1, T) \oplus \cdots \oplus G(\lambda_s, T). \tag{1}
\end{gather}
$$
For each $j \in \{1, \dots, s\}$, Parts 2 and 3 of [[Proof of Invariance, Stabilization, and Maximal-Exponent Characterization of Generalized Eigenspaces]] establish that $G(\lambda_j, T)$ is a nonzero $T$-invariant subspace of $V$. As a subspace of the finite-dimensional space $V$, each $G(\lambda_j, T)$ is finite-dimensional ([[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional]]), with $d_j := \dim G(\lambda_j, T) \ge 1$. Because $G(\lambda_j, T)$ is $T$-invariant, the restriction $T_j := T|_{G(\lambda_j, T)} \in \mathcal{L}\big(G(\lambda_j, T)\big)$ is well-defined ([[Chapter 1 - Invariant Subspaces]]).

Fix $j \in \{1, \dots, s\}$ and set $N_j := (T - \lambda_j I_V)|_{G(\lambda_j, T)} = T_j - \lambda_j I_{G(\lambda_j, T)} \in \mathcal{L}\big(G(\lambda_j, T)\big)$. By [[Proof of Restriction of Shifted Operators to Generalized Eigenspaces]] and [[Proof of Dimension Bound on Nilpotency Index]], $N_j$ is nilpotent on $G(\lambda_j, T)$ and has a well-defined index of nilpotency $r_j$ satisfying $1 \le r_j \le d_j$, with $N_j^{r_j} = 0_{\mathcal{L}(G(\lambda_j, T))}$ and $N_j^k \neq 0_{\mathcal{L}(G(\lambda_j, T))}$ for $1 \le k < r_j$. Because $\lambda_j \neq 0_{\mathbb{C}}$, the scalar $\lambda_j^{-1} \in \mathbb{C} \setminus \{0_{\mathbb{C}}\}$ exists, and $T_j$ factors as
$$
\begin{gather}
T_j = \lambda_j I_{G(\lambda_j, T)} + N_j = \lambda_j \left(I_{G(\lambda_j, T)} + \lambda_j^{-1} N_j\right). \tag{2}
\end{gather}
$$
Using the zeroth-power convention $A^0 := I_{G(\lambda_j, T)}$ ([[Proof of Exponent Laws for Linear Operators]]), induction on $k \ge 0$ shows that $(\lambda_j^{-1} N_j)^k = \lambda_j^{-k} N_j^k$: the base case $k = 0$ is $I_{G(\lambda_j, T)} = 1_{\mathbb{C}} I_{G(\lambda_j, T)}$, and the inductive step uses homogeneity of operator composition to give $(\lambda_j^{-1} N_j)^{k+1} = (\lambda_j^{-1} N_j)(\lambda_j^{-k} N_j^k) = \lambda_j^{-(k+1)} N_j^{k+1}$. Because $\lambda_j^{-k} \neq 0_{\mathbb{C}}$ for every $k \ge 1$, it follows that $(\lambda_j^{-1} N_j)^k = 0_{\mathcal{L}(G(\lambda_j, T))}$ if and only if $N_j^k = 0_{\mathcal{L}(G(\lambda_j, T))}$. Hence $\lambda_j^{-1} N_j \in \mathcal{L}\big(G(\lambda_j, T)\big)$ is nilpotent of the same index $r_j \ge 1$.

Applying [[Proof of Existence of Square Roots of Unipotent Operators via Binomial Expansion]] to the nilpotent operator $\lambda_j^{-1} N_j$ of index $r_j \ge 1$ shows that the operator
$$
\begin{gather}
U_j := \sum_{k=0}^{r_j - 1} \binom{1/2}{k} (\lambda_j^{-1} N_j)^k = \sum_{k=0}^{r_j - 1} \binom{1/2}{k} \lambda_j^{-k} N_j^k \in \mathcal{L}\big(G(\lambda_j, T)\big) \tag{3}
\end{gather}
$$
satisfies
$$
\begin{gather}
U_j^2 = I_{G(\lambda_j, T)} + \lambda_j^{-1} N_j. \tag{4}
\end{gather}
$$
(Note that if $r_j < d_j$, the terms with $r_j \le k \le d_j - 1$ vanish because $N_j^k = 0_{\mathcal{L}(G(\lambda_j, T))}$, so step 3 coincides identically with the polynomial sum truncated at $d_j - 1$.)

For each $j \in \{1, \dots, s\}$, the polynomial $z^2 - \lambda_j \in \mathcal{P}(\mathbb{C})$ has degree $2 \ge 1$, so by [[Proof of Unique Linear Factorization of Complex Polynomials]] there exists at least one scalar $\omega_j \in \mathbb{C}$ satisfying $\omega_j^2 = \lambda_j$. Let $\omega_1, \dots, \omega_s \in \mathbb{C}$ be any choice of scalars satisfying $\omega_j^2 = \lambda_j$ for every $j \in \{1, \dots, s\}$, and define
$$
\begin{gather}
R_j := \omega_j U_j = \omega_j \sum_{k=0}^{r_j - 1} \binom{1/2}{k} \lambda_j^{-k} N_j^k \in \mathcal{L}\big(G(\lambda_j, T)\big). \tag{5}
\end{gather}
$$
Combining steps 2, 4, and 5 yields
$$
\begin{gather}
R_j^2 = \omega_j^2 U_j^2 = \lambda_j \left(I_{G(\lambda_j, T)} + \lambda_j^{-1} N_j\right) = T_j. \tag{6}
\end{gather}
$$

By step 1 and [[Proof of Zero-Representation Criterion for Direct Sums]], every $v \in V$ admits a unique decomposition $v = \sum_{j=1}^s v_j$ with $v_j \in G(\lambda_j, T)$ for $j \in \{1, \dots, s\}$. Define $R : V \to V$ blockwise by
$$
\begin{gather}
R\!\left(\sum_{j=1}^s v_j\right) := \sum_{j=1}^s R_j(v_j) \qquad \big(v_j \in G(\lambda_j, T)\big). \tag{7}
\end{gather}
The map $R$ is well-defined by uniqueness of the direct-sum decomposition. For any $v = \sum_{j=1}^s v_j$ and $w = \sum_{j=1}^s w_j$ in $V$ (with $v_j, w_j \in G(\lambda_j, T)$) and any $a, b \in \mathbb{C}$, subspace closure gives $av_j + bw_j \in G(\lambda_j, T)$ for each $j$, and linearity of each $R_j$ ([[Chapter 1 - Vector Space of Linear Maps]]) yields
$$
\begin{gather}
R(av + bw) = R\!\left(\sum_{j=1}^s (av_j + bw_j)\right) = \sum_{j=1}^s R_j(av_j + bw_j) = a \sum_{j=1}^s R_j(v_j) + b \sum_{j=1}^s R_j(w_j) = aR(v) + bR(w), \tag{8}
\end{gather}
$$
so $R \in \mathcal{L}(V)$. In particular, for any fixed $j \in \{1, \dots, s\}$ and any $v_j \in G(\lambda_j, T)$, setting $v_i := 0_V$ for all $i \neq j$ in step 7 yields $R(v_j) = R_j(v_j)$, so $R|_{G(\lambda_j, T)} = R_j$ matches the formula in step 5.

Because $R_j(v_j) \in G(\lambda_j, T)$ for every $j \in \{1, \dots, s\}$, applying step 7 twice, invoking step 6, and using the linearity of $T$ yields, for every $v = \sum_{j=1}^s v_j \in V$,
$$
\begin{gather}
R^2(v) = R\!\left(\sum_{j=1}^s R_j(v_j)\right) = \sum_{j=1}^s R_j^2(v_j) = \sum_{j=1}^s T_j(v_j) = \sum_{j=1}^s T(v_j) = T(v). \tag{9}
\end{gather}
$$
Thus $R^2 = T$. Finally, because $T$ is invertible in $\mathcal{L}(V)$, step 9 gives
$$
\begin{gather}
(T^{-1} R) R = T^{-1} R^2 = T^{-1} T = I_V \qquad \text{and} \qquad R (R T^{-1}) = R^2 T^{-1} = T T^{-1} = I_V. \tag{10}
\end{gather}
$$
By associativity of composition, $T^{-1} R = (T^{-1} R)\big(R(R T^{-1})\big) = \big((T^{-1} R)R\big)(R T^{-1}) = R T^{-1}$, so $R$ is invertible in $\mathcal{L}(V)$ with inverse $R^{-1} = T^{-1} R = R T^{-1}$ ([[Chapter 4 - Invertibility and Isomorphisms]]).
$$\textbf{Q.E.D.}$$
