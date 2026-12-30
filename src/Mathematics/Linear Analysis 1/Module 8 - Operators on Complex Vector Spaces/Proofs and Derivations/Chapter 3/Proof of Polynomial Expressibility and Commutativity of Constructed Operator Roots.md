---
dg-publish: true
---
Let $V$ be a finite-dimensional vector space over the complex field $\mathbb{C}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]) with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and dimension $n := \dim V \ge 0$ ([[Chapter 3 - Dimension]]), let $T \in \mathcal{L}(V)$ be an invertible linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]], [[Chapter 4 - Invertibility and Isomorphisms]]), let $k \in \mathbb{Z}_{\ge 1}$ be a positive integer, and let $S \in \mathcal{L}(V)$ be a $k$-th root of $T$ constructed as in [[Proof of Existence of Arbitrary Positive Integer Roots of Invertible Complex Operators]] (or, for $k = 2$, [[Proof of Existence of Square Roots of Invertible Complex Operators]]). Taking $V = \mathbb{C}^2$ ($n = 2$) over $\mathbb{C}$ ([[Proof of Algebraic Properties of Fn]]) with $k = 2$ and $T(z_1, z_2) := (4z_1 + z_2, 4z_2)$—where the constructed square root $S(z_1, z_2) := (2z_1 + \frac{1}{4}z_2, 2z_2)$ satisfies $S = P(T)$ for $P(z) := \left(\frac{1}{4}z + 1\right) - \frac{1}{16}(z - 4)^2 = -\frac{1}{16}z^2 + \frac{3}{4}z$ with $P(0_{\mathbb{C}}) = 0_{\mathbb{C}}$, commutes with every $R \in \mathcal{L}(V)$ satisfying $RT = TR$, and preserves every $T$-invariant subspace—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

If $n = 0$, then $V = \{0_V\}$ ([[Chapter 3 - Dimension]]) and $\mathcal{L}(V) = \{0_{\mathcal{L}(V)}\}$, so $S = I_V = 0_{\mathcal{L}(V)} = P(T)$ for $P(z) := 0_{\mathbb{C}} \in \mathcal{P}(\mathbb{C})$, every $R \in \mathcal{L}(V)$ satisfies $RS = 0_{\mathcal{L}(V)} = SR$, and the sole subspace $\{0_V\}$ is $S$-invariant. If $k = 1$, then $S = T = P(T)$ for $P(z) := z \in \mathcal{P}(\mathbb{C})$ (which satisfies $P(0_{\mathbb{C}}) = 0_{\mathbb{C}}$), any $R \in \mathcal{L}(V)$ satisfying $RT = TR$ immediately satisfies $RS = SR$, and every $T$-invariant subspace is immediately $S$-invariant. Assume henceforth that $n \ge 1$ and $k \ge 2$.

---
# Proposition 1
By [[Proof of Existence of Eigenvalues on Finite-Dimensional Complex Vector Spaces]] and [[Proof of Finite-Dimensional Upper Bound on Distinct Eigenvalues]], $T$ has finitely many distinct eigenvalues $\lambda_1, \dots, \lambda_m \in \mathbb{C}$ ($m \ge 1$), each nonzero because $T$ is invertible. By [[Proof of Generalized Eigenspace Decomposition on Complex Vector Spaces]],
$$
\begin{gather}
V = G(\lambda_1, T) \oplus \cdots \oplus G(\lambda_m, T), \tag{1}
\end{gather}
$$
with $d_j := \dim G(\lambda_j, T) \ge 1$ for every $j \in \{1, \dots, m\}$ (Part 3 of [[Proof of Invariance, Stabilization, and Maximal-Exponent Characterization of Generalized Eigenspaces]]). By construction in [[Proof of Existence of Arbitrary Positive Integer Roots of Invertible Complex Operators]], on each $T$-invariant subspace $G(\lambda_j, T)$ there exist $\mu_j \in \mathbb{C}$ with $\mu_j^k = \lambda_j$ and $p_{k, d_j} \in \mathcal{P}(\mathbb{C})$ such that
$$
\begin{gather}
S|_{G(\lambda_j, T)} = \mu_j \, p_{k, d_j}\!\left(\lambda_j^{-1}(T - \lambda_j I_V)|_{G(\lambda_j, T)}\right). \tag{2}
\end{gather}
$$
For each $j \in \{1, \dots, m\}$, write $p_{k, d_j}(z) = \sum_{r=0}^{d_j - 1} c_r^{(k)} z^r \in \mathcal{P}(\mathbb{C})$ (noting that truncating at the nilpotency index $r_j \le d_j$ of $(T - \lambda_j I_V)|_{G(\lambda_j, T)}$, as verified by [[Proof of Dimension Bound on Nilpotency Index]], defines the identical operator on $G(\lambda_j, T)$ because all terms with $r_j \le r \le d_j - 1$ vanish) and define the polynomial $q_j \in \mathcal{P}(\mathbb{C})$ ([[Chapter 1 - Polynomials and Factorization]]) by
$$
\begin{gather}
q_j(z) := \mu_j \, p_{k, d_j}\!\left(\lambda_j^{-1}(z - \lambda_j)\right) = \mu_j \sum_{r=0}^{d_j - 1} c_r^{(k)} \lambda_j^{-r} (z - \lambda_j)^r. \tag{3}
\end{gather}
$$
Because $G(\lambda_j, T)$ is $T$-invariant, Part 1 of [[Proof of Restriction of Shifted Operators to Generalized Eigenspaces]] gives $(T - \lambda_j I_V)^r v_j = \big((T - \lambda_j I_V)|_{G(\lambda_j, T)}\big)^r v_j \in G(\lambda_j, T)$ for every integer $r \ge 0$ and every $v_j \in G(\lambda_j, T)$. Applying Parts 1 and 2 of [[Proof of Algebraic Properties of Operator Polynomial Evaluation]] to step 3 and comparing with step 2 yields
$$
\begin{gather}
q_j(T)v_j = \mu_j \sum_{r=0}^{d_j - 1} c_r^{(k)} \lambda_j^{-r} (T - \lambda_j I_V)^r v_j = \mu_j \sum_{r=0}^{d_j - 1} c_r^{(k)} \lambda_j^{-r} \big((T - \lambda_j I_V)|_{G(\lambda_j, T)}\big)^r v_j = S v_j \qquad \text{for all } v_j \in G(\lambda_j, T). \tag{4}
\end{gather}
$$

Next, construct spectral projection polynomials $e_1, \dots, e_m \in \mathcal{P}(\mathbb{C})$:
1. If $m = 1$, set $e_1(z) := 1 \in \mathcal{P}(\mathbb{C})$, so $e_1(T) = I_V$ acts as the identity on $G(\lambda_1, T) = V$.
2. If $m \ge 2$, then for each $j \in \{1, \dots, m\}$ define $f_j(z) := (z - \lambda_j)^{d_j}$ and $g_j(z) := \prod_{i \neq j} (z - \lambda_i)^{d_i}$ in $\mathcal{P}(\mathbb{C})$. Because $m \ge 2$ and $d_i \ge 1$ for every $i \in \{1, \dots, m\}$, [[Proof of Degree Arithmetic and Integral-Domain Property of Polynomials]] gives $\deg f_j = d_j \ge 1$ and $\deg g_j = \sum_{i \neq j} d_i \ge 1$. Moreover, because $\mathbb{C}$ has no zero divisors ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), $f_j(z) = 0_{\mathbb{C}}$ holds if and only if $z = \lambda_j$, whereas $g_j(z) = 0_{\mathbb{C}}$ holds if and only if $z \in \{\lambda_i : i \neq j\}$; since $\lambda_1, \dots, \lambda_m$ are distinct, $f_j$ and $g_j$ share no common zero in $\mathbb{C}$. By [[Proof of Bezout's Identity for Coprime Complex Polynomials]], there exist $a_j, b_j \in \mathcal{P}(\mathbb{C})$ such that $a_j(z) f_j(z) + b_j(z) g_j(z) = 1$. Define $e_j(z) := b_j(z) g_j(z) \in \mathcal{P}(\mathbb{C})$. By Parts 1 and 2 of [[Proof of Algebraic Properties of Operator Polynomial Evaluation]], $e_j(T) = I_V - a_j(T) f_j(T)$.
   - For every $v_j \in G(\lambda_j, T)$, [[Proof of Restriction of Shifted Operators to Generalized Eigenspaces]] and [[Proof of Dimension Bound on Nilpotency Index]] give $f_j(T) v_j = (T - \lambda_j I_V)^{d_j} v_j = 0_V$, whence $e_j(T) v_j = v_j - a_j(T)(0_V) = v_j$ by [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]].
   - For every $v_i \in G(\lambda_i, T)$ with $i \neq j$, write $g_j(z) = h_{ij}(z)(z - \lambda_i)^{d_i}$ with $h_{ij}(z) := \prod_{\ell \notin \{i, j\}} (z - \lambda_\ell)^{d_\ell} \in \mathcal{P}(\mathbb{C})$ (taking the empty product to be $1$ when $m = 2$). By Part 2 of [[Proof of Algebraic Properties of Operator Polynomial Evaluation]], [[Proof of Restriction of Shifted Operators to Generalized Eigenspaces]], [[Proof of Dimension Bound on Nilpotency Index]], and [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]], $g_j(T) v_i = h_{ij}(T)(T - \lambda_i I_V)^{d_i} v_i = h_{ij}(T)(0_V) = 0_V$, and consequently $e_j(T) v_i = b_j(T) g_j(T) v_i = b_j(T)(0_V) = 0_V$.

In either case ($m = 1$ or $m \ge 2$), define $P_0 \in \mathcal{P}(\mathbb{C})$ by
$$
\begin{gather}
P_0(z) := \sum_{j=1}^m q_j(z) e_j(z). \tag{5}
\end{gather}
$$
For any $v \in V$, step 1 and [[Proof of Zero-Representation Criterion for Direct Sums]] give a unique decomposition $v = \sum_{i=1}^m v_i$ with $v_i \in G(\lambda_i, T)$. Because $e_j(T) v_i = v_i$ for $j = i$ and $e_j(T) v_i = 0_V$ for $j \neq i$, applying $P_0(T)$ via Parts 1 and 2 of [[Proof of Algebraic Properties of Operator Polynomial Evaluation]], [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]], step 4, and linearity of $S$ gives
$$
\begin{gather}
P_0(T)v = \sum_{i=1}^m \sum_{j=1}^m q_j(T) e_j(T) v_i = \sum_{i=1}^m q_i(T) v_i = \sum_{i=1}^m S v_i = Sv. \tag{6}
\end{gather}
$$
Thus $S = P_0(T)$. To ensure $P(0_{\mathbb{C}}) = 0_{\mathbb{C}}$, define $h \in \mathcal{P}(\mathbb{C})$ by $h(z) := \prod_{j=1}^m (z - \lambda_j)^{d_j}$. For any $i \in \{1, \dots, m\}$ and $v_i \in G(\lambda_i, T)$, factoring $h(z) = \left(\prod_{j \neq i} (z - \lambda_j)^{d_j}\right)(z - \lambda_i)^{d_i}$ (empty product $1$ when $m = 1$) and applying Part 2 of [[Proof of Algebraic Properties of Operator Polynomial Evaluation]] together with $(T - \lambda_i I_V)^{d_i} v_i = 0_V$ gives $h(T) v_i = 0_V$; by linearity and step 1, $h(T) = 0_{\mathcal{L}(V)}$. Because every eigenvalue $\lambda_j$ is nonzero and $\mathbb{C}$ has no zero divisors, $h(0_{\mathbb{C}}) = \prod_{j=1}^m (-\lambda_j)^{d_j} \neq 0_{\mathbb{C}}$. Setting
$$
\begin{gather}
P(z) := P_0(z) - \frac{P_0(0_{\mathbb{C}})}{h(0_{\mathbb{C}})} h(z) \in \mathcal{P}(\mathbb{C}) \tag{7}
\end{gather}
$$
yields $P(0_{\mathbb{C}}) = P_0(0_{\mathbb{C}}) - P_0(0_{\mathbb{C}}) = 0_{\mathbb{C}}$, and by Part 1 of [[Proof of Algebraic Properties of Operator Polynomial Evaluation]] and step 6,
$$
\begin{gather}
P(T) = P_0(T) - \frac{P_0(0_{\mathbb{C}})}{h(0_{\mathbb{C}})} h(T) = S - 0_{\mathcal{L}(V)} = S. \tag{8}
\end{gather}
$$

---
# Proposition 2
Let $R \in \mathcal{L}(V)$ be any linear operator satisfying $RT = TR$. Induction on $r \ge 0$ verifies $R T^r = T^r R$ for every integer $r \ge 0$: the base case $r = 0$ holds because $R T^0 = R I_V = R = I_V R = T^0 R$, and if $R T^r = T^r R$ for a fixed $r \ge 0$, then $R T^{r+1} = (R T^r) T = (T^r R) T = T^r (RT) = T^r (TR) = T^{r+1} R$. Writing $P(z) = \sum_{r=0}^d c_r z^r \in \mathcal{P}(\mathbb{C})$ from step 7 and applying step 8 together with linearity of operator composition ([[Chapter 1 - Vector Space of Linear Maps]], [[Proof of Algebraic Properties of Operator Polynomial Evaluation]]) yields
$$
\begin{gather}
RS = R P(T) = R \left(\sum_{r=0}^d c_r T^r\right) = \sum_{r=0}^d c_r R T^r = \sum_{r=0}^d c_r T^r R = \left(\sum_{r=0}^d c_r T^r\right) R = P(T) R = SR. \tag{9}
\end{gather}
$$
In particular, taking $R := T$ (which satisfies $TT = TT$) yields $TS = ST$.

Finally, let $U$ be any $T$-invariant subspace of $V$. Because $S = P(T)$ for $P \in \mathcal{P}(\mathbb{C})$ by step 8, Part 2 of [[Proof of Invariance of Null Spaces, Ranges, and Subspaces under Operator Polynomials]] implies that $U$ is invariant under $P(T) = S$.
$$\textbf{Q.E.D.}$$
