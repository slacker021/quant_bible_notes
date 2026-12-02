---
dg-publish: true
---
Let $V$ be a finite-dimensional vector space over the complex field $\mathbb{C}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]) with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and dimension $n := \dim V \ge 0$ ([[Chapter 3 - Dimension]]), and let $T \in \mathcal{L}(V)$ be a linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]). Taking $V = \mathbb{C}^2$ ($n = 2$) over $\mathbb{C}$ ([[Proof of Algebraic Properties of Fn]]) with $T(x_1, x_2) := (x_1 + x_2, 2x_2)$—whose distinct eigenvalues are $\lambda_1 = 1$ and $\lambda_2 = 2$, with $G(1, T) = \operatorname{span}((1, 0))$, $G(2, T) = \operatorname{span}((1, 1))$, and $\mathbb{C}^2 = G(1, T) \oplus G(2, T)$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

The proof proceeds by strong induction on $n := \dim V \ge 0$.

---
### Base Case ($n = 0$)
If $n = 0$, then $V = \{0_V\}$ ([[Chapter 3 - Dimension]]). Because $V$ contains no nonzero vectors, $T$ has no eigenvalues ($m = 0$), and the empty direct sum equals $\{0_V\} = V$.

---
### Inductive Step ($n \ge 1$)
Assume that $n \ge 1$ and that every linear operator on any finite-dimensional complex vector space of dimension strictly less than $n$ decomposes its ambient space into the direct sum of its generalized eigenspaces. Because $V$ is a finite-dimensional complex vector space with $\dim V \ge 1$, [[Proof of Existence of Eigenvalues on Finite-Dimensional Complex Vector Spaces]] guarantees that $T$ possesses at least one eigenvalue $\lambda_1 \in \mathbb{C}$.

Applying [[Proof of Fitting Direct-Sum Decomposition of a Finite-Dimensional Space]] to the operator $T - \lambda_1 I_V \in \mathcal{L}(V)$ yields
$$
\begin{gather}
V = \operatorname{null}(T - \lambda_1 I_V)^n \oplus \operatorname{range}(T - \lambda_1 I_V)^n. \tag{1}
\end{gather}
$$
By Part 1 of [[Proof of Invariance, Stabilization, and Maximal-Exponent Characterization of Generalized Eigenspaces]], $G(\lambda_1, T) = \operatorname{null}(T - \lambda_1 I_V)^n$. Defining $U := \operatorname{range}(T - \lambda_1 I_V)^n$, step 1 becomes
$$
\begin{gather}
V = G(\lambda_1, T) \oplus U. \tag{2}
\end{gather}
$$
Because $\lambda_1$ is an eigenvalue of $T$, Part 3 of [[Proof of Invariance, Stabilization, and Maximal-Exponent Characterization of Generalized Eigenspaces]] gives $G(\lambda_1, T) \neq \{0_V\}$, whence $\dim G(\lambda_1, T) \ge 1$. By [[Proof of Subadditivity of Dimension and Direct-Sum Equality Criterion]] applied to step 2,
$$
\begin{gather}
\dim U = \dim V - \dim G(\lambda_1, T) = n - \dim G(\lambda_1, T) < n. \tag{3}
\end{gather}
$$

Next verify that $U$ is $T$-invariant. Set $p(z) := (z - \lambda_1)^n \in \mathcal{P}(\mathbb{C})$ ([[Chapter 1 - Polynomials and Factorization]]), so that $p(T) = (T - \lambda_1 I_V)^n$ and $U = \operatorname{range} p(T)$. By Part 2 of [[Proof of Invariance of Null Spaces, Ranges, and Subspaces under Operator Polynomials]], $\operatorname{range} p(T)$ is invariant under $T$. Hence the restriction $T|_U \in \mathcal{L}(U)$ is a well-defined linear operator on the complex vector space $U$.

Consider two subcases according to whether $U = \{0_V\}$.

1. If $U = \{0_V\}$, then step 2 simplifies to $V = G(\lambda_1, T)$. Suppose for the sake of contradiction that $T$ had another eigenvalue $\lambda \in \mathbb{C}$ with $\lambda \neq \lambda_1$, and let $v \in V \setminus \{0_V\}$ be a corresponding eigenvector. Because $V = G(\lambda_1, T)$, $(T - \lambda I_V)|_{G(\lambda_1, T)} v = (T - \lambda I_V)v = 0_V$ with $v \neq 0_V$, contradicting Part 3 of [[Proof of Restriction of Shifted Operators to Generalized Eigenspaces]], which states that $(T - \lambda I_V)|_{G(\lambda_1, T)}$ is invertible. Thus $\lambda_1$ is the unique eigenvalue of $T$ ($m = 1$) and $V = G(\lambda_1, T)$.

2. Assume now that $U \neq \{0_V\}$, so $1 \le \dim U < n$ by step 3. By [[Proof of Existence of Eigenvalues on Finite-Dimensional Complex Vector Spaces]] and [[Proof of Finite-Dimensional Upper Bound on Distinct Eigenvalues]], $T|_U$ has finitely many distinct eigenvalues $\mu_1, \dots, \mu_r \in \mathbb{C}$ ($r \ge 1$). By the induction hypothesis applied to $T|_U \in \mathcal{L}(U)$,
$$
\begin{gather}
U = G(\mu_1, T|_U) \oplus \cdots \oplus G(\mu_r, T|_U). \tag{4}
\end{gather}
$$

First identify the spectrum of $T|_U$ with $\sigma(T) \setminus \{\lambda_1\}$:
- Every eigenvalue $\mu_j$ of $T|_U$ ($1 \le j \le r$) is an eigenvalue of $T$, because an eigenvector $u \in U \setminus \{0_V\}$ of $T|_U$ satisfies $Tu = T|_U u = \mu_j u$. Moreover, $\mu_j \neq \lambda_1$: if $\mu_j = \lambda_1$, then $(T - \lambda_1 I_V)u = 0_V$ would place $u \in \operatorname{null}(T - \lambda_1 I_V) \subseteq G(\lambda_1, T)$, yielding $u \in G(\lambda_1, T) \cap U = \{0_V\}$ by step 2, contradicting $u \neq 0_V$.
- Conversely, let $\lambda \in \sigma(T) \setminus \{\lambda_1\}$ be any eigenvalue of $T$ distinct from $\lambda_1$, and let $v \in V \setminus \{0_V\}$ satisfy $(T - \lambda I_V)v = 0_V$. By step 2, write $v = w + u$ with $w \in G(\lambda_1, T)$ and $u \in U$. Applying $T - \lambda I_V$ gives
$$
\begin{gather}
0_V = (T - \lambda I_V)v = (T - \lambda I_V)w + (T - \lambda I_V)u. \tag{5}
\end{gather}
$$
Because $G(\lambda_1, T)$ is $T$-invariant (Part 2 of [[Proof of Invariance, Stabilization, and Maximal-Exponent Characterization of Generalized Eigenspaces]]) and $U$ is $T$-invariant, both subspaces are $(T - \lambda I_V)$-invariant, so $(T - \lambda I_V)w \in G(\lambda_1, T)$ and $(T - \lambda I_V)u \in U$. By step 2, $G(\lambda_1, T) \cap U = \{0_V\}$, so step 5 forces $(T - \lambda I_V)w = 0_V$ and $(T - \lambda I_V)u = 0_V$. Since $\lambda \neq \lambda_1$, $(T - \lambda I_V)|_{G(\lambda_1, T)}$ is invertible (Part 3 of [[Proof of Restriction of Shifted Operators to Generalized Eigenspaces]]), which forces $w = 0_V$. Consequently $u = v \neq 0_V$, so $(T|_U - \lambda I_U)u = 0_V$, proving $\lambda \in \sigma(T|_U)$.

Relabeling $\lambda_2 := \mu_1, \dots, \lambda_m := \mu_r$ with $m := r + 1$, the distinct eigenvalues of $T$ are $\lambda_1, \lambda_2, \dots, \lambda_m$.

Next prove that $G(\lambda_j, T|_U) = G(\lambda_j, T)$ for every $j \in \{2, \dots, m\}$. The inclusion $G(\lambda_j, T|_U) \subseteq G(\lambda_j, T)$ follows immediately from $(T|_U - \lambda_j I_U)^k u = (T - \lambda_j I_V)^k u$ for all $u \in U$ and $k \ge 1$. Conversely, let $v \in G(\lambda_j, T)$, so there exists $k \ge 1$ such that $(T - \lambda_j I_V)^k v = 0_V$. Write $v = w + u$ with $w \in G(\lambda_1, T)$ and $u \in U$ via step 2. Then
$$
\begin{gather}
0_V = (T - \lambda_j I_V)^k v = (T - \lambda_j I_V)^k w + (T - \lambda_j I_V)^k u. \tag{6}
\end{gather}
$$
By $(T - \lambda_j I_V)$-invariance of $G(\lambda_1, T)$ and $U$, $(T - \lambda_j I_V)^k w \in G(\lambda_1, T)$ and $(T - \lambda_j I_V)^k u \in U$. Because $G(\lambda_1, T) \cap U = \{0_V\}$, step 6 forces $(T - \lambda_j I_V)^k w = 0_V$ and $(T - \lambda_j I_V)^k u = 0_V$. Since $\lambda_j \neq \lambda_1$, $(T - \lambda_j I_V)|_{G(\lambda_1, T)}$ is invertible (Part 3 of [[Proof of Restriction of Shifted Operators to Generalized Eigenspaces]]), so its $k$-th power $\big((T - \lambda_j I_V)|_{G(\lambda_1, T)}\big)^k$ is also invertible, forcing $w = 0_V$. Thus $v = u \in U$ and $(T|_U - \lambda_j I_U)^k u = 0_V$, establishing $v \in G(\lambda_j, T|_U)$.

Substituting $G(\lambda_j, T|_U) = G(\lambda_j, T)$ for $j \in \{2, \dots, m\}$ into step 4 and combining with step 2 via associativity of direct sums ([[Chapter 3 - Subspaces, Sums, and Direct Sums]]) yields
$$
\begin{gather}
V = G(\lambda_1, T) \oplus G(\lambda_2, T) \oplus \cdots \oplus G(\lambda_m, T), \tag{7}
\end{gather}
$$
completing the induction.
$$\textbf{Q.E.D.}$$
