---
dg-publish: true
---
Let $V$ be a finite-dimensional vector space over the complex field $\mathbb{C}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]) with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and dimension $n := \dim V \ge 0$ ([[Chapter 3 - Dimension]]), let $T \in \mathcal{L}(V)$ be a linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]), and let $\mathcal{B} = (v_1, \dots, v_n)$ be a basis of $V$ ([[Chapter 2 - Bases]]) with respect to which the matrix $A := \mathcal{M}(T, \mathcal{B})$ is upper triangular with main diagonal entries $A_{1,1}, \dots, A_{n,n} \in \mathbb{C}$. For each $\lambda \in \mathbb{C}$, let $c(\lambda) := \lvert \{k \in \{1, \dots, n\} : A_{k,k} = \lambda\} \rvert$ denote the number of times $\lambda$ appears on the main diagonal of $A$, and recall the [[Chapter 1 - Generalized Eigenvectors and Nilpotent Operators|generalized eigenspace]] $G(\lambda, T)$ and the [[Chapter 2 - Generalized Eigenspace Decomposition|algebraic multiplicity]] $m_a(\lambda, T) := \dim G(\lambda, T)$. Taking $V = \mathbb{C}^2$ ($n = 2$) over $\mathbb{C}$ ([[Proof of Algebraic Properties of Fn]]) with the linear operator $T(x_1, x_2) := (x_1 + x_2, x_2)$ and the standard basis $\mathcal{B} = ((1_{\mathbb{C}}, 0_{\mathbb{C}}), (0_{\mathbb{C}}, 1_{\mathbb{C}}))$—where $A = \mathcal{M}(T, \mathcal{B}) = \begin{pmatrix} 1_{\mathbb{C}} & 1_{\mathbb{C}} \\ 0_{\mathbb{C}} & 1_{\mathbb{C}} \end{pmatrix}$, $(T - I_{\mathbb{C}^2})^2 = 0_{\mathcal{L}(\mathbb{C}^2)}$ gives $c(1_{\mathbb{C}}) = 2 = \dim G(1_{\mathbb{C}}, T)$, and $(T - \lambda I_{\mathbb{C}^2})(x_1, x_2) = (0_{\mathbb{C}}, 0_{\mathbb{C}})$ forces $(x_1, x_2) = (0_{\mathbb{C}}, 0_{\mathbb{C}})$ for every $\lambda \neq 1_{\mathbb{C}}$ (so $\lambda \notin \sigma(T)$ and $c(\lambda) = 0 = \dim G(\lambda, T)$)—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously. (The theorem states $n \ge 1$; proving the claim for all $n \ge 0$ includes the boundary case $n = 0$ needed for the inductive step at $n = 1$.)

The proof proceeds by induction on $n := \dim V \ge 0$.

---
### Base Case
If $n = 0$, then $V = \{0_V\}$ ([[Chapter 3 - Dimension]]) and $\mathcal{B} = ()$ is the empty basis, so $\{k \in \{1, \dots, 0\} : A_{k,k} = \lambda\} = \emptyset$ and hence $c(\lambda) = 0$ for every $\lambda \in \mathbb{C}$. On the other hand, $0_V \in G(\lambda, T) \subseteq V = \{0_V\}$ forces $G(\lambda, T) = \{0_V\}$ and thus $m_a(\lambda, T) = \dim G(\lambda, T) = 0$, whence $c(\lambda) = \dim G(\lambda, T) = m_a(\lambda, T)$ for all $\lambda \in \mathbb{C}$.

---
### Inductive Step
Assume that $n \ge 1$ and that the claim holds for every finite-dimensional complex vector space of dimension $n - 1$. Define $U := \operatorname{span}(v_1, \dots, v_{n-1})$ and $\mathcal{B}_U := (v_1, \dots, v_{n-1})$ (interpreting the empty span and empty list for $n = 1$ as $U = \{0_V\}$ and $\mathcal{B}_U = ()$). Verify the hypotheses of the induction hypothesis for the restricted operator $T|_U \in \mathcal{L}(U)$ and $\mathcal{B}_U$:

- *If $n = 1$:* $U = \{0_V\}$ is $T$-invariant (since $T(0_V) = 0_V$ by linearity), $\mathcal{B}_U = ()$ is a basis of $U$ with $\dim U = 0 = n - 1$, and $\mathcal{M}(T|_U, \mathcal{B}_U)$ is the empty $0 \times 0$ matrix, which is vacuously upper triangular.
- *If $n \ge 2$:* Because $A = \mathcal{M}(T, \mathcal{B})$ is upper triangular, [[Proof of Equivalent Flag Conditions for Upper-Triangular Matrices]] guarantees that $U$ is $T$-invariant. As a sublist of the linearly independent list $\mathcal{B}$, the list $\mathcal{B}_U = (v_1, \dots, v_{n-1})$ is linearly independent, and it spans $U$ by definition; hence $\mathcal{B}_U$ is a basis of $U$ with $\dim U = n - 1$. Moreover, for each $j \in \{1, \dots, n - 1\}$, upper-triangularity of $A$ ($A_{r,j} = 0_{\mathbb{C}}$ for $r > j$) yields
$$
\begin{gather}
T|_U v_j = T v_j = \sum_{r=1}^n A_{r,j} v_r = \sum_{r=1}^j A_{r,j} v_r, \tag{1}
\end{gather}
$$
so step 1 shows that the $(r, j)$-entry of $\mathcal{M}(T|_U, \mathcal{B}_U)$ equals $A_{r,j}$ for all $1 \le r, j \le n - 1$. Thus $\mathcal{M}(T|_U, \mathcal{B}_U)$ is upper triangular with main diagonal entries $A_{1,1}, \dots, A_{n-1, n-1}$.

In either case, the induction hypothesis applied to $T|_U \in \mathcal{L}(U)$ and $\mathcal{B}_U$ gives, for every $\mu \in \mathbb{C}$,
$$
\begin{gather}
\dim G(\mu, T|_U) = \lvert \{k \in \{1, \dots, n - 1\} : A_{k,k} = \mu\} \rvert. \tag{2}
\end{gather}
$$

First consider an arbitrary scalar $\mu \in \mathbb{C}$ satisfying $\mu \neq A_{n,n}$; it is established that $G(\mu, T) = G(\mu, T|_U)$. Because $U$ is a $T$-invariant subspace of $V$, for every $u \in U$ one has $Tu \in U$ and $\mu u \in U$, so $(T - \mu I_V)u = Tu - \mu u \in U$; hence $U$ is $(T - \mu I_V)$-invariant. Induction on $k \ge 1$ shows that $(T|_U - \mu I_U)^k u = (T - \mu I_V)^k u$ for all $u \in U$: for $k = 1$, $(T|_U - \mu I_U)u = Tu - \mu u = (T - \mu I_V)u$; assuming the equality for $k$, the fact that $(T|_U - \mu I_U)^k u \in U$ yields
$$
\begin{gather}
(T|_U - \mu I_U)^{k+1} u = (T|_U - \mu I_U)\big((T - \mu I_V)^k u\big) = (T - \mu I_V)\big((T - \mu I_V)^k u\big) = (T - \mu I_V)^{k+1} u. \tag{3}
\end{gather}
$$
Since $0_U = 0_V$, step 3 gives the inclusion $G(\mu, T|_U) \subseteq G(\mu, T)$ directly.

Conversely, let $v \in G(\mu, T)$, so there exists an integer $k \ge 1$ such that $(T - \mu I_V)^k v = 0_V$. Because $\mathcal{B} = (v_1, \dots, v_n)$ is a basis of $V$, write $v = u + \alpha v_n$ with $u \in U$ and $\alpha \in \mathbb{C}$ ([[Proof of the Unique Representation Criterion for a Basis]], taking $u = 0_V$ if $n = 1$). From the $n$-th column of $A = \mathcal{M}(T, \mathcal{B})$, $T v_n = w + A_{n,n} v_n$ for some $w \in U$ (with $w = 0_V$ if $n = 1$), whence $(T - \mu I_V)v_n = w + (A_{n,n} - \mu)v_n$. Induction on $j \ge 1$ shows that there exists $u_j \in U$ such that
$$
\begin{gather}
(T - \mu I_V)^j v_n = u_j + (A_{n,n} - \mu)^j v_n. \tag{4}
\end{gather}
$$
Indeed, the base case $j = 1$ holds with $u_1 := w \in U$; assuming step 4 holds for $j$, linearity of $T - \mu I_V$ gives
$$
\begin{align}
(T - \mu I_V)^{j+1} v_n &= (T - \mu I_V)u_j + (A_{n,n} - \mu)^j \big(w + (A_{n,n} - \mu)v_n\big) \\[2mm]
&= \big((T - \mu I_V)u_j + (A_{n,n} - \mu)^j w\big) + (A_{n,n} - \mu)^{j+1} v_n, \tag{5}
\end{align}
$$
and $u_{j+1} := (T - \mu I_V)u_j + (A_{n,n} - \mu)^j w \in U$ by $(T - \mu I_V)$-invariance and subspace closure of $U$, so step 5 completes the induction for step 4.

Applying $(T - \mu I_V)^k$ to $v = u + \alpha v_n$ and substituting step 4 (at $j = k$) yields
$$
\begin{gather}
0_V = (T - \mu I_V)^k v = \big((T - \mu I_V)^k u + \alpha u_k\big) + \alpha (A_{n,n} - \mu)^k v_n. \tag{6}
\end{gather}
$$
Because $U$ is $(T - \mu I_V)$-invariant (so $(T - \mu I_V)^k u \in U$ by induction on $k$) and $u_k \in U$, the vector $u' := (T - \mu I_V)^k u + \alpha u_k$ lies in $U = \operatorname{span}(v_1, \dots, v_{n-1})$ and thus expands as $u' = \sum_{r=1}^{n-1} b_r v_r$ for some scalars $b_1, \dots, b_{n-1} \in \mathbb{C}$ (empty sum $0_V$ if $n = 1$). Substituting this expansion into step 6 gives $\sum_{r=1}^{n-1} b_r v_r + \alpha(A_{n,n} - \mu)^k v_n = 0_V = \sum_{r=1}^n 0_{\mathbb{C}} v_r$, so [[Proof of the Unique Representation Criterion for a Basis]] forces $\alpha (A_{n,n} - \mu)^k = 0_{\mathbb{C}}$. Since $\mu \neq A_{n,n}$ gives $A_{n,n} - \mu \neq 0_{\mathbb{C}}$ and $\mathbb{C}$ has no zero divisors ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), induction on $k \ge 1$ yields $(A_{n,n} - \mu)^k \neq 0_{\mathbb{C}}$, forcing $\alpha = 0_{\mathbb{C}}$. Thus $v = u \in U$, and by step 3, $(T|_U - \mu I_U)^k u = (T - \mu I_V)^k v = 0_V = 0_U$, so $v \in G(\mu, T|_U)$. Consequently, $G(\mu, T) = G(\mu, T|_U)$, and combining this with step 2 and $\mu \neq A_{n,n}$ gives
$$
\begin{gather}
\dim G(\mu, T) = \dim G(\mu, T|_U) = \lvert \{k \in \{1, \dots, n - 1\} : A_{k,k} = \mu\} \rvert = c(\mu) \qquad (\forall \mu \neq A_{n,n}). \tag{7}
\end{gather}
$$

It remains to verify the equality at $\mu = A_{n,n}$. By [[Proof of Determination of Eigenvalues from an Upper-Triangular Matrix]], the spectrum of $T$ is $\sigma(T) = \{A_{1,1}, \dots, A_{n,n}\}$. Because $n \ge 1$, one has $A_{n,n} \in \sigma(T)$, so the number $m$ of distinct eigenvalues of $T$ satisfies $m \ge 1$. Order the distinct eigenvalues $\lambda_1, \dots, \lambda_m$ of $T$ without loss of generality so that $\lambda_m = A_{n,n}$. By step 7, $\dim G(\lambda_j, T) = c(\lambda_j)$ for every $j \in \{1, \dots, m - 1\}$ (since distinctness gives $\lambda_j \neq \lambda_m = A_{n,n}$). Applying [[Proof of Sum of Algebraic Multiplicities Equals Ambient Dimension]] gives
$$
\begin{gather}
\sum_{j=1}^m \dim G(\lambda_j, T) = n. \tag{8}
\end{gather}
$$
On the other hand, because $\{A_{1,1}, \dots, A_{n,n}\} = \{\lambda_1, \dots, \lambda_m\}$ with $\lambda_1, \dots, \lambda_m$ distinct, the index sets $\{k \in \{1, \dots, n\} : A_{k,k} = \lambda_j\}$ ($j = 1, \dots, m$) partition $\{1, \dots, n\}$, so
$$
\begin{gather}
\sum_{j=1}^m c(\lambda_j) = n. \tag{9}
\end{gather}
$$
Subtracting $\sum_{j=1}^{m-1} \dim G(\lambda_j, T) = \sum_{j=1}^{m-1} c(\lambda_j)$ (interpreting $\sum_{j=1}^0$ as the empty sum $0$ when $m = 1$) from step 8 and step 9 yields
$$
\begin{gather}
\dim G(A_{n,n}, T) = \dim G(\lambda_m, T) = n - \sum_{j=1}^{m-1} \dim G(\lambda_j, T) = n - \sum_{j=1}^{m-1} c(\lambda_j) = c(\lambda_m) = c(A_{n,n}). \tag{10}
\end{gather}
$$
Combining step 7 and step 10 establishes $m_a(\lambda, T) = \dim G(\lambda, T) = c(\lambda)$ for every $\lambda \in \mathbb{C}$, completing the induction.
$$\textbf{Q.E.D.}$$
