---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be a finite-dimensional nonzero vector space over $\mathbb{F}$ with $\dim V \ge 1$ and additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), and let $T \in \mathcal{L}(V)$ be a diagonalizable linear operator with distinct eigenvalues $\lambda_1, \dots, \lambda_m \in \mathbb{F}$ ($m \ge 1$, guaranteed nonempty since $\dim V \ge 1$ and $T$ admits an eigenbasis by [[Proof of Equivalent Geometric Characterizations of Diagonalizability]]). Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $T(x, y) := (2x, 5y)$—where $L_1(z) = -\frac{1}{3}(z - 5)$, $L_2(z) = \frac{1}{3}(z - 2)$, $P_1(x, y) = (x, 0)$, $P_2(x, y) = (0, y)$, $P_1^2 = P_1$, $P_2^2 = P_2$, $P_1 P_2 = P_2 P_1 = 0$, $P_1 + P_2 = I_{\mathbb{F}^2}$, and $T = 2P_1 + 5P_2$—supplies an explicit non-degenerate witness satisfying all parts simultaneously.

---
### Boundary Case ($m = 1$)
When $m = 1$, $T$ has the sole eigenvalue $\lambda_1 \in \mathbb{F}$. By [[Proof of Equivalent Geometric Characterizations of Diagonalizability]], $V = E(\lambda_1, T)$, so $T = \lambda_1 I_V$. By definition, $L_1(z) := 1_{\mathbb{F}}$, hence $P_1 = L_1(T) = I_V$. Consequently:
1. $P_1^2 = I_V^2 = I_V = P_1$, $\operatorname{range} P_1 = V = E(\lambda_1, T)$, and $\operatorname{null} P_1 = \{0_V\}$, which equals the empty direct sum over $j \neq 1$.
2. The condition $P_j P_k = 0_{\mathcal{L}(V)}$ for $j \neq k$ holds vacuously.
3. $\sum_{k=1}^1 P_k = P_1 = I_V$.
4. For every $q \in \mathcal{P}(\mathbb{F})$ written $q(z) = \sum_{r=0}^d a_r z^r$, $q(T) = \sum_{r=0}^d a_r (\lambda_1 I_V)^r = q(\lambda_1)I_V = q(\lambda_1)P_1$. In particular, $T = \lambda_1 P_1$, $T^r = \lambda_1^r P_1$ for all integers $r \ge 0$, and if $0_{\mathbb{F}} \notin \sigma(T)$ (so $\lambda_1 \neq 0_{\mathbb{F}}$), $T^{-r} = \lambda_1^{-r} I_V = \lambda_1^{-r} P_1$.

Assume henceforth that $m \ge 2$.

---
### Eigenbasis Decomposition and Action of $P_k$ on Eigenspaces
Because $T$ is diagonalizable, [[Proof of Equivalent Geometric Characterizations of Diagonalizability]] yields the direct-sum decomposition:
$$
\begin{gather}
V = E(\lambda_1, T) \oplus E(\lambda_2, T) \oplus \cdots \oplus E(\lambda_m, T). \tag{1}
\end{gather}
$$
For each $k \in \{1, \dots, m\}$, the Lagrange basis polynomial $L_k(z) := \prod_{j=1, j \neq k}^m \frac{z - \lambda_j}{\lambda_k - \lambda_j} \in \mathcal{P}(\mathbb{F})$ satisfies the Kronecker delta evaluation property ([[Proof of Lagrange Polynomial Interpolation]]):
$$
\begin{gather}
L_k(\lambda_j) = \begin{cases} 1_{\mathbb{F}} & \text{if } j = k, \\ 0_{\mathbb{F}} & \text{if } j \neq k. \end{cases} \tag{2}
\end{gather}
$$
Fix $j, k \in \{1, \dots, m\}$ and let $v_j \in E(\lambda_j, T)$. If $v_j = 0_V$, then $P_k v_j = 0_V = L_k(\lambda_j) v_j$ by [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]]; if $v_j \neq 0_V$, then $v_j$ is an eigenvector of $T$ for $\lambda_j$, so item 3 of [[Proof of Invariance of Null Spaces, Ranges, and Subspaces under Operator Polynomials]] together with step 2 gives:
$$
\begin{gather}
P_k v_j = L_k(T) v_j = L_k(\lambda_j) v_j = \begin{cases} v_j & \text{if } j = k, \\ 0_V & \text{if } j \neq k. \end{cases} \tag{3}
\end{gather}
$$
By step 1, every vector $v \in V$ decomposes uniquely as $v = v_1 + v_2 + \cdots + v_m$ with $v_j \in E(\lambda_j, T)$ for each $j \in \{1, \dots, m\}$. Applying $P_k$ to this decomposition and using linearity together with step 3 yields:
$$
\begin{gather}
P_k v = \sum_{j=1}^m P_k v_j = v_k \qquad \text{for every } k \in \{1, \dots, m\}. \tag{4}
\end{gather}
$$

---
### Verification of Parts 1 through 4
Let $v \in V$ be arbitrary with unique decomposition $v = v_1 + \cdots + v_m$ ($v_j \in E(\lambda_j, T)$).

1. **Idempotence, Range, and Null Space:** Because $v_k \in E(\lambda_k, T)$ has unique decomposition $0_V + \cdots + v_k + \cdots + 0_V$ in step 1, applying step 4 twice gives:
$$
\begin{gather}
P_k^2 v = P_k(P_k v) = P_k v_k = v_k = P_k v. \tag{5}
\end{gather}
$$
   Step 5 proves $P_k^2 = P_k$. Moreover, step 4 implies $P_k v = v_k \in E(\lambda_k, T)$ for every $v \in V$, so $\operatorname{range} P_k \subseteq E(\lambda_k, T)$; conversely, for any $u \in E(\lambda_k, T)$, step 3 gives $P_k u = u \in \operatorname{range} P_k$, establishing $\operatorname{range} P_k = E(\lambda_k, T)$. Likewise, by step 4, $P_k v = 0_V$ if and only if $v_k = 0_V$, which holds if and only if $v = \sum_{j \neq k} v_j \in \bigoplus_{j \neq k} E(\lambda_j, T)$, proving $\operatorname{null} P_k = \bigoplus_{j \neq k} E(\lambda_j, T)$ (consistent with [[Proof of Direct-Sum Decomposition Induced by Idempotent Operators]]).

2. **Pairwise Orthogonality ($P_j P_k = 0_{\mathcal{L}(V)}$ for $j \neq k$):** For $j \neq k$, step 4 and step 3 yield:
$$
\begin{gather}
(P_j P_k)(v) = P_j(v_k) = 0_V \qquad \text{for all } v \in V, \tag{6}
\end{gather}
$$
   proving $P_j P_k = 0_{\mathcal{L}(V)}$.

3. **Resolution of the Identity:** Summing step 4 over $k = 1, \dots, m$ gives:
$$
\begin{gather}
\left(\sum_{k=1}^m P_k\right)v = \sum_{k=1}^m P_k v = \sum_{k=1}^m v_k = v = I_V v \qquad \text{for all } v \in V, \tag{7}
\end{gather}
   proving $\sum_{k=1}^m P_k = I_V$.

4. **Polynomial and Power Spectral Formulas:** Let $q \in \mathcal{P}(\mathbb{F})$. For each $k \in \{1, \dots, m\}$, since $v_k \in E(\lambda_k, T)$, item 3 of [[Proof of Invariance of Null Spaces, Ranges, and Subspaces under Operator Polynomials]] (together with linearity at $0_V$) gives $q(T)v_k = q(\lambda_k)v_k$. Using $v = \sum_{k=1}^m v_k$ and step 4:
$$
\begin{gather}
q(T)v = \sum_{k=1}^m q(T)v_k = \sum_{k=1}^m q(\lambda_k)v_k = \sum_{k=1}^m q(\lambda_k)P_k v = \left(\sum_{k=1}^m q(\lambda_k)P_k\right)v. \tag{8}
\end{gather}
$$
   Because step 8 holds for all $v \in V$, $q(T) = \sum_{k=1}^m q(\lambda_k)P_k$. Taking $q(z) = z$ gives $T = \sum_{k=1}^m \lambda_k P_k$, and taking $q(z) = z^r$ ($r \ge 0$) gives $T^r = \sum_{k=1}^m \lambda_k^r P_k$. Finally, if $0_{\mathbb{F}} \notin \sigma(T)$, then $\lambda_k \neq 0_{\mathbb{F}}$ for every $k \in \{1, \dots, m\}$ and $T$ is invertible ([[Proof of Equivalent Conditions for Eigenvalues on Finite-Dimensional Spaces]]). Setting $S := \sum_{k=1}^m \lambda_k^{-1} P_k \in \mathcal{L}(V)$ and using Parts 1, 2, and 3 gives:
$$
\begin{gather}
TS = \left(\sum_{j=1}^m \lambda_j P_j\right)\left(\sum_{k=1}^m \lambda_k^{-1} P_k\right) = \sum_{k=1}^m \lambda_k \lambda_k^{-1} P_k^2 + \sum_{j \neq k} \lambda_j \lambda_k^{-1} P_j P_k = \sum_{k=1}^m P_k = I_V. \tag{9}
\end{gather}
$$
   By [[Proof of Equivalence of Left and Right Inverses on Equidimensional Spaces]] and [[Proof of Uniqueness and Algebraic Laws of Operator Inverses]], step 9 forces $T^{-1} = \sum_{k=1}^m \lambda_k^{-1} P_k$. Inducting on $r \ge 1$ via $P_k^2 = P_k$ and $P_j P_k = 0_{\mathcal{L}(V)}$ ($j \neq k$) yields $T^{-r} = (T^{-1})^r = \sum_{k=1}^m \lambda_k^{-r} P_k$.
$$\textbf{Q.E.D.}$$