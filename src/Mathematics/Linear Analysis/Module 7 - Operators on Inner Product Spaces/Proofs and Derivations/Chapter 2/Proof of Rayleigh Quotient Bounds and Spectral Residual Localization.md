---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field, let $V$ be a nonzero finite-dimensional inner product space over $\mathbb{F}$ of dimension $n := \dim V \ge 1$ with [[Chapter 1 - Inner Products and Norms|inner product]] $\langle \cdot, \cdot \rangle$ and induced norm $\|v\| := \sqrt{\langle v, v \rangle}$, and let $T \in \mathcal{L}(V)$ be [[Chapter 1 - Self-Adjoint and Normal Operators|self-adjoint]] ($T^* = T$). For every $v \in V \setminus \{0_V\}$, self-adjointness of $T$ gives $\langle Tv, v \rangle = \langle v, Tv \rangle = \overline{\langle Tv, v \rangle}$, so $\langle Tv, v \rangle \in \mathbb{R}$, and $\|v\|^2 > 0$, making the Rayleigh quotient
$$
R_T(v) := \frac{\langle Tv, v \rangle}{\|v\|^2} \in \mathbb{R}
$$
well-defined. Taking $V = \mathbb{R}^2$ with the Euclidean inner product, $T(x_1, x_2) := (3x_1, x_2)$ (self-adjoint with eigenvalues $\lambda_1 = 3 \ge 1 = \lambda_2$), $v = (1, 0)$ ($\|v\| = 1$), $\lambda = 3.1$, and $\epsilon = 0.2$ gives $\|Tv - \lambda v\| = 0.1 < 0.2$, $|\lambda - \lambda_1| = 0.1 < 0.2$, and $R_T(x_1, x_2) = \frac{3x_1^2 + x_2^2}{x_1^2 + x_2^2} \in [1, 3]$, providing an explicit **Non-Vacuity Witness** satisfying all hypotheses simultaneously.

When $\mathbb{F} = \mathbb{R}$, the [[Chapter 2 - The Spectral Theorem|Real Spectral Theorem]] yields an orthonormal basis $(e_1, \dots, e_n)$ of $V$ consisting of eigenvectors of $T$ with real eigenvalues $\lambda_1, \dots, \lambda_n \in \mathbb{R}$. When $\mathbb{F} = \mathbb{C}$, $T$ is normal (since $T^* = T$), so the [[Chapter 2 - The Spectral Theorem|Complex Spectral Theorem]] yields an orthonormal basis $(e_1, \dots, e_n)$ of $V$ consisting of eigenvectors of $T$, and [[Proof of Reality of Eigenvalues of Self-Adjoint Operators|the reality of eigenvalues of self-adjoint operators]] ensures that the corresponding eigenvalues $\lambda_1, \dots, \lambda_n$ lie in $\mathbb{R}$. Relabeling $(e_1, \dots, e_n)$ if necessary, order the eigenvalues so that:
$$
\begin{gather}
\lambda_1 \ge \lambda_2 \ge \cdots \ge \lambda_n. \tag{1}
\end{gather}
$$

---
### Spectral Residual Localization ($\|Tv - \lambda v\| < \epsilon \implies \exists \lambda' \text{ eigenvalue with } |\lambda - \lambda'| < \epsilon$)
Let $\lambda \in \mathbb{F}$ and $\epsilon > 0$, and suppose $v \in V$ satisfies $\|v\| = 1$ and $\|Tv - \lambda v\| < \epsilon$. Expand $v$ in the orthonormal basis $(e_1, \dots, e_n)$ as $v = \sum_{j=1}^n c_j e_j$, where $c_j := \langle v, e_j \rangle \in \mathbb{F}$. By [[Chapter 2 - Orthonormal Bases|Parseval's identity]]:
$$
\begin{gather}
\sum_{j=1}^n |c_j|^2 = \|v\|^2 = 1. \tag{2}
\end{gather}
$$
Applying $T - \lambda I_V$ to $v$ and using $T e_j = \lambda_j e_j$ gives $(T - \lambda I_V)v = \sum_{j=1}^n c_j (\lambda_j - \lambda) e_j$. By the Pythagorean theorem for the orthonormal list $(e_1, \dots, e_n)$:
$$
\begin{gather}
\|Tv - \lambda v\|^2 = \sum_{j=1}^n |c_j|^2 |\lambda_j - \lambda|^2. \tag{3}
\end{gather}
$$
Let $\delta := \min_{1 \le j \le n} |\lambda - \lambda_j|$. Because $\{1, \dots, n\}$ is finite and nonempty ($n \ge 1$), this minimum is attained at some index $k \in \{1, \dots, n\}$, so $\delta = |\lambda - \lambda_k|$. Since $|\lambda_j - \lambda|^2 \ge \delta^2$ for every $j \in \{1, \dots, n\}$, combining steps 2 and 3 yields:
$$
\epsilon^2 > \|Tv - \lambda v\|^2 = \sum_{j=1}^n |c_j|^2 |\lambda_j - \lambda|^2 \ge \delta^2 \sum_{j=1}^n |c_j|^2 = \delta^2.
$$
Because $\epsilon > 0$ and $\delta \ge 0$, taking square roots yields $|\lambda - \lambda_k| = \delta < \epsilon$. Thus $\lambda' := \lambda_k$ is an eigenvalue of $T$ satisfying $|\lambda - \lambda'| < \epsilon$.

---
### Rayleigh–Ritz Extrema ($\lambda_n \le R_T(v) \le \lambda_1$)
Let $v \in V \setminus \{0_V\}$ be arbitrary, and write $v = \sum_{j=1}^n c_j e_j$ with $c_j := \langle v, e_j \rangle$. By orthonormality of $(e_1, \dots, e_n)$:
$$
\begin{gather}
\|v\|^2 = \sum_{j=1}^n |c_j|^2 > 0, \qquad \langle Tv, v \rangle = \left\langle \sum_{j=1}^n c_j \lambda_j e_j, \sum_{i=1}^n c_i e_i \right\rangle = \sum_{j=1}^n \lambda_j |c_j|^2. \tag{4}
\end{gather}
$$
By step 1, $\lambda_n \le \lambda_j \le \lambda_1$ for every $j \in \{1, \dots, n\}$. Multiplying by $|c_j|^2 \ge 0$, summing over $j = 1, \dots, n$, and substituting step 4 gives:
$$
\lambda_n \|v\|^2 = \sum_{j=1}^n \lambda_n |c_j|^2 \le \langle Tv, v \rangle \le \sum_{j=1}^n \lambda_1 |c_j|^2 = \lambda_1 \|v\|^2.
$$
Dividing by $\|v\|^2 > 0$ yields $\lambda_n \le R_T(v) \le \lambda_1$ for every $v \in V \setminus \{0_V\}$. Moreover, $R_T(e_n) = \frac{\langle \lambda_n e_n, e_n \rangle}{\|e_n\|^2} = \lambda_n$ and $R_T(e_1) = \frac{\langle \lambda_1 e_1, e_1 \rangle}{\|e_1\|^2} = \lambda_1$, so both bounds are attained:
$$
\min_{v \in V \setminus \{0_V\}} R_T(v) = \lambda_n, \qquad \max_{v \in V \setminus \{0_V\}} R_T(v) = \lambda_1.
$$

---
### Courant–Fischer Min-Max Characterization
First, for any nonzero subspace $S \subseteq V$, let $P_S \in \mathcal{L}(V)$ be the [[Chapter 3 - Orthogonal Complements and Minimization Problems|orthogonal projection]] onto $S$ (which exists because $S$ is a finite-dimensional subspace of $V$), and define $T_S \in \mathcal{L}(S)$ by $T_S u := P_S T u$ for $u \in S$. For all $u, w \in S$, since $P_S u = u$ and $P_S w = w$, self-adjointness of $T$ and [[Proof of Characterization of Orthogonal Projections via Self-Adjoint and Normal Idempotents|of $P_S$]] gives:
$$
\langle T_S u, w \rangle = \langle P_S T u, w \rangle = \langle T u, P_S w \rangle = \langle T u, w \rangle = \langle u, T w \rangle = \langle P_S u, T w \rangle = \langle u, P_S T w \rangle = \langle u, T_S w \rangle.
$$
Thus $T_S \in \mathcal{L}(S)$ is self-adjoint on the nonzero finite-dimensional inner product space $S$, and $R_T(u) = R_{T_S}(u)$ for all $u \in S \setminus \{0_V\}$. Applying the Rayleigh–Ritz extrema established above to $T_S$ guarantees that $\min_{u \in S \setminus \{0_V\}} R_T(u)$ and $\max_{u \in S \setminus \{0_V\}} R_T(u)$ both exist and are attained.

Fix $k \in \{1, \dots, n\}$, and define $U_0 := \operatorname{span}(e_1, \dots, e_k)$ ($\dim U_0 = k$) and $W_0 := \operatorname{span}(e_k, \dots, e_n)$ ($\dim W_0 = n - k + 1$).

#### Max-Min Formula ($\lambda_k = \max_{\dim U = k} \min_{v \in U \setminus \{0_V\}} R_T(v)$)
For every $v = \sum_{j=1}^k c_j e_j \in U_0 \setminus \{0_V\}$, step 1 gives $\lambda_j \ge \lambda_k$ for all $j \in \{1, \dots, k\}$, so:
$$
R_T(v) = \frac{\sum_{j=1}^k \lambda_j |c_j|^2}{\sum_{j=1}^k |c_j|^2} \ge \lambda_k,
$$
with equality at $v = e_k \in U_0 \setminus \{0_V\}$. Hence $\min_{v \in U_0 \setminus \{0_V\}} R_T(v) = \lambda_k$.

Now let $U \subseteq V$ be any subspace with $\dim U = k$. Because $U + W_0$ is a subspace of $V$, $\dim(U + W_0) \le n$, so the [[Chapter 2 - Finite-Dimensional Vector Spaces|dimension formula for sums of subspaces]] gives:
$$
\dim(U \cap W_0) = \dim U + \dim W_0 - \dim(U + W_0) \ge k + (n - k + 1) - n = 1.
$$
Thus there exists a nonzero vector $v_0 \in U \cap W_0$. Writing $v_0 = \sum_{j=k}^n c_j e_j$ and using $\lambda_j \le \lambda_k$ for $j \in \{k, \dots, n\}$ (step 1) yields:
$$
\min_{v \in U \setminus \{0_V\}} R_T(v) \le R_T(v_0) = \frac{\sum_{j=k}^n \lambda_j |c_j|^2}{\sum_{j=k}^n |c_j|^2} \le \lambda_k.
$$
Because $\min_{v \in U \setminus \{0_V\}} R_T(v) \le \lambda_k$ for every $k$-dimensional subspace $U \subseteq V$ and equality is attained at $U = U_0$:
$$
\lambda_k = \max_{\substack{U \subseteq V \\ \dim U = k}} \min_{\substack{v \in U \\ v \ne 0_V}} R_T(v).
$$

#### Min-Max Formula ($\lambda_k = \min_{\dim W = n - k + 1} \max_{v \in W \setminus \{0_V\}} R_T(v)$)
For every $v = \sum_{j=k}^n c_j e_j \in W_0 \setminus \{0_V\}$, step 1 gives $\lambda_j \le \lambda_k$ for all $j \in \{k, \dots, n\}$, so $R_T(v) \le \lambda_k$, with equality at $v = e_k \in W_0 \setminus \{0_V\}$. Hence $\max_{v \in W_0 \setminus \{0_V\}} R_T(v) = \lambda_k$.

Now let $W \subseteq V$ be any subspace with $\dim W = n - k + 1$. By the dimension formula for sums of subspaces:
$$
\dim(U_0 \cap W) = \dim U_0 + \dim W - \dim(U_0 + W) \ge k + (n - k + 1) - n = 1,
$$
so there exists a nonzero vector $v_1 \in U_0 \cap W$. Writing $v_1 = \sum_{j=1}^k c_j e_j$ and using $\lambda_j \ge \lambda_k$ for $j \in \{1, \dots, k\}$ (step 1) yields:
$$
\max_{v \in W \setminus \{0_V\}} R_T(v) \ge R_T(v_1) = \frac{\sum_{j=1}^k \lambda_j |c_j|^2}{\sum_{j=1}^k |c_j|^2} \ge \lambda_k.
$$
Because $\max_{v \in W \setminus \{0_V\}} R_T(v) \ge \lambda_k$ for every $(n - k + 1)$-dimensional subspace $W \subseteq V$ and equality is attained at $W = W_0$:
$$
\lambda_k = \min_{\substack{W \subseteq V \\ \dim W = n - k + 1}} \max_{\substack{v \in W \\ v \ne 0_V}} R_T(v).
$$
$$\textbf{Q.E.D.}$$