---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], let $V$ and $W$ be finite-dimensional [[Chapter 1 - Inner Products and Norms|inner product spaces]] over $\mathbb{F}$ with $n := \dim V \ge 1$ and additive identities $0_V \in V$ and $0_W \in W$, let $T \in \mathcal{L}(V, W)$ be a linear map with [[Chapter 5 - Singular Value Decomposition|singular values]] $s_1 \ge \dots \ge s_n \ge 0$, and let $k \in \{1, \dots, n\}$. Taking $V = \mathbb{R}^3$ and $W = \mathbb{R}^2$ with their standard Euclidean inner products, $T(x_1, x_2, x_3) := (3x_1, 2x_2)$, and $k = 2$ gives singular values $s_1 = 3 \ge s_2 = 2 \ge s_3 = 0$, $n - k + 1 = 2$, and $\min\{\|T|_U\|_{\mathrm{op}} : U \subseteq \mathbb{R}^3,\ \dim U = 2\} = 2 = s_2$ (attained on $U = \operatorname{span}((0, 1, 0), (0, 0, 1))$), providing an explicit **Non-Vacuity Witness**.

---
### Spectral Representation of $\|Tv\|_W^2$
By part (a) of the [[Proof of Structural Properties of the Gram Operator|structural properties of the Gram operator]], $T^*T \in \mathcal{L}(V)$ is a positive, and hence self-adjoint, operator on the nonzero finite-dimensional inner product space $V$. All preconditions of the [[Proof of The Real Spectral Theorem|Real Spectral Theorem]] (when $\mathbb{F} = \mathbb{R}$) or the [[Proof of The Complex Spectral Theorem|Complex Spectral Theorem]] (when $\mathbb{F} = \mathbb{C}$) hold for $T^*T$, yielding an orthonormal basis $(e_1, \dots, e_n)$ of $V$ consisting of eigenvectors of $T^*T$ ordered so that
$$
\begin{gather}
(T^*T)e_j = s_j^2 e_j \qquad \forall j \in \{1, \dots, n\}. \tag{1}
\end{gather}
$$
For any $v \in V$, [[Proof of Fourier Expansion, Parseval's Identity, and Inner-Product Coordinates|Fourier expansion and Parseval's identity]] yield $v = \sum_{j=1}^n \langle v, e_j \rangle_V e_j$ and $\|v\|_V^2 = \sum_{j=1}^n |\langle v, e_j \rangle_V|^2$. Applying the defining property of the [[Proof of Linearity of the Adjoint Map|adjoint]] $T^* \in \mathcal{L}(W, V)$, step 1, and orthonormality of $(e_1, \dots, e_n)$ gives
$$
\begin{gather}
\|Tv\|_W^2 = \langle Tv, Tv \rangle_W = \langle v, (T^*T)v \rangle_V = \left\langle \sum_{i=1}^n \langle v, e_i \rangle_V e_i, \sum_{j=1}^n s_j^2 \langle v, e_j \rangle_V e_j \right\rangle_V = \sum_{j=1}^n s_j^2 |\langle v, e_j \rangle_V|^2. \tag{2}
\end{gather}
$$

---
### Upper Bound via an Explicit $k$-Dimensional Subspace
Define $U_0 := \operatorname{span}(e_{n-k+1}, \dots, e_n) \subseteq V$. Because $(e_1, \dots, e_n)$ is an orthonormal basis of $V$, its sublist $(e_{n-k+1}, \dots, e_n)$ is orthonormal and hence linearly independent, so $\dim U_0 = k$. For every $v \in U_0$, orthonormality of $(e_1, \dots, e_n)$ implies $\langle v, e_j \rangle_V = 0$ for all $j \in \{1, \dots, n-k\}$. Because $s_{n-k+1} \ge s_j \ge 0$ for every $j \in \{n-k+1, \dots, n\}$, step 2 and Parseval's identity yield, for every $v \in U_0$ with $\|v\|_V \le 1$,
$$
\|T|_{U_0} v\|_W^2 = \|Tv\|_W^2 = \sum_{j=n-k+1}^n s_j^2 |\langle v, e_j \rangle_V|^2 \le s_{n-k+1}^2 \sum_{j=n-k+1}^n |\langle v, e_j \rangle_V|^2 = s_{n-k+1}^2 \|v\|_V^2 \le s_{n-k+1}^2.
$$
Taking nonnegative square roots shows that $\|T|_{U_0} v\|_W \le s_{n-k+1}$ for all $v \in U_0$ with $\|v\|_V \le 1$. By the definition of the operator norm (with $U_0$ endowed with the restricted inner product from $V$), $\|T|_{U_0}\|_{\mathrm{op}} \le s_{n-k+1}$.

---
### Lower Bound for Every $k$-Dimensional Subspace
Let $U \subseteq V$ be an arbitrary subspace with $\dim U = k$, and define $W_0 := \operatorname{span}(e_1, \dots, e_{n-k+1}) \subseteq V$. Because $(e_1, \dots, e_{n-k+1})$ is orthonormal and hence linearly independent, $\dim W_0 = n - k + 1$. Since $U + W_0$ is a subspace of $V$, $\dim(U + W_0) \le \dim V = n$, so the subspace dimension identity gives
$$
\dim(U \cap W_0) = \dim U + \dim W_0 - \dim(U + W_0) \ge k + (n - k + 1) - n = 1.
$$
Consequently, there exists a nonzero vector $u \in U \cap W_0$. Setting $v := u / \|u\|_V$ produces a vector $v \in U \cap W_0$ satisfying $\|v\|_V = 1$.

Because $v \in W_0 = \operatorname{span}(e_1, \dots, e_{n-k+1})$, orthonormality of $(e_1, \dots, e_n)$ implies $\langle v, e_j \rangle_V = 0$ for all $j \in \{n-k+2, \dots, n\}$, whence Parseval's identity reduces to $\sum_{j=1}^{n-k+1} |\langle v, e_j \rangle_V|^2 = \|v\|_V^2 = 1$. Because $s_j \ge s_{n-k+1} \ge 0$ for all $j \in \{1, \dots, n-k+1\}$, step 2 gives
$$
\|T|_U v\|_W^2 = \|Tv\|_W^2 = \sum_{j=1}^{n-k+1} s_j^2 |\langle v, e_j \rangle_V|^2 \ge s_{n-k+1}^2 \sum_{j=1}^{n-k+1} |\langle v, e_j \rangle_V|^2 = s_{n-k+1}^2.
$$
Taking nonnegative square roots yields $\|T|_U v\|_W \ge s_{n-k+1}$. Since $v \in U$ and $\|v\|_V = 1$, it follows that $\|T|_U\|_{\mathrm{op}} \ge \|T|_U v\|_W \ge s_{n-k+1}$.

---
### Attainment of the Minimum
For every $k$-dimensional subspace $U \subseteq V$, $\|T|_U\|_{\mathrm{op}} \ge s_{n-k+1}$, and for the $k$-dimensional subspace $U_0$, $s_{n-k+1} \le \|T|_{U_0}\|_{\mathrm{op}} \le s_{n-k+1}$, so $\|T|_{U_0}\|_{\mathrm{op}} = s_{n-k+1}$. Therefore,
$$
\min\{\|T|_U\|_{\mathrm{op}} : U \subseteq V \text{ is a subspace with } \dim U = k\} = s_{n-k+1}.
$$
$$\textbf{Q.E.D.}$$
