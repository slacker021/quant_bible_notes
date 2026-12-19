---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], let $V$ and $W$ be finite-dimensional [[Chapter 1 - Inner Products and Norms|inner product spaces]] over $\mathbb{F}$ with $n := \dim V \ge 0$ and additive identities $0_V \in V$ and $0_W \in W$, let $T \in \mathcal{L}(V, W)$ be a linear map with [[Proof of Linearity of the Adjoint Map|adjoint]] $T^* \in \mathcal{L}(W, V)$, and let $s_1 \ge \dots \ge s_m > 0$ (with $m \in \{0, 1, \dots, n\}$) be the [[Chapter 5 - Singular Value Decomposition|positive singular values]] of $T$. Taking $V = \mathbb{R}^4$ and $W = \mathbb{R}^3$ with their Euclidean inner products and $T(x_1, x_2, x_3, x_4) := (-5x_4, 0, x_1 + x_2)$ gives positive singular values $s_1 = 5$ and $s_2 = \sqrt{2}$, and the orthonormal lists $e_1 = (0, 0, 0, 1)$, $e_2 = \bigl(\frac{1}{\sqrt{2}}, \frac{1}{\sqrt{2}}, 0, 0\bigr)$ in $\mathbb{R}^4$ and $f_1 = (-1, 0, 0)$, $f_2 = (0, 0, 1)$ in $\mathbb{R}^3$ satisfy $Tv = 5\langle v, e_1 \rangle f_1 + \sqrt{2}\langle v, e_2 \rangle f_2$ for all $v \in \mathbb{R}^4$, providing an explicit **Non-Vacuity Witness**.

---
### Boundary Cases ($n = 0$ or $m = 0$)
If $n = \dim V = 0$, then [[Proof of Uniqueness of Basis Classification|$V = \{0_V\}$]], $T = 0_{\mathcal{L}(\{0_V\}, W)}$, and $m = 0$. Taking the empty orthonormal lists $()$ in $V$ and $()$ in $W$, the empty sum evaluates to $0_W = T 0_V$.

If $n \ge 1$ and $m = 0$, then [[Proof of Rank, Injectivity, and Surjectivity via Positive Singular Values|$\dim \operatorname{range} T = m = 0$]], so $\operatorname{range} T = \{0_W\}$ and $Tv = 0_W$ for every $v \in V$. Taking the empty orthonormal lists $()$ in $V$ and $()$ in $W$, the empty sum evaluates to $0_W = Tv$ for every $v \in V$. Assume henceforth that $n \ge 1$ and $m \ge 1$.

---
### Spectral Basis of $T^*T$ and Construction of $(f_1, \dots, f_m)$
Let $s_1 \ge \dots \ge s_n \ge 0$ denote the full list of singular values of $T$ (so $s_k > 0$ for $1 \le k \le m$ and $s_k = 0$ for $m < k \le n$). Since [[Proof of Structural Properties of the Gram Operator|$T^*T \in \mathcal{L}(V)$ is a positive, and hence self-adjoint, operator]] on the nonzero finite-dimensional inner product space $V$, the preconditions of the [[Proof of The Real Spectral Theorem|Real Spectral Theorem]] (when $\mathbb{F} = \mathbb{R}$) or the [[Proof of The Complex Spectral Theorem|Complex Spectral Theorem]] (when $\mathbb{F} = \mathbb{C}$) and the [[Proof of Orthogonal Direct-Sum Decomposition into Eigenspaces and Spectral Resolution|orthogonal direct-sum decomposition into eigenspaces]] hold for $T^*T$, yielding an orthonormal basis $(e_1, \dots, e_n)$ of $V$ consisting of eigenvectors of $T^*T$ ordered so that
$$
\begin{gather}
(T^*T)e_k = s_k^2 e_k \qquad \forall k \in \{1, \dots, n\}. \tag{1}
\end{gather}
$$
Because $s_k > 0$ for every $k \in \{1, \dots, m\}$, the vectors $f_1, \dots, f_m \in W$ given by
$$
\begin{gather}
f_k := \frac{Te_k}{s_k} \qquad \forall k \in \{1, \dots, m\} \tag{2}
\end{gather}
$$
are well-defined. For arbitrary $j, k \in \{1, \dots, m\}$, sesquilinearity of $\langle \cdot, \cdot \rangle_W$ (using $s_k \in \mathbb{R}$ so $\overline{s_k} = s_k$), the defining property of the adjoint $T^*$, step 1, and orthonormality of $(e_1, \dots, e_n)$ give
$$
\langle f_j, f_k \rangle_W = \frac{1}{s_j s_k} \langle Te_j, Te_k \rangle_W = \frac{1}{s_j s_k} \langle e_j, (T^*T)e_k \rangle_V = \frac{s_k^2}{s_j s_k} \langle e_j, e_k \rangle_V = \frac{s_k}{s_j} \langle e_j, e_k \rangle_V = \begin{cases} 1 & \text{if } j = k, \\ 0 & \text{if } j \neq k. \end{cases}
$$
Hence $(f_1, \dots, f_m)$ is an orthonormal list in $W$, and $(e_1, \dots, e_m)$ is an orthonormal list in $V$ as a sublist of $(e_1, \dots, e_n)$.

---
### Vanishing on Residual Basis Vectors and SVD Expansion
For any $k \in \{1, \dots, n\}$ satisfying $k > m$, one has $s_k = 0$, so step 1 yields $(T^*T)e_k = 0_V$, i.e., $e_k \in \operatorname{null}(T^*T)$. Since [[Proof of Structural Properties of the Gram Operator|$\operatorname{null}(T^*T) = \operatorname{null} T$]], it follows that
$$
\begin{gather}
Te_k = 0_W \qquad \forall k \in \{m+1, \dots, n\}. \tag{3}
\end{gather}
$$
Now let $v \in V$ be arbitrary. Because $(e_1, \dots, e_n)$ is an orthonormal basis of $V$, [[Proof of Fourier Expansion, Parseval's Identity, and Inner-Product Coordinates|Fourier expansion]] yields $v = \sum_{k=1}^n \langle v, e_k \rangle_V e_k$. Applying the linear map $T$, invoking step 3 to eliminate terms with $k > m$, and substituting $Te_k = s_k f_k$ from step 2 produces
$$
Tv = T\left(\sum_{k=1}^n \langle v, e_k \rangle_V e_k\right) = \sum_{k=1}^n \langle v, e_k \rangle_V Te_k = \sum_{k=1}^m \langle v, e_k \rangle_V Te_k = \sum_{k=1}^m s_k \langle v, e_k \rangle_V f_k,
$$
which establishes the singular value decomposition formula for every $v \in V$.
$$\textbf{Q.E.D.}$$