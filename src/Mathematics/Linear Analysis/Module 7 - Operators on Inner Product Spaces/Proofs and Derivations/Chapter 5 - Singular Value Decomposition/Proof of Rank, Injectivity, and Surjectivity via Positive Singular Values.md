---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ and $W$ be finite-dimensional inner product spaces over $\mathbb{F}$ with $n := \dim V \ge 0$, $m := \dim W \ge 0$, and additive identities $0_V \in V$ and $0_W \in W$ ([[Chapter 1 - Inner Products and Norms]]), and let $T \in \mathcal{L}(V, W)$ be a linear map ([[Chapter 1 - Vector Space of Linear Maps]]). By definition ([[Chapter 5 - Singular Value Decomposition]]), the singular values of $T$ are the nonnegative square roots of the eigenvalues of $T^*T \in \mathcal{L}(V)$, listed in decreasing order and each repeated according to the dimension of the corresponding eigenspace of $T^*T$. Taking $V = W = \mathbb{R}^2$ with the Euclidean inner product and $T(x_1, x_2) := (3x_1, 2x_2)$ yields $(T^*T)(x_1, x_2) = (9x_1, 4x_2)$ with eigenvalues $9$ and $4$ of multiplicity $1$ each, so the singular values of $T$ are $3$ and $2$: $T$ is injective and $0$ is not a singular value, the number of positive singular values is $2 = \dim \operatorname{range} T = \dim W$, and $T$ is surjective, providing an explicit **Non-Vacuity Witness**.

---
### Boundary Case ($\dim V = 0$)
If $n = \dim V = 0$, then $V = \{0_V\}$ ([[Proof of Uniqueness of Basis Classification]]) and $T = 0_{\mathcal{L}(\{0_V\}, W)}$, which has the empty list of singular values. Thus $0$ is not a singular value of $T$, and $T$ is injective because $\operatorname{null} T = \{0_V\}$ ([[Proof of Null-Space Criterion for Injectivity]]). Moreover, the number of positive singular values of $T$ is $0 = \dim\{0_W\} = \dim \operatorname{range} T$. Finally, $T$ is surjective if and only if $W = \operatorname{range} T = \{0_W\}$, which holds if and only if $\dim W = 0$, matching the number of positive singular values. Assume henceforth that $n \ge 1$.

---
### (a) Injectivity Criterion
By [[Proof of Null-Space Criterion for Injectivity]] and part (b) of [[Proof of Structural Properties of the Gram Operator]],
$$
\begin{align*}
T \text{ is injective} &\iff \operatorname{null} T = \{0_V\} \\
&\iff \operatorname{null}(T^*T) = \{0_V\} \\
&\iff \operatorname{null}(T^*T - 0 \cdot I_V) = \{0_V\} \\
&\iff 0 \text{ is not an eigenvalue of } T^*T.
\end{align*}
$$
Because every eigenvalue $\lambda$ of the positive operator $T^*T$ (part (a) of [[Proof of Structural Properties of the Gram Operator]]) is nonnegative ([[Proof of Equivalent Characterizations of Positive Operators]]), its nonnegative square root satisfies $\sqrt{\lambda} = 0$ if and only if $\lambda = 0$. Therefore, $0$ is not an eigenvalue of $T^*T$ if and only if $0$ is not a singular value of $T$, establishing part (a).

---
### (b) Rank Equals Number of Positive Singular Values
By part (a) of [[Proof of Structural Properties of the Gram Operator]], $T^*T \in \mathcal{L}(V)$ is a positive, and hence self-adjoint, operator on the nonzero finite-dimensional inner product space $V$. All preconditions of [[Proof of The Real Spectral Theorem]] (when $\mathbb{F} = \mathbb{R}$) or [[Proof of The Complex Spectral Theorem]] (when $\mathbb{F} = \mathbb{C}$) and [[Proof of Orthogonal Direct-Sum Decomposition into Eigenspaces and Spectral Resolution]] therefore hold for $T^*T$, yielding an orthonormal basis $(e_1, \dots, e_n)$ of $V$ consisting of eigenvectors of $T^*T$ with corresponding eigenvalues $\lambda_1, \dots, \lambda_n \ge 0$ ([[Proof of Equivalent Characterizations of Positive Operators]]), in which each distinct eigenvalue $\lambda$ of $T^*T$ appears exactly $\dim E(\lambda, T^*T)$ times.

Reordering $(e_1, \dots, e_n)$ so that $\lambda_1 \ge \dots \ge \lambda_n \ge 0$, let $r \in \{0, 1, \dots, n\}$ denote the number of strictly positive entries among $\lambda_1, \dots, \lambda_n$ (so $\lambda_k > 0$ for $1 \le k \le r$ and $\lambda_k = 0$ for $r < k \le n$). Because $\sqrt{\lambda_k} > 0$ if and only if $\lambda_k > 0$, $r$ is also the number of positive singular values of $T$.

Let $v \in V$ be arbitrary. Expanding $v = \sum_{k=1}^n c_k e_k$ for unique scalars $c_1, \dots, c_n \in \mathbb{F}$ and applying linearity of $T^*T$ gives
$$
\begin{gather}
(T^*T)v = \sum_{k=1}^n c_k (T^*T)e_k = \sum_{k=1}^n c_k \lambda_k e_k = \sum_{k=1}^r (c_k \lambda_k) e_k \in \operatorname{span}(e_1, \dots, e_r), \tag{1}
\end{gather}
$$
where the empty sum for $r = 0$ denotes $0_V$. Conversely, for each $k \in \{1, \dots, r\}$, $\lambda_k > 0$ implies $e_k = (T^*T)(\lambda_k^{-1} e_k) \in \operatorname{range}(T^*T)$. Since $\operatorname{range}(T^*T)$ is a subspace of $V$ ([[Proof that the Range Is a Subspace]]), [[Proof that Span is the Smallest Containing Subspace]] and step 1 give $\operatorname{range}(T^*T) = \operatorname{span}(e_1, \dots, e_r)$. Because $(e_1, \dots, e_r)$ is an orthonormal list in $V$, it is linearly independent ([[Proof of Linear Independence of Orthonormal Lists]]) and hence a basis of $\operatorname{range}(T^*T)$ (if $r = 0$, the empty basis spans $\{0_V\}$). Combining this with part (d) of [[Proof of Structural Properties of the Gram Operator]] gives
$$
\begin{gather}
\dim \operatorname{range} T = \dim \operatorname{range}(T^*T) = r. \tag{2}
\end{gather}
$$

---
### (c) Surjectivity Criterion
Because $\operatorname{range} T$ is a subspace of the finite-dimensional vector space $W$ ([[Proof that the Range Is a Subspace]]), [[Proof that a Subspace of Full Dimension Equals the Ambient Space]] applies and yields
$$
T \text{ is surjective} \iff \operatorname{range} T = W \iff \dim \operatorname{range} T = \dim W.
$$
Substituting step 2 shows that $T$ is surjective if and only if the number $r$ of positive singular values of $T$ equals $\dim W$.
$$\textbf{Q.E.D.}$$