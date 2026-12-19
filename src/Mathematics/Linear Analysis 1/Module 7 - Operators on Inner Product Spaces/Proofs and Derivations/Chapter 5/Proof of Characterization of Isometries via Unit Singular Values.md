---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], let $V$ and $W$ be finite-dimensional [[Chapter 1 - Inner Products and Norms|inner product spaces]] over $\mathbb{F}$ with $n := \dim V \ge 0$ and additive identities $0_V \in V$ and $0_W \in W$, and let $S \in \mathcal{L}(V, W)$ be a linear map with [[Proof of Linearity of the Adjoint Map|adjoint]] $S^* \in \mathcal{L}(W, V)$. Taking $V = \mathbb{R}^2$ and $W = \mathbb{R}^3$ with their Euclidean inner products and $S(x_1, x_2) := (x_1, x_2, 0)$ yields $\|S(x_1, x_2)\|_W = \|(x_1, x_2)\|_V$ for every $(x_1, x_2) \in \mathbb{R}^2$ (so $S$ is an isometry) and $S^*S = I_{\mathbb{R}^2}$ (whose sole eigenvalue is $1$ with eigenspace dimension $2$, so all singular values of $S$ equal $1$), providing an explicit **Non-Vacuity Witness**.

---
### Boundary Case ($\dim V = 0$)
If $n = \dim V = 0$, then $V = \{0_V\}$ by [[Proof of Uniqueness of Basis Classification|uniqueness of basis classification]], and $S = 0_{\mathcal{L}(\{0_V\}, W)}$. Then $\|S 0_V\|_W = 0 = \|0_V\|_V$, so $S$ is an isometry, and the list of singular values of $S$ has length $n = 0$ (empty list), so vacuously every singular value of $S$ equals $1$. Thus both sides of the equivalence hold. Assume henceforth that $n \ge 1$.

---
### Isometry Equivalence via $S^*S = I_V$ and Spectrum of $S^*S$
By [[Proof of Equivalent Characterizations of Isometries|the equivalent characterizations of isometries]] (equivalence of parts (a) and (b)), $S$ is an isometry if and only if
$$
\begin{gather}
S^*S = I_V. \tag{1}
\end{gather}
$$
Next, it is shown that step 1 holds if and only if every eigenvalue of $S^*S$ equals $1$:
- **($\implies$):** Suppose $S^*S = I_V$. Let $\lambda \in \mathbb{F}$ be an arbitrary eigenvalue of $S^*S$, so there exists a nonzero vector $v \in V$ such that $(S^*S)v = \lambda v$. Then $\lambda v = (S^*S)v = I_V v = v$, whence $(\lambda - 1)v = 0_V$. Because $v \neq 0_V$, this forces $\lambda = 1$. (Moreover, since $n \ge 1$, $V$ contains a nonzero vector $v$, which satisfies $(S^*S)v = v$, so $1$ is indeed an eigenvalue of $S^*S$.)
- **($\Longleftarrow$):** Suppose every eigenvalue of $S^*S$ equals $1$. By part (a) of [[Proof of Structural Properties of the Gram Operator|the structural properties of the Gram operator]], $S^*S \in \mathcal{L}(V)$ is a positive, and hence self-adjoint, operator on the nonzero finite-dimensional inner product space $V$. All preconditions of [[Proof of The Real Spectral Theorem|the Real Spectral Theorem]] (when $\mathbb{F} = \mathbb{R}$) or [[Proof of The Complex Spectral Theorem|the Complex Spectral Theorem]] (when $\mathbb{F} = \mathbb{C}$) therefore hold for $S^*S$, yielding an orthonormal basis $(e_1, \dots, e_n)$ of $V$ consisting of eigenvectors of $S^*S$. Because $1$ is the only possible eigenvalue of $S^*S$, each basis vector satisfies $(S^*S)e_k = 1 \cdot e_k = e_k = I_V e_k$ for all $k \in \{1, \dots, n\}$. For any $v \in V$, expanding $v = \sum_{k=1}^n c_k e_k$ ($c_k \in \mathbb{F}$) and using linearity of $S^*S$ and $I_V$ gives
$$
(S^*S)v = \sum_{k=1}^n c_k (S^*S)e_k = \sum_{k=1}^n c_k e_k = I_V v,
$$
establishing step 1.

---
### Equivalence of Eigenvalues and Singular Values Equal to $1$
By part (a) of [[Proof of Structural Properties of the Gram Operator|the structural properties of the Gram operator]] and [[Proof of Equivalent Characterizations of Positive Operators|the equivalent characterizations of positive operators]], every eigenvalue $\lambda$ of $S^*S$ is a nonnegative real number. By definition of [[Chapter 5 - Singular Value Decomposition|singular values]], the singular values of $S$ are the nonnegative square roots $\sqrt{\lambda}$ of the eigenvalues $\lambda$ of $S^*S$ (repeated according to eigenspace dimension; in particular, the list is nonempty because $n \ge 1$ and $S^*S$ has an orthonormal eigenbasis). For any $\lambda \ge 0$, $\sqrt{\lambda} = 1$ if and only if $\lambda = 1$. Consequently, all eigenvalues of $S^*S$ equal $1$ if and only if all singular values of $S$ equal $1$. Combining this with step 1 completes the equivalence.
$$\textbf{Q.E.D.}$$