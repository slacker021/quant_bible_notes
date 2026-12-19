---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], let $V$ and $W$ be finite-dimensional [[Chapter 1 - Inner Products and Norms|inner product spaces]] over $\mathbb{F}$ with $n := \dim V \ge 0$, $m := \dim W \ge 0$, and additive identities $0_V \in V$ and $0_W \in W$, and let $T \in \mathcal{L}(V, W)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear map]]. By the [[Chapter 5 - Singular Value Decomposition|definition of singular values]], the singular values of $T$ are the nonnegative square roots of the eigenvalues of $T^*T \in \mathcal{L}(V)$, listed in decreasing order and each repeated according to the dimension of the corresponding eigenspace of $T^*T$. Taking $V = W = \mathbb{R}^2$ with the Euclidean inner product and $T(x_1, x_2) := (3x_1, 2x_2)$ yields $(T^*T)(x_1, x_2) = (9x_1, 4x_2)$ with eigenvalues $9$ and $4$ of multiplicity $1$ each, so the singular values of $T$ are $3$ and $2$: $T$ is injective and $0$ is not a singular value, the number of positive singular values is $2 = \dim \operatorname{range} T = \dim W$, and $T$ is surjective, providing an explicit **Non-Vacuity Witness**.

---
### Boundary Case ($\dim V = 0$)
If $n = \dim V = 0$, then [[Proof of Uniqueness of Basis Classification|$V = \{0_V\}$]] and $T = 0_{\mathcal{L}(\{0_V\}, W)}$, which has the empty list of singular values. Thus $0$ is not a singular value of $T$, and $T$ is injective because [[Proof of Null-Space Criterion for Injectivity|$\operatorname{null} T = \{0_V\}$]]. Moreover, the number of positive singular values of $T$ is $0 = \dim\{0_W\} = \dim \operatorname{range} T$. Finally, $T$ is surjective if and only if $W = \operatorname{range} T = \{0_W\}$, which holds if and only if $\dim W = 0$, matching the number of positive singular values. Assume henceforth that $n \ge 1$.

---
### (a) Injectivity Criterion
By the [[Proof of Null-Space Criterion for Injectivity|null-space criterion for injectivity]] and part (b) of the [[Proof of Structural Properties of the Gram Operator|structural properties of the Gram operator]],
$$
\begin{align*}
T \text{ is injective} &\iff \operatorname{null} T = \{0_V\} \\
&\iff \operatorname{null}(T^*T) = \{0_V\} \\
&\iff \operatorname{null}(T^*T - 0 \cdot I_V) = \{0_V\} \\
&\iff 0 \text{ is not an eigenvalue of } T^*T.
\end{align*}
$$
Because every eigenvalue $\lambda$ of the [[Proof of Structural Properties of the Gram Operator|positive operator]] $T^*T$ is [[Proof of Equivalent Characterizations of Positive Operators|nonnegative]], its nonnegative square root satisfies $\sqrt{\lambda} = 0$ if and only if $\lambda = 0$. Therefore, $0$ is not an eigenvalue of $T^*T$ if and only if $0$ is not a singular value of $T$, establishing part (a).

---
### (b) Rank Equals Number of Positive Singular Values
By part (a) of the [[Proof of Structural Properties of the Gram Operator|structural properties of the Gram operator]], $T^*T \in \mathcal{L}(V)$ is a positive, and hence self-adjoint, operator on the nonzero finite-dimensional inner product space $V$. All preconditions of the [[Proof of The Real Spectral Theorem|Real Spectral Theorem]] (when $\mathbb{F} = \mathbb{R}$) or the [[Proof of The Complex Spectral Theorem|Complex Spectral Theorem]] (when $\mathbb{F} = \mathbb{C}$) and the [[Proof of Orthogonal Direct-Sum Decomposition into Eigenspaces and Spectral Resolution|orthogonal direct-sum decomposition into eigenspaces]] therefore hold for $T^*T$, yielding an orthonormal basis $(e_1, \dots, e_n)$ of $V$ consisting of eigenvectors of $T^*T$ with corresponding [[Proof of Equivalent Characterizations of Positive Operators|nonnegative eigenvalues]] $\lambda_1, \dots, \lambda_n \ge 0$, in which each distinct eigenvalue $\lambda$ of $T^*T$ appears exactly $\dim E(\lambda, T^*T)$ times.

Reordering $(e_1, \dots, e_n)$ so that $\lambda_1 \ge \dots \ge \lambda_n \ge 0$, let $r \in \{0, 1, \dots, n\}$ denote the number of strictly positive entries among $\lambda_1, \dots, \lambda_n$ (so $\lambda_k > 0$ for $1 \le k \le r$ and $\lambda_k = 0$ for $r < k \le n$). Because $\sqrt{\lambda_k} > 0$ if and only if $\lambda_k > 0$, $r$ is also the number of positive singular values of $T$.

Let $v \in V$ be arbitrary. Expanding $v = \sum_{k=1}^n c_k e_k$ for unique scalars $c_1, \dots, c_n \in \mathbb{F}$ and applying linearity of $T^*T$ gives
$$
\begin{gather}
(T^*T)v = \sum_{k=1}^n c_k (T^*T)e_k = \sum_{k=1}^n c_k \lambda_k e_k = \sum_{k=1}^r (c_k \lambda_k) e_k \in \operatorname{span}(e_1, \dots, e_r), \tag{1}
\end{gather}
$$
where the empty sum for $r = 0$ denotes $0_V$. Conversely, for each $k \in \{1, \dots, r\}$, $\lambda_k > 0$ implies $e_k = (T^*T)(\lambda_k^{-1} e_k) \in \operatorname{range}(T^*T)$. Since $\operatorname{range}(T^*T)$ is a [[Proof that the Range Is a Subspace|subspace of $V$]], the fact that [[Proof that Span is the Smallest Containing Subspace|span is the smallest containing subspace]] and step 1 give $\operatorname{range}(T^*T) = \operatorname{span}(e_1, \dots, e_r)$. Because $(e_1, \dots, e_r)$ is an orthonormal list in $V$, it is [[Proof of Linear Independence of Orthonormal Lists|linearly independent]] and hence a basis of $\operatorname{range}(T^*T)$ (if $r = 0$, the empty basis spans $\{0_V\}$). Combining this with part (d) of the [[Proof of Structural Properties of the Gram Operator|structural properties of the Gram operator]] gives
$$
\begin{gather}
\dim \operatorname{range} T = \dim \operatorname{range}(T^*T) = r. \tag{2}
\end{gather}
$$

---
### (c) Surjectivity Criterion
Because $\operatorname{range} T$ is a [[Proof that the Range Is a Subspace|subspace]] of the finite-dimensional vector space $W$, the fact that [[Proof that a Subspace of Full Dimension Equals the Ambient Space|a subspace of full dimension equals the ambient space]] applies and yields
$$
T \text{ is surjective} \iff \operatorname{range} T = W \iff \dim \operatorname{range} T = \dim W.
$$
Substituting step 2 shows that $T$ is surjective if and only if the number $r$ of positive singular values of $T$ equals $\dim W$.
$$\textbf{Q.E.D.}$$