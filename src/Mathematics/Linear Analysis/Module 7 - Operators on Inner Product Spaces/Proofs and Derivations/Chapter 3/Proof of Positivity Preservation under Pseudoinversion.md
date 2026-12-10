---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field, let $V$ be a nonzero finite-dimensional inner product space over $\mathbb{F}$ with [[Chapter 1 - Inner Products and Norms|inner product]] $\langle \cdot, \cdot \rangle$, and let $T \in \mathcal{L}(V)$. Taking $V = \mathbb{F}^2$ with the Euclidean inner product and $T(x_1, x_2) := (2x_1, 0)$ yields a positive operator whose pseudoinverse $T^\dagger(x_1, x_2) = (\frac{1}{2}x_1, 0)$ is likewise a positive operator, providing an explicit **Non-Vacuity Witness** satisfying all hypotheses simultaneously.

---
### Forward Direction ($T$ Positive $\implies T^\dagger$ Positive)
Suppose $T$ is a positive operator on $V$. Then $T$ is [[Chapter 3 - Positive Operators|self-adjoint]]. Because $V$ is a nonzero finite-dimensional inner product space over $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$, [[Proof of The Real Spectral Theorem|the Real Spectral Theorem]] when $\mathbb{F} = \mathbb{R}$, or [[Proof of The Complex Spectral Theorem|the Complex Spectral Theorem]] when $\mathbb{F} = \mathbb{C}$, yields an orthonormal basis $(e_1, \dots, e_n)$ of $V$ ($n := \dim V \ge 1$) consisting of eigenvectors of $T$ with corresponding eigenvalues $\lambda_1, \dots, \lambda_n \in \mathbb{F}$. Because $T$ is positive, [[Chapter 3 - Positive Operators|the Characterization of Positive Operators]] guarantees that $\lambda_j \ge 0$ (in particular, $\lambda_j \in \mathbb{R}$) for every $j \in \{1, \dots, n\}$.

Applying [[Proof of Spectral Formula for the Moore-Penrose Pseudoinverse of Orthonormally Diagonalizable Operators|the spectral formula for the Moore-Penrose pseudoinverse]] to $T$ and $(e_1, \dots, e_n)$ gives:
$$
T^\dagger e_j = \begin{cases} \dfrac{1}{\lambda_j} e_j & \text{if } \lambda_j > 0, \\[6pt] 0_V & \text{if } \lambda_j = 0, \end{cases} \qquad \forall j \in \{1, \dots, n\}.
$$
With respect to the orthonormal basis $(e_1, \dots, e_n)$, the matrix of $T^\dagger$ is diagonal with diagonal entries $\mu_j \in \{1/\lambda_j, 0\}$ satisfying $\mu_j \ge 0$ for every $j \in \{1, \dots, n\}$. By [[Chapter 3 - Positive Operators|the Characterization of Positive Operators]], $T^\dagger$ is a positive operator on $V$.

---
### Reverse Direction ($T^\dagger$ Positive $\implies T$ Positive)
First, establish the involution identity $(T^\dagger)^\dagger = T$ for any $T \in \mathcal{L}(V)$. Because $\operatorname{null} T$ and $\operatorname{range} T$ are subspaces of the finite-dimensional inner product space $V$, [[Proof of Direct-Sum Decomposition of a Subspace and Its Orthogonal Complement|the direct-sum decomposition of a subspace and its orthogonal complement]] gives $V = (\operatorname{null} T)^\perp \oplus \operatorname{null} T$ and $V = \operatorname{range} T \oplus (\operatorname{range} T)^\perp$, and the restriction $\widetilde{T} := T|_{(\operatorname{null} T)^\perp} : (\operatorname{null} T)^\perp \to \operatorname{range} T$ is an invertible linear map. By definition, $T^\dagger = \widetilde{T}^{-1} P_{\operatorname{range} T}$, where $P_{\operatorname{range} T} \in \mathcal{L}(V)$ is the orthogonal projection onto $\operatorname{range} T$.

1. Because $\widetilde{T}^{-1}$ is invertible, $T^\dagger v = 0_V$ if and only if $P_{\operatorname{range} T} v = 0_V$, which holds if and only if $v \in (\operatorname{range} T)^\perp$. Thus $\operatorname{null}(T^\dagger) = (\operatorname{range} T)^\perp$, and taking orthogonal complements in the finite-dimensional space $V$ yields:
   $$
   \begin{gather}
   (\operatorname{null}(T^\dagger))^\perp = ((\operatorname{range} T)^\perp)^\perp = \operatorname{range} T. \tag{1}
   \end{gather}
   $$
2. Because $P_{\operatorname{range} T}$ maps $V$ surjectively onto $\operatorname{range} T$ and $\widetilde{T}^{-1}$ maps $\operatorname{range} T$ surjectively onto $(\operatorname{null} T)^\perp$:
   $$
   \begin{gather}
   \operatorname{range}(T^\dagger) = (\operatorname{null} T)^\perp. \tag{2}
   \end{gather}
   $$
3. By step 1, for every $y \in (\operatorname{null}(T^\dagger))^\perp = \operatorname{range} T$, $P_{\operatorname{range} T} y = y$, so $T^\dagger y = \widetilde{T}^{-1} y$. Hence $\left(T^\dagger|_{(\operatorname{null}(T^\dagger))^\perp}\right)^{-1} = (\widetilde{T}^{-1})^{-1} = \widetilde{T}$.

Combining step 2 and the identity $\left(T^\dagger|_{(\operatorname{null}(T^\dagger))^\perp}\right)^{-1} = \widetilde{T}$ in the definition of the pseudoinverse of $T^\dagger$ yields:
$$
(T^\dagger)^\dagger = \left(T^\dagger|_{(\operatorname{null}(T^\dagger))^\perp}\right)^{-1} P_{\operatorname{range}(T^\dagger)} = \widetilde{T} P_{(\operatorname{null} T)^\perp}.
$$
For any $v \in V$, decompose $v = u + w$ with $u \in (\operatorname{null} T)^\perp$ and $w \in \operatorname{null} T$. Then $P_{(\operatorname{null} T)^\perp} v = u$ and $Tw = 0_V$, so:
$$
(T^\dagger)^\dagger v = \widetilde{T} u = Tu = Tu + Tw = T(u + w) = Tv.
$$
Therefore $(T^\dagger)^\dagger = T$.

Now suppose $T^\dagger$ is a positive operator on $V$. Applying the Forward Direction to $T^\dagger$ shows that $(T^\dagger)^\dagger$ is a positive operator on $V$. Since $(T^\dagger)^\dagger = T$, $T$ is a positive operator on $V$.
$$\textbf{Q.E.D.}$$
