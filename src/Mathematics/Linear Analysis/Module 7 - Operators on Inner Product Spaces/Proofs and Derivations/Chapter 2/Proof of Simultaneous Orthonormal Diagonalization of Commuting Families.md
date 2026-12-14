---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field, let $V$ be a nonzero finite-dimensional inner product space over $\mathbb{F}$ with [[Chapter 1 - Inner Products and Norms|inner product]] $\langle \cdot, \cdot \rangle$, and let $\mathcal{E} \subseteq \mathcal{L}(V)$ be a collection of operators on $V$. Taking $V = \mathbb{F}^2$ with the Euclidean inner product and $\mathcal{E} = \{S, T\}$ where $S(x_1, x_2) := (2x_1 + x_2, x_1 + 2x_2)$ and $T(x_1, x_2) := (3x_1 - x_2, -x_1 + 3x_2)$ yields two commuting self-adjoint (hence also normal) operators sharing the orthonormal eigenbasis $\left(\frac{1}{\sqrt{2}}(1, 1), \frac{1}{\sqrt{2}}(1, -1)\right)$—with respect to which $\mathcal{M}(S) = \operatorname{diag}(3, 1)$ and $\mathcal{M}(T) = \operatorname{diag}(2, 4)$—providing an explicit **Non-Vacuity Witness** for both $\mathbb{F} = \mathbb{R}$ and $\mathbb{F} = \mathbb{C}$.

---
### Forward Direction (Simultaneous Orthonormal Diagonalization $\implies$ Commuting Normal or Self-Adjoint Family)
Suppose there exists an orthonormal basis $(e_1, \dots, e_n)$ of $V$ ($n := \dim V \ge 1$) with respect to which every $T \in \mathcal{E}$ has a diagonal matrix. Let $S, T \in \mathcal{E}$ be arbitrary, and write $\mathcal{M}(S) = \operatorname{diag}(a_1, \dots, a_n)$ and $\mathcal{M}(T) = \operatorname{diag}(b_1, \dots, b_n)$ with respect to $(e_1, \dots, e_n)$.

Because diagonal matrices commute under matrix multiplication:
$$
\mathcal{M}(ST) = \mathcal{M}(S)\mathcal{M}(T) = \operatorname{diag}(a_1 b_1, \dots, a_n b_n) = \operatorname{diag}(b_1 a_1, \dots, b_n a_n) = \mathcal{M}(T)\mathcal{M}(S) = \mathcal{M}(TS),
$$
which implies that $S$ and $T$ [[Chapter 5 - Commuting Operators|commute]] ($ST = TS$).

Furthermore, because $(e_1, \dots, e_n)$ is an orthonormal basis of $V$, the [[Proof of Matrix Representation of the Adjoint in Orthonormal Bases|matrix representation of the adjoint in orthonormal bases]] gives $\mathcal{M}(T^*) = (\mathcal{M}(T))^*$ (the conjugate transpose of $\mathcal{M}(T)$):
1. **Complex Case ($\mathbb{F} = \mathbb{C}$):** $\mathcal{M}(T^*) = \operatorname{diag}(\bar{b}_1, \dots, \bar{b}_n)$ is diagonal, so $\mathcal{M}(T)\mathcal{M}(T^*) = \operatorname{diag}(|b_1|^2, \dots, |b_n|^2) = \mathcal{M}(T^*)\mathcal{M}(T)$, whence $T T^* = T^* T$ and $T$ is normal.
2. **Real Case ($\mathbb{F} = \mathbb{R}$):** Every entry $b_j \in \mathbb{R}$ satisfies $\bar{b}_j = b_j$, so $\mathcal{M}(T^*) = \mathcal{M}(T)$, whence $T^* = T$ and $T$ is self-adjoint.

---
### Reverse Direction (Commuting Normal or Self-Adjoint Family $\implies$ Simultaneous Orthonormal Diagonalization)
If $\mathcal{E} = \emptyset$, then any orthonormal basis of $V$ (which exists by [[Chapter 2 - Orthonormal Bases|Gram-Schmidt]] on the nonzero finite-dimensional inner product space $V$) satisfies the conclusion vacuously. Assume henceforth that $\mathcal{E} \ne \emptyset$, and that all $S, T \in \mathcal{E}$ commute ($ST = TS$) and are normal (when $\mathbb{F} = \mathbb{C}$) or self-adjoint (when $\mathbb{F} = \mathbb{R}$).

Proceed by strong mathematical induction on $n := \dim V \ge 1$.

#### Base Case ($n = 1$)
Let $v \in V$ be any nonzero vector and set $e_1 := \frac{1}{\|v\|} v$. Then $(e_1)$ is an orthonormal basis of $V$, and with respect to $(e_1)$, every operator $T \in \mathcal{E}$ has a $1 \times 1$ matrix, which is diagonal.

#### Inductive Step ($n \ge 2$)
Assume the claim holds for every inner product space $W$ over $\mathbb{F}$ satisfying $1 \le \dim W < n$ and every commuting family of normal (when $\mathbb{F} = \mathbb{C}$) or self-adjoint (when $\mathbb{F} = \mathbb{R}$) operators in $\mathcal{L}(W)$.

- **Case 1 (Every $T \in \mathcal{E}$ is a scalar multiple of $I_V$):** For every $T \in \mathcal{E}$, there exists $\lambda_T \in \mathbb{F}$ such that $T = \lambda_T I_V$. With respect to any orthonormal basis $(e_1, \dots, e_n)$ of $V$ (produced by Gram-Schmidt), every $T \in \mathcal{E}$ has the diagonal matrix $\lambda_T I_n$.
- **Case 2 (Some $T_0 \in \mathcal{E}$ is not a scalar multiple of $I_V$):** When $\mathbb{F} = \mathbb{C}$, $T_0$ is normal on the nonzero finite-dimensional complex inner product space $V$, so the [[Chapter 2 - The Spectral Theorem|Complex Spectral Theorem]] guarantees that $T_0$ has an eigenvalue $\lambda \in \mathbb{C}$. When $\mathbb{F} = \mathbb{R}$, $T_0$ is self-adjoint on the nonzero finite-dimensional real inner product space $V$, so the [[Chapter 2 - The Spectral Theorem|Real Spectral Theorem]] guarantees that $T_0$ has an eigenvalue $\lambda \in \mathbb{R}$.

Let $U := E(\lambda, T_0) = \operatorname{null}(T_0 - \lambda I_V)$ be the eigenspace of $T_0$ corresponding to $\lambda$. Because $\lambda$ is an eigenvalue of $T_0$, $U \ne \{0_V\}$, so $\dim U \ge 1$. Because $T_0 \ne \lambda I_V$, $U \ne V$, so $\dim U < n$. By the [[Proof of Direct-Sum Decomposition of a Subspace and Its Orthogonal Complement|direct-sum decomposition of a subspace and its orthogonal complement]], $V = U \oplus U^\perp$, and hence:
$$
\begin{gather}
1 \le \dim U < n \qquad \text{and} \qquad 1 \le \dim U^\perp = n - \dim U < n. \tag{1}
\end{gather}
$$
Let $S \in \mathcal{E}$ be arbitrary. Because $S T_0 = T_0 S$, for every $u \in U$:
$$
T_0(Su) = S(T_0 u) = S(\lambda u) = \lambda(Su),
$$
so $Su \in E(\lambda, T_0) = U$. Thus $U$ is invariant under every $S \in \mathcal{E}$. Applying [[Proof of Invariant Subspace Reduction for Self-Adjoint and Normal Operators|invariant subspace reduction for self-adjoint and normal operators]] to each $S \in \mathcal{E}$ and the $S$-invariant subspace $U$ shows that:
1. $U^\perp$ is invariant under every $S \in \mathcal{E}$.
2. When $\mathbb{F} = \mathbb{C}$, $S|_U \in \mathcal{L}(U)$ and $S|_{U^\perp} \in \mathcal{L}(U^\perp)$ are normal for every $S \in \mathcal{E}$.
3. When $\mathbb{F} = \mathbb{R}$, $S|_U \in \mathcal{L}(U)$ and $S|_{U^\perp} \in \mathcal{L}(U^\perp)$ are self-adjoint for every $S \in \mathcal{E}$.

Moreover, for any $S, T \in \mathcal{E}$ and any $W \in \{U, U^\perp\}$, $(S|_W)(T|_W) = (ST)|_W = (TS)|_W = (T|_W)(S|_W)$. Therefore, the restricted families $\mathcal{E}_U := \{S|_U : S \in \mathcal{E}\} \subseteq \mathcal{L}(U)$ and $\mathcal{E}_{U^\perp} := \{S|_{U^\perp} : S \in \mathcal{E}\} \subseteq \mathcal{L}(U^\perp)$ satisfy all hypotheses of the inductive hypothesis on the nonzero inner product spaces $U$ and $U^\perp$, whose dimensions satisfy step 1.

By the inductive hypothesis, there exist an orthonormal basis $(u_1, \dots, u_m)$ of $U$ with respect to which every element of $\mathcal{E}_U$ has a diagonal matrix, and an orthonormal basis $(w_1, \dots, w_k)$ of $U^\perp$ with respect to which every element of $\mathcal{E}_{U^\perp}$ has a diagonal matrix ($m + k = n$). Because $V = U \oplus U^\perp$ and $U \perp U^\perp$, the concatenated list $(u_1, \dots, u_m, w_1, \dots, w_k)$ is an orthonormal basis of $V$. For every $S \in \mathcal{E}$, each $u_i$ is an eigenvector of $S|_U$ (hence of $S$) and each $w_j$ is an eigenvector of $S|_{U^\perp}$ (hence of $S$); consequently, every $S \in \mathcal{E}$ has a diagonal matrix with respect to $(u_1, \dots, u_m, w_1, \dots, w_k)$.
$$\textbf{Q.E.D.}$$