---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field, let $V$ be a nonzero finite-dimensional inner product space over $\mathbb{F}$ with [[Chapter 1 - Inner Products and Norms|inner product]] $\langle \cdot, \cdot \rangle$ and induced norm $\|v\| := \sqrt{\langle v, v \rangle}$, let $T \in \mathcal{L}(V)$ with [[Proof of Linearity of the Adjoint Map|adjoint]] $T^* \in \mathcal{L}(V)$, and let $U$ be a subspace of $V$ [[Chapter 1 - Invariant Subspaces|invariant under $T$]]. Equip every subspace $W \subseteq V$ with the restricted inner product $\langle \cdot, \cdot \rangle|_W$, making $W$ a finite-dimensional inner product space over $\mathbb{F}$. Taking $V = \mathbb{R}^3$ with the Euclidean inner product, $U := \operatorname{span}((1, 0, 0))$, $T_1(x_1, x_2, x_3) := (2x_1, 3x_2, 3x_3)$ (self-adjoint), and $T_2(x_1, x_2, x_3) := (2x_1, -x_3, x_2)$ (normal) supplies explicit **Non-Vacuity Witnesses** for both the self-adjoint and normal regimes, as $U$ and $U^\perp = \operatorname{span}((0, 1, 0), (0, 0, 1))$ are invariant under $T_1$, $T_2$, and $T_2^*$.

---
### Self-Adjoint Invariant Subspace Reduction ($T^* = T$)
Suppose $T \in \mathcal{L}(V)$ is self-adjoint ($T^* = T$) and $U$ is invariant under $T$.

#### Invariance of $U^\perp$ under $T$
Because $U$ is invariant under $T$ on the finite-dimensional inner product space $V$, [[Proof of Invariant Subspace Complementarity under the Adjoint|invariant subspace complementarity under the adjoint]] establishes that $U^\perp$ is invariant under $T^*$. Since $T^* = T$, $U^\perp$ is invariant under $T$.

#### Self-Adjointness of $T|_U$ and $T|_{U^\perp}$
Let $W \in \{U, U^\perp\}$. Because $W$ is invariant under $T$, the restriction $T|_W$ maps $W$ into $W$, so $T|_W \in \mathcal{L}(W)$. For all $w_1, w_2 \in W$, self-adjointness of $T$ on $V$ gives:
$$
\langle (T|_W) w_1, w_2 \rangle = \langle T w_1, w_2 \rangle = \langle w_1, T w_2 \rangle = \langle w_1, (T|_W) w_2 \rangle.
$$
By [[Chapter 1 - Self-Adjoint and Normal Operators|uniqueness of the adjoint]] on the finite-dimensional inner product space $W$, $(T|_W)^* = T|_W$. Hence $T|_U \in \mathcal{L}(U)$ and $T|_{U^\perp} \in \mathcal{L}(U^\perp)$ are self-adjoint.

---
### Normal Invariant Subspace Reduction ($T T^* = T^* T$)
Suppose $T \in \mathcal{L}(V)$ is normal ($T T^* = T^* T$) and $U$ is invariant under $T$.

#### Invariance of $U$ under $T^*$
Let $m := \dim U$ and $k := \dim U^\perp$. If $m = 0$, then $U = \{0_V\}$, which is invariant under $T^*$ because $T^* 0_V = 0_V \in U$. If $k = 0$, then by the [[Proof of Direct-Sum Decomposition of a Subspace and Its Orthogonal Complement|direct-sum decomposition]] $V = U \oplus U^\perp$, $U = V$, which is invariant under $T^* \in \mathcal{L}(V)$.

Assume now that $m \ge 1$ and $k \ge 1$. Because $U$ and $U^\perp$ are nonzero finite-dimensional inner product spaces, the [[Chapter 2 - Orthonormal Bases|Gram-Schmidt procedure]] produces an orthonormal basis $(e_1, \dots, e_m)$ of $U$ and an orthonormal basis $(f_1, \dots, f_k)$ of $U^\perp$. Since $V = U \oplus U^\perp$ and $U \perp U^\perp$, the concatenated tuple $(e_1, \dots, e_m, f_1, \dots, f_k)$ is an orthonormal basis of $V$.

For each $j \in \{1, \dots, m\}$, invariance of $U$ under $T$ gives $T e_j \in U$, so $\langle T e_j, f_r \rangle = 0$ for all $r \in \{1, \dots, k\}$. Expanding $T e_j$ and $T^* e_j$ in the orthonormal basis $(e_1, \dots, e_m, f_1, \dots, f_k)$ via [[Chapter 2 - Orthonormal Bases|Parseval's identity]] yields:
$$
\begin{gather}
\|T e_j\|^2 = \sum_{i=1}^m |\langle T e_j, e_i \rangle|^2, \qquad \|T^* e_j\|^2 = \sum_{i=1}^m |\langle T^* e_j, e_i \rangle|^2 + \sum_{r=1}^k |\langle T^* e_j, f_r \rangle|^2. \tag{1}
\end{gather}
$$
For all $i, j \in \{1, \dots, m\}$, the defining property of the adjoint and conjugate symmetry of the inner product give:
$$
|\langle T^* e_j, e_i \rangle| = |\langle e_j, T e_i \rangle| = |\overline{\langle T e_i, e_j \rangle}| = |\langle T e_i, e_j \rangle|.
$$
Summing step 1 over $j = 1, \dots, m$ and relabeling summation indices $(i, j)$ in the first sum on the right-hand side therefore gives:
$$
\begin{gather}
\sum_{j=1}^m \|T^* e_j\|^2 = \sum_{j=1}^m \sum_{i=1}^m |\langle T e_i, e_j \rangle|^2 + \sum_{j=1}^m \sum_{r=1}^k |\langle T^* e_j, f_r \rangle|^2 = \sum_{i=1}^m \|T e_i\|^2 + \sum_{j=1}^m \sum_{r=1}^k |\langle T^* e_j, f_r \rangle|^2. \tag{2}
\end{gather}
$$
Because $T$ is normal on the nonzero finite-dimensional inner product space $V$, the [[Proof of Norm-Equality Characterization of Normal Operators|norm-equality characterization of normal operators]] gives $\|T^* e_j\| = \|T e_j\|$ for every $j \in \{1, \dots, m\}$. Consequently, $\sum_{j=1}^m \|T^* e_j\|^2 = \sum_{i=1}^m \|T e_i\|^2$, and step 2 simplifies to:
$$
\sum_{j=1}^m \sum_{r=1}^k |\langle T^* e_j, f_r \rangle|^2 = 0.
$$
Because each summand is nonnegative, $\langle T^* e_j, f_r \rangle = 0$ for all $j \in \{1, \dots, m\}$ and all $r \in \{1, \dots, k\}$. Because $(f_1, \dots, f_k)$ spans $U^\perp$, $T^* e_j \in (U^\perp)^\perp$ for every $j \in \{1, \dots, m\}$. By [[Proof of Double Orthogonal Complement Recovery|double orthogonal complement recovery]], $(U^\perp)^\perp = U$, so $T^* e_j \in U$ for every $j \in \{1, \dots, m\}$. Since $(e_1, \dots, e_m)$ spans $U$ and $T^*$ is linear, $T^* u \in U$ for every $u \in U$, proving that $U$ is invariant under $T^*$.

#### Invariance of $U^\perp$ under $T$
Because $U$ is invariant under $T^* \in \mathcal{L}(V)$, [[Proof of Invariant Subspace Complementarity under the Adjoint|invariant subspace complementarity under the adjoint]] applied to $T^*$ and $U$ shows that $U^\perp$ is invariant under $(T^*)^*$. By part (c) of [[Proof of Algebraic Properties of the Adjoint|the algebraic properties of the adjoint]], $(T^*)^* = T$, so $U^\perp$ is invariant under $T$.

#### Adjoint of the Restriction ($(T|_U)^* = (T^*)|_U$)
Because $U$ is invariant under both $T$ and $T^*$, both $T|_U$ and $(T^*)|_U$ belong to $\mathcal{L}(U)$. For all $u_1, u_2 \in U$:
$$
\langle (T|_U) u_1, u_2 \rangle = \langle T u_1, u_2 \rangle = \langle u_1, T^* u_2 \rangle = \langle u_1, (T^*)|_U u_2 \rangle.
$$
By uniqueness of the adjoint on the finite-dimensional inner product space $U$, $(T|_U)^* = (T^*)|_U$.

#### Normality of $T|_U$ and $T|_{U^\perp}$
Let $W \in \{U, U^\perp\}$. Since $U$ is invariant under $T$, [[Proof of Invariant Subspace Complementarity under the Adjoint|invariant subspace complementarity under the adjoint]] gives that $U^\perp$ is invariant under $T^*$. Together with the results above, $W$ is invariant under both $T$ and $T^*$, so $T|_W, (T^*)|_W \in \mathcal{L}(W)$, and the preceding argument applied to $W$ yields $(T|_W)^* = (T^*)|_W$. For every $w \in W$, normality of $T$ on $V$ gives:
$$
(T|_W)(T|_W)^* w = (T|_W)((T^*)|_W w) = T(T^* w) = T^*(T w) = (T^*)|_W((T|_W) w) = (T|_W)^*(T|_W) w.
$$
Thus $T|_U \in \mathcal{L}(U)$ and $T|_{U^\perp} \in \mathcal{L}(U^\perp)$ are normal operators.
$$\textbf{Q.E.D.}$$