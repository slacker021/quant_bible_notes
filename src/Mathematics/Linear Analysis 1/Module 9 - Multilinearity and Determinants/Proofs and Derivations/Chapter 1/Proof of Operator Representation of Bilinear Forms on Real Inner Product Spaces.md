---
dg-publish: true
---
Let $V$ be a finite-dimensional nonzero [[Chapter 1 - Inner Products and Norms|real inner product space]] with inner product $\langle \cdot, \cdot \rangle$, and let $\beta \in V^{(2)}$ be a bilinear form on $V$.

Taking $V = \mathbb{R}^2$ with the Euclidean inner product $\langle (x_1, x_2), (y_1, y_2) \rangle = x_1 y_1 + x_2 y_2$ and $\beta((x_1, x_2), (y_1, y_2)) = x_1 y_1 + 2x_2 y_2$ supplies an explicit **Non-Vacuity Witness**: $\beta(u, v) = \langle u, Tv \rangle$ for the unique operator $T(y_1, y_2) = (y_1, 2y_2)$, which is positive and invertible (with eigenvalues $1, 2 > 0$), and $\beta$ is an inner product on $\mathbb{R}^2$.

---
### Existence and Uniqueness of the Representing Operator
Fix $v \in V$. Because $\beta \in V^{(2)}$, the map $\varphi_v : V \to \mathbb{R}$ defined by $\varphi_v(u) := \beta(u, v)$ is a linear functional on $V$. Because $V$ is a finite-dimensional real inner product space, all preconditions of the [[Proof of the Riesz Representation Theorem|Riesz Representation Theorem]] from [[Chapter 2 - Orthonormal Bases|orthonormal bases]] are satisfied; hence there exists a unique vector $w_v \in V$ such that
$$
\begin{gather}
\beta(u, v) = \varphi_v(u) = \langle u, w_v \rangle \quad \text{for all } u \in V. \tag{1}
\end{gather}
$$
Define $T : V \to V$ by $Tv := w_v$ for all $v \in V$, so that $\beta(u, v) = \langle u, Tv \rangle$ for all $u, v \in V$.

Verify that $T \in \mathcal{L}(V)$. Let $v_1, v_2 \in V$ and $\lambda \in \mathbb{R}$. For every $u \in V$, bilinearity of $\beta$ in the second slot together with [[Chapter 1 - Inner Products and Norms|additivity and real homogeneity]] of $\langle \cdot, \cdot \rangle$ in the second slot gives
$$
\begin{aligned}
\langle u, T(v_1 + \lambda v_2) \rangle &= \beta(u, v_1 + \lambda v_2) \\
&= \beta(u, v_1) + \lambda \beta(u, v_2) \\
&= \langle u, Tv_1 \rangle + \lambda \langle u, Tv_2 \rangle \\
&= \langle u, Tv_1 + \lambda Tv_2 \rangle.
\end{aligned}
$$
Consequently, $\langle u, T(v_1 + \lambda v_2) - (Tv_1 + \lambda Tv_2) \rangle = 0$ for every $u \in V$. Setting $u = T(v_1 + \lambda v_2) - (Tv_1 + \lambda Tv_2)$ gives $\|T(v_1 + \lambda v_2) - (Tv_1 + \lambda Tv_2)\|^2 = 0$, whence $T(v_1 + \lambda v_2) = Tv_1 + \lambda Tv_2$ by [[Chapter 1 - Inner Products and Norms|definiteness of the inner product]]. Thus $T \in \mathcal{L}(V)$.

To prove uniqueness, suppose $S \in \mathcal{L}(V)$ also satisfies $\beta(u, v) = \langle u, Sv \rangle$ for all $u, v \in V$. Then for every $v \in V$ and every $u \in V$,
$$
\langle u, (T - S)v \rangle = \langle u, Tv \rangle - \langle u, Sv \rangle = \beta(u, v) - \beta(u, v) = 0.
$$
Setting $u = (T - S)v$ yields $\|(T - S)v\|^2 = 0$, so $(T - S)v = 0$ by [[Chapter 1 - Inner Products and Norms|definiteness of the inner product]], i.e., $Tv = Sv$. Because $v \in V$ was arbitrary, $S = T$.

---
### Equivalence of Inner Product and Invertible Positive Operator
Let $T \in \mathcal{L}(V)$ be the unique operator satisfying $\beta(u, v) = \langle u, Tv \rangle$ for all $u, v \in V$.

**($\Longrightarrow$)** Suppose $\beta$ is an [[Chapter 1 - Inner Products and Norms|inner product]] on $V$.
- For all $u, v \in V$, symmetry of both $\langle \cdot, \cdot \rangle$ and $\beta$ over $\mathbb{R}$ gives
  $$
  \langle Tu, v \rangle = \langle v, Tu \rangle = \beta(v, u) = \beta(u, v) = \langle u, Tv \rangle.
  $$
  By [[Chapter 1 - Self-Adjoint and Normal Operators|definition of the adjoint]], $T^* = T$, so $T$ is self-adjoint.
- For every $v \in V$, $\langle Tv, v \rangle = \langle v, Tv \rangle = \beta(v, v) \ge 0$, with $\langle Tv, v \rangle = \beta(v, v) > 0$ whenever $v \neq 0$ by positivity and definiteness of the inner product $\beta$. Hence $T$ is a [[Chapter 3 - Positive Operators|positive operator]] on $V$.
- If $v \in \ker(T)$, then $Tv = 0$, so $\beta(v, v) = \langle v, Tv \rangle = \langle v, 0 \rangle = 0$, which forces $v = 0$ by definiteness of $\beta$. Thus $T$ is injective; because $V$ is finite-dimensional, $T$ is [[Chapter 4 - Invertibility and Isomorphisms|invertible]].

**($\Longleftarrow$)** Conversely, suppose $T$ is an invertible positive operator on $V$. Because $T$ is [[Chapter 3 - Positive Operators|positive]], $T$ is self-adjoint ($T^* = T$) and satisfies $\langle Tv, v \rangle \ge 0$ for all $v \in V$. Verify the [[Chapter 1 - Inner Products and Norms|inner product axioms]] for $\beta$:
- Additivity and homogeneity in the first slot hold because $\beta \in V^{(2)}$.
- Symmetry: for all $u, v \in V$, using $T^* = T$ and symmetry of the real inner product $\langle \cdot, \cdot \rangle$,
  $$
  \beta(u, v) = \langle u, Tv \rangle = \langle T^* u, v \rangle = \langle Tu, v \rangle = \langle v, Tu \rangle = \beta(v, u).
  $$
- Positivity and definiteness: for every $v \in V$, $\beta(v, v) = \langle v, Tv \rangle = \langle Tv, v \rangle \ge 0$, and $\beta(0, 0) = \langle 0, T(0) \rangle = 0$. Moreover, because $T$ is a positive invertible operator on the finite-dimensional inner product space $V$, the [[Proof of Strict Quadratic-Form Characterization of Positive Invertible Operators|strict quadratic-form characterization of positive invertible operators]] implies $\langle Tv, v \rangle > 0$ for every nonzero $v \in V$; hence $\beta(v, v) = 0$ implies $v = 0$.

Therefore $\beta$ is an inner product on $V$.
$$
\textbf{Q.E.D.}
$$
