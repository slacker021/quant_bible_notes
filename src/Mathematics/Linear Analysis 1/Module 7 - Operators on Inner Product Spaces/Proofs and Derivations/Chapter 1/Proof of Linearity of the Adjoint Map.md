---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$, let $V$ and $W$ be nonzero finite-dimensional [[Chapter 1 - Inner Products and Norms|inner product spaces]] over $\mathbb{F}$ with inner products denoted $\langle \cdot, \cdot \rangle$, and let $T \in \mathcal{L}(V, W)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear map]]. For each $w \in W$, the map $\varphi_w : V \to \mathbb{F}$ defined by $\varphi_w(v) := \langle Tv, w \rangle$ is a linear functional on $V$: for all $v_1, v_2 \in V$ and $\alpha \in \mathbb{F}$, linearity of $T$ and linearity in the first slot of the inner product yield $\varphi_w(\alpha v_1 + v_2) = \langle T(\alpha v_1 + v_2), w \rangle = \alpha \langle Tv_1, w \rangle + \langle Tv_2, w \rangle = \alpha \varphi_w(v_1) + \varphi_w(v_2)$. Because $V$ is a finite-dimensional inner product space, the [[Proof of the Riesz Representation Theorem|Riesz Representation Theorem]] guarantees the existence of a unique vector $T^*w \in V$ such that
$$
\begin{gather}
\langle Tv, w \rangle = \langle v, T^*w \rangle \qquad \forall v \in V. \tag{1}
\end{gather}
$$
Thus the adjoint $T^* : W \to V$ is a well-defined function. Taking $V = W = \mathbb{R}^2$ with the Euclidean inner product and $T(x_1, x_2) := (x_1 + 2x_2, 3x_1)$ gives $\langle T(x_1, x_2), (y_1, y_2) \rangle = x_1 y_1 + 2x_2 y_1 + 3x_1 y_2 = \langle (x_1, x_2), (y_1 + 3y_2, 2y_1) \rangle$, so $T^*(y_1, y_2) = (y_1 + 3y_2, 2y_1)$ is an explicit linear map in $\mathcal{L}(\mathbb{R}^2, \mathbb{R}^2)$, providing a **Non-Vacuity Witness**.

---
### Additivity of $T^*$
Let $w_1, w_2 \in W$ be arbitrary. For every $v \in V$, additivity in the second slot of the inner product on $W$, step 1 applied to $w_1$ and $w_2$, and additivity in the second slot of the inner product on $V$ yield:
$$
\begin{gather}
\langle Tv, w_1 + w_2 \rangle = \langle Tv, w_1 \rangle + \langle Tv, w_2 \rangle = \langle v, T^*w_1 \rangle + \langle v, T^*w_2 \rangle = \langle v, T^*w_1 + T^*w_2 \rangle. \tag{2}
\end{gather}
$$
On the other hand, step 1 applied to $w_1 + w_2$ gives $\langle Tv, w_1 + w_2 \rangle = \langle v, T^*(w_1 + w_2) \rangle$ for all $v \in V$. By the uniqueness clause of the [[Proof of the Riesz Representation Theorem|Riesz Representation Theorem]] applied to the linear functional $\varphi_{w_1 + w_2}$, step 2 forces:
$$
\begin{gather}
T^*(w_1 + w_2) = T^*w_1 + T^*w_2. \tag{3}
\end{gather}
$$

---
### Homogeneity of $T^*$
Let $\lambda \in \mathbb{F}$ and $w \in W$ be arbitrary. For every $v \in V$, [[Chapter 1 - Inner Products and Norms|conjugate homogeneity]] in the second slot of the inner product on $W$, step 1 applied to $w$, and conjugate homogeneity in the second slot of the inner product on $V$ give:
$$
\begin{gather}
\langle Tv, \lambda w \rangle = \overline{\lambda}\langle Tv, w \rangle = \overline{\lambda}\langle v, T^*w \rangle = \langle v, \lambda T^*w \rangle. \tag{4}
\end{gather}
$$
Because step 1 applied to $\lambda w$ gives $\langle Tv, \lambda w \rangle = \langle v, T^*(\lambda w) \rangle$ for all $v \in V$, the uniqueness clause of the [[Proof of the Riesz Representation Theorem|Riesz Representation Theorem]] applied to $\varphi_{\lambda w}$ and step 4 together force:
$$
\begin{gather}
T^*(\lambda w) = \lambda T^*w. \tag{5}
\end{gather}
$$

Combining step 3 and step 5 shows that $T^*$ satisfies both [[Chapter 1 - Vector Space of Linear Maps|additivity and homogeneity]], and therefore $T^* \in \mathcal{L}(W, V)$.
$$\textbf{Q.E.D.}$$