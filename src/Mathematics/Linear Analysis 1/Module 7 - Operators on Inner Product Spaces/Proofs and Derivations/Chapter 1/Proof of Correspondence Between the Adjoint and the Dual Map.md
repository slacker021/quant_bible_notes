---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]], let $V$ and $W$ be nonzero finite-dimensional inner product spaces over $\mathbb{F}$ with [[Chapter 6 - Duality|dual spaces]] $V' := \mathcal{L}(V, \mathbb{F})$ and $W' := \mathcal{L}(W, \mathbb{F})$, and let $T \in \mathcal{L}(V, W)$ be a linear map with [[Proof of Linearity of the Adjoint Map|adjoint]] $T^* \in \mathcal{L}(W, V)$ and [[Chapter 6 - Duality|dual map]] $T' \in \mathcal{L}(W', V')$ defined by $(T'\psi)(v) := \psi(Tv)$ for all $\psi \in W'$ and $v \in V$. Because $V$ and $W$ are finite-dimensional inner product spaces, the [[Proof of the Riesz Representation Theorem|Riesz Representation Theorem]] identifies $V$ with $V'$ via $u \mapsto \varphi_u$, where $\varphi_u(v) := \langle v, u \rangle$ for all $v \in V$, and identifies $W$ with $W'$ via $w \mapsto \varphi_w$, where $\varphi_w(y) := \langle y, w \rangle$ for all $y \in W$. Taking $V = \mathbb{R}^2$ and $W = \mathbb{R}$ with their Euclidean inner products, $T(x_1, x_2) := 2x_1 - x_2$, $T^*(y) = (2y, -y)$, and $w = 3 \in \mathbb{R}$ gives $(T'(\varphi_3))(x_1, x_2) = \varphi_3(2x_1 - x_2) = 6x_1 - 3x_2 = \langle (x_1, x_2), (6, -3) \rangle = \varphi_{T^* 3}(x_1, x_2)$, providing an explicit **Non-Vacuity Witness**.

---
### Verification of the Intertwining Identity $T'(\varphi_w) = \varphi_{T^*w}$
Let $w \in W$ be arbitrary. Because $\varphi_w \in W'$ and $T' \in \mathcal{L}(W', V')$, the composition $T'(\varphi_w)$ is a linear functional in $V'$. Likewise, because $T^*w \in V$, $\varphi_{T^*w}$ is a linear functional in $V'$. For every $v \in V$, the definition of the dual map $T'$, the definition of $\varphi_w$, the defining property of the adjoint $T^*$, and the definition of $\varphi_{T^*w}$ yield:
$$
\begin{gather}
(T'(\varphi_w))(v) = \varphi_w(Tv) = \langle Tv, w \rangle = \langle v, T^*w \rangle = \varphi_{T^*w}(v). \tag{1}
\end{gather}
Because step 1 holds for every $v \in V$, the two linear functionals $T'(\varphi_w)$ and $\varphi_{T^*w}$ in $V'$ are equal:
$$
\begin{gather}
T'(\varphi_w) = \varphi_{T^*w} \qquad \forall w \in W. \tag{2}
\end{gather}
Step 2 shows that under the Riesz identifications $\Phi_V : V \to V'$ ($u \mapsto \varphi_u$) and $\Phi_W : W \to W'$ ($w \mapsto \varphi_w$), the diagram $T' \circ \Phi_W = \Phi_V \circ T^*$ commutes, so $T^*$ corresponds to $T'$.
$$\textbf{Q.E.D.}$$