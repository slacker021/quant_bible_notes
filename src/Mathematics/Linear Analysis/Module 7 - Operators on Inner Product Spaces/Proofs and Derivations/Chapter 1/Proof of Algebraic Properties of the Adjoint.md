---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]], let $V$, $W$, and $U$ be nonzero finite-dimensional [[Chapter 1 - Inner Products and Norms|inner product spaces]] over $\mathbb{F}$ with inner products denoted $\langle \cdot, \cdot \rangle$, and let $T \in \mathcal{L}(V, W)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear map]]. By the [[Proof of Linearity of the Adjoint Map|linearity of the adjoint map]] and the [[Proof of the Riesz Representation Theorem|Riesz representation theorem]], the adjoint $T^* \in \mathcal{L}(W, V)$ is the unique linear map satisfying $\langle Tv, w \rangle = \langle v, T^*w \rangle$ for all $v \in V$ and $w \in W$. Taking $V = W = U = \mathbb{C}^2$ with the standard inner product, $T = 2I$, $S = iI$, and $\lambda = 1 + i$ gives $(S+T)^* = (2 - i)I = S^* + T^*$, $(\lambda T)^* = (2 - 2i)I = \overline{\lambda}T^*$, $(T^*)^* = 2I = T$, $(ST)^* = -2iI = T^*S^*$, $I^* = I$, and $(T^*)^{-1} = \frac{1}{2}I = (T^{-1})^*$, providing an explicit **Non-Vacuity Witness**.

---
### (a) Additivity: $(S + T)^* = S^* + T^*$
Let $S \in \mathcal{L}(V, W)$ be arbitrary. For every $v \in V$ and every $w \in W$, linearity of the inner product in the first slot, the defining property of the adjoint, and additivity in the second slot yield:
$$
\begin{gather}
\langle (S + T)v, w \rangle = \langle Sv + Tv, w \rangle = \langle Sv, w \rangle + \langle Tv, w \rangle = \langle v, S^*w \rangle + \langle v, T^*w \rangle = \langle v, (S^* + T^*)w \rangle. \tag{1}
\end{gather}
By the uniqueness clause of the [[Proof of the Riesz Representation Theorem|Riesz representation theorem]] applied to the functional $v \mapsto \langle (S + T)v, w \rangle$ on the finite-dimensional space $V$, step 1 forces $(S + T)^*w = (S^* + T^*)w$ for every $w \in W$, so $(S + T)^* = S^* + T^*$.

---
### (b) Conjugate Homogeneity: $(\lambda T)^* = \overline{\lambda}T^*$
Let $\lambda \in \mathbb{F}$ be arbitrary. For every $v \in V$ and every $w \in W$, homogeneity in the first slot and conjugate homogeneity in the second slot of the [[Chapter 1 - Inner Products and Norms|inner product]] give:
$$
\begin{gather}
\langle (\lambda T)v, w \rangle = \lambda \langle Tv, w \rangle = \lambda \langle v, T^*w \rangle = \langle v, \overline{\lambda}T^*w \rangle. \tag{2}
\end{gather}
By uniqueness of the Riesz representation vector in $V$, step 2 implies $(\lambda T)^*w = (\overline{\lambda}T^*)w$ for every $w \in W$, whence $(\lambda T)^* = \overline{\lambda}T^*$.

---
### (c) Involution: $(T^*)^* = T$
Because $T^* \in \mathcal{L}(W, V)$ by the [[Proof of Linearity of the Adjoint Map|linearity of the adjoint map]] and $W$ is a finite-dimensional inner product space, the adjoint $(T^*)^* \in \mathcal{L}(V, W)$ is well-defined. For every $w \in W$ and every $v \in V$, conjugate symmetry of the [[Chapter 1 - Inner Products and Norms|inner product]] and the defining property of $T^*$ yield:
$$
\begin{gather}
\langle T^*w, v \rangle = \overline{\langle v, T^*w \rangle} = \overline{\langle Tv, w \rangle} = \langle w, Tv \rangle. \tag{3}
\end{gather}
By uniqueness of the Riesz representation vector in $W$ for the functional $w \mapsto \langle T^*w, v \rangle$, step 3 gives $(T^*)^*v = Tv$ for every $v \in V$, so $(T^*)^* = T$.

---
### (d) Contravariance of Composition: $(ST)^* = T^*S^*$
Let $S \in \mathcal{L}(W, U)$ be arbitrary. Then $ST \in \mathcal{L}(V, U)$, so $(ST)^* \in \mathcal{L}(U, V)$, while $S^* \in \mathcal{L}(U, W)$ and $T^* \in \mathcal{L}(W, V)$ yield $T^*S^* \in \mathcal{L}(U, V)$. For every $v \in V$ and every $u \in U$:
$$
\begin{gather}
\langle (ST)v, u \rangle = \langle S(Tv), u \rangle = \langle Tv, S^*u \rangle = \langle v, T^*(S^*u) \rangle = \langle v, (T^*S^*)u \rangle. \tag{4}
\end{gather}
By uniqueness of the Riesz representation vector in $V$, step 4 gives $(ST)^*u = (T^*S^*)u$ for every $u \in U$, so $(ST)^* = T^*S^*$.

---
### (e) Identity Operator: $I_V^* = I_V$
Let $I_V \in \mathcal{L}(V)$ denote the identity operator on $V$. For all $u, v \in V$:
$$
\begin{gather}
\langle I_V u, v \rangle = \langle u, v \rangle = \langle u, I_V v \rangle. \tag{5}
\end{gather}
By uniqueness of the Riesz representation vector in $V$, step 5 implies $I_V^* v = I_V v$ for every $v \in V$, hence $I_V^* = I_V$.

---
### (f) Invertibility and Inverse: $(T^*)^{-1} = (T^{-1})^*$
Suppose $T \in \mathcal{L}(V, W)$ is [[Chapter 4 - Invertibility and Isomorphisms|invertible]], with inverse $T^{-1} \in \mathcal{L}(W, V)$. By the [[Proof of Linearity of the Adjoint Map|linearity of the adjoint map]], $(T^{-1})^* \in \mathcal{L}(V, W)$. Applying parts (d) and (e) to the identities $T^{-1}T = I_V$ and $TT^{-1} = I_W$ gives:
$$
\begin{gather}
T^*(T^{-1})^* = (T^{-1}T)^* = I_V^* = I_V, \qquad (T^{-1})^* T^* = (TT^{-1})^* = I_W^* = I_W. \tag{6}
\end{gather}
Step 6 shows that $(T^{-1})^*$ is a [[Chapter 4 - Invertibility and Isomorphisms|two-sided inverse]] of $T^*$. Therefore $T^*$ is invertible and $(T^*)^{-1} = (T^{-1})^*$.
$$\textbf{Q.E.D.}$$