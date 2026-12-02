---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ and $W$ be nonzero finite-dimensional inner product spaces over $\mathbb{F}$ with additive identities $0_V \in V$ and $0_W \in W$ ([[Chapter 1 - Inner Products and Norms]]), and let $T \in \mathcal{L}(V, W)$ be a linear map with adjoint $T^* \in \mathcal{L}(W, V)$ ([[Proof of Linearity of the Adjoint Map]]). Taking $V = W = \mathbb{R}^2$ with the Euclidean inner product and $T(x_1, x_2) := (x_1, 0)$ yields $T^* = T$, $\operatorname{null} T = \operatorname{null} T^* = \operatorname{span}((0, 1)) = (\operatorname{range} T)^\perp$, and $\operatorname{range} T = \operatorname{range} T^* = \operatorname{span}((1, 0)) = (\operatorname{null} T)^\perp$, providing an explicit **Non-Vacuity Witness**.

---
### (a) $\operatorname{null} T^* = (\operatorname{range} T)^\perp$
Let $w \in W$ be arbitrary. By positive-definiteness of the inner product on $V$ ([[Chapter 1 - Inner Products and Norms]]) and the defining property of $T^*$, a vector $u \in V$ equals $0_V$ if and only if $\langle v, u \rangle = 0_{\mathbb{F}}$ for all $v \in V$ (setting $v = u$ for the converse). Applying this to $u = T^*w$ yields the chain of equivalences:
$$
\begin{align*}
w \in \operatorname{null} T^* &\iff T^*w = 0_V \\
&\iff \langle v, T^*w \rangle = 0_{\mathbb{F}} \quad \forall v \in V \\
&\iff \langle Tv, w \rangle = 0_{\mathbb{F}} \quad \forall v \in V \\
&\iff w \in (\operatorname{range} T)^\perp,
\end{align*}
$$
where the final equivalence uses the definition of $\operatorname{range} T$ ([[Chapter 2 - Null Spaces and Ranges]]) and the orthogonal complement ([[Chapter 3 - Orthogonal Complements and Minimization Problems]]). Hence:
$$
\begin{gather}
\operatorname{null} T^* = (\operatorname{range} T)^\perp. \tag{1}
\end{gather}

---
### (d) $\operatorname{range} T = (\operatorname{null} T^*)^\perp$
By [[Proof that the Range Is a Subspace]], $\operatorname{range} T$ is a subspace of $W$. Because $W$ is finite-dimensional, $\operatorname{range} T$ is a finite-dimensional subspace of $W$ ([[Chapter 2 - Finite-Dimensional Vector Spaces]]). Taking the orthogonal complement of both sides of step 1 and applying [[Proof of Double Orthogonal Complement Recovery]] to $\operatorname{range} T$ gives:
$$
\begin{gather}
(\operatorname{null} T^*)^\perp = \bigl((\operatorname{range} T)^\perp\bigr)^\perp = \operatorname{range} T. \tag{2}
\end{gather}

---
### (c) $\operatorname{null} T = (\operatorname{range} T^*)^\perp$
Because $T^* \in \mathcal{L}(W, V)$ is a linear map between finite-dimensional inner product spaces ([[Proof of Linearity of the Adjoint Map]]), step 1 may be applied with $T^*$ in place of $T$. Invoking the involution identity $(T^*)^* = T$ from part (c) of [[Proof of Algebraic Properties of the Adjoint]] yields:
$$
\begin{gather}
\operatorname{null} T = \operatorname{null}((T^*)^*) = (\operatorname{range} T^*)^\perp. \tag{3}
\end{gather}

---
### (b) $\operatorname{range} T^* = (\operatorname{null} T)^\perp$
Similarly, applying step 2 with $T^* \in \mathcal{L}(W, V)$ in place of $T$ and invoking $(T^*)^* = T$ from part (c) of [[Proof of Algebraic Properties of the Adjoint]] yields:
$$
\begin{gather}
\operatorname{range} T^* = (\operatorname{null}((T^*)^*))^\perp = (\operatorname{null} T)^\perp. \tag{4}
\end{gather}

Steps 1, 4, 3, and 2 establish parts (a), (b), (c), and (d) respectively.
$$\textbf{Q.E.D.}$$