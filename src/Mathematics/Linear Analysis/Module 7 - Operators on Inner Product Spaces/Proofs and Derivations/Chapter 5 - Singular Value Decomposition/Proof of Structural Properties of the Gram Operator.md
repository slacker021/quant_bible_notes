---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ and $W$ be finite-dimensional inner product spaces over $\mathbb{F}$ with additive identities $0_V \in V$ and $0_W \in W$, inner products $\langle \cdot, \cdot \rangle_V$ and $\langle \cdot, \cdot \rangle_W$, and induced norms $\|\cdot\|_V$ and $\|\cdot\|_W$ ([[Chapter 1 - Inner Products and Norms]]), and let $T \in \mathcal{L}(V, W)$ be a linear map with adjoint $T^* \in \mathcal{L}(W, V)$ ([[Proof of Linearity of the Adjoint Map]]). Taking $V = \mathbb{R}^2$ and $W = \mathbb{R}^3$ with their Euclidean inner products and $T(x_1, x_2) := (x_1, 0, 0)$ yields $T^*(y_1, y_2, y_3) = (y_1, 0)$ and $(T^*T)(x_1, x_2) = (x_1, 0)$, which is a positive operator on $\mathbb{R}^2$ satisfying $\operatorname{null}(T^*T) = \operatorname{null} T = \operatorname{span}((0, 1))$, $\operatorname{range}(T^*T) = \operatorname{range} T^* = \operatorname{span}((1, 0))$, and $\dim \operatorname{range} T = \dim \operatorname{range} T^* = \dim \operatorname{range}(T^*T) = 1$, providing an explicit **Non-Vacuity Witness**.

---
### Boundary Case ($\dim V = 0$ or $\dim W = 0$)
If $\dim V = 0$, then $V = \{0_V\}$ ([[Proof of Uniqueness of Basis Classification]]), so $T = 0_{\mathcal{L}(V, W)}$, $T^* = 0_{\mathcal{L}(W, V)}$, and $T^*T = 0_{\mathcal{L}(V)}$. The zero operator $0_{\mathcal{L}(V)}$ is self-adjoint and satisfies $\langle 0_{\mathcal{L}(V)} 0_V, 0_V \rangle_V = 0_{\mathbb{F}} \ge 0$, so $T^*T$ is positive; moreover, $\operatorname{null}(T^*T) = \{0_V\} = \operatorname{null} T$, $\operatorname{range}(T^*T) = \{0_V\} = \operatorname{range} T^*$, and $\dim \operatorname{range} T = \dim \operatorname{range} T^* = \dim \operatorname{range}(T^*T) = 0$.

If $\dim W = 0$ and $\dim V \ge 1$, then $W = \{0_W\}$, so $T = 0_{\mathcal{L}(V, W)}$, $T^* = 0_{\mathcal{L}(W, V)}$, and $T^*T = 0_{\mathcal{L}(V)}$. Again $T^*T$ is positive on $V$, $\operatorname{null}(T^*T) = V = \operatorname{null} T$, $\operatorname{range}(T^*T) = \{0_V\} = \operatorname{range} T^*$, and $\dim \operatorname{range} T = \dim \operatorname{range} T^* = \dim \operatorname{range}(T^*T) = 0$. Assume henceforth that $\dim V \ge 1$ and $\dim W \ge 1$.

---
### (a) Positivity of $T^*T$
By parts (b) and (c) of [[Proof of Algebraic Properties of the Adjoint]], the operator $T^*T \in \mathcal{L}(V)$ satisfies
$$
\begin{gather}
(T^*T)^* = T^*(T^*)^* = T^*T, \tag{1}
\end{gather}
$$
so $T^*T$ is self-adjoint on $V$ ([[Chapter 1 - Self-Adjoint and Normal Operators]]). For every $v \in V$, the defining property of the adjoint and the definition of the induced norm yield
$$
\langle (T^*T)v, v \rangle_V = \langle T^*(Tv), v \rangle_V = \langle Tv, Tv \rangle_W = \|Tv\|_W^2 \ge 0.
$$
Because $T^*T$ is self-adjoint and has a nonnegative quadratic form on $V$, $T^*T$ is a positive operator on $V$ ([[Chapter 3 - Positive Operators]]).

---
### (b) Kernel Equality: $\operatorname{null}(T^*T) = \operatorname{null} T$
To prove $\operatorname{null}(T^*T) \subseteq \operatorname{null} T$, let $v \in \operatorname{null}(T^*T)$ be arbitrary, so $(T^*T)v = 0_V$. Using the defining property of the adjoint and [[Proof of Elementary Algebraic Properties of an Inner Product]],
$$
\|Tv\|_W^2 = \langle Tv, Tv \rangle_W = \langle (T^*T)v, v \rangle_V = \langle 0_V, v \rangle_V = 0_{\mathbb{F}}.
$$
By positive-definiteness of the induced norm ([[Chapter 1 - Inner Products and Norms]]), $Tv = 0_W$, and hence $v \in \operatorname{null} T$.

For the reverse inclusion $\operatorname{null} T \subseteq \operatorname{null}(T^*T)$, let $v \in \operatorname{null} T$ be arbitrary, so $Tv = 0_W$. By linearity of $T^*$,
$$
(T^*T)v = T^*(Tv) = T^*(0_W) = 0_V,
$$
which shows that $v \in \operatorname{null}(T^*T)$. Combining both inclusions yields
$$
\begin{gather}
\operatorname{null}(T^*T) = \operatorname{null} T. \tag{2}
\end{gather}
$$

---
### (c) Range Equality: $\operatorname{range}(T^*T) = \operatorname{range} T^*$
Because $V$ and $W$ are nonzero finite-dimensional inner product spaces, all preconditions of [[Proof of Four Fundamental Subspace Relations for the Adjoint]] hold for both $T^*T \in \mathcal{L}(V)$ and $T \in \mathcal{L}(V, W)$. Applying part (b) of [[Proof of Four Fundamental Subspace Relations for the Adjoint]] to $T^*T$, substituting step 1 and step 2, and then applying part (b) of [[Proof of Four Fundamental Subspace Relations for the Adjoint]] to $T$ produces
$$
\begin{gather}
\operatorname{range}(T^*T) = \operatorname{range}((T^*T)^*) = (\operatorname{null}(T^*T))^\perp = (\operatorname{null} T)^\perp = \operatorname{range} T^*. \tag{3}
\end{gather}
$$

---
### (d) Rank Equality: $\dim \operatorname{range} T = \dim \operatorname{range} T^* = \dim \operatorname{range}(T^*T)$
Applying part (d) of [[Proof of Four Fundamental Subspace Relations for the Adjoint]] to $T$ gives $\operatorname{range} T = (\operatorname{null} T^*)^\perp$. By [[Proof that the Null Space Is a Subspace]], $\operatorname{null} T^*$ is a subspace of the finite-dimensional inner product space $W$. All preconditions of [[Proof of Dimension of the Orthogonal Complement]] and [[Proof of the Fundamental Theorem of Linear Maps]] (applied to $T^* \in \mathcal{L}(W, V)$) therefore hold, yielding
$$
\dim \operatorname{range} T = \dim\bigl((\operatorname{null} T^*)^\perp\bigr) = \dim W - \dim \operatorname{null} T^* = \dim \operatorname{range} T^*.
$$
Finally, taking dimensions on both sides of step 3 gives $\dim \operatorname{range} T^* = \dim \operatorname{range}(T^*T)$, completing the chain of equalities.
$$\textbf{Q.E.D.}$$