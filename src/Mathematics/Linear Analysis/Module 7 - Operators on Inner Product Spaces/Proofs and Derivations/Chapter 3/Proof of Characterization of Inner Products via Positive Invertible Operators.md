---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field, and let $V$ be a nonzero finite-dimensional inner product space over $\mathbb{F}$ with inner product $\langle \cdot, \cdot \rangle$ ([[Chapter 1 - Inner Products and Norms]]). For any $T \in \mathcal{L}(V)$, define $\langle \cdot, \cdot \rangle_T : V \times V \to \mathbb{F}$ by $\langle u, v \rangle_T := \langle Tu, v \rangle$ for all $u, v \in V$. Taking $V = \mathbb{F}^2$ with the Euclidean inner product and $T(x_1, x_2) := (2x_1, 3x_2)$ yields an invertible positive operator on $V$ for which $\langle (x_1, x_2), (y_1, y_2) \rangle_T = 2x_1 \overline{y_1} + 3x_2 \overline{y_2}$ is an inner product on $V$, providing an explicit **Non-Vacuity Witness** satisfying all hypotheses simultaneously.

---
### Part (a): Characterization of $\langle \cdot, \cdot \rangle_T$ as an Inner Product

#### Forward Direction ($\langle \cdot, \cdot \rangle_T$ Is an Inner Product $\implies T$ Is Positive and Invertible)
Suppose $\langle \cdot, \cdot \rangle_T$ is an inner product on $V$.

1. **Positivity of $T$:** By positivity of $\langle \cdot, \cdot \rangle_T$, $\langle Tv, v \rangle = \langle v, v \rangle_T \ge 0$ for every $v \in V$. Moreover, by conjugate symmetry of $\langle \cdot, \cdot \rangle_T$ and $\langle \cdot, \cdot \rangle$, for all $u, v \in V$:
   $$
   \langle Tu, v \rangle = \langle u, v \rangle_T = \overline{\langle v, u \rangle_T} = \overline{\langle Tv, u \rangle} = \langle u, Tv \rangle.
   $$
   By uniqueness of the adjoint ([[Chapter 1 - Self-Adjoint and Normal Operators]]), $T^* = T$, so $T$ is self-adjoint. Hence $T$ is a positive operator on $V$ with respect to $\langle \cdot, \cdot \rangle$.

2. **Invertibility of $T$:** Let $v \in \operatorname{null} T$, so $Tv = 0_V$. Then:
   $$
   \langle v, v \rangle_T = \langle Tv, v \rangle = \langle 0_V, v \rangle = 0.
   $$
   By definiteness of the inner product $\langle \cdot, \cdot \rangle_T$, $v = 0_V$. Thus $\operatorname{null} T = \{0_V\}$, so $T$ is injective. Because $V$ is finite-dimensional and $T \in \mathcal{L}(V)$, injectivity implies that $T$ is invertible.

#### Reverse Direction ($T$ Is Positive and Invertible $\implies \langle \cdot, \cdot \rangle_T$ Is an Inner Product)
Suppose $T \in \mathcal{L}(V)$ is a positive invertible operator with respect to $\langle \cdot, \cdot \rangle$. Verify each inner product axiom ([[Chapter 1 - Inner Products and Norms]]) for $\langle \cdot, \cdot \rangle_T$:

1. **Positivity:** Because $T$ is positive, $\langle v, v \rangle_T = \langle Tv, v \rangle \ge 0$ for all $v \in V$.
2. **Definiteness:** If $v \in V$ satisfies $\langle v, v \rangle_T = 0$, then $\langle Tv, v \rangle = 0$. Because $T$ is positive, $T$ admits a unique positive square root $\sqrt{T}$ ([[Chapter 3 - Positive Operators]]), whence:
   $$
   0 = \langle Tv, v \rangle = \langle \sqrt{T}\sqrt{T} v, v \rangle = \langle \sqrt{T} v, \sqrt{T} v \rangle = \|\sqrt{T} v\|^2,
   $$
   so $\sqrt{T} v = 0_V$ and $Tv = \sqrt{T}(\sqrt{T} v) = 0_V$. Since $T$ is invertible, $\operatorname{null} T = \{0_V\}$, yielding $v = 0_V$. Conversely, $\langle 0_V, 0_V \rangle_T = \langle T(0_V), 0_V \rangle = \langle 0_V, 0_V \rangle = 0$.
3. **Additivity in the first slot:** For all $u_1, u_2, v \in V$, linearity of $T$ and additivity of $\langle \cdot, \cdot \rangle$ give:
   $$
   \langle u_1 + u_2, v \rangle_T = \langle T(u_1 + u_2), v \rangle = \langle Tu_1 + Tu_2, v \rangle = \langle Tu_1, v \rangle + \langle Tu_2, v \rangle = \langle u_1, v \rangle_T + \langle u_2, v \rangle_T.
   $$
4. **Homogeneity in the first slot:** For all $\alpha \in \mathbb{F}$ and $u, v \in V$, linearity of $T$ and homogeneity of $\langle \cdot, \cdot \rangle$ give:
   $$
   \langle \alpha u, v \rangle_T = \langle T(\alpha u), v \rangle = \langle \alpha (Tu), v \rangle = \alpha \langle Tu, v \rangle = \alpha \langle u, v \rangle_T.
   $$
5. **Conjugate symmetry:** Because $T$ is positive, $T$ is self-adjoint ($T^* = T$). For all $u, v \in V$:
   $$
   \langle u, v \rangle_T = \langle Tu, v \rangle = \langle u, T^* v \rangle = \langle u, Tv \rangle = \overline{\langle Tv, u \rangle} = \overline{\langle v, u \rangle_T}.
   $$

Thus $\langle \cdot, \cdot \rangle_T$ is an inner product on $V$.

---
### Part (b): Representation of Arbitrary Inner Products on $V$
Let $\langle \cdot, \cdot \rangle'$ be an arbitrary inner product on $V$. For each fixed $u \in V$, define $\varphi_u : V \to \mathbb{F}$ by:
$$
\varphi_u(v) := \langle v, u \rangle' \qquad \forall v \in V.
$$
Because $\langle \cdot, \cdot \rangle'$ is an inner product on $V$, $\varphi_u$ is additive and homogeneous in $v$, so $\varphi_u \in V'$ (the dual space of $V$). Because $V$ is a finite-dimensional inner product space with respect to $\langle \cdot, \cdot \rangle$, the Riesz Representation Theorem guarantees the existence of a unique vector $w_u \in V$ such that $\varphi_u(v) = \langle v, w_u \rangle$ for all $v \in V$. Define $T : V \to V$ by $Tu := w_u$ for every $u \in V$. Taking conjugates gives:
$$
\begin{gather}
\langle Tu, v \rangle = \overline{\langle v, Tu \rangle} = \overline{\varphi_u(v)} = \overline{\langle v, u \rangle'} = \langle u, v \rangle' \qquad \forall u, v \in V. \tag{1}
\end{gather}
$$

To verify linearity of $T$, let $u_1, u_2 \in V$ and $\alpha \in \mathbb{F}$. For every $v \in V$, step 1 and linearity of $\langle \cdot, \cdot \rangle'$ in the first slot yield:
$$
\langle T(u_1 + \alpha u_2), v \rangle = \langle u_1 + \alpha u_2, v \rangle' = \langle u_1, v \rangle' + \alpha \langle u_2, v \rangle' = \langle Tu_1, v \rangle + \alpha \langle Tu_2, v \rangle = \langle Tu_1 + \alpha Tu_2, v \rangle.
$$
Setting $v := T(u_1 + \alpha u_2) - (Tu_1 + \alpha Tu_2)$ gives $\|v\|^2 = \langle v, v \rangle = 0$, whence $v = 0_V$ by definiteness of $\langle \cdot, \cdot \rangle$. Hence $T(u_1 + \alpha u_2) = Tu_1 + \alpha Tu_2$, so $T \in \mathcal{L}(V)$.

Finally, step 1 states that $\langle \cdot, \cdot \rangle_T = \langle \cdot, \cdot \rangle'$, which is an inner product on $V$. Applying Part (a) shows that $T$ is a positive invertible operator on $V$ with respect to $\langle \cdot, \cdot \rangle$.
$$\textbf{Q.E.D.}$$
