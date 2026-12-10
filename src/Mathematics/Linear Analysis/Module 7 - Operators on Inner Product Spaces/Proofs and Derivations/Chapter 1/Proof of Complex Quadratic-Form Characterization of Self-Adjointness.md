---
dg-publish: true
---
Let $V$ be a nonzero finite-dimensional complex inner product space over $\mathbb{C}$ with [[Chapter 1 - Inner Products and Norms|inner product]] $\langle \cdot, \cdot \rangle : V \times V \to \mathbb{C}$, and let $T \in \mathcal{L}(V)$ be a linear operator with [[Chapter 1 - Self-Adjoint and Normal Operators|adjoint]] $T^* \in \mathcal{L}(V)$. Taking $V = \mathbb{C}^2$ with the standard Euclidean inner product and $T \in \mathcal{L}(\mathbb{C}^2)$ defined by $T(z_1, z_2) := (2z_1 + iz_2, -iz_1 + 3z_2)$—a self-adjoint operator satisfying $\langle T(z_1, z_2), (z_1, z_2) \rangle = 2|z_1|^2 + 3|z_2|^2 + 2\operatorname{Re}(iz_2\overline{z_1}) \in \mathbb{R}$ for all $(z_1, z_2) \in \mathbb{C}^2$—supplies an explicit **Non-Vacuity Witness** satisfying all standing hypotheses.

For every $v \in V$, the [[Chapter 1 - Self-Adjoint and Normal Operators|defining property of the adjoint]] $T^*$ and [[Chapter 1 - Inner Products and Norms|conjugate symmetry of the inner product]] yield:
$$
\begin{gather}
\langle T^*v, v \rangle = \overline{\langle v, T^*v \rangle} = \overline{\langle Tv, v \rangle}. \tag{1}
\end{gather}
$$
By additivity in the first slot of the inner product and step 1, every $v \in V$ satisfies:
$$
\begin{gather}
\langle (T - T^*)v, v \rangle = \langle Tv, v \rangle - \langle T^*v, v \rangle = \langle Tv, v \rangle - \overline{\langle Tv, v \rangle}. \tag{2}
\end{gather}
$$
Because $V$ is a nonzero finite-dimensional complex inner product space and $T - T^* \in \mathcal{L}(V)$, the preconditions of the [[Proof of Complex Quadratic-Form Vanishing Criterion|complex quadratic-form vanishing criterion]] are satisfied for the operator $T - T^*$. Applying that criterion together with step 2 yields the equivalence chain:
$$
\begin{align}
T \text{ is self-adjoint} &\iff T = T^* \\
&\iff T - T^* = 0 \\
&\iff \langle (T - T^*)v, v \rangle = 0 \quad \forall v \in V \\
&\iff \langle Tv, v \rangle - \overline{\langle Tv, v \rangle} = 0 \quad \forall v \in V \\
&\iff \langle Tv, v \rangle = \overline{\langle Tv, v \rangle} \quad \forall v \in V \\
&\iff \langle Tv, v \rangle \in \mathbb{R} \quad \forall v \in V,
\end{align}
$$
where the final equivalence holds because a complex number equals its complex conjugate if and only if it is real.
$$\textbf{Q.E.D.}$$