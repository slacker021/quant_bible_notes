---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field, let $V$ be a nonzero finite-dimensional inner product space over $\mathbb{F}$ with [[Chapter 1 - Inner Products and Norms|inner product]] $\langle \cdot, \cdot \rangle : V \times V \to \mathbb{F}$ and induced norm $\|v\| := \sqrt{\langle v, v \rangle}$, and let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Self-Adjoint and Normal Operators|self-adjoint operator]], so $T = T^*$. Taking $V = \mathbb{R}^2$ with the Euclidean inner product and $T \in \mathcal{L}(\mathbb{R}^2)$ defined by $T(x_1, x_2) := (x_1, -x_2)$—a nonzero self-adjoint operator satisfying $\langle T(1, 0), (1, 0) \rangle = 1 \neq 0$—supplies an explicit **Non-Vacuity Witness** satisfying all hypotheses.

---
### Sufficiency ($T = 0 \implies \langle Tv, v \rangle = 0_{\mathbb{F}}$ for all $v \in V$)
Suppose $T = 0$. Then $Tv = 0_V$ for every $v \in V$, and [[Proof of Elementary Algebraic Properties of an Inner Product|homogeneity in the first slot of the inner product]] gives $\langle Tv, v \rangle = \langle 0_V, v \rangle = 0_{\mathbb{F}}$ for every $v \in V$.

---
### Necessity ($\langle Tv, v \rangle = 0_{\mathbb{F}}$ for all $v \in V \implies T = 0$)
Assume $\langle Tv, v \rangle = 0_{\mathbb{F}}$ for every $v \in V$. The argument proceeds by cases on $\mathbb{F}$.

1. **Complex Case ($\mathbb{F} = \mathbb{C}$):** Because $V$ is a nonzero finite-dimensional complex inner product space and $T \in \mathcal{L}(V)$, all preconditions of the [[Proof of Complex Quadratic-Form Vanishing Criterion|complex quadratic-form vanishing criterion]] hold. That result immediately yields $T = 0$.
2. **Real Case ($\mathbb{F} = \mathbb{R}$):** Assume $\mathbb{F} = \mathbb{R}$. For all $u, w \in V$, self-adjointness of $T$ and [[Chapter 1 - Inner Products and Norms|symmetry of the real inner product]] ($\langle x, y \rangle = \overline{\langle y, x \rangle} = \langle y, x \rangle$) give:
$$
\begin{gather}
\langle Tw, u \rangle = \langle w, T^*u \rangle = \langle w, Tu \rangle = \langle Tu, w \rangle. \tag{1}
\end{gather}
$$
   Expanding $\langle T(u + w), u + w \rangle$ and $\langle T(u - w), u - w \rangle$ by linearity of $T$ and bilinearity of the real inner product yields:
$$
\begin{align}
\langle T(u + w), u + w \rangle &= \langle Tu, u \rangle + \langle Tu, w \rangle + \langle Tw, u \rangle + \langle Tw, w \rangle, \\[2mm]
\langle T(u - w), u - w \rangle &= \langle Tu, u \rangle - \langle Tu, w \rangle - \langle Tw, u \rangle + \langle Tw, w \rangle.
\end{align}
$$
   Subtracting the second equation from the first and substituting step 1 produces $4\langle Tu, w \rangle = \langle T(u + w), u + w \rangle - \langle T(u - w), u - w \rangle$, whence:
$$
\begin{gather}
\langle Tu, w \rangle = \frac{\langle T(u + w), u + w \rangle - \langle T(u - w), u - w \rangle}{4} \qquad \forall u, w \in V. \tag{2}
\end{gather}
   For arbitrary $u, w \in V$, both $u + w$ and $u - w$ lie in $V$, so the hypothesis $\langle Tv, v \rangle = 0$ for all $v \in V$ forces the right-hand side of step 2 to vanish. Thus $\langle Tu, w \rangle = 0$ for all $u, w \in V$. Fixing an arbitrary $u \in V$ and setting $w := Tu \in V$ gives $\|Tu\|^2 = \langle Tu, Tu \rangle = 0$. By [[Chapter 1 - Inner Products and Norms|definiteness of the inner product]], $Tu = 0_V$. Because $u \in V$ was arbitrary, $T = 0$.
$$\textbf{Q.E.D.}$$