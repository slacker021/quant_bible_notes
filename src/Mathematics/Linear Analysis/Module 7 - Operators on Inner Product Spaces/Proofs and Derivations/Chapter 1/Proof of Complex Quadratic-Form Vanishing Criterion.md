---
dg-publish: true
---
Let $V$ be a nonzero finite-dimensional complex inner product space over $\mathbb{C}$ with inner product $\langle \cdot, \cdot \rangle : V \times V \to \mathbb{C}$ and induced norm $\|v\| := \sqrt{\langle v, v \rangle}$ ([[Chapter 1 - Inner Products and Norms]]), and let $T \in \mathcal{L}(V)$ be a linear operator on $V$. Taking $V = \mathbb{C}^2$ with the standard Euclidean inner product and $T \in \mathcal{L}(\mathbb{C}^2)$ defined by $T(z_1, z_2) := (z_1, 0)$—a nonzero linear operator for which $\langle T(1, 0), (1, 0) \rangle = 1 \neq 0$—supplies an explicit **Non-Vacuity Witness** satisfying all standing hypotheses.

---
### Sufficiency ($T = 0 \implies \langle Tv, v \rangle = 0$ for all $v \in V$)
Suppose $T = 0$. Then $Tv = 0_V$ for every $v \in V$. By additivity and homogeneity in the first slot of the inner product ([[Proof of Elementary Algebraic Properties of an Inner Product]]),
$$
\langle Tv, v \rangle = \langle 0_V, v \rangle = 0 \qquad \forall v \in V.
$$

---
### Necessity ($\langle Tv, v \rangle = 0$ for all $v \in V \implies T = 0$)
1. **Complex Polarization Identity for Operators:** Let $u, w \in V$ be arbitrary. Using the linearity of $T$, additivity in both slots of $\langle \cdot, \cdot \rangle$, homogeneity in the first slot, and conjugate homogeneity in the second slot ([[Chapter 1 - Inner Products and Norms]]), expand the four quadratic-form terms:
$$
\begin{align}
\langle T(u + w), u + w \rangle &= \langle Tu, u \rangle + \langle Tu, w \rangle + \langle Tw, u \rangle + \langle Tw, w \rangle, \\[2mm]
\langle T(u - w), u - w \rangle &= \langle Tu, u \rangle - \langle Tu, w \rangle - \langle Tw, u \rangle + \langle Tw, w \rangle, \\[2mm]
\langle T(u + iw), u + iw \rangle &= \langle Tu, u \rangle - i\langle Tu, w \rangle + i\langle Tw, u \rangle + \langle Tw, w \rangle, \\[2mm]
\langle T(u - iw), u - iw \rangle &= \langle Tu, u \rangle + i\langle Tu, w \rangle - i\langle Tw, u \rangle + \langle Tw, w \rangle,
\end{align}
$$
   where the cross terms in the last two equations use $\langle Tu, \pm iw \rangle = \overline{(\pm i)}\langle Tu, w \rangle = \mp i\langle Tu, w \rangle$, $\langle T(\pm iw), u \rangle = \pm i\langle Tw, u \rangle$, and $\langle T(\pm iw), \pm iw \rangle = (\pm i)\overline{(\pm i)}\langle Tw, w \rangle = |i|^2 \langle Tw, w \rangle = \langle Tw, w \rangle$. Subtracting the second equation from the first and the fourth from the third yields:
$$
\begin{align}
\langle T(u + w), u + w \rangle - \langle T(u - w), u - w \rangle &= 2\langle Tu, w \rangle + 2\langle Tw, u \rangle, \\[2mm]
\langle T(u + iw), u + iw \rangle - \langle T(u - iw), u - iw \rangle &= -2i\langle Tu, w \rangle + 2i\langle Tw, u \rangle.
\end{align}
$$
   Multiplying the first difference by $\frac{1}{4}$ and the second by $\frac{i}{4}$ (noting that $i(-2i) = 2$ and $i(2i) = -2$) and adding produces the complex polarization identity:
$$
\begin{gather}
\langle Tu, w \rangle = \frac{\langle T(u + w), u + w \rangle - \langle T(u - w), u - w \rangle}{4} + \frac{\langle T(u + iw), u + iw \rangle - \langle T(u - iw), u - iw \rangle}{4}\, i. \tag{1}
\end{gather}
$$
2. **Vanishing of $T$:** Assume $\langle Tv, v \rangle = 0$ for every $v \in V$. For any $u, w \in V$, each of the four vectors $u + w$, $u - w$, $u + iw$, and $u - iw$ belongs to $V$, so every term on the right-hand side of step 1 equals $0$. Consequently,
$$
\langle Tu, w \rangle = 0 \qquad \forall u, w \in V. \tag{2}
$$
   Fix an arbitrary $u \in V$ and instantiate $w := Tu \in V$ in step 2. This yields $\|Tu\|^2 = \langle Tu, Tu \rangle = 0$. By definiteness of the inner product ([[Chapter 1 - Inner Products and Norms]]), $Tu = 0_V$. Because $u \in V$ was arbitrary, $T = 0$.
$$\textbf{Q.E.D.}$$