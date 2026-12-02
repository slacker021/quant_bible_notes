---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be a nonzero finite-dimensional inner product space over $\mathbb{F}$ with additive identity $0_V \in V$ and inner product $\langle \cdot, \cdot \rangle$ ([[Chapter 1 - Inner Products and Norms]]), and let $T \in \mathcal{L}(V)$ be a self-adjoint operator, meaning $T = T^*$ ([[Proof of Linearity of the Adjoint Map]]). Taking $V = \mathbb{C}^2$ with the standard inner product and $T(z_1, z_2) := (2z_1 + (1 + i)z_2, (1 - i)z_1 + 2z_2)$ gives $T^* = T$ and eigenvalues $2 + \sqrt{2}, 2 - \sqrt{2} \in \mathbb{R}$, providing an explicit **Non-Vacuity Witness**.

---
### Reality of Eigenvalues
If $\mathbb{F} = \mathbb{R}$, then every scalar in $\mathbb{F}$—and in particular every eigenvalue of $T$—belongs to $\mathbb{R}$ by definition. Assume now $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ in general, and let $\lambda \in \mathbb{F}$ be an eigenvalue of $T$. By definition of an eigenvalue ([[Chapter 1 - Invariant Subspaces]]), there exists a nonzero vector $v \in V$ ($v \neq 0_V$) such that:
$$
\begin{gather}
Tv = \lambda v. \tag{1}
\end{gather}
Because $v \neq 0_V$, positive-definiteness of the inner product on $V$ ([[Chapter 1 - Inner Products and Norms]]) implies $\|v\|^2 = \langle v, v \rangle > 0$. Using homogeneity in the first slot of the inner product, step 1, the defining property of the adjoint $T^*$, self-adjointness $T^* = T$, step 1 again, and conjugate homogeneity in the second slot of the inner product yields:
$$
\begin{gather}
\lambda \|v\|^2 = \lambda \langle v, v \rangle = \langle \lambda v, v \rangle = \langle Tv, v \rangle = \langle v, T^*v \rangle = \langle v, Tv \rangle = \langle v, \lambda v \rangle = \overline{\lambda}\langle v, v \rangle = \overline{\lambda}\|v\|^2. \tag{2}
\end{gather}
Subtracting $\overline{\lambda}\|v\|^2$ from both sides of step 2 gives $(\lambda - \overline{\lambda})\|v\|^2 = 0_{\mathbb{F}}$. Because $\|v\|^2 > 0$, dividing by $\|v\|^2$ forces $\lambda = \overline{\lambda}$, which means $\lambda \in \mathbb{R}$.
$$\textbf{Q.E.D.}$$