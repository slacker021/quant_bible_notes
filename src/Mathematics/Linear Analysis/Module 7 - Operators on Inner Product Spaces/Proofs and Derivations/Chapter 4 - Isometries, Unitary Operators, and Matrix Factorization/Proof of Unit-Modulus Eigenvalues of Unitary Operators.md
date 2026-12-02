---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be a finite-dimensional inner product space over $\mathbb{F}$ with additive identity $0_V \in V$, inner product $\langle \cdot, \cdot \rangle$, and induced norm $\|\cdot\|$ ([[Chapter 1 - Inner Products and Norms]]), let $S \in \mathcal{L}(V)$ be a unitary operator, and let $\lambda \in \mathbb{F}$ be an eigenvalue of $S$. Taking $V = \mathbb{C}^2$ with the Euclidean inner product and $S(z_1, z_2) := (iz_1, -z_2)$—which is unitary ($S^* S = S S^* = I_{\mathbb{C}^2}$) and has eigenvalues $\lambda_1 = i$ and $\lambda_2 = -1$ satisfying $|\lambda_1| = |i| = 1$ and $|\lambda_2| = |-1| = 1$—supplies an explicit **Non-Vacuity Witness** satisfying all hypotheses.

---
### Derivation of Unit Modulus
Because $\lambda$ is an eigenvalue of $S$, there exists a nonzero eigenvector $v \in V \setminus \{0_V\}$ such that:
$$
\begin{gather}
Sv = \lambda v. \tag{1}
\end{gather}
$$
(In particular, existence of an eigenvalue forces $\dim V \ge 1$.) Because $v \neq 0_V$, definiteness of the inner product ([[Chapter 1 - Inner Products and Norms]]) implies $\|v\| > 0$. Because $S$ is a unitary operator, $S$ is an isometry, so $\|Sv\| = \|v\|$. Applying the homogeneity of the norm ([[Proof of Elementary Properties of the Induced Norm]]) to step 1 yields:
$$
|\lambda|\|v\| = \|\lambda v\| = \|Sv\| = \|v\|.
$$
Dividing both sides by $\|v\| > 0$ gives $|\lambda| = 1$.
$$\textbf{Q.E.D.}$$