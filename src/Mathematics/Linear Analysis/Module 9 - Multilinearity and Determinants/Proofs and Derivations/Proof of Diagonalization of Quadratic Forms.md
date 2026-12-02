---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be a finite-dimensional nonzero vector space over $\mathbb{F}$ of dimension $n := \dim V \ge 1$ ([[Chapter 3 - Dimension]]), and let $q : V \to \mathbb{F}$ be a quadratic form on $V$ ([[Chapter 1 - Bilinear Forms and Quadratic Forms]]).

As an explicit **Non-Vacuity Witness**, taking $V = \mathbb{R}^2$ with the Euclidean inner product and $q_0(x_1, x_2) := 2x_1 x_2$, the orthonormal basis $e_1 = \frac{1}{\sqrt{2}}(1, 1)$, $e_2 = \frac{1}{\sqrt{2}}(1, -1)$ satisfies $q_0(c_1 e_1 + c_2 e_2) = c_1^2 - c_2^2$ for all $c_1, c_2 \in \mathbb{R}$, with $\lambda_1 = 1$ and $\lambda_2 = -1$.

---
### Part (a): Diagonalization over $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$
Because $q$ is a quadratic form on $V$, [[Proof of Polarization Characterization of Quadratic Forms]] guarantees the existence of a unique symmetric bilinear form $\rho \in V^{(2)}_{\mathrm{sym}}$ such that $q = q_\rho$. By the diagonalization theorem for symmetric bilinear forms ([[Chapter 1 - Bilinear Forms and Quadratic Forms]]), there exists a basis $(e_1, \dots, e_n)$ of $V$ such that $\mathcal{M}(\rho, (e_1, \dots, e_n)) \in \mathbb{F}^{n \times n}$ is a diagonal matrix. Letting $\lambda_1, \dots, \lambda_n \in \mathbb{F}$ denote the diagonal entries of $\mathcal{M}(\rho, (e_1, \dots, e_n))$, it follows that
$$
\begin{gather}
\rho(e_j, e_k) = \begin{cases} \lambda_j & \text{if } j = k, \\ 0 & \text{if } j \neq k \end{cases} \qquad \forall j, k \in \{1, \dots, n\}. \tag{1}
\end{gather}
$$
For arbitrary scalars $x_1, \dots, x_n \in \mathbb{F}$, bilinearity of $\rho$ and step 1 give
$$
\begin{gather}
q\left(\sum_{j=1}^n x_j e_j\right) = \rho\left(\sum_{j=1}^n x_j e_j, \sum_{k=1}^n x_k e_k\right) = \sum_{k=1}^n \sum_{j=1}^n x_j x_k \rho(e_j, e_k) = \sum_{j=1}^n \lambda_j x_j^2, \tag{2}
\end{gather}
$$
since every term with $j \neq k$ vanishes by step 1.

---
### Part (b): Orthonormal Diagonalization on a Real Inner Product Space
Now suppose $\mathbb{F} = \mathbb{R}$ and $V$ is a real inner product space equipped with inner product $\langle \cdot, \cdot \rangle : V \times V \to \mathbb{R}$ ([[Chapter 1 - Inner Products and Norms]]). Because $V$ is finite-dimensional over $\mathbb{R}$ and $\rho \in V^{(2)}_{\mathrm{sym}}$ is the symmetric bilinear form from Part (a) satisfying $q = q_\rho$, the orthonormal diagonalization theorem for real symmetric bilinear forms ([[Chapter 1 - Bilinear Forms and Quadratic Forms]], established via [[Proof of The Real Spectral Theorem]] and the change-of-basis formula for bilinear forms) guarantees that there exists an orthonormal basis $(e_1, \dots, e_n)$ of $V$ ([[Chapter 2 - Orthonormal Bases]]) such that $\mathcal{M}(\rho, (e_1, \dots, e_n))$ is diagonal. Letting $\lambda_1, \dots, \lambda_n \in \mathbb{R}$ denote its diagonal entries, steps 1 and 2 hold with respect to this orthonormal basis $(e_1, \dots, e_n)$.

$$
\textbf{Q.E.D.}
$$
