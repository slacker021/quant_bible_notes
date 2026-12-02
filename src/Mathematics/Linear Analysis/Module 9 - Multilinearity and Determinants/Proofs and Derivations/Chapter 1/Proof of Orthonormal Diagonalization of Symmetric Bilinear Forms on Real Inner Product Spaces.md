---
dg-publish: true
---
Let $V$ be a finite-dimensional nonzero real inner product space with inner product $\langle \cdot, \cdot \rangle$ ([[Chapter 1 - Inner Products and Norms]]) and $n := \dim V \ge 1$ ([[Chapter 3 - Dimension]]), and let $\rho \in V^{(2)}_{\mathrm{sym}}$ be a symmetric bilinear form on $V$.

Taking $V = \mathbb{R}^2$ with the Euclidean inner product and $\rho((x_1, x_2), (y_1, y_2)) = x_1 y_2 + x_2 y_1$ supplies an explicit **Non-Vacuity Witness**: with respect to the orthonormal basis $\left(\frac{1}{\sqrt{2}}(1, 1), \frac{1}{\sqrt{2}}(1, -1)\right)$ of $\mathbb{R}^2$, $\mathcal{M}(\rho) = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$ is a diagonal matrix.

Because $V$ is a finite-dimensional real inner product space, $V$ admits an orthonormal basis $(f_1, \dots, f_n)$ ([[Proof of Existence of an Orthonormal Basis in Finite-Dimensional Spaces]], [[Chapter 2 - Orthonormal Bases]]). Let $B := \mathcal{M}\bigl(\rho, (f_1, \dots, f_n)\bigr) \in \mathbb{R}^{n,n}$. By [[Proof of Diagonalizability and Symmetry Equivalence for Bilinear Forms]], $B$ is a symmetric matrix ($B^{\mathrm{t}} = B$).

Let $T \in \mathcal{L}(V)$ be the unique linear operator on $V$ such that $\mathcal{M}\bigl(T, (f_1, \dots, f_n)\bigr) = B$ ([[Chapter 3 - Matrices]]). Because $(f_1, \dots, f_n)$ is an orthonormal basis of the real inner product space $V$ and $B \in \mathbb{R}^{n,n}$ satisfies $B^* = B^{\mathrm{t}} = B$, [[Proof of Matrix Representation of the Adjoint in Orthonormal Bases]] gives
$$
\mathcal{M}\bigl(T^*, (f_1, \dots, f_n)\bigr) = B^* = B^{\mathrm{t}} = B = \mathcal{M}\bigl(T, (f_1, \dots, f_n)\bigr),
$$
whence $T^* = T$ by injectivity of the matrix representation map ([[Chapter 3 - Matrices]]). Thus $T$ is a self-adjoint operator on $V$.

By the Real Spectral Theorem ([[Chapter 2 - The Spectral Theorem]]), there exists an orthonormal basis $(e_1, \dots, e_n)$ of $V$ such that $\mathcal{M}\bigl(T, (e_1, \dots, e_n)\bigr)$ is a diagonal matrix. Let
$$
C := \mathcal{M}\bigl(I_V, (e_1, \dots, e_n), (f_1, \dots, f_n)\bigr) \in \mathbb{R}^{n,n}.
$$
By the change-of-basis formula for linear operators ([[Chapter 3 - Matrices]]),
$$
\begin{gather}
\mathcal{M}\bigl(T, (e_1, \dots, e_n)\bigr) = C^{-1} \mathcal{M}\bigl(T, (f_1, \dots, f_n)\bigr) C = C^{-1} B C. \tag{1}
\end{gather}
$$
Hence $C^{-1} B C$ is a diagonal matrix.

Next, verify that $C^{\mathrm{t}} = C^{-1}$. Let $U \in \mathcal{L}(V)$ be the unique operator satisfying $U f_k = e_k$ for each $k \in \{1, \dots, n\}$ ([[Chapter 1 - Vector Space of Linear Maps]]). Because $(f_1, \dots, f_n)$ and $(e_1, \dots, e_n)$ are both orthonormal bases of $V$, $U$ is a unitary operator ([[Proof of Equivalent Characterizations of Unitary Operators]]). Moreover, as shown in [[Proof of Change-of-Basis Congruence Formula for Bilinear Forms]], $\mathcal{M}\bigl(U, (f_1, \dots, f_n)\bigr) = C$. Because $(f_1, \dots, f_n)$ is an orthonormal basis and $U$ is unitary, $C \in \mathbb{R}^{n,n}$ is a unitary matrix ([[Proof of Equivalent Characterizations of Unitary Matrices]]). Since $C$ has real entries, $C^* = C^{\mathrm{t}}$, and the unitarity identity $C^* C = I$ gives $C^{-1} = C^* = C^{\mathrm{t}}$.

Applying [[Proof of Change-of-Basis Congruence Formula for Bilinear Forms]] together with $C^{\mathrm{t}} = C^{-1}$ and step 1 yields
$$
\mathcal{M}\bigl(\rho, (e_1, \dots, e_n)\bigr) = C^{\mathrm{t}} B C = C^{-1} B C,
$$
which is a diagonal matrix. Thus $\rho$ has a diagonal matrix with respect to the orthonormal basis $(e_1, \dots, e_n)$ of $V$.
$$
\textbf{Q.E.D.}
$$
