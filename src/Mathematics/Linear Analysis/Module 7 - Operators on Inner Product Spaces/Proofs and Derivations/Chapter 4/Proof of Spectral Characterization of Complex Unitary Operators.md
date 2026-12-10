---
dg-publish: true
---
Let $\mathbb{F} = \mathbb{C}$ be the [[Chapter 1 - Formal Vector Fields|complex scalar field]], let $V$ be a finite-dimensional [[Chapter 1 - Inner Products and Norms|complex inner product space]] with additive identity $0_V \in V$, inner product $\langle \cdot, \cdot \rangle$, and induced norm $\|\cdot\|$, and let $S \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]]. Taking $V = \mathbb{C}^2$ with the Euclidean inner product and $S(z_1, z_2) := (iz_1, e^{i\pi/3} z_2)$—which is unitary ($S^* S = S S^* = I_{\mathbb{C}^2}$) and admits the standard orthonormal basis $((1, 0), (0, 1))$ consisting of eigenvectors of $S$ with eigenvalues $i$ and $e^{i\pi/3}$ of absolute value $1$—supplies an explicit **Non-Vacuity Witness** satisfying both conditions (a) and (b) simultaneously.

---
### Boundary Case ($\dim V = 0$)
If $n := \dim V = 0$, then [[Proof of Uniqueness of Basis Classification|$V = \{0_V\}$]] and $S = I_{\{0_V\}}$. Then $S$ is unitary, and the empty orthonormal basis $()$ of $V$ vacuously consists of eigenvectors of $S$ whose corresponding eigenvalues have absolute value $1$. Assume henceforth that $n \ge 1$.

---
### (a) $\implies$ (b): Unitary Implies Orthonormal Eigenbasis with Unit-Modulus Eigenvalues
Suppose $S$ is a unitary operator. By the [[Proof of Equivalent Characterizations of Unitary Operators|equivalent characterizations of unitary operators]], $S^* S = I_V = S S^*$, so $S$ is a [[Chapter 1 - Self-Adjoint and Normal Operators|normal operator]]. Because $V$ is a nonzero finite-dimensional complex inner product space and $S \in \mathcal{L}(V)$ is normal, all preconditions of [[Proof of The Complex Spectral Theorem|the Complex Spectral Theorem]] hold, yielding an orthonormal basis $(e_1, \dots, e_n)$ of $V$ consisting of eigenvectors of $S$. For each $k \in \{1, \dots, n\}$, let $\lambda_k \in \mathbb{C}$ be the eigenvalue of $S$ corresponding to $e_k$. Because $S$ is unitary, the [[Proof of Unit-Modulus Eigenvalues of Unitary Operators|unit-modulus eigenvalues property of unitary operators]] implies $|\lambda_k| = 1$ for every $k \in \{1, \dots, n\}$.

---
### (b) $\implies$ (a): Orthonormal Eigenbasis with Unit-Modulus Eigenvalues Implies Unitary
Suppose there exists an orthonormal basis $(e_1, \dots, e_n)$ of $V$ consisting of eigenvectors of $S$ whose corresponding eigenvalues $\lambda_1, \dots, \lambda_n \in \mathbb{C}$ satisfy $|\lambda_k| = 1$ for every $k \in \{1, \dots, n\}$. Using sesquilinearity of the inner product and orthonormality of $(e_1, \dots, e_n)$, for all $j, k \in \{1, \dots, n\}$:
$$
\langle Se_j, Se_k \rangle = \langle \lambda_j e_j, \lambda_k e_k \rangle = \lambda_j \overline{\lambda_k} \langle e_j, e_k \rangle = \begin{cases} \lambda_j \overline{\lambda_j} \cdot 1 = |\lambda_j|^2 = 1 & \text{if } j = k, \\ \lambda_j \overline{\lambda_k} \cdot 0 = 0 & \text{if } j \neq k. \end{cases}
$$
Thus $(Se_1, \dots, Se_n)$ is an orthonormal list of length $n = \dim V$ in $V$. Since [[Proof of Full-Length Orthonormal Lists Are Orthonormal Bases|full-length orthonormal lists are orthonormal bases]], $(Se_1, \dots, Se_n)$ is an orthonormal basis of $V$. By the [[Proof of Equivalent Characterizations of Unitary Operators|equivalent characterizations of unitary operators]], $S$ is a unitary operator.
$$\textbf{Q.E.D.}$$