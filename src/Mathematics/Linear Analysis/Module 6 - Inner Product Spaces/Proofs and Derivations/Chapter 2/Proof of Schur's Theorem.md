---
dg-publish: true
---
Let $V$ be a finite-dimensional [[Chapter 1 - Scalar Fields and Coordinate Spaces|complex]] [[Chapter 1 - Inner Products and Norms|inner product space]] ($\mathbb{F} = \mathbb{C}$) with dimension $n := \dim V \ge 0$, [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, inner product $\langle \cdot, \cdot \rangle$, and induced norm $\|\cdot\|$, and let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]] on $V$. Taking [[Proof of Algebraic Properties of Fn|$V = \mathbb{C}^2$ over $\mathbb{C}$]] with the standard Euclidean inner product and $T(z_1, z_2) := (-z_2, z_1)$—which has no real eigenvalues, yet relative to the orthonormal basis $u_1 := \frac{1}{\sqrt{2}}(1, -i)$, $u_2 := \frac{1}{\sqrt{2}}(1, i)$ satisfies $T u_1 = i u_1$ and $T u_2 = -i u_2$, yielding the upper-triangular matrix $\mathcal{M}\big(T, (u_1, u_2)\big) = \begin{pmatrix} i & 0 \\ 0 & -i \end{pmatrix}$—supplies an explicit non-degenerate **Non-Vacuity Witness** satisfying all hypotheses.

---
### Boundary Case ($\dim V = 0$)
If $\dim V = 0$, then [[Proof of Uniqueness of Basis Classification|$V = \{0_V\}$]] and $T = 0_{\mathcal{L}(\{0_V\})}$. The empty list $()$ is an [[Chapter 2 - Orthonormal Bases|orthonormal basis]] of $\{0_V\}$, with respect to which $T$ is represented by the empty $0$-by-$0$ matrix, which is vacuously [[Chapter 3 - Upper-Triangular Matrices|upper triangular]]. Assume henceforth that $n := \dim V \ge 1$.

---
### Factorization of the Minimal Polynomial and Orthonormal Triangularization ($n \ge 1$)
1. By the [[Proof of Existence, Uniqueness, and Degree Bound of the Minimal Polynomial|existence and uniqueness of the minimal polynomial]], $T$ possesses a unique monic minimal polynomial $p_T \in \mathcal{P}(\mathbb{C})$. Because $n \ge 1$, $V \neq \{0_V\}$ and hence $I_V \neq 0_{\mathcal{L}(V)}$, so no nonzero constant polynomial annihilates $T$. Thus $m := \deg p_T \ge 1$.
2. Because $p_T \in \mathcal{P}(\mathbb{C})$ is a monic complex polynomial of degree $m \ge 1$, the [[Proof of Unique Linear Factorization of Complex Polynomials|unique linear factorization of complex polynomials]] guarantees the existence of scalars $\lambda_1, \dots, \lambda_m \in \mathbb{C}$ such that
$$
\begin{gather}
p_T(z) = (z - \lambda_1)(z - \lambda_2)\cdots(z - \lambda_m) \qquad (z \in \mathbb{C}). \tag{1}
\end{gather}
$$
3. Applying the [[Proof of Upper-Triangular Matrix with Respect to an Orthonormal Basis|orthonormal upper-triangularization theorem]] to $T \in \mathcal{L}(V)$ and the factorization in step 1 produces an orthonormal basis $e_1, \dots, e_n$ of $V$ with respect to which the [[Chapter 3 - Matrices|matrix]] $\mathcal{M}\big(T, (e_1, \dots, e_n)\big)$ is upper triangular.
$$\textbf{Q.E.D.}$$
