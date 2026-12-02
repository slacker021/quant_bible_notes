---
dg-publish: true
---
Let $\mathbb{F} = \mathbb{R}$ denote the real scalar field ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be a finite-dimensional real inner product space with additive identity $0_V \in V$ and inner product $\langle \cdot, \cdot \rangle : V \times V \to \mathbb{R}$ ([[Chapter 1 - Inner Products and Norms]]), and let $T \in \mathcal{L}(V)$ be a linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]). Taking $V = \mathbb{R}^2$ with the Euclidean inner product and $T(x_1, x_2) := (x_1 + 2x_2, 2x_1 + x_2)$—which is self-adjoint, has the diagonal matrix $\operatorname{diag}(3, -1)$ with respect to the orthonormal basis $\big(\frac{1}{\sqrt{2}}(1, 1), \frac{1}{\sqrt{2}}(1, -1)\big)$, and whose basis vectors are eigenvectors of $T$ with eigenvalues $3$ and $-1$—supplies an explicit **Non-Vacuity Witness** satisfying all three equivalent conditions simultaneously.

---
### Boundary Case ($\dim V = 0$)
If $\dim V = 0$, then $V = \{0_V\}$ ([[Proof of Uniqueness of Basis Classification]]) and $T = 0_{\mathcal{L}(\{0_V\})} = T^*$ is self-adjoint. Simultaneously, the empty list $()$ is an orthonormal basis of $\{0_V\}$ ([[Chapter 2 - Orthonormal Bases]]) consisting vacuously of eigenvectors of $T$, with respect to which $T$ is represented by the empty $0$-by-$0$ diagonal matrix. Thus all three conditions hold. Assume henceforth that $n := \dim V \ge 1$.

---
### Self-Adjointness Implies Diagonal Matrix in an Orthonormal Basis
Suppose $T$ is self-adjoint ($T^* = T$, [[Chapter 1 - Self-Adjoint and Normal Operators]]). Because $T$ is self-adjoint on the finite-dimensional real inner product space $V$, [[Proof of Real Linear Factorization of the Minimal Polynomial of a Self-Adjoint Operator]] guarantees that the minimal polynomial $p_T \in \mathcal{P}(\mathbb{R})$ of $T$ factors completely into linear factors over $\mathbb{R}$:
$$
\begin{gather}
p_T(z) = (z - \lambda_1)\cdots(z - \lambda_m) \qquad \text{for some } \lambda_1, \dots, \lambda_m \in \mathbb{R}. \tag{1}
\end{gather}
$$
Because $V$ is a finite-dimensional inner product space over $\mathbb{R}$ and $p_T$ splits over $\mathbb{R}$ by step 1, all preconditions of [[Proof of Upper-Triangular Matrix with Respect to an Orthonormal Basis]] are satisfied; hence there exists an orthonormal basis $(e_1, \dots, e_n)$ of $V$ with respect to which $A := \mathcal{M}(T, (e_1, \dots, e_n)) \in \mathbb{R}^{n \times n}$ is upper triangular ($A_{j, k} = 0$ whenever $j > k$, [[Chapter 3 - Upper-Triangular Matrices]]).

By [[Proof of Matrix Representation of the Adjoint in Orthonormal Bases]], because $(e_1, \dots, e_n)$ is an orthonormal basis of $V$ and $\mathbb{F} = \mathbb{R}$, the matrix of $T^*$ with respect to $(e_1, \dots, e_n)$ is the conjugate transpose $A^*$, which over $\mathbb{R}$ equals the transpose $A^{\mathsf{T}}$:
$$
\begin{gather}
\mathcal{M}(T^*, (e_1, \dots, e_n)) = A^{\mathsf{T}}. \tag{2}
\end{gather}
$$
Because $T^* = T$, step 2 yields $A^{\mathsf{T}} = A$, so $A_{j, k} = A_{k, j}$ for all $j, k \in \{1, \dots, n\}$. Whenever $j < k$, $k > j$ implies $A_{k, j} = 0$ by upper-triangularity, and therefore $A_{j, k} = A_{k, j} = 0$ for all $j < k$ as well. Hence $A_{j, k} = 0$ for all $j \neq k$, meaning $\mathcal{M}(T, (e_1, \dots, e_n))$ is diagonal.

---
### Diagonal Matrix in an Orthonormal Basis Implies Self-Adjointness
Conversely, suppose there exists an orthonormal basis $(e_1, \dots, e_n)$ of $V$ with respect to which $D := \mathcal{M}(T, (e_1, \dots, e_n)) \in \mathbb{R}^{n \times n}$ is diagonal ($D_{j, k} = 0$ whenever $j \neq k$). By [[Proof of Matrix Representation of the Adjoint in Orthonormal Bases]] over $\mathbb{R}$,
$$
\begin{gather}
\mathcal{M}(T^*, (e_1, \dots, e_n)) = D^{\mathsf{T}} = D = \mathcal{M}(T, (e_1, \dots, e_n)), \tag{3}
\end{gather}
$$
where $D^{\mathsf{T}} = D$ holds because $D$ is diagonal. Because the matrix representation map $S \mapsto \mathcal{M}(S, (e_1, \dots, e_n))$ from $\mathcal{L}(V)$ to $\mathbb{R}^{n \times n}$ is injective ([[Chapter 3 - Matrices]]), step 3 implies $T^* = T$. Thus $T$ is self-adjoint.

---
### Equivalence of Diagonal Matrix in an Orthonormal Basis and Orthonormal Eigenbasis
Let $(e_1, \dots, e_n)$ be an orthonormal basis of $V$. By [[Proof of Columns of Matrix of a Linear Map as Basis Image Coordinates]], the $k$-th column of $\mathcal{M}(T, (e_1, \dots, e_n))$ consists of the coordinates of $Te_k$ relative to $(e_1, \dots, e_n)$ for each $k \in \{1, \dots, n\}$. Therefore $\mathcal{M}(T, (e_1, \dots, e_n))$ is diagonal—say with diagonal entries $\lambda_1, \dots, \lambda_n \in \mathbb{R}$—if and only if
$$
\begin{gather}
Te_k = \lambda_k e_k \qquad \forall k \in \{1, \dots, n\}. \tag{4}
\end{gather}
$$
Because every vector $e_k$ in an orthonormal basis has norm $\|e_k\| = 1 > 0$ and is thus nonzero ($e_k \neq 0_V$), step 4 holds if and only if every $e_k$ ($k \in \{1, \dots, n\}$) is an eigenvector of $T$.
$$\textbf{Q.E.D.}$$
