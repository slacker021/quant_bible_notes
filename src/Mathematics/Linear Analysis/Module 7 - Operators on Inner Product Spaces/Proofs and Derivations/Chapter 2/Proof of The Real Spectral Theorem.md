---
dg-publish: true
---
Let $\mathbb{F} = \mathbb{R}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|real scalar field]], let $V$ be a finite-dimensional [[Chapter 1 - Inner Products and Norms|real inner product space]] with additive identity $0_V \in V$ and inner product $\langle \cdot, \cdot \rangle : V \times V \to \mathbb{R}$, and let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]] on $V$. Taking $V = \mathbb{R}^2$ with the Euclidean inner product and $T(x_1, x_2) := (x_1 + 2x_2, 2x_1 + x_2)$—which is self-adjoint, has the diagonal matrix $\operatorname{diag}(3, -1)$ with respect to the orthonormal basis $\big(\frac{1}{\sqrt{2}}(1, 1), \frac{1}{\sqrt{2}}(1, -1)\big)$, and whose basis vectors are eigenvectors of $T$ with eigenvalues $3$ and $-1$—supplies an explicit **Non-Vacuity Witness** satisfying all three equivalent conditions simultaneously.

---
### Boundary Case ($\dim V = 0$)
If $\dim V = 0$, then [[Proof of Uniqueness of Basis Classification|$V = \{0_V\}$]] and $T = 0_{\mathcal{L}(\{0_V\})} = T^*$ is self-adjoint. Simultaneously, the empty list $()$ is an [[Chapter 2 - Orthonormal Bases|orthonormal basis]] of $\{0_V\}$ consisting vacuously of eigenvectors of $T$, with respect to which $T$ is represented by the empty $0$-by-$0$ diagonal matrix. Thus all three conditions hold. Assume henceforth that $n := \dim V \ge 1$.

---
### Self-Adjointness Implies Diagonal Matrix in an Orthonormal Basis
Suppose $T$ is [[Chapter 1 - Self-Adjoint and Normal Operators|self-adjoint]] ($T^* = T$). Because $T$ is self-adjoint on the finite-dimensional real inner product space $V$, the [[Proof of Real Linear Factorization of the Minimal Polynomial of a Self-Adjoint Operator|real linear factorization of its minimal polynomial]] guarantees that $p_T \in \mathcal{P}(\mathbb{R})$ factors completely into linear factors over $\mathbb{R}$:
$$
\begin{gather}
p_T(z) = (z - \lambda_1)\cdots(z - \lambda_m) \qquad \text{for some } \lambda_1, \dots, \lambda_m \in \mathbb{R}. \tag{1}
\end{gather}
$$
Because $V$ is a finite-dimensional inner product space over $\mathbb{R}$ and $p_T$ splits over $\mathbb{R}$ by step 1, $T$ admits an [[Proof of Upper-Triangular Matrix with Respect to an Orthonormal Basis|upper-triangular matrix representation with respect to an orthonormal basis]]: there exists an orthonormal basis $(e_1, \dots, e_n)$ of $V$ with respect to which $A := \mathcal{M}(T, (e_1, \dots, e_n)) \in \mathbb{R}^{n \times n}$ is [[Chapter 3 - Upper-Triangular Matrices|upper triangular]] ($A_{j, k} = 0$ whenever $j > k$).

Because $(e_1, \dots, e_n)$ is an orthonormal basis of $V$ and $\mathbb{F} = \mathbb{R}$, the [[Proof of Matrix Representation of the Adjoint in Orthonormal Bases|matrix of the adjoint in orthonormal bases]] is the conjugate transpose $A^*$, which over $\mathbb{R}$ equals the transpose $A^{\mathsf{T}}$:
$$
\begin{gather}
\mathcal{M}(T^*, (e_1, \dots, e_n)) = A^{\mathsf{T}}. \tag{2}
\end{gather}
$$
Because $T^* = T$, step 2 yields $A^{\mathsf{T}} = A$, so $A_{j, k} = A_{k, j}$ for all $j, k \in \{1, \dots, n\}$. Whenever $j < k$, $k > j$ implies $A_{k, j} = 0$ by upper-triangularity, and therefore $A_{j, k} = A_{k, j} = 0$ for all $j < k$ as well. Hence $A_{j, k} = 0$ for all $j \neq k$, meaning $\mathcal{M}(T, (e_1, \dots, e_n))$ is diagonal.

---
### Diagonal Matrix in an Orthonormal Basis Implies Self-Adjointness
Conversely, suppose there exists an orthonormal basis $(e_1, \dots, e_n)$ of $V$ with respect to which $D := \mathcal{M}(T, (e_1, \dots, e_n)) \in \mathbb{R}^{n \times n}$ is diagonal ($D_{j, k} = 0$ whenever $j \neq k$). By the [[Proof of Matrix Representation of the Adjoint in Orthonormal Bases|matrix representation of the adjoint in orthonormal bases]] over $\mathbb{R}$,
$$
\begin{gather}
\mathcal{M}(T^*, (e_1, \dots, e_n)) = D^{\mathsf{T}} = D = \mathcal{M}(T, (e_1, \dots, e_n)), \tag{3}
\end{gather}
$$
where $D^{\mathsf{T}} = D$ holds because $D$ is diagonal. Because the [[Chapter 3 - Matrices|matrix representation map]] $S \mapsto \mathcal{M}(S, (e_1, \dots, e_n))$ from $\mathcal{L}(V)$ to $\mathbb{R}^{n \times n}$ is injective, step 3 implies $T^* = T$. Thus $T$ is self-adjoint.

---
### Equivalence of Diagonal Matrix in an Orthonormal Basis and Orthonormal Eigenbasis
Let $(e_1, \dots, e_n)$ be an orthonormal basis of $V$. For each $k \in \{1, \dots, n\}$, the $k$-th column of $\mathcal{M}(T, (e_1, \dots, e_n))$ consists of the [[Proof of Columns of Matrix of a Linear Map as Basis Image Coordinates|coordinates of $Te_k$ relative to $(e_1, \dots, e_n)$]]. Therefore $\mathcal{M}(T, (e_1, \dots, e_n))$ is diagonal—say with diagonal entries $\lambda_1, \dots, \lambda_n \in \mathbb{R}$—if and only if
$$
\begin{gather}
Te_k = \lambda_k e_k \qquad \forall k \in \{1, \dots, n\}. \tag{4}
\end{gather}
$$
Because every vector $e_k$ in an orthonormal basis has norm $\|e_k\| = 1 > 0$ and is thus nonzero ($e_k \neq 0_V$), step 4 holds if and only if every $e_k$ ($k \in \{1, \dots, n\}$) is an eigenvector of $T$.
$$\textbf{Q.E.D.}$$
