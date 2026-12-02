---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be a finite-dimensional inner product space over $\mathbb{F}$ with additive identity $0_V \in V$ and inner product $\langle \cdot, \cdot \rangle : V \times V \to \mathbb{F}$ ([[Chapter 1 - Inner Products and Norms]]), let $T \in \mathcal{L}(V)$ be a linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]), and let $\lambda_1, \dots, \lambda_m \in \mathbb{F}$ ($m \ge 0$) denote the distinct eigenvalues of $T$ with corresponding eigenspaces $E(\lambda_j, T) := \operatorname{null}(T - \lambda_j I_V)$ ([[Chapter 1 - Invariant Subspaces]]). Taking $V = \mathbb{C}^2$ with the Euclidean inner product and $T(z_1, z_2) := (iz_1, -iz_2)$—which is normal with distinct eigenvalues $\lambda_1 = i$ and $\lambda_2 = -i$, orthogonal eigenspaces $E(i, T) = \operatorname{span}((1, 0))$ and $E(-i, T) = \operatorname{span}((0, 1))$, $V = E(i, T) \oplus E(-i, T)$, $P_{E(i, T)} + P_{E(-i, T)} = I_{\mathbb{C}^2}$, and $T = i P_{E(i, T)} - i P_{E(-i, T)}$—supplies an explicit **Non-Vacuity Witness** satisfying all hypotheses and conclusions simultaneously.

---
### Boundary Case ($\dim V = 0$)
If $\dim V = 0$, then $V = \{0_V\}$ ([[Proof of Uniqueness of Basis Classification]]) and $T = 0_{\mathcal{L}(\{0_V\})}$, which is both self-adjoint and normal. Here $T$ has $m = 0$ eigenvalues, eigenvectors for distinct eigenvalues are vacuously orthogonal, $V = \{0_V\}$ is the empty direct sum, and the empty sums $\sum_{j=1}^0 P_{E(\lambda_j, T)} = 0_{\mathcal{L}(\{0_V\})} = I_V$ and $\sum_{j=1}^0 \lambda_j P_{E(\lambda_j, T)} = 0_{\mathcal{L}(\{0_V\})} = T$ hold. Assume henceforth that $n := \dim V \ge 1$.

---
### Forward Implication (Self-Adjoint over $\mathbb{R}$ or Normal over $\mathbb{C}$ $\implies$ Orthogonal Eigenspace Direct Sum)
Assume that $T$ is self-adjoint when $\mathbb{F} = \mathbb{R}$, or that $T$ is normal when $\mathbb{F} = \mathbb{C}$. In both cases $T$ is normal (since $T^* = T$ implies $T^*T = T^2 = TT^*$). Because $T$ is normal on the nonzero finite-dimensional inner product space $V$, [[Proof of Orthogonality of Eigenvectors for Distinct Eigenvalues of Normal Operators]] implies that any two eigenvectors of $T$ corresponding to distinct eigenvalues are orthogonal.

Applying [[Proof of The Real Spectral Theorem]] (when $\mathbb{F} = \mathbb{R}$) or [[Proof of The Complex Spectral Theorem]] (when $\mathbb{F} = \mathbb{C}$) yields an orthonormal basis $(e_1, \dots, e_n)$ of $V$ consisting of eigenvectors of $T$. Because $n \ge 1$, $T$ possesses at least one eigenvalue, so $m \ge 1$. For each $k \in \{1, \dots, n\}$, $e_k \in E(\lambda_j, T)$ for some $j \in \{1, \dots, m\}$, whence:
$$
\begin{gather}
V = \operatorname{span}(e_1, \dots, e_n) \subseteq E(\lambda_1, T) + \cdots + E(\lambda_m, T) \subseteq V, \tag{1}
\end{gather}
$$
so $V = E(\lambda_1, T) + \cdots + E(\lambda_m, T)$. To verify that this sum is a direct sum, suppose $v_1 + \cdots + v_m = 0_V$ with $v_j \in E(\lambda_j, T)$ for each $j \in \{1, \dots, m\}$. Fix $k \in \{1, \dots, m\}$. Because $E(\lambda_j, T) \perp E(\lambda_k, T)$ for every $j \neq k$, taking the inner product with $v_k$ yields
$$
\begin{gather}
\|v_k\|^2 = \langle v_k, v_k \rangle = \sum_{j=1}^m \langle v_j, v_k \rangle = \left\langle \sum_{j=1}^m v_j, v_k \right\rangle = \langle 0_V, v_k \rangle = 0, \tag{2}
\end{gather}
$$
which forces $v_k = 0_V$ by positive-definiteness of the inner product ([[Chapter 1 - Inner Products and Norms]]). By [[Proof of Zero-Representation Criterion for Direct Sums]], $V = E(\lambda_1, T) \oplus \cdots \oplus E(\lambda_m, T)$.

---
### Converse Implication (Orthogonal Eigenspace Direct Sum $\implies$ Self-Adjoint over $\mathbb{R}$ or Normal over $\mathbb{C}$)
Conversely, suppose that all pairs of eigenvectors corresponding to distinct eigenvalues of $T$ are orthogonal and that $V = E(\lambda_1, T) \oplus \cdots \oplus E(\lambda_m, T)$. Because $n \ge 1$, $m \ge 1$, and because each $\lambda_j$ is an eigenvalue of $T$, $\dim E(\lambda_j, T) \ge 1$ for every $j \in \{1, \dots, m\}$.

Each eigenspace $E(\lambda_j, T)$ is a finite-dimensional inner product space ([[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional]]), so [[Proof of Existence of an Orthonormal Basis in Finite-Dimensional Spaces]] guarantees an orthonormal basis $\mathcal{B}_j$ of $E(\lambda_j, T)$ for each $j \in \{1, \dots, m\}$. Let $\mathcal{B}$ be the concatenation of $\mathcal{B}_1, \dots, \mathcal{B}_m$. By [[Proof of Concatenation of Bases for Direct Sums]], $\mathcal{B}$ is a basis of $V$. Every vector in $\mathcal{B}$ has norm $1$ and is an eigenvector of $T$; vectors within the same $\mathcal{B}_j$ are pairwise orthogonal, and vectors in $\mathcal{B}_j$ and $\mathcal{B}_k$ with $j \neq k$ are orthogonal by hypothesis. Thus $\mathcal{B}$ is an orthonormal basis of $V$ consisting of eigenvectors of $T$. Applying [[Proof of The Real Spectral Theorem]] when $\mathbb{F} = \mathbb{R}$ establishes that $T$ is self-adjoint, and applying [[Proof of The Complex Spectral Theorem]] when $\mathbb{F} = \mathbb{C}$ establishes that $T$ is normal.

---
### Resolution of the Identity and Spectral Projection Formula
Assume now that $V = E(\lambda_1, T) \oplus \cdots \oplus E(\lambda_m, T)$ with $E(\lambda_j, T) \perp E(\lambda_k, T)$ whenever $j \neq k$. For each $j \in \{1, \dots, m\}$, let $P_{E(\lambda_j, T)} \in \mathcal{L}(V)$ denote the orthogonal projection of $V$ onto $E(\lambda_j, T)$ ([[Chapter 3 - Orthogonal Complements and Minimization Problems]]).

Let $v \in V$ be arbitrary. By definition of a direct sum ([[Chapter 3 - Subspaces, Sums, and Direct Sums]]), there exist unique vectors $v_j \in E(\lambda_j, T)$ ($j = 1, \dots, m$) such that:
$$
\begin{gather}
v = \sum_{j=1}^m v_j. \tag{3}
\end{gather}
$$
Fix $k \in \{1, \dots, m\}$ and write $v = v_k + \sum_{j \neq k} v_j$. Here $v_k \in E(\lambda_k, T)$, and for every $w \in E(\lambda_k, T)$, pairwise orthogonality of distinct eigenspaces gives $\big\langle \sum_{j \neq k} v_j, w \big\rangle = \sum_{j \neq k} \langle v_j, w \rangle = 0_{\mathbb{F}}$, so $\sum_{j \neq k} v_j \in E(\lambda_k, T)^\perp$. By the defining decomposition $V = E(\lambda_k, T) \oplus E(\lambda_k, T)^\perp$ for the orthogonal projection $P_{E(\lambda_k, T)}$ ([[Proof of Algebraic and Metric Properties of Orthogonal Projections]]), it follows that:
$$
\begin{gather}
P_{E(\lambda_k, T)} v = v_k \qquad \forall k \in \{1, \dots, m\}. \tag{4}
\end{gather}
$$
Substituting step 4 into step 3 gives:
$$
\begin{gather}
\left(\sum_{j=1}^m P_{E(\lambda_j, T)}\right) v = \sum_{j=1}^m P_{E(\lambda_j, T)} v = \sum_{j=1}^m v_j = v = I_V v \qquad \forall v \in V, \tag{5}
\end{gather}
$$
which establishes $\sum_{j=1}^m P_{E(\lambda_j, T)} = I_V$. Furthermore, applying $T$ to step 3, using $Tv_j = \lambda_j v_j$ (as $v_j \in E(\lambda_j, T)$), and substituting step 4 yields:
$$
\begin{gather}
Tv = \sum_{j=1}^m Tv_j = \sum_{j=1}^m \lambda_j v_j = \sum_{j=1}^m \lambda_j P_{E(\lambda_j, T)} v = \left(\sum_{j=1}^m \lambda_j P_{E(\lambda_j, T)}\right) v \qquad \forall v \in V, \tag{6}
\end{gather}
$$
which establishes $T = \sum_{j=1}^m \lambda_j P_{E(\lambda_j, T)}$.
$$\textbf{Q.E.D.}$$
