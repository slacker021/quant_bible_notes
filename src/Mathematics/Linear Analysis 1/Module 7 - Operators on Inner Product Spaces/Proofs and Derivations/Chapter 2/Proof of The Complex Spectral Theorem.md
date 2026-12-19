---
dg-publish: true
---
Let $\mathbb{F} = \mathbb{C}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|complex scalar field]], let $V$ be a finite-dimensional [[Chapter 1 - Inner Products and Norms|complex inner product space]] with additive identity $0_V \in V$, inner product $\langle \cdot, \cdot \rangle : V \times V \to \mathbb{C}$, and induced norm $\|\cdot\|$, and let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]] on $V$. Taking $V = \mathbb{C}^2$ with the standard Euclidean inner product and $T(z_1, z_2) := (-z_2, z_1)$—which is normal ($T^*T = I_{\mathbb{C}^2} = TT^*$), has the diagonal matrix $\operatorname{diag}(i, -i)$ with respect to the orthonormal basis $\big(\frac{1}{\sqrt{2}}(1, -i), \frac{1}{\sqrt{2}}(1, i)\big)$, and whose basis vectors are eigenvectors of $T$ with eigenvalues $i$ and $-i$—supplies an explicit **Non-Vacuity Witness** satisfying all three equivalent conditions simultaneously.

---
### Boundary Case ($\dim V = 0$)
If $\dim V = 0$, then [[Proof of Uniqueness of Basis Classification|$V = \{0_V\}$]] and $T = 0_{\mathcal{L}(\{0_V\})}$, which satisfies $T^*T = 0_{\mathcal{L}(\{0_V\})} = TT^*$ and is therefore normal. Simultaneously, the empty list $()$ is an [[Chapter 2 - Orthonormal Bases|orthonormal basis]] of $\{0_V\}$ consisting vacuously of eigenvectors of $T$, with respect to which $T$ is represented by the empty $0$-by-$0$ diagonal matrix. Thus all three conditions hold. Assume henceforth that $n := \dim V \ge 1$.

---
### Normality Implies Diagonal Matrix in an Orthonormal Basis
Suppose $T$ is [[Chapter 1 - Self-Adjoint and Normal Operators|normal]] ($T^*T = TT^*$). Because $V$ is a finite-dimensional complex inner product space, [[Proof of Schur's Theorem|Schur's theorem]] guarantees the existence of an orthonormal basis $(e_1, \dots, e_n)$ of $V$ with respect to which the matrix $A := \mathcal{M}(T, (e_1, \dots, e_n)) = (a_{j, k})_{1 \le j, k \le n} \in \mathbb{C}^{n \times n}$ is [[Chapter 3 - Upper-Triangular Matrices|upper triangular]] ($a_{j, k} = 0$ whenever $j > k$). By the [[Proof of Matrix Representation of the Adjoint in Orthonormal Bases|matrix representation of the adjoint in orthonormal bases]], the matrix of $T^*$ with respect to $(e_1, \dots, e_n)$ is the conjugate transpose $A^*$, whose $(j, k)$-entry is $\overline{a_{k, j}}$.

For each $k \in \{1, \dots, n\}$, applying [[Proof of Fourier Expansion, Parseval's Identity, and Inner-Product Coordinates|Parseval's identity]] to $Te_k$ and $T^*e_k$ in the orthonormal basis $(e_1, \dots, e_n)$ and using $a_{j, k} = 0$ for $j > k$ yields:
$$
\begin{gather}
\|Te_k\|^2 = \sum_{j=1}^n |\langle Te_k, e_j \rangle|^2 = \sum_{j=1}^n |a_{j, k}|^2 = \sum_{j=1}^k |a_{j, k}|^2, \tag{1}
\end{gather}
$$
and
$$
\begin{gather}
\|T^*e_k\|^2 = \sum_{j=1}^n |\langle T^*e_k, e_j \rangle|^2 = \sum_{j=1}^n |\overline{a_{k, j}}|^2 = \sum_{j=k}^n |a_{k, j}|^2. \tag{2}
\end{gather}
$$
Because $T$ is normal on the nonzero finite-dimensional inner product space $V$, the [[Proof of Norm-Equality Characterization of Normal Operators|norm-equality characterization of normal operators]] guarantees $\|Te_k\| = \|T^*e_k\|$, and hence $\|Te_k\|^2 = \|T^*e_k\|^2$, for every $k \in \{1, \dots, n\}$.

It is shown by induction on $k \in \{1, \dots, n\}$ that $a_{k, j} = 0$ for all $j \in \{k + 1, \dots, n\}$:
1. **Base Case ($k = 1$):** Step 1 gives $\|Te_1\|^2 = |a_{1, 1}|^2$ and step 2 gives $\|T^*e_1\|^2 = |a_{1, 1}|^2 + \sum_{j=2}^n |a_{1, j}|^2$. Equating these yields $\sum_{j=2}^n |a_{1, j}|^2 = 0$. Because $|a_{1, j}|^2 \ge 0$ for every $j$, it follows that $a_{1, j} = 0$ for all $j \in \{2, \dots, n\}$.
2. **Inductive Step:** Fix $k \in \{2, \dots, n\}$ and assume that for every $i \in \{1, \dots, k - 1\}$, $a_{i, j} = 0$ for all $j \in \{i + 1, \dots, n\}$. In particular, taking $j = k$ yields $a_{i, k} = 0$ for all $i \in \{1, \dots, k - 1\}$. Substituting this into step 1 gives $\|Te_k\|^2 = |a_{k, k}|^2$. Equating this with step 2 yields
$$
\begin{gather}
|a_{k, k}|^2 = |a_{k, k}|^2 + \sum_{j=k+1}^n |a_{k, j}|^2, \tag{3}
\end{gather}
$$
so $\sum_{j=k+1}^n |a_{k, j}|^2 = 0$, forcing $a_{k, j} = 0$ for every $j \in \{k + 1, \dots, n\}$.

By induction, $a_{k, j} = 0$ for all $k \in \{1, \dots, n\}$ and all $j > k$. Combined with $a_{j, k} = 0$ for all $j > k$ (upper-triangularity), all off-diagonal entries of $A$ vanish, so $\mathcal{M}(T, (e_1, \dots, e_n))$ is diagonal.

---
### Diagonal Matrix in an Orthonormal Basis Implies Normality
Conversely, suppose there exists an orthonormal basis $(e_1, \dots, e_n)$ of $V$ with respect to which $D := \mathcal{M}(T, (e_1, \dots, e_n)) \in \mathbb{C}^{n \times n}$ is diagonal. By the [[Proof of Matrix Representation of the Adjoint in Orthonormal Bases|matrix representation of the adjoint in orthonormal bases]], $\mathcal{M}(T^*, (e_1, \dots, e_n)) = D^*$, which is also diagonal. Because any two diagonal matrices commute ($DD^* = D^*D$) and [[Proof of Action of a Linear Map via Matrix Multiplication|matrix representation with respect to a fixed basis preserves products]],
$$
\begin{gather}
\mathcal{M}(TT^*, (e_1, \dots, e_n)) = DD^* = D^*D = \mathcal{M}(T^*T, (e_1, \dots, e_n)). \tag{4}
\end{gather}
$$
Because the [[Chapter 3 - Matrices|matrix representation map]] $S \mapsto \mathcal{M}(S, (e_1, \dots, e_n))$ is injective, step 4 implies $TT^* = T^*T$. Hence $T$ is normal.

---
### Equivalence of Diagonal Matrix in an Orthonormal Basis and Orthonormal Eigenbasis
Let $(e_1, \dots, e_n)$ be an orthonormal basis of $V$. Since the [[Proof of Columns of Matrix of a Linear Map as Basis Image Coordinates|columns of the matrix of a linear map are the basis image coordinates]], the $k$-th column of $\mathcal{M}(T, (e_1, \dots, e_n))$ consists of the coordinates of $Te_k$ relative to $(e_1, \dots, e_n)$ for each $k \in \{1, \dots, n\}$. Hence $\mathcal{M}(T, (e_1, \dots, e_n))$ is diagonal—say with diagonal entries $\lambda_1, \dots, \lambda_n \in \mathbb{C}$—if and only if
$$
\begin{gather}
Te_k = \lambda_k e_k \qquad \forall k \in \{1, \dots, n\}. \tag{5}
\end{gather}
$$
Because every vector $e_k$ in an orthonormal basis satisfies $\|e_k\| = 1 > 0$ and is therefore nonzero ($e_k \neq 0_V$), step 5 holds if and only if every $e_k$ ($k \in \{1, \dots, n\}$) is an eigenvector of $T$.
$$\textbf{Q.E.D.}$$
