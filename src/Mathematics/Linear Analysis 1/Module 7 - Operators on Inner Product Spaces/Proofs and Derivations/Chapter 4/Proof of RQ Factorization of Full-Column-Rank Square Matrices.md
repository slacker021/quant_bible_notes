---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], let $n \ge 1$ be a positive integer, let $\mathbb{F}^n$ be equipped with the [[Chapter 1 - Inner Products and Norms|Euclidean inner product]] $\langle \cdot, \cdot \rangle$, and let $A \in \mathbb{F}^{n,n}$ be an $n$-by-$n$ matrix whose columns $v_1, \dots, v_n \in \mathbb{F}^n$ are linearly independent.

Taking $n = 2$, $\mathbb{F} = \mathbb{R}$, and
$$
A = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}
$$
(whose columns $(1, 0)$ and $(1, 1)$ are linearly independent) yields the factorization
$$
A = R Q = \begin{pmatrix} \sqrt{2} & 0 \\ \frac{1}{\sqrt{2}} & \frac{1}{\sqrt{2}} \end{pmatrix} \begin{pmatrix} \frac{1}{\sqrt{2}} & \frac{1}{\sqrt{2}} \\ -\frac{1}{\sqrt{2}} & \frac{1}{\sqrt{2}} \end{pmatrix},
$$
where $R$ is lower triangular with positive diagonal entries $\sqrt{2}, \frac{1}{\sqrt{2}} > 0$ and $Q$ is unitary; this supplies an explicit **Non-Vacuity Witness**.

---
### Linear Independence of the Columns of $A^*$
Let $(e_1, \dots, e_n)$ denote the standard orthonormal basis of $\mathbb{F}^n$, and let $T \in \mathcal{L}(\mathbb{F}^n)$ be the linear operator defined by $Tx := Ax$ for all $x \in \mathbb{F}^n$, so that its [[Chapter 3 - Matrices|matrix representation]] is $\mathcal{M}(T, (e_1, \dots, e_n)) = A$. Because the columns $Te_1, \dots, Te_n$ of $A$ form a linearly independent list of length $n = \dim \mathbb{F}^n$, $(Te_1, \dots, Te_n)$ is a [[Chapter 2 - Bases|basis]] of $\mathbb{F}^n$. Consequently, $T$ is surjective and hence [[Chapter 3 - Invertibility and Isomorphisms|invertible]] on the finite-dimensional space $\mathbb{F}^n$.

By [[Proof of Injectivity, Surjectivity, and Rank-Nullity Duality of the Adjoint|adjoint duality]], invertibility of $T$ implies invertibility of $T^*$ (in particular, $T^*$ is injective). Because $(e_1, \dots, e_n)$ is an orthonormal basis of $\mathbb{F}^n$, [[Proof of Matrix Representation of the Adjoint in Orthonormal Bases|the matrix of the adjoint]] is $\mathcal{M}(T^*, (e_1, \dots, e_n)) = A^*$. Thus the columns of $A^*$ are $T^* e_1, \dots, T^* e_n$. Because $(e_1, \dots, e_n)$ is linearly independent and $T^*$ is injective, $T^* e_1, \dots, T^* e_n$ is linearly independent: if $\sum_{k=1}^n c_k (T^* e_k) = 0$ for scalars $c_1, \dots, c_n \in \mathbb{F}$, then $T^*\!\left(\sum_{k=1}^n c_k e_k\right) = 0$, so $\sum_{k=1}^n c_k e_k = 0$ by injectivity of $T^*$, forcing $c_1 = \dots = c_n = 0$.

---
### Existence of the Factorization
Because $A^* \in \mathbb{F}^{n,n}$ is a square matrix with linearly independent columns, all preconditions of the [[Proof of QR Factorization|QR factorization]] hold for $A^*$. Hence there exist a unitary matrix $\widetilde{Q} \in \mathbb{F}^{n,n}$ and an upper-triangular matrix $\widetilde{R} \in \mathbb{F}^{n,n}$ with strictly positive real diagonal entries $\widetilde{R}_{k,k} > 0$ for all $k \in \{1, \dots, n\}$ such that
$$
\begin{gather}
A^* = \widetilde{Q} \widetilde{R}. \tag{1}
\end{gather}
$$
Taking the conjugate transpose of both sides of step 1 using [[Proof of Algebraic Properties of the Adjoint|the algebraic properties of the adjoint]] ($(XY)^* = Y^* X^*$ and $(X^*)^* = X$) gives
$$
A = (A^*)^* = (\widetilde{Q} \widetilde{R})^* = \widetilde{R}^* \widetilde{Q}^*.
$$
Define $R := \widetilde{R}^*$ and $Q := \widetilde{Q}^*$. Then $A = RQ$, and:
1. **Lower-Triangularity and Positive Diagonal of $R$:** For all $j, k \in \{1, \dots, n\}$ with $j < k$, $k > j$ and hence $\widetilde{R}_{k,j} = 0$ because $\widetilde{R}$ is upper triangular; therefore $R_{j,k} = \overline{\widetilde{R}_{k,j}} = 0$, so $R$ is lower triangular. Moreover, for every $k \in \{1, \dots, n\}$, $\widetilde{R}_{k,k} \in (0, \infty) \subseteq \mathbb{R}$, so $R_{k,k} = \overline{\widetilde{R}_{k,k}} = \widetilde{R}_{k,k} > 0$.
2. **Unitarity of $Q$:** Because $\widetilde{Q}$ is unitary, the [[Proof of Equivalent Characterizations of Unitary Matrices|characterization of unitary matrices]] gives $\widetilde{Q}^* \widetilde{Q} = \widetilde{Q} \widetilde{Q}^* = I$. Since $Q = \widetilde{Q}^*$ and $Q^* = (\widetilde{Q}^*)^* = \widetilde{Q}$, it follows that $Q^* Q = \widetilde{Q} \widetilde{Q}^* = I$ and $Q Q^* = \widetilde{Q}^* \widetilde{Q} = I$. By the [[Proof of Equivalent Characterizations of Unitary Matrices|same characterization]], $Q$ is unitary.

---
### Uniqueness of the Factorization
Suppose $A = \widehat{R} \widehat{Q}$, where $\widehat{R} \in \mathbb{F}^{n,n}$ is lower triangular with strictly positive real diagonal entries $\widehat{R}_{k,k} > 0$ for all $k \in \{1, \dots, n\}$ and $\widehat{Q} \in \mathbb{F}^{n,n}$ is unitary. Taking the conjugate transpose of $A = \widehat{R} \widehat{Q}$ yields
$$
\begin{gather}
A^* = \widehat{Q}^* \widehat{R}^*. \tag{2}
\end{gather}
$$
Because $\widehat{Q}$ is unitary, the [[Proof of Equivalent Characterizations of Unitary Matrices|characterization of unitary matrices]] gives $\widehat{Q}^* \widehat{Q} = \widehat{Q} \widehat{Q}^* = I$, whence $(\widehat{Q}^*)^* \widehat{Q}^* = \widehat{Q} \widehat{Q}^* = I = \widehat{Q}^* \widehat{Q} = \widehat{Q}^* (\widehat{Q}^*)^*$, so $\widehat{Q}^*$ is also unitary. Because $\widehat{R}$ is lower triangular with strictly positive real diagonal entries, $(\widehat{R}^*)_{j,k} = \overline{\widehat{R}_{k,j}} = 0$ whenever $j > k$ (so $\widehat{R}^*$ is upper triangular), and $(\widehat{R}^*)_{k,k} = \overline{\widehat{R}_{k,k}} = \widehat{R}_{k,k} > 0$ for every $k \in \{1, \dots, n\}$.

Applying the [[Proof of QR Factorization|uniqueness of the QR factorization]] to $A^*$ (whose columns are linearly independent) in steps 1 and 2 yields $\widehat{Q}^* = \widetilde{Q} = Q^*$ and $\widehat{R}^* = \widetilde{R} = R^*$. Taking conjugate transposes gives $\widehat{Q} = Q$ and $\widehat{R} = R$.
$$\textbf{Q.E.D.}$$
