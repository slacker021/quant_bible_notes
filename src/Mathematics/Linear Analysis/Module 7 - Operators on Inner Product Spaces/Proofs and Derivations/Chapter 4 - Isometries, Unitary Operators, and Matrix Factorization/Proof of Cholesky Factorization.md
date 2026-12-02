---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $n \ge 1$ be a positive integer, let $\mathbb{F}^n$ be equipped with the Euclidean inner product $\langle \cdot, \cdot \rangle$ ([[Chapter 1 - Inner Products and Norms]]), and let $B \in \mathbb{F}^{n,n}$ be a positive definite matrix, meaning that $B^* = B$ and $\langle Bx, x \rangle > 0$ for every nonzero $x \in \mathbb{F}^n$ (identifying elements of $\mathbb{F}^n$ with $n$-by-$1$ column vectors). Let $(e_1, \dots, e_n)$ denote the standard orthonormal basis of $\mathbb{F}^n$.

Taking $n = 2$, $\mathbb{F} = \mathbb{R}$, and
$$
B = \begin{pmatrix} 1 & 2 \\ 2 & 5 \end{pmatrix}
$$
supplies an explicit **Non-Vacuity Witness**: $B^* = B^T = B$, every nonzero $(x_1, x_2) \in \mathbb{R}^2$ satisfies
$$
\langle B(x_1, x_2), (x_1, x_2) \rangle = x_1^2 + 4x_1 x_2 + 5x_2^2 = (x_1 + 2x_2)^2 + x_2^2 > 0,
$$
and $B = R^* R$ for the upper-triangular matrix
$$
R = \begin{pmatrix} 1 & 2 \\ 0 & 1 \end{pmatrix}
$$
with strictly positive diagonal entries $1, 1 > 0$.

---
### Existence of the Factorization
Let $T \in \mathcal{L}(\mathbb{F}^n)$ be the linear operator defined by $Tx := Bx$ for all $x \in \mathbb{F}^n$, so that $\mathcal{M}(T, (e_1, \dots, e_n)) = B$ ([[Chapter 3 - Matrices]]). Because $(e_1, \dots, e_n)$ is an orthonormal basis of $\mathbb{F}^n$, [[Proof of Matrix Representation of the Adjoint in Orthonormal Bases]] gives
$$
\mathcal{M}(T^*, (e_1, \dots, e_n)) = B^* = B = \mathcal{M}(T, (e_1, \dots, e_n)),
$$
so $T^* = T$ by injectivity of the matrix representation map ([[Chapter 3 - Matrices]]). Thus $T$ is self-adjoint, and $\langle Tx, x \rangle = \langle Bx, x \rangle > 0$ for every nonzero $x \in \mathbb{F}^n$. All preconditions of [[Proof of Strict Quadratic-Form Characterization of Positive Invertible Operators]] are satisfied, whence $T$ is a positive invertible operator.

Because $T$ is a positive operator on the finite-dimensional inner product space $\mathbb{F}^n$, [[Proof of Equivalent Characterizations of Positive Operators]] guarantees the existence of a positive square root $P \in \mathcal{L}(\mathbb{F}^n)$ of $T$, so $P^* = P$ and $P^2 = T$. Observe that $P$ is invertible: if $x \in \ker(P)$, then $Tx = P(Px) = P(0) = 0$, so $x = 0$ by injectivity of $T$; because $\mathbb{F}^n$ is finite-dimensional, injectivity of $P$ implies that $P$ is invertible ([[Chapter 3 - Invertibility and Isomorphisms]]).

Let $A := \mathcal{M}(P, (e_1, \dots, e_n)) \in \mathbb{F}^{n,n}$. By [[Proof of Matrix Representation of the Adjoint in Orthonormal Bases]], $A^* = \mathcal{M}(P^*, (e_1, \dots, e_n)) = \mathcal{M}(P, (e_1, \dots, e_n)) = A$, and because matrix multiplication corresponds to operator composition ([[Chapter 3 - Matrices]]),
$$
\begin{gather}
B = \mathcal{M}(T, (e_1, \dots, e_n)) = \mathcal{M}(P^2, (e_1, \dots, e_n)) = \mathcal{M}(P^* P, (e_1, \dots, e_n)) = A^* A. \tag{1}
\end{gather}
$$
Moreover, because $P$ is invertible and $(e_1, \dots, e_n)$ is a basis of $\mathbb{F}^n$, $(Pe_1, \dots, Pe_n)$ is a basis of $\mathbb{F}^n$; hence the columns $Pe_1, \dots, Pe_n$ of $A$ are linearly independent.

All preconditions of [[Proof of QR Factorization]] are satisfied for $A \in \mathbb{F}^{n,n}$. Thus there exist a unitary matrix $Q \in \mathbb{F}^{n,n}$ and an upper-triangular matrix $R \in \mathbb{F}^{n,n}$ with only strictly positive real numbers on its diagonal such that $A = QR$. Taking conjugate transposes gives $A^* = (QR)^* = R^* Q^*$. Because $Q$ is unitary, [[Proof of Equivalent Characterizations of Unitary Matrices]] gives $Q^* Q = I$. Substituting into step 1 yields
$$
B = A^* A = (R^* Q^*)(QR) = R^* (Q^* Q) R = R^* I R = R^* R,
$$
establishing existence.

---
### Uniqueness of the Factorization
Suppose $S \in \mathbb{F}^{n,n}$ is an upper-triangular matrix with only strictly positive real numbers on its diagonal such that
$$
\begin{gather}
B = S^* S. \tag{2}
\end{gather}
$$
First, verify that $S$ is invertible. Let $U \in \mathcal{L}(\mathbb{F}^n)$ be the operator $Ux := Sx$ for $x \in \mathbb{F}^n$. If $x \in \ker(U)$, then $Sx = 0$ and step 2 gives $Tx = Bx = S^*(Sx) = S^*(0) = 0$. Because $T$ is invertible, $Tx = 0$ forces $x = 0$, so $\ker(U) = \{0\}$ and $U$ is injective. Since $\mathbb{F}^n$ is finite-dimensional, $U$ is invertible ([[Chapter 3 - Invertibility and Isomorphisms]]), so $S$ has a matrix inverse $S^{-1} = \mathcal{M}(U^{-1}, (e_1, \dots, e_n))$. By [[Proof of Algebraic Properties of the Adjoint]] and [[Proof of Matrix Representation of the Adjoint in Orthonormal Bases]], $S^*$ is also invertible with $(S^*)^{-1} = (S^{-1})^*$.

Multiplying step 2 on the right by $S^{-1}$ yields $B S^{-1} = S^*$. Using $A \in \mathbb{F}^{n,n}$ from step 1 ($B = A^* A$), compute
$$
(A S^{-1})^* (A S^{-1}) = (S^{-1})^* A^* A S^{-1} = (S^*)^{-1} B S^{-1} = (S^*)^{-1} S^* = I.
$$
Consequently, for every $x \in \mathbb{F}^n$,
$$
\|(A S^{-1})x\|^2 = \langle (A S^{-1})x, (A S^{-1})x \rangle = \langle (A S^{-1})^* (A S^{-1})x, x \rangle = \langle Ix, x \rangle = \|x\|^2,
$$
so $\|(A S^{-1})x\| = \|x\|$ for all $x \in \mathbb{F}^n$. By [[Proof of Equivalent Characterizations of Unitary Matrices]], the matrix $A S^{-1}$ is unitary.

Thus $A = (A S^{-1}) S$ expresses $A$ as the product of a unitary matrix $A S^{-1}$ and an upper-triangular matrix $S$ with only strictly positive real numbers on its diagonal. Because $A$ has linearly independent columns, the uniqueness part of [[Proof of QR Factorization]] implies $S = R$.
$$\textbf{Q.E.D.}$$
