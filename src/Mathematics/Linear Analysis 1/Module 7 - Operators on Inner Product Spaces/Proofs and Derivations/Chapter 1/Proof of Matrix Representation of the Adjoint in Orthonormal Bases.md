---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]], let $V$ and $W$ be nonzero finite-dimensional [[Chapter 1 - Inner Products and Norms|inner product spaces]] over $\mathbb{F}$ with $n := \dim V \ge 1$ and $m := \dim W \ge 1$, let $T \in \mathcal{L}(V, W)$ be a linear map with [[Proof of Linearity of the Adjoint Map|adjoint]] $T^* \in \mathcal{L}(W, V)$, let $(e_1, \dots, e_n)$ be an orthonormal basis of $V$, and let $(f_1, \dots, f_m)$ be an [[Chapter 2 - Orthonormal Bases|orthonormal basis]] of $W$. Taking $V = W = \mathbb{C}^2$ with the standard orthonormal bases and $T(z_1, z_2) := (iz_1 + 2z_2, (3 - 4i)z_1)$ gives $T^*(w_1, w_2) = (-iw_1 + (3 + 4i)w_2, 2w_1)$, so $\mathcal{M}(T) = \begin{pmatrix} i & 2 \\ 3 - 4i & 0 \end{pmatrix}$ and $\mathcal{M}(T^*) = \begin{pmatrix} -i & 3 + 4i \\ 2 & 0 \end{pmatrix} = (\mathcal{M}(T))^*$, providing an explicit **Non-Vacuity Witness**.

---
### Entrywise Computation in Orthonormal Bases
Let $A := \mathcal{M}(T, (e_1, \dots, e_n), (f_1, \dots, f_m)) \in \mathbb{F}^{m \times n}$ and $B := \mathcal{M}(T^*, (f_1, \dots, f_m), (e_1, \dots, e_n)) \in \mathbb{F}^{n \times m}$ denote the [[Chapter 3 - Matrices|matrices]] of $T$ and $T^*$ with respect to the given bases. For each $k \in \{1, \dots, n\}$, $Te_k \in W$. Because $(f_1, \dots, f_m)$ is an orthonormal basis of $W$, the [[Proof of Fourier Expansion, Parseval's Identity, and Inner-Product Coordinates|Fourier expansion]] yields:
$$
\begin{gather}
Te_k = \sum_{j=1}^m \langle Te_k, f_j \rangle f_j. \tag{1}
\end{gather}
By definition of the [[Chapter 3 - Matrices|matrix of a linear map]], the entries in the $k$th column of $A$ are the scalars in the expansion of $Te_k$ with respect to $(f_1, \dots, f_m)$. Step 1 therefore gives:
$$
\begin{gather}
A_{j, k} = \langle Te_k, f_j \rangle \qquad \forall j \in \{1, \dots, m\},\; \forall k \in \{1, \dots, n\}. \tag{2}
\end{gather}
Analogously, for each $j \in \{1, \dots, m\}$, $T^*f_j \in V$. Because $(e_1, \dots, e_n)$ is an orthonormal basis of $V$, the [[Proof of Fourier Expansion, Parseval's Identity, and Inner-Product Coordinates|Fourier expansion]] yields:
$$
\begin{gather}
T^*f_j = \sum_{k=1}^n \langle T^*f_j, e_k \rangle e_k, \tag{3}
\end{gather}
and hence the $(k, j)$-entry of $B$ is:
$$
\begin{gather}
B_{k, j} = \langle T^*f_j, e_k \rangle \qquad \forall k \in \{1, \dots, n\},\; \forall j \in \{1, \dots, m\}. \tag{4}
\end{gather}

---
### Identification with the Conjugate Transpose
Let $k \in \{1, \dots, n\}$ and $j \in \{1, \dots, m\}$ be arbitrary. Combining step 4, [[Chapter 1 - Inner Products and Norms|conjugate symmetry]] of the inner product on $V$, the defining property of $T^*$, and step 2 yields:
$$
\begin{gather}
B_{k, j} = \langle T^*f_j, e_k \rangle = \overline{\langle e_k, T^*f_j \rangle} = \overline{\langle Te_k, f_j \rangle} = \overline{A_{j, k}} = (A^*)_{k, j}. \tag{5}
\end{gather}
Because $B$ and $A^*$ are both $n$-by-$m$ matrices over $\mathbb{F}$ whose $(k, j)$-entries agree for every $k \in \{1, \dots, n\}$ and $j \in \{1, \dots, m\}$ by step 5, it follows that $\mathcal{M}(T^*, (f_1, \dots, f_m), (e_1, \dots, e_n)) = (\mathcal{M}(T, (e_1, \dots, e_n), (f_1, \dots, f_m)))^*$.
$$\textbf{Q.E.D.}$$