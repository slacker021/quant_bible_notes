---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], and let $V$ and $W$ be finite-dimensional nonzero [[Chapter 1 - Inner Products and Norms|inner product spaces]] over $\mathbb{F}$ with [[Chapter 3 - Dimension|dimensions]] $m := \dim V \ge 1$ and $n := \dim W \ge 1$. Equip $V \otimes W$ with its [[Proof of Existence and Uniqueness of the Tensor-Product Inner Product|unique tensor-product inner product]] satisfying $\langle v \otimes w, u \otimes x \rangle = \langle v, u \rangle \langle w, x \rangle$ for all $v, u \in V$ and $w, x \in W$. Let $(e_1, \dots, e_m)$ be any [[Chapter 2 - Orthonormal Bases|orthonormal basis]] of $V$ and $(f_1, \dots, f_n)$ be any orthonormal basis of $W$.

Taking $V = W = \mathbb{R}^2$ with the standard inner product, $e_1 = \frac{1}{\sqrt{2}}(1, 1)$, $e_2 = \frac{1}{\sqrt{2}}(1, -1)$, and $f_1 = (1, 0)$, $f_2 = (0, 1)$ supplies an explicit **Non-Vacuity Witness**: the four tensors $\{e_j \otimes f_k\}_{j,k \in \{1,2\}}$ form a basis of $\mathbb{R}^2 \otimes \mathbb{R}^2$ with $\langle e_j \otimes f_k, e_M \otimes f_N \rangle = \langle e_j, e_M \rangle \langle f_k, f_N \rangle = \delta_{j,M} \delta_{k,N}$ for all $j, k, M, N \in \{1, 2\}$, so they constitute an orthonormal basis.

By the [[Chapter 4 - Tensor Products|basis theorem for tensor products]], the doubly indexed list
$$
\{e_j \otimes f_k\}_{j=1,\dots,m;\, k=1,\dots,n}
$$
is a basis of $V \otimes W$. It therefore suffices to verify that this list is orthonormal with respect to the tensor-product inner product on $V \otimes W$.

Let $j, M \in \{1, \dots, m\}$ and $k, N \in \{1, \dots, n\}$ be arbitrary. By the [[Proof of Existence and Uniqueness of the Tensor-Product Inner Product|defining property of the tensor-product inner product]]—correcting the index-swap typographical error $e_N \otimes f_M$ in the primary source—and the orthonormality of $(e_1, \dots, e_m)$ in $V$ and $(f_1, \dots, f_n)$ in $W$,
$$
\langle e_j \otimes f_k,\, e_M \otimes f_N \rangle = \langle e_j, e_M \rangle \langle f_k, f_N \rangle = \delta_{j,M} \delta_{k,N} =
\begin{cases}
1 & \text{if } j = M \text{ and } k = N, \\
0 & \text{otherwise.}
\end{cases}
$$
Because $\{e_j \otimes f_k\}_{j=1,\dots,m;\, k=1,\dots,n}$ is both an orthonormal list in $V \otimes W$ and a basis of $V \otimes W$, it is an [[Chapter 2 - Orthonormal Bases|orthonormal basis]] of $V \otimes W$.
$$
\textbf{Q.E.D.}
$$
