---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), and let $V$ and $W$ be finite-dimensional nonzero inner product spaces over $\mathbb{F}$ with $m := \dim V \ge 1$ and $n := \dim W \ge 1$ ([[Chapter 1 - Inner Products and Norms]], [[Chapter 3 - Dimension]]). Let $(e_1, \dots, e_m)$ be an orthonormal basis of $V$ and $(f_1, \dots, f_n)$ be an orthonormal basis of $W$, both of which exist by the Gram–Schmidt procedure ([[Chapter 2 - Orthonormal Bases]]). By the basis theorem for tensor products ([[Chapter 4 - Tensor Products]]), $\{e_j \otimes f_k\}_{j=1,\dots,m;\, k=1,\dots,n}$ is a basis of $V \otimes W$, so every element of $V \otimes W$ has a unique representation as a linear combination of the vectors $e_j \otimes f_k$.

Taking $V = W = \mathbb{C}^2$ with the standard inner product and standard orthonormal basis $(e_1, e_2)$ supplies an explicit **Non-Vacuity Witness**: for $v = (1, i)$, $u = (2, 1)$, $w = (0, 1)$, and $x = (1, -i)$, expanding in $\{e_j \otimes e_k\}$ gives $v \otimes w = e_1 \otimes e_2 + i(e_2 \otimes e_2)$ and $u \otimes x = 2(e_1 \otimes e_1) - 2i(e_1 \otimes e_2) + e_2 \otimes e_1 - i(e_2 \otimes e_2)$, so the inner product yields $\langle v \otimes w, u \otimes x \rangle = 1 \cdot \overline{(-2i)} + i \cdot \overline{(-i)} = 2i - 1 = (2 + i)i = \langle v, u \rangle \langle w, x \rangle$.

---
### Construction and Verification of the Inner Product Axioms
Define a function $\langle \cdot, \cdot \rangle : (V \otimes W) \times (V \otimes W) \to \mathbb{F}$ on $V \otimes W$ (correcting the typographical error $V \times W$ in the primary source) by
$$
\left\langle \sum_{k=1}^n \sum_{j=1}^m b_{j,k} (e_j \otimes f_k),\; \sum_{k=1}^n \sum_{j=1}^m c_{j,k} (e_j \otimes f_k) \right\rangle := \sum_{k=1}^n \sum_{j=1}^m b_{j,k} \overline{c_{j,k}} \tag{1}
$$
for all scalars $b_{j,k}, c_{j,k} \in \mathbb{F}$. Because $\{e_j \otimes f_k\}_{j=1,\dots,m;\, k=1,\dots,n}$ is a basis of $V \otimes W$, the coefficient lists $\{b_{j,k}\}$ and $\{c_{j,k}\}$ are uniquely determined by the two arguments, so step 1 is well-defined.

Verify explicitly that step 1 satisfies all five inner product axioms ([[Chapter 1 - Inner Products and Norms]]):
1. **Positivity**: For any $z = \sum_{k=1}^n \sum_{j=1}^m b_{j,k} (e_j \otimes f_k) \in V \otimes W$,
   $$
   \langle z, z \rangle = \sum_{k=1}^n \sum_{j=1}^m b_{j,k} \overline{b_{j,k}} = \sum_{k=1}^n \sum_{j=1}^m |b_{j,k}|^2 \ge 0,
   $$
   because each $|b_{j,k}|^2$ is a nonnegative real number.
2. **Definiteness**: If $z = 0$, then $b_{j,k} = 0$ for all $j \in \{1, \dots, m\}$ and $k \in \{1, \dots, n\}$ by linear independence of $\{e_j \otimes f_k\}$, so $\langle z, z \rangle = 0$. Conversely, if $\langle z, z \rangle = \sum_{k=1}^n \sum_{j=1}^m |b_{j,k}|^2 = 0$, then each nonnegative real summand satisfies $|b_{j,k}|^2 = 0$, whence $b_{j,k} = 0$ for all $j$ and $k$, and therefore $z = 0$.
3. **Additivity in the first slot**: For $z_1 = \sum_{k=1}^n \sum_{j=1}^m b^{(1)}_{j,k} (e_j \otimes f_k)$, $z_2 = \sum_{k=1}^n \sum_{j=1}^m b^{(2)}_{j,k} (e_j \otimes f_k)$, and $y = \sum_{k=1}^n \sum_{j=1}^m c_{j,k} (e_j \otimes f_k)$ in $V \otimes W$,
   $$
   \begin{aligned}
   \langle z_1 + z_2, y \rangle &= \left\langle \sum_{k=1}^n \sum_{j=1}^m \bigl(b^{(1)}_{j,k} + b^{(2)}_{j,k}\bigr)(e_j \otimes f_k),\; \sum_{k=1}^n \sum_{j=1}^m c_{j,k} (e_j \otimes f_k) \right\rangle \\
   &= \sum_{k=1}^n \sum_{j=1}^m \bigl(b^{(1)}_{j,k} + b^{(2)}_{j,k}\bigr) \overline{c_{j,k}} \\
   &= \sum_{k=1}^n \sum_{j=1}^m b^{(1)}_{j,k} \overline{c_{j,k}} + \sum_{k=1}^n \sum_{j=1}^m b^{(2)}_{j,k} \overline{c_{j,k}} = \langle z_1, y \rangle + \langle z_2, y \rangle.
   \end{aligned}
   $$
4. **Homogeneity in the first slot**: For $\lambda \in \mathbb{F}$, $z = \sum_{k=1}^n \sum_{j=1}^m b_{j,k} (e_j \otimes f_k)$, and $y = \sum_{k=1}^n \sum_{j=1}^m c_{j,k} (e_j \otimes f_k)$ in $V \otimes W$,
   $$
   \langle \lambda z, y \rangle = \left\langle \sum_{k=1}^n \sum_{j=1}^m (\lambda b_{j,k}) (e_j \otimes f_k),\; \sum_{k=1}^n \sum_{j=1}^m c_{j,k} (e_j \otimes f_k) \right\rangle = \sum_{k=1}^n \sum_{j=1}^m (\lambda b_{j,k}) \overline{c_{j,k}} = \lambda \sum_{k=1}^n \sum_{j=1}^m b_{j,k} \overline{c_{j,k}} = \lambda \langle z, y \rangle.
   $$
5. **Conjugate symmetry**: For $z = \sum_{k=1}^n \sum_{j=1}^m b_{j,k} (e_j \otimes f_k)$ and $y = \sum_{k=1}^n \sum_{j=1}^m c_{j,k} (e_j \otimes f_k)$ in $V \otimes W$,
   $$
   \langle y, z \rangle = \sum_{k=1}^n \sum_{j=1}^m c_{j,k} \overline{b_{j,k}} = \sum_{k=1}^n \sum_{j=1}^m \overline{b_{j,k} \overline{c_{j,k}}} = \overline{\sum_{k=1}^n \sum_{j=1}^m b_{j,k} \overline{c_{j,k}}} = \overline{\langle z, y \rangle}.
   $$

Thus step 1 defines an inner product on $V \otimes W$.

---
### Verification of the Multiplicative Formula
Let $v, u \in V$ and $w, x \in W$. Expanding these vectors in the orthonormal bases $(e_1, \dots, e_m)$ and $(f_1, \dots, f_n)$ gives
$$
v = \sum_{j=1}^m v_j e_j, \qquad u = \sum_{j=1}^m u_j e_j, \qquad w = \sum_{k=1}^n w_k f_k, \qquad x = \sum_{k=1}^n x_k f_k
$$
for unique scalars $v_j, u_j, w_k, x_k \in \mathbb{F}$. By orthonormality of $(e_1, \dots, e_m)$ and $(f_1, \dots, f_n)$, $\langle v, u \rangle = \sum_{j=1}^m v_j \overline{u_j}$ and $\langle w, x \rangle = \sum_{k=1}^n w_k \overline{x_k}$ ([[Chapter 2 - Orthonormal Bases]]). By bilinearity of the tensor product ([[Chapter 4 - Tensor Products]]) and step 1,
$$
\begin{aligned}
\langle v \otimes w,\, u \otimes x \rangle &= \left\langle \sum_{k=1}^n \sum_{j=1}^m v_j w_k (e_j \otimes f_k),\; \sum_{k=1}^n \sum_{j=1}^m u_j x_k (e_j \otimes f_k) \right\rangle \\
&= \sum_{k=1}^n \sum_{j=1}^m (v_j w_k)\overline{(u_j x_k)} \\
&= \sum_{k=1}^n \sum_{j=1}^m v_j \overline{u_j} w_k \overline{x_k} \\
&= \left(\sum_{j=1}^m v_j \overline{u_j}\right)\left(\sum_{k=1}^n w_k \overline{x_k}\right) \\
&= \langle v, u \rangle \langle w, x \rangle.
\end{aligned}
$$

---
### Uniqueness
Suppose $\langle \cdot, \cdot \rangle_1$ and $\langle \cdot, \cdot \rangle_2$ are inner products on $V \otimes W$ such that
$$
\langle v \otimes w,\, u \otimes x \rangle_1 = \langle v, u \rangle \langle w, x \rangle = \langle v \otimes w,\, u \otimes x \rangle_2
$$
for all $v, u \in V$ and $w, x \in W$. Let $z, y \in V \otimes W$ be arbitrary. Because $\{e_j \otimes f_k\}_{j=1,\dots,m;\, k=1,\dots,n}$ is a basis of $V \otimes W$, there exist scalars $b_{j,k}, c_{r,s} \in \mathbb{F}$ such that $z = \sum_{k=1}^n \sum_{j=1}^m b_{j,k} (e_j \otimes f_k)$ and $y = \sum_{s=1}^n \sum_{r=1}^m c_{r,s} (e_r \otimes f_s)$. Using additivity and homogeneity in the first slot and additivity and conjugate homogeneity in the second slot ([[Chapter 1 - Inner Products and Norms]]),
$$
\begin{aligned}
\langle z, y \rangle_1 &= \sum_{s=1}^n \sum_{r=1}^m \sum_{k=1}^n \sum_{j=1}^m b_{j,k} \overline{c_{r,s}} \langle e_j \otimes f_k,\, e_r \otimes f_s \rangle_1 \\
&= \sum_{s=1}^n \sum_{r=1}^m \sum_{k=1}^n \sum_{j=1}^m b_{j,k} \overline{c_{r,s}} \langle e_j \otimes f_k,\, e_r \otimes f_s \rangle_2 = \langle z, y \rangle_2.
\end{aligned}
$$
Hence $\langle \cdot, \cdot \rangle_1 = \langle \cdot, \cdot \rangle_2$, establishing uniqueness.
$$
\textbf{Q.E.D.}
$$
