---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], let $m > 1$ be an integer, and let $V_1, \dots, V_m$ be finite-dimensional nonzero [[Chapter 1 - Inner Products and Norms|inner product spaces]] over $\mathbb{F}$ with [[Chapter 3 - Dimension|dimension]] $n_k := \dim V_k \ge 1$ for each $k \in \{1, \dots, m\}$. For each $k \in \{1, \dots, m\}$, let $(e^{(k)}_1, \dots, e^{(k)}_{n_k})$ be an orthonormal basis of $V_k$, which exists by the [[Chapter 2 - Orthonormal Bases|Gram–Schmidt procedure]]. By the [[Proof of Dimension, Basis, and Universal Property of Multi-Fold Tensor Products|basis theorem for multi-fold tensor products]], the multi-indexed list
$$
\bigl\{e^{(1)}_{j_1} \otimes \cdots \otimes e^{(m)}_{j_m}\bigr\}_{j_1=1,\dots,n_1;\,\dots;\, j_m=1,\dots,n_m}
$$
is a basis of $V_1 \otimes \cdots \otimes V_m$.

Taking $m = 3$ and $V_1 = V_2 = V_3 = \mathbb{R}^2$ with the standard inner product and standard orthonormal basis $(e_1, e_2)$ supplies an explicit **Non-Vacuity Witness**: for $v_1 = (3, 4)$, $v_2 = (0, 2)$, and $v_3 = (1, 1)$, the inner product gives $\|v_1 \otimes v_2 \otimes v_3\| = \sqrt{25 \cdot 4 \cdot 2} = 10\sqrt{2} = 5 \cdot 2 \cdot \sqrt{2} = \|v_1\| \|v_2\| \|v_3\|$, and the eight basis vectors $\{e_{j_1} \otimes e_{j_2} \otimes e_{j_3}\}_{j_1, j_2, j_3 \in \{1, 2\}}$ satisfy $\langle e_{j_1} \otimes e_{j_2} \otimes e_{j_3}, e_{r_1} \otimes e_{r_2} \otimes e_{r_3} \rangle = \delta_{j_1, r_1} \delta_{j_2, r_2} \delta_{j_3, r_3}$.

---
### Existence and Uniqueness of the Multi-Fold Inner Product
Define $\langle \cdot, \cdot \rangle : (V_1 \otimes \cdots \otimes V_m) \times (V_1 \otimes \cdots \otimes V_m) \to \mathbb{F}$ by
$$
\left\langle \sum_{j_1,\dots,j_m} b_{j_1,\dots,j_m} \bigl(e^{(1)}_{j_1} \otimes \cdots \otimes e^{(m)}_{j_m}\bigr),\; \sum_{j_1,\dots,j_m} c_{j_1,\dots,j_m} \bigl(e^{(1)}_{j_1} \otimes \cdots \otimes e^{(m)}_{j_m}\bigr) \right\rangle := \sum_{j_1,\dots,j_m} b_{j_1,\dots,j_m} \overline{c_{j_1,\dots,j_m}}, \tag{1}
$$
where each multi-index sum runs over $1 \le j_k \le n_k$ for $k = 1, \dots, m$. Because $\bigl\{e^{(1)}_{j_1} \otimes \cdots \otimes e^{(m)}_{j_m}\bigr\}$ is a basis of $V_1 \otimes \cdots \otimes V_m$, the coefficient arrays $(b_{j_1,\dots,j_m})$ and $(c_{j_1,\dots,j_m})$ are uniquely determined, so step 1 is well-defined.

Verify the five [[Chapter 1 - Inner Products and Norms|inner product axioms]] for step 1:
1. **Positivity**: For $z = \sum_{j_1,\dots,j_m} b_{j_1,\dots,j_m} \bigl(e^{(1)}_{j_1} \otimes \cdots \otimes e^{(m)}_{j_m}\bigr)$, $\langle z, z \rangle = \sum_{j_1,\dots,j_m} |b_{j_1,\dots,j_m}|^2 \ge 0$.
2. **Definiteness**: $\langle z, z \rangle = 0$ if and only if $|b_{j_1,\dots,j_m}|^2 = 0$ for every multi-index $(j_1, \dots, j_m)$, which holds if and only if $b_{j_1,\dots,j_m} = 0$ for all $(j_1, \dots, j_m)$, i.e., $z = 0$.
3. **Additivity in the first slot**: For $z_1 = \sum b^{(1)}_{j_1,\dots,j_m} (e^{(1)}_{j_1} \otimes \cdots \otimes e^{(m)}_{j_m})$, $z_2 = \sum b^{(2)}_{j_1,\dots,j_m} (e^{(1)}_{j_1} \otimes \cdots \otimes e^{(m)}_{j_m})$, and $y = \sum c_{j_1,\dots,j_m} (e^{(1)}_{j_1} \otimes \cdots \otimes e^{(m)}_{j_m})$,
   $$
   \langle z_1 + z_2, y \rangle = \sum_{j_1,\dots,j_m} \bigl(b^{(1)}_{j_1,\dots,j_m} + b^{(2)}_{j_1,\dots,j_m}\bigr) \overline{c_{j_1,\dots,j_m}} = \langle z_1, y \rangle + \langle z_2, y \rangle.
   $$
4. **Homogeneity in the first slot**: For $\lambda \in \mathbb{F}$,
   $$
   \langle \lambda z, y \rangle = \sum_{j_1,\dots,j_m} \bigl(\lambda b_{j_1,\dots,j_m}\bigr) \overline{c_{j_1,\dots,j_m}} = \lambda \langle z, y \rangle.
   $$
5. **Conjugate symmetry**:
   $$
   \langle y, z \rangle = \sum_{j_1,\dots,j_m} c_{j_1,\dots,j_m} \overline{b_{j_1,\dots,j_m}} = \overline{\sum_{j_1,\dots,j_m} b_{j_1,\dots,j_m} \overline{c_{j_1,\dots,j_m}}} = \overline{\langle z, y \rangle}.
   $$

Next, let $v_k, u_k \in V_k$ for $k = 1, \dots, m$. Expanding in the [[Chapter 2 - Orthonormal Bases|orthonormal bases]] $(e^{(k)}_1, \dots, e^{(k)}_{n_k})$ gives $v_k = \sum_{j_k=1}^{n_k} v^{(k)}_{j_k} e^{(k)}_{j_k}$ and $u_k = \sum_{j_k=1}^{n_k} u^{(k)}_{j_k} e^{(k)}_{j_k}$ with $\langle v_k, u_k \rangle = \sum_{j_k=1}^{n_k} v^{(k)}_{j_k} \overline{u^{(k)}_{j_k}}$. By [[Proof of Dimension, Basis, and Universal Property of Multi-Fold Tensor Products|multilinearity of the tensor product]] and step 1,
$$
\begin{aligned}
\langle v_1 \otimes \cdots \otimes v_m,\, u_1 \otimes \cdots \otimes u_m \rangle
&= \left\langle \sum_{j_1,\dots,j_m} v^{(1)}_{j_1} \cdots v^{(m)}_{j_m} \bigl(e^{(1)}_{j_1} \otimes \cdots \otimes e^{(m)}_{j_m}\bigr),\; \sum_{j_1,\dots,j_m} u^{(1)}_{j_1} \cdots u^{(m)}_{j_m} \bigl(e^{(1)}_{j_1} \otimes \cdots \otimes e^{(m)}_{j_m}\bigr) \right\rangle \\
&= \sum_{j_1=1}^{n_1} \cdots \sum_{j_m=1}^{n_m} \bigl(v^{(1)}_{j_1} \overline{u^{(1)}_{j_1}}\bigr) \cdots \bigl(v^{(m)}_{j_m} \overline{u^{(m)}_{j_m}}\bigr) \\
&= \prod_{k=1}^m \left(\sum_{j_k=1}^{n_k} v^{(k)}_{j_k} \overline{u^{(k)}_{j_k}}\right) \\
&= \prod_{k=1}^m \langle v_k, u_k \rangle.
\end{aligned}
\tag{2}
$$

To prove uniqueness, suppose $\langle \cdot, \cdot \rangle_1$ and $\langle \cdot, \cdot \rangle_2$ are inner products on $V_1 \otimes \cdots \otimes V_m$ satisfying step 2 on all elementary tensors. For any $z = \sum_{j_1,\dots,j_m} b_{j_1,\dots,j_m} \bigl(e^{(1)}_{j_1} \otimes \cdots \otimes e^{(m)}_{j_m}\bigr)$ and $y = \sum_{r_1,\dots,r_m} c_{r_1,\dots,r_m} \bigl(e^{(1)}_{r_1} \otimes \cdots \otimes e^{(m)}_{r_m}\bigr)$ in $V_1 \otimes \cdots \otimes V_m$, linearity in the first slot and conjugate-linearity in the second slot yield
$$
\begin{aligned}
\langle z, y \rangle_1 &= \sum_{j_1,\dots,j_m} \sum_{r_1,\dots,r_m} b_{j_1,\dots,j_m} \overline{c_{r_1,\dots,r_m}} \bigl\langle e^{(1)}_{j_1} \otimes \cdots \otimes e^{(m)}_{j_m},\; e^{(1)}_{r_1} \otimes \cdots \otimes e^{(m)}_{r_m} \bigr\rangle_1 \\
&= \sum_{j_1,\dots,j_m} \sum_{r_1,\dots,r_m} b_{j_1,\dots,j_m} \overline{c_{r_1,\dots,r_m}} \bigl\langle e^{(1)}_{j_1} \otimes \cdots \otimes e^{(m)}_{j_m},\; e^{(1)}_{r_1} \otimes \cdots \otimes e^{(m)}_{r_m} \bigr\rangle_2 = \langle z, y \rangle_2,
\end{aligned}
$$
so $\langle \cdot, \cdot \rangle_1 = \langle \cdot, \cdot \rangle_2$.

---
### Norm Multiplicativity
For any $(v_1, \dots, v_m) \in V_1 \times \cdots \times V_m$, setting $u_k = v_k$ for all $k \in \{1, \dots, m\}$ in step 2 gives
$$
\|v_1 \otimes \cdots \otimes v_m\|^2 = \langle v_1 \otimes \cdots \otimes v_m,\, v_1 \otimes \cdots \otimes v_m \rangle = \prod_{k=1}^m \langle v_k, v_k \rangle = \prod_{k=1}^m \|v_k\|^2.
$$
Taking nonnegative square roots of both sides yields
$$
\|v_1 \otimes \cdots \otimes v_m\| = \prod_{k=1}^m \|v_k\|.
$$

---
### Orthonormal Basis of $V_1 \otimes \cdots \otimes V_m$
Now let $(f^{(k)}_1, \dots, f^{(k)}_{n_k})$ be any orthonormal basis of $V_k$ for each $k \in \{1, \dots, m\}$ (not necessarily the bases used in step 1). By the [[Proof of Dimension, Basis, and Universal Property of Multi-Fold Tensor Products|basis theorem for multi-fold tensor products]], the multi-indexed list
$$
\bigl\{f^{(1)}_{j_1} \otimes \cdots \otimes f^{(m)}_{j_m}\bigr\}_{j_1=1,\dots,n_1;\,\dots;\, j_m=1,\dots,n_m}
$$
is a basis of $V_1 \otimes \cdots \otimes V_m$. For any two multi-indices $(j_1, \dots, j_m)$ and $(r_1, \dots, r_m)$ with $1 \le j_k, r_k \le n_k$, step 2 and the orthonormality of each $(f^{(k)}_1, \dots, f^{(k)}_{n_k})$ give
$$
\bigl\langle f^{(1)}_{j_1} \otimes \cdots \otimes f^{(m)}_{j_m},\; f^{(1)}_{r_1} \otimes \cdots \otimes f^{(m)}_{r_m} \bigr\rangle = \prod_{k=1}^m \bigl\langle f^{(k)}_{j_k},\, f^{(k)}_{r_k} \bigr\rangle = \prod_{k=1}^m \delta_{j_k, r_k} =
\begin{cases}
1 & \text{if } (j_1, \dots, j_m) = (r_1, \dots, r_m), \\
0 & \text{otherwise.}
\end{cases}
$$
Hence $\bigl\{f^{(1)}_{j_1} \otimes \cdots \otimes f^{(m)}_{j_m}\bigr\}_{j_1=1,\dots,n_1;\,\dots;\, j_m=1,\dots,n_m}$ is an [[Chapter 2 - Orthonormal Bases|orthonormal basis]] of $V_1 \otimes \cdots \otimes V_m$.
$$
\textbf{Q.E.D.}
$$
