---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ and $W$ be finite-dimensional vector spaces over $\mathbb{F}$ ([[Chapter 3 - Dimension]]) with additive identities $0_V$ and $0_W$, and let $U$ be a vector space over $\mathbb{F}$ with additive identity $0_U$ ([[Chapter 2 - Axiomatic Vector Spaces and Elementary Properties]]). Recall that a function $\Gamma : V \times W \to U$ is a bilinear map if $v \mapsto \Gamma(v, w)$ belongs to $\mathcal{L}(V, U)$ for each $w \in W$ and $w \mapsto \Gamma(v, w)$ belongs to $\mathcal{L}(W, U)$ for each $v \in V$ ([[Chapter 1 - Vector Space of Linear Maps]]).

Taking $V = \mathbb{F}^2$ with standard basis $(e_1, e_2)$, $W = \mathbb{F}^2$ with standard basis $(f_1, f_2)$, $U = \mathbb{F}$, and $\Gamma_0\bigl((x_1, x_2), (y_1, y_2)\bigr) := x_1 y_1 + x_2 y_2$ supplies an explicit **Non-Vacuity Witness**: $\Gamma_0$ is bilinear, the unique linear map $\widehat{\Gamma}_0 \in \mathcal{L}(\mathbb{F}^2 \otimes \mathbb{F}^2, \mathbb{F})$ satisfies $\widehat{\Gamma}_0(e_j \otimes f_k) = \delta_{j, k}$ (so $\widehat{\Gamma}_0(e_1 \otimes f_1 + e_2 \otimes f_2) = 2 \neq 0$), and $(\widehat{\Gamma}_0)^\# = \Gamma_0$.

---
### Boundary Case ($\dim V = 0$ or $\dim W = 0$)
If $\dim V = 0$ or $\dim W = 0$, then $V = \{0_V\}$ or $W = \{0_W\}$. By [[Proof of Dimension of the Tensor Product of Two Vector Spaces]], $\dim(V \otimes W) = (\dim V)(\dim W) = 0$, so $V \otimes W = \{0_{V \otimes W}\}$, and every elementary tensor $v \otimes w$ equals $0_{V \otimes W}$ by [[Proof of Bilinearity and Zero-Vanishing Criterion for Elementary Tensors]].
- Given any bilinear map $\Gamma : V \times W \to U$, linearity in the zero-space slot implies $\Gamma(v, w) = 0_U$ for all $(v, w) \in V \times W$. Thus the zero map $\widehat{\Gamma} := 0 \in \mathcal{L}(V \otimes W, U)$ is the unique linear map satisfying $\widehat{\Gamma}(v \otimes w) = \Gamma(v, w)$ for all $(v, w) \in V \times W$.
- Given any $T \in \mathcal{L}(V \otimes W, U)$, $T(v \otimes w) = T(0_{V \otimes W}) = 0_U$ for all $(v, w) \in V \times W$, so the zero bilinear map $T^\#(v, w) := 0_U$ is the unique bilinear map satisfying $T^\#(v, w) = T(v \otimes w)$ for all $(v, w) \in V \times W$.

Henceforth assume $m := \dim V \ge 1$ and $n := \dim W \ge 1$.

---
### Universal Property: From Bilinear Maps on $V \times W$ to Linear Maps on $V \otimes W$
Let $\Gamma : V \times W \to U$ be a bilinear map. Let $(e_1, \dots, e_m)$ be a basis of $V$ and let $(f_1, \dots, f_n)$ be a basis of $W$ ([[Chapter 2 - Bases]]). By [[Proof of Tensor-Product Basis and Linear Independence Preservation]], $\{e_j \otimes f_k\}_{j = 1, \dots, m;\, k = 1, \dots, n}$ (in any fixed ordering) is a basis of $V \otimes W$.

By the Linear Map Lemma ([[Chapter 1 - Vector Space of Linear Maps]]), there exists a unique linear map $\widehat{\Gamma} \in \mathcal{L}(V \otimes W, U)$ such that
$$
\widehat{\Gamma}(e_j \otimes f_k) = \Gamma(e_j, f_k) \qquad \text{for all } j \in \{1, \dots, m\} \text{ and } k \in \{1, \dots, n\}. \tag{1}
$$
Let $(v, w) \in V \times W$ be arbitrary, and write $v = \sum_{j=1}^m a_j e_j$ and $w = \sum_{k=1}^n b_k f_k$ with $a_1, \dots, a_m, b_1, \dots, b_n \in \mathbb{F}$. By bilinearity of the tensor product ([[Proof of Bilinearity and Zero-Vanishing Criterion for Elementary Tensors]]), linearity of $\widehat{\Gamma}$, step 1, and bilinearity of $\Gamma$,
$$
\begin{aligned}
\widehat{\Gamma}(v \otimes w)
&= \widehat{\Gamma}\!\left(\sum_{k=1}^n \sum_{j=1}^m (a_j b_k)(e_j \otimes f_k)\right) \\
&= \sum_{k=1}^n \sum_{j=1}^m a_j b_k \widehat{\Gamma}(e_j \otimes f_k) \\
&= \sum_{k=1}^n \sum_{j=1}^m a_j b_k \Gamma(e_j, f_k) \\
&= \sum_{k=1}^n b_k \Gamma\!\left(\sum_{j=1}^m a_j e_j, f_k\right) \\
&= \Gamma\!\left(\sum_{j=1}^m a_j e_j, \sum_{k=1}^n b_k f_k\right) = \Gamma(v, w).
\end{aligned}
$$

To establish uniqueness, suppose $\widetilde{\Gamma} \in \mathcal{L}(V \otimes W, U)$ also satisfies $\widetilde{\Gamma}(v \otimes w) = \Gamma(v, w)$ for all $(v, w) \in V \times W$. In particular, $\widetilde{\Gamma}(e_j \otimes f_k) = \Gamma(e_j, f_k) = \widehat{\Gamma}(e_j \otimes f_k)$ for all $j \in \{1, \dots, m\}$ and $k \in \{1, \dots, n\}$. Because $\widetilde{\Gamma}$ and $\widehat{\Gamma}$ agree on the basis $\{e_j \otimes f_k\}_{j = 1, \dots, m;\, k = 1, \dots, n}$ of $V \otimes W$, uniqueness in the Linear Map Lemma ([[Chapter 1 - Vector Space of Linear Maps]]) forces $\widetilde{\Gamma} = \widehat{\Gamma}$.

---
### Converse: From Linear Maps on $V \otimes W$ to Bilinear Maps on $V \times W$
Let $T \in \mathcal{L}(V \otimes W, U)$ be a linear map. Define $T^\# : V \times W \to U$ by
$$
T^\#(v, w) := T(v \otimes w) \qquad \text{for all } (v, w) \in V \times W.
$$
Verify that $T^\#$ is bilinear:
- Fix $w \in W$. For all $v_1, v_2 \in V$ and $\lambda \in \mathbb{F}$, bilinearity of the tensor product ([[Proof of Bilinearity and Zero-Vanishing Criterion for Elementary Tensors]]) and linearity of $T$ yield
  $$
  T^\#(v_1 + \lambda v_2, w) = T\bigl((v_1 + \lambda v_2) \otimes w\bigr) = T\bigl(v_1 \otimes w + \lambda(v_2 \otimes w)\bigr) = T(v_1 \otimes w) + \lambda T(v_2 \otimes w) = T^\#(v_1, w) + \lambda T^\#(v_2, w),
  $$
  so $v \mapsto T^\#(v, w)$ belongs to $\mathcal{L}(V, U)$.
- Fix $v \in V$. For all $w_1, w_2 \in W$ and $\lambda \in \mathbb{F}$, bilinearity of the tensor product and linearity of $T$ yield
  $$
  T^\#(v, w_1 + \lambda w_2) = T\bigl(v \otimes (w_1 + \lambda w_2)\bigr) = T\bigl(v \otimes w_1 + \lambda(v \otimes w_2)\bigr) = T(v \otimes w_1) + \lambda T(v \otimes w_2) = T^\#(v, w_1) + \lambda T^\#(v, w_2),
  $$
  so $w \mapsto T^\#(v, w)$ belongs to $\mathcal{L}(W, U)$.

Hence $T^\#$ is a bilinear map from $V \times W$ to $U$. For uniqueness, if $\Gamma : V \times W \to U$ is any bilinear map satisfying $\Gamma(v, w) = T(v \otimes w)$ for all $(v, w) \in V \times W$, then $\Gamma(v, w) = T^\#(v, w)$ for every $(v, w) \in V \times W$, so $\Gamma = T^\#$.
$$
\textbf{Q.E.D.}
$$
