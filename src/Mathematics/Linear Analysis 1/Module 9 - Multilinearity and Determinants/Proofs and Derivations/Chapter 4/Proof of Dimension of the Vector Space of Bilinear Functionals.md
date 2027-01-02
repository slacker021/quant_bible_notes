---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]], and let $V$ and $W$ be [[Chapter 3 - Dimension|finite-dimensional vector spaces]] over $\mathbb{F}$ with additive identities $0_V$ and $0_W$, respectively. Equip $\mathbb{F}^{V \times W}$, the set of all functions $f : V \times W \to \mathbb{F}$, with [[Chapter 2 - Axiomatic Vector Spaces and Elementary Properties|pointwise addition and scalar multiplication]]: for $f, g \in \mathbb{F}^{V \times W}$, $\lambda \in \mathbb{F}$, and $(v, w) \in V \times W$,
$$
(f + g)(v, w) := f(v, w) + g(v, w), \qquad (\lambda f)(v, w) := \lambda f(v, w).
$$
Let $\mathcal{B}(V, W) \subseteq \mathbb{F}^{V \times W}$ denote the set of all bilinear functionals on $V \times W$, namely functions $\beta : V \times W \to \mathbb{F}$ such that $v \mapsto \beta(v, w)$ belongs to the [[Chapter 6 - Duality|dual space]] $V'$ for each $w \in W$ and $w \mapsto \beta(v, w)$ belongs to $W'$ for each $v \in V$.

Taking $V = \mathbb{F}^2$, $W = \mathbb{F}^3$, and $\beta_0 : \mathbb{F}^2 \times \mathbb{F}^3 \to \mathbb{F}$ defined by $\beta_0\bigl((x_1, x_2), (y_1, y_2, y_3)\bigr) := x_1 y_1 + 2x_2 y_3$ supplies an explicit **Non-Vacuity Witness**: $\beta_0 \in \mathcal{B}(\mathbb{F}^2, \mathbb{F}^3)$ is nonzero since $\beta_0\bigl((1, 0), (1, 0, 0)\bigr) = 1$, and $\dim \mathcal{B}(\mathbb{F}^2, \mathbb{F}^3) = 2 \cdot 3 = 6$.

---
### Subspace Structure of $\mathcal{B}(V, W)$
Because $\mathcal{B}(V, W) \subseteq \mathbb{F}^{V \times W}$ and $\mathbb{F}^{V \times W}$ is a vector space over $\mathbb{F}$ under [[Chapter 2 - Axiomatic Vector Spaces and Elementary Properties|pointwise addition and scalar multiplication]], by the [[Chapter 3 - Subspaces, Sums, and Direct Sums|subspace criterion]] it suffices to verify that $\mathcal{B}(V, W)$ contains the zero function and is closed under addition and scalar multiplication.

1. **Zero element.** Let $0_{\mathbb{F}^{V \times W}} : V \times W \to \mathbb{F}$ denote the zero function, $0_{\mathbb{F}^{V \times W}}(v, w) := 0$ for all $(v, w) \in V \times W$. For every fixed $w \in W$, $v \mapsto 0_{\mathbb{F}^{V \times W}}(v, w) = 0$ is the [[Chapter 1 - Vector Space of Linear Maps|zero linear functional]] in $V'$; for every fixed $v \in V$, $w \mapsto 0_{\mathbb{F}^{V \times W}}(v, w) = 0$ is the zero linear functional in $W'$. Hence $0_{\mathbb{F}^{V \times W}} \in \mathcal{B}(V, W)$.

2. **Closure under addition.** Let $\alpha, \beta \in \mathcal{B}(V, W)$. Fix $w \in W$; for all $v_1, v_2 \in V$ and $\lambda \in \mathbb{F}$, linearity of $\alpha$ and $\beta$ in the first slot yields
   $$
   \begin{aligned}
   (\alpha + \beta)(v_1 + \lambda v_2, w)
   &= \alpha(v_1 + \lambda v_2, w) + \beta(v_1 + \lambda v_2, w) \\
   &= \alpha(v_1, w) + \lambda \alpha(v_2, w) + \beta(v_1, w) + \lambda \beta(v_2, w) \\
   &= (\alpha + \beta)(v_1, w) + \lambda (\alpha + \beta)(v_2, w).
   \end{aligned}
   $$
   Similarly, fix $v \in V$; for all $w_1, w_2 \in W$ and $\lambda \in \mathbb{F}$, linearity of $\alpha$ and $\beta$ in the second slot yields
   $$
   \begin{aligned}
   (\alpha + \beta)(v, w_1 + \lambda w_2)
   &= \alpha(v, w_1 + \lambda w_2) + \beta(v, w_1 + \lambda w_2) \\
   &= \alpha(v, w_1) + \lambda \alpha(v, w_2) + \beta(v, w_1) + \lambda \beta(v, w_2) \\
   &= (\alpha + \beta)(v, w_1) + \lambda (\alpha + \beta)(v, w_2).
   \end{aligned}
   $$
   Thus $\alpha + \beta \in \mathcal{B}(V, W)$.

3. **Closure under scalar multiplication.** Let $\beta \in \mathcal{B}(V, W)$ and $\lambda \in \mathbb{F}$. Fix $w \in W$; for all $v_1, v_2 \in V$ and $\mu \in \mathbb{F}$, linearity of $\beta$ in the first slot yields
   $$
   (\lambda \beta)(v_1 + \mu v_2, w) = \lambda \bigl(\beta(v_1, w) + \mu \beta(v_2, w)\bigr) = (\lambda \beta)(v_1, w) + \mu (\lambda \beta)(v_2, w).
   $$
   Fix $v \in V$; for all $w_1, w_2 \in W$ and $\mu \in \mathbb{F}$, linearity of $\beta$ in the second slot yields
   $$
   (\lambda \beta)(v, w_1 + \mu w_2) = \lambda \bigl(\beta(v, w_1) + \mu \beta(v, w_2)\bigr) = (\lambda \beta)(v, w_1) + \mu (\lambda \beta)(v, w_2).
   $$
   Thus $\lambda \beta \in \mathcal{B}(V, W)$.

Therefore $\mathcal{B}(V, W)$ is a subspace of $\mathbb{F}^{V \times W}$, and hence is a vector space over $\mathbb{F}$ under pointwise addition and scalar multiplication.

---
### Explicit Isomorphism and Dimension of $\mathcal{B}(V, W)$
First consider the boundary case in which $\dim V = 0$ or $\dim W = 0$, so that $V = \{0_V\}$ or $W = \{0_W\}$. For any $\beta \in \mathcal{B}(V, W)$ and $(v, w) \in V \times W$, if $V = \{0_V\}$ then $v = 0_V$ and [[Chapter 1 - Vector Space of Linear Maps|linearity]] in the first slot implies $\beta(0_V, w) = 0$; if $W = \{0_W\}$ then $w = 0_W$ and linearity in the second slot implies $\beta(v, 0_W) = 0$. Consequently $\mathcal{B}(V, W) = \{0_{\mathbb{F}^{V \times W}}\}$, whence its [[Chapter 3 - Dimension|dimension]] satisfies $\dim \mathcal{B}(V, W) = 0 = (\dim V)(\dim W)$.

Suppose now that $m := \dim V \ge 1$ and $n := \dim W \ge 1$. Let $(e_1, \dots, e_m)$ be a [[Chapter 2 - Bases|basis]] of $V$ and $(f_1, \dots, f_n)$ be a basis of $W$. Recall that $\mathbb{F}^{m, n}$ denotes the [[Chapter 3 - Matrices|vector space]] of $m$-by-$n$ matrices with entries in $\mathbb{F}$, and $\dim \mathbb{F}^{m, n} = mn$.

Define $\Phi : \mathcal{B}(V, W) \to \mathbb{F}^{m, n}$ by $\Phi(\beta) := \mathcal{M}(\beta)$, where $\mathcal{M}(\beta)_{j, k} := \beta(e_j, f_k)$ for all $j \in \{1, \dots, m\}$ and $k \in \{1, \dots, n\}$. Conversely, for each $C \in \mathbb{F}^{m, n}$, define $\beta_C : V \times W \to \mathbb{F}$ by
$$
\beta_C\!\left(\sum_{j=1}^m a_j e_j, \sum_{k=1}^n b_k f_k\right) := \sum_{k=1}^n \sum_{j=1}^m C_{j, k} a_j b_k
$$
for all $a_1, \dots, a_m, b_1, \dots, b_n \in \mathbb{F}$; this map is well-defined because every vector in $V$ and in $W$ has a [[Chapter 2 - Bases|unique coordinate representation]] with respect to $(e_1, \dots, e_m)$ and $(f_1, \dots, f_n)$, respectively.

First verify that $\beta_C \in \mathcal{B}(V, W)$ for every $C \in \mathbb{F}^{m, n}$. Fix $C \in \mathbb{F}^{m, n}$ and $v = \sum_{j=1}^m a_j e_j \in V$. For any $w_1 = \sum_{k=1}^n b_k f_k \in W$, $w_2 = \sum_{k=1}^n c_k f_k \in W$, and $\lambda \in \mathbb{F}$,
$$
\begin{aligned}
\beta_C(v, w_1 + \lambda w_2)
&= \beta_C\!\left(\sum_{j=1}^m a_j e_j, \sum_{k=1}^n (b_k + \lambda c_k) f_k\right) \\
&= \sum_{k=1}^n \sum_{j=1}^m C_{j, k} a_j (b_k + \lambda c_k) \\
&= \sum_{k=1}^n \sum_{j=1}^m C_{j, k} a_j b_k + \lambda \sum_{k=1}^n \sum_{j=1}^m C_{j, k} a_j c_k \\
&= \beta_C(v, w_1) + \lambda \beta_C(v, w_2),
\end{aligned}
$$
so $w \mapsto \beta_C(v, w)$ belongs to $W'$. By the same calculation in the first slot, for $v_1 = \sum_{j=1}^m a_j e_j \in V$, $v_2 = \sum_{j=1}^m d_j e_j \in V$, $w = \sum_{k=1}^n b_k f_k \in W$, and $\lambda \in \mathbb{F}$,
$$
\beta_C(v_1 + \lambda v_2, w) = \sum_{k=1}^n \sum_{j=1}^m C_{j, k} (a_j + \lambda d_j) b_k = \beta_C(v_1, w) + \lambda \beta_C(v_2, w),
$$
so $v \mapsto \beta_C(v, w)$ belongs to $V'$. Hence $\beta_C \in \mathcal{B}(V, W)$, and the map $\Psi : \mathbb{F}^{m, n} \to \mathcal{B}(V, W)$ given by $\Psi(C) := \beta_C$ is well-defined.

Next verify that $\Phi$ and $\Psi$ are linear maps:
- For $\alpha, \beta \in \mathcal{B}(V, W)$, $\lambda \in \mathbb{F}$, $j \in \{1, \dots, m\}$, and $k \in \{1, \dots, n\}$,
  $$
  \mathcal{M}(\alpha + \lambda \beta)_{j, k} = (\alpha + \lambda \beta)(e_j, f_k) = \alpha(e_j, f_k) + \lambda \beta(e_j, f_k) = \bigl(\mathcal{M}(\alpha) + \lambda \mathcal{M}(\beta)\bigr)_{j, k},
  $$
  so $\Phi(\alpha + \lambda \beta) = \Phi(\alpha) + \lambda \Phi(\beta)$.
- For $C, D \in \mathbb{F}^{m, n}$, $\lambda \in \mathbb{F}$, $v = \sum_{j=1}^m a_j e_j \in V$, and $w = \sum_{k=1}^n b_k f_k \in W$,
  $$
  \beta_{C + \lambda D}(v, w) = \sum_{k=1}^n \sum_{j=1}^m (C_{j, k} + \lambda D_{j, k}) a_j b_k = \beta_C(v, w) + \lambda \beta_D(v, w) = (\beta_C + \lambda \beta_D)(v, w),
  $$
  so $\Psi(C + \lambda D) = \Psi(C) + \lambda \Psi(D)$.

Finally verify that $\Phi \circ \Psi = I_{\mathbb{F}^{m, n}}$ and $\Psi \circ \Phi = I_{\mathcal{B}(V, W)}$:
1. Let $C \in \mathbb{F}^{m, n}$. For any $j \in \{1, \dots, m\}$ and $k \in \{1, \dots, n\}$, writing $e_j = \sum_{r=1}^m \delta_{r, j} e_r$ and $f_k = \sum_{s=1}^n \delta_{s, k} f_s$ (where $\delta_{p, q} = 1$ if $p = q$ and $0$ otherwise),
   $$
   \bigl(\Phi(\Psi(C))\bigr)_{j, k} = \mathcal{M}(\beta_C)_{j, k} = \beta_C(e_j, f_k) = \sum_{s=1}^n \sum_{r=1}^m C_{r, s} \delta_{r, j} \delta_{s, k} = C_{j, k}.
   $$
   Thus $\Phi(\Psi(C)) = \mathcal{M}(\beta_C) = C$.

2. Let $\beta \in \mathcal{B}(V, W)$. For any $v = \sum_{j=1}^m a_j e_j \in V$ and $w = \sum_{k=1}^n b_k f_k \in W$, linearity of $\beta$ in the first slot followed by linearity of $\beta$ in the second slot yields
   $$
   \begin{aligned}
   \beta(v, w)
   &= \beta\!\left(\sum_{j=1}^m a_j e_j, w\right) \\
   &= \sum_{j=1}^m a_j \beta(e_j, w) \\
   &= \sum_{j=1}^m a_j \beta\!\left(e_j, \sum_{k=1}^n b_k f_k\right) \\
   &= \sum_{k=1}^n \sum_{j=1}^m \beta(e_j, f_k) a_j b_k \\
   &= \sum_{k=1}^n \sum_{j=1}^m \mathcal{M}(\beta)_{j, k} a_j b_k \\
   &= \beta_{\mathcal{M}(\beta)}(v, w) = \bigl(\Psi(\Phi(\beta))\bigr)(v, w).
   \end{aligned}
   $$
   Thus $\Psi(\Phi(\beta)) = \beta_{\mathcal{M}(\beta)} = \beta$.

Because $\Phi$ and $\Psi$ are linear maps that are mutual inverses, both $\beta \mapsto \mathcal{M}(\beta)$ and $C \mapsto \beta_C$ are [[Chapter 4 - Invertibility and Isomorphisms|isomorphisms]] between $\mathcal{B}(V, W)$ and $\mathbb{F}^{m, n}$. In particular, because $\mathbb{F}^{m, n}$ is finite-dimensional and $\Psi : \mathbb{F}^{m, n} \to \mathcal{B}(V, W)$ is surjective, $\mathcal{B}(V, W)$ is spanned by the image under $\Psi$ of any basis of $\mathbb{F}^{m, n}$ and is therefore finite-dimensional. Since [[Chapter 4 - Invertibility and Isomorphisms|isomorphic finite-dimensional vector spaces have equal dimension]],
$$
\dim \mathcal{B}(V, W) = \dim \mathbb{F}^{m, n} = mn = (\dim V)(\dim W).
$$
$$
\textbf{Q.E.D.}
$$
