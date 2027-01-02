---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], let $V$ and $W$ be [[Chapter 3 - Dimension|finite-dimensional]] vector spaces over $\mathbb{F}$, and let $m, n \ge 0$ be nonnegative integers with lists $(e_1, \dots, e_m)$ in $V$ and $(f_1, \dots, f_n)$ in $W$ (taking the list to be empty when its length is $0$). If $\dim V = 0$ or $\dim W = 0$, then any linearly independent list (and any basis) of that zero space is the empty list, so the doubly indexed tensor-product list is empty and vacuously linearly independent; moreover, by the [[Proof of Dimension of the Tensor Product of Two Vector Spaces|dimension of the tensor product]], $\dim(V \otimes W) = (\dim V)(\dim W) = 0$, whose unique basis is the empty list. Likewise, if $\dim V \ge 1$ and $\dim W \ge 1$ with either $m = 0$ or $n = 0$, then $\{e_j \otimes f_k\}_{j = 1, \dots, m;\, k = 1, \dots, n}$ is the empty list and hence vacuously linearly independent (and the corresponding empty list is not a basis of $V$ or of $W$, so the basis claim does not apply). Henceforth assume $\dim V \ge 1$, $\dim W \ge 1$, and $m, n \ge 1$.

Taking $V = \mathbb{F}^2$ with standard basis $(e_1, e_2)$ and $W = \mathbb{F}^2$ with standard basis $(f_1, f_2)$ supplies an explicit **Non-Vacuity Witness**: $(e_1 \otimes f_1, e_1 \otimes f_2, e_2 \otimes f_1, e_2 \otimes f_2)$ is a linearly independent list of length $4 = \dim(\mathbb{F}^2 \otimes \mathbb{F}^2)$, and hence is a basis of $\mathbb{F}^2 \otimes \mathbb{F}^2$.

---
### Preservation of Linear Independence
Suppose $(e_1, \dots, e_m)$ is [[Chapter 1 - Span and Linear Independence|linearly independent]] in $V$ and $(f_1, \dots, f_n)$ is linearly independent in $W$. Because $V$ and $W$ are finite-dimensional, $(e_1, \dots, e_m)$ [[Chapter 2 - Bases|extends to a basis]] $(e_1, \dots, e_d)$ of $V$ (with $d = \dim V \ge m$) and $(f_1, \dots, f_n)$ extends to a basis $(f_1, \dots, f_p)$ of $W$ (with $p = \dim W \ge n$). By the [[Chapter 1 - Vector Space of Linear Maps|Linear Map Lemma]] applied to these bases with codomain $\mathbb{F}$ (setting each functional to $0$ on the appended basis vectors), there exist [[Chapter 6 - Duality|linear functionals]] $\varphi_1, \dots, \varphi_m \in V'$ and $\tau_1, \dots, \tau_n \in W'$ such that
$$
\varphi_r(e_j) = \delta_{r, j} \quad (r, j \in \{1, \dots, m\}) \qquad \text{and} \qquad \tau_s(f_k) = \delta_{s, k} \quad (s, k \in \{1, \dots, n\}),
$$
where $\delta_{p, q} := 1$ if $p = q$ and $0$ otherwise.

Suppose $\{a_{j, k}\}_{j = 1, \dots, m;\, k = 1, \dots, n}$ is a family of scalars in $\mathbb{F}$ such that
$$
\sum_{k=1}^n \sum_{j=1}^m a_{j, k} (e_j \otimes f_k) = 0_{V \otimes W}. \tag{1}
$$
Fix arbitrary indices $M \in \{1, \dots, m\}$ and $N \in \{1, \dots, n\}$. For every $j \in \{1, \dots, m\}$ and $k \in \{1, \dots, n\}$,
$$
(e_j \otimes f_k)(\varphi_M, \tau_N) = \varphi_M(e_j)\tau_N(f_k) = \delta_{M, j}\delta_{N, k}.
$$
Evaluating both sides of step 1 at $(\varphi_M, \tau_N) \in V' \times W'$ under the pointwise vector space operations of $V \otimes W = \mathcal{B}(V', W')$ yields
$$
0 = \left(\sum_{k=1}^n \sum_{j=1}^m a_{j, k} (e_j \otimes f_k)\right)(\varphi_M, \tau_N) = \sum_{k=1}^n \sum_{j=1}^m a_{j, k} \delta_{M, j} \delta_{N, k} = a_{M, N}.
$$
Because $M \in \{1, \dots, m\}$ and $N \in \{1, \dots, n\}$ were arbitrary, $a_{j, k} = 0$ for all $j \in \{1, \dots, m\}$ and $k \in \{1, \dots, n\}$. Therefore, in any fixed ordering, the list $\{e_j \otimes f_k\}_{j = 1, \dots, m;\, k = 1, \dots, n}$ is [[Chapter 1 - Span and Linear Independence|linearly independent]] in $V \otimes W$.

---
### Tensor-Product Basis
Suppose now that $(e_1, \dots, e_m)$ is a [[Chapter 2 - Bases|basis]] of $V$ and $(f_1, \dots, f_n)$ is a basis of $W$. Then, by the [[Chapter 3 - Dimension|definition of dimension]], $\dim V = m$ and $\dim W = n$, and both lists are linearly independent. By the first part of this proof, $\{e_j \otimes f_k\}_{j = 1, \dots, m;\, k = 1, \dots, n}$ (in any fixed ordering) is a linearly independent list in $V \otimes W$ of length $mn$.

By the [[Proof of Dimension of the Tensor Product of Two Vector Spaces|dimension formula for tensor products]],
$$
\dim(V \otimes W) = (\dim V)(\dim W) = mn.
$$
Because any linearly independent list in a finite-dimensional vector space whose [[Chapter 3 - Dimension|length equals the dimension of the space is a basis]] of that space, $\{e_j \otimes f_k\}_{j = 1, \dots, m;\, k = 1, \dots, n}$ is a basis of $V \otimes W$.
$$
\textbf{Q.E.D.}
$$
