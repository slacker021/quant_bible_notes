---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], let $V$ be a [[Chapter 3 - Dimension|finite-dimensional]] nonzero vector space over $\mathbb{F}$ with $n := \dim V \ge 1$, and let $(e_1, \dots, e_n)$ be a [[Chapter 2 - Bases|basis]] of $V$. Let $v_1, \dots, v_n \in V$, and for each $k \in \{1, \dots, n\}$, let $b_{1,k}, \dots, b_{n,k} \in \mathbb{F}$ be the unique scalars satisfying
$$
v_k = \sum_{j=1}^n b_{j,k} e_j.
$$
Let $\alpha \in V^{(n)}_{\mathrm{alt}}$ be an [[Chapter 2 - Alternating Multilinear Forms|alternating $n$-linear form]] on $V$.

Taking $V = \mathbb{F}^2$ ($n = 2$) with standard basis $(e_1, e_2)$, $\alpha_0((x_1, x_2), (y_1, y_2)) := x_1 y_2 - x_2 y_1 \in (\mathbb{F}^2)^{(2)}_{\mathrm{alt}}$, $v_1 = 2e_1 + 3e_2$, and $v_2 = e_1 + 4e_2$ supplies an explicit **Non-Vacuity Witness**: $\alpha_0(e_1, e_2) = 1$, and $\alpha_0(v_1, v_2) = 2\cdot 4 - 3\cdot 1 = 5 = 1 \cdot \bigl((1)b_{1,1}b_{2,2} + (-1)b_{2,1}b_{1,2}\bigr)$.

---
### Multilinear Expansion in the Basis $(e_1, \dots, e_n)$
Expanding $v_1, \dots, v_n$ in the basis $(e_1, \dots, e_n)$ gives
$$
\alpha(v_1, \dots, v_n) = \alpha\!\left(\sum_{j_1=1}^n b_{j_1, 1} e_{j_1}, \dots, \sum_{j_n=1}^n b_{j_n, n} e_{j_n}\right).
$$
Apply linearity of $\alpha$ in the first slot (holding slots $2, \dots, n$ fixed), then linearity in the second slot (holding slot $1$ and slots $3, \dots, n$ fixed), and inductively through the $n$-th slot:
$$
\alpha(v_1, \dots, v_n) = \sum_{j_1=1}^n \cdots \sum_{j_n=1}^n b_{j_1, 1} \cdots b_{j_n, n}\, \alpha(e_{j_1}, \dots, e_{j_n}). \tag{1}
$$

---
### Reduction to Permutations and Sign Factoring
Partition the index set $\{1, \dots, n\}^n$ into $\operatorname{perm}_n$ (the $n$-tuples $(j_1, \dots, j_n)$ whose entries are pairwise distinct) and its complement $\{1, \dots, n\}^n \setminus \operatorname{perm}_n$ (the $n$-tuples in which $j_a = j_b$ for some distinct $a, b \in \{1, \dots, n\}$). For any $(j_1, \dots, j_n) \notin \operatorname{perm}_n$, the list $(e_{j_1}, \dots, e_{j_n})$ contains two equal vectors $e_{j_a} = e_{j_b}$ with $a \neq b$; because $\alpha \in V^{(n)}_{\mathrm{alt}}$, $\alpha(e_{j_1}, \dots, e_{j_n}) = 0$. Consequently, every term in step 1 with $(j_1, \dots, j_n) \notin \operatorname{perm}_n$ vanishes, yielding
$$
\alpha(v_1, \dots, v_n) = \sum_{(j_1, \dots, j_n) \in \operatorname{perm}_n} b_{j_1, 1} \cdots b_{j_n, n}\, \alpha(e_{j_1}, \dots, e_{j_n}). \tag{2}
$$
By [[Proof of Permutation Equivariance of Alternating Multilinear Forms|permutation equivariance of alternating multilinear forms]], for every $(j_1, \dots, j_n) \in \operatorname{perm}_n$,
$$
\alpha(e_{j_1}, \dots, e_{j_n}) = \operatorname{sign}(j_1, \dots, j_n)\,\alpha(e_1, \dots, e_n).
$$
Substituting this identity into step 2 and factoring out the common scalar $\alpha(e_1, \dots, e_n)$ establishes
$$
\alpha(v_1, \dots, v_n) = \alpha(e_1, \dots, e_n) \sum_{(j_1, \dots, j_n) \in \operatorname{perm}_n} \operatorname{sign}(j_1, \dots, j_n)\, b_{j_1, 1} \cdots b_{j_n, n}.
$$

$$
\textbf{Q.E.D.}
$$
