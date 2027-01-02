---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], let $V$ be a finite-dimensional nonzero vector space over $\mathbb{F}$ with [[Chapter 3 - Dimension|dimension]] $n := \dim V \ge 1$, and let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]]. Let $q(z) := \det(z I_V - T) \in \mathcal{P}(\mathbb{F})$ denote the [[Chapter 3 - Determinants|characteristic polynomial]] of $T$.

Taking $V = \mathbb{R}^2$ ($n = 2$) with $T_0(x_1, x_2) := (2x_1 + x_2, 3x_2)$ supplies an explicit **Non-Vacuity Witness**: $\operatorname{tr} T_0 = 2 + 3 = 5$, $\det T_0 = 2 \cdot 3 = 6$, and
$$
\det(z I_{\mathbb{R}^2} - T_0) = \det \begin{pmatrix} z - 2 & -1 \\ 0 & z - 3 \end{pmatrix} = z^2 - 5z + 6 = z^2 - (\operatorname{tr} T_0)z + (-1)^2 (\det T_0).
$$

---
### Constant Term $(-1)^n \det T$
The constant term of the polynomial $q(z)$ equals its evaluation at $z = 0$. Using the [[Chapter 3 - Determinants|scalar homogeneity property]] $\det(\lambda T) = \lambda^n \det T$ for $\lambda = -1$,
$$
q(0) = \det(0 \cdot I_V - T) = \det(-T) = (-1)^n \det T. \tag{1}
$$

---
### Leading Term $z^n$ and Coefficient of $z^{n-1}$
Fix a [[Chapter 2 - Bases|basis]] $(e_1, \dots, e_n)$ of $V$, and let $A := \mathcal{M}\bigl(T, (e_1, \dots, e_n)\bigr) \in \mathbb{F}^{n,n}$ be the [[Chapter 3 - Matrices|matrix]] of $T$ with respect to $(e_1, \dots, e_n)$. For each $z \in \mathbb{F}$, the matrix of $z I_V - T$ with respect to $(e_1, \dots, e_n)$ is $z I_n - A$, whose $(j, k)$-entry is $z \delta_{j,k} - A_{j,k}$ for $j, k \in \{1, \dots, n\}$.

By equality of the determinant of an operator and the determinant of its matrix, together with the [[Chapter 3 - Determinants|Leibniz permutation formula]] for the determinant of a square matrix,
$$
q(z) = \det(z I_n - A) = \sum_{(j_1, \dots, j_n) \in \operatorname{perm}_n} \operatorname{sign}(j_1, \dots, j_n) \prod_{k=1}^n (z \delta_{j_k, k} - A_{j_k, k}). \tag{2}
$$
Partition $\operatorname{perm}_n$ into the identity permutation $(1, \dots, n)$ and its complement $\operatorname{perm}_n \setminus \{(1, \dots, n)\}$:

1. *Contribution of $(1, \dots, n)$*: Because $\operatorname{sign}(1, \dots, n) = 1$ and $\delta_{k,k} = 1$, the term in step 2 corresponding to $(1, \dots, n)$ is $\prod_{k=1}^n (z - A_{k,k})$. Expanding this product by choosing either $z$ or $-A_{k,k}$ from each factor—taking $z$ from all $n$ factors yields $z^n$, taking $-A_{k,k}$ from a single factor yields $-\left(\sum_{k=1}^n A_{k,k}\right) z^{n-1}$, and taking $-A_{k,k}$ from at least two factors yields terms of degree at most $n - 2$—gives
   $$
   \prod_{k=1}^n (z - A_{k,k}) = z^n - \left(\sum_{k=1}^n A_{k,k}\right) z^{n-1} + r(z), \tag{3}
   $$
   where $r(z) \in \mathcal{P}(\mathbb{F})$ has degree at most $n - 2$ (with $r(z) = 0$, of degree $-\infty$, when $n = 1$). By [[Proof of Equality of Operator Trace and Matrix Trace|equality of operator trace and matrix trace]], $\sum_{k=1}^n A_{k,k} = \operatorname{tr} T$, so the contribution of $(1, \dots, n)$ to $z^n$ has coefficient $1$ and its contribution to $z^{n-1}$ has coefficient $-\operatorname{tr} T$.

2. *Contribution of $\operatorname{perm}_n \setminus \{(1, \dots, n)\}$*: If $(j_1, \dots, j_n) \in \operatorname{perm}_n$ is not $(1, \dots, n)$, then it cannot have $n - 1$ fixed points (for fixing $n - 1$ entries of a permutation of $\{1, \dots, n\}$ forces the remaining entry to be fixed as well). Hence there exist at least two distinct indices $a, b \in \{1, \dots, n\}$ with $j_a \neq a$ and $j_b \neq b$, so $\delta_{j_a, a} = \delta_{j_b, b} = 0$. Consequently, the product $\prod_{k=1}^n (z \delta_{j_k, k} - A_{j_k, k})$ has at least two constant factors $-A_{j_k, k}$ (each of degree $0$ or $-\infty$) and at most $n - 2$ factors of degree $1$ in $z$, so it is a polynomial of degree at most $n - 2$ (when $n = 1$, $\operatorname{perm}_1 \setminus \{(1)\} = \emptyset$). Thus no permutation other than $(1, \dots, n)$ contributes to the coefficients of $z^n$ or $z^{n-1}$.

Combining step 2, step 3, and item 2 shows that for all $z \in \mathbb{F}$, $q(z) = z^n - (\operatorname{tr} T)z^{n-1} + s(z)$ for a polynomial $s \in \mathcal{P}(\mathbb{F})$ of degree at most $n - 2$ (with $s = 0$ when $n = 1$). Because $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ is infinite, polynomial coefficients are uniquely determined by evaluation on $\mathbb{F}$; combining this with step 1 establishes that
$$
\det(z I_V - T) = z^n - (\operatorname{tr} T)z^{n-1} + \cdots + (-1)^n (\det T)
$$
(where for $n = 1$, the $z^{n-1}$ and constant terms coincide: the constant term $-(\operatorname{tr} T)z^0$ of $z^1 - (\operatorname{tr} T)z^0$ agrees with step 1 because $\operatorname{tr} T = A_{1,1} = \det A = \det T$).

$$
\textbf{Q.E.D.}
$$