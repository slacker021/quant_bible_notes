---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], let $n \ge 1$ be a positive integer, let $(e_1, \dots, e_n)$ be the [[Chapter 2 - Bases|standard basis]] of $\mathbb{F}^n$, and let $A \in \mathbb{F}^{n,n}$ be an $n$-by-$n$ matrix with entries $A_{j,k} \in \mathbb{F}$ ($1 \le j, k \le n$). Let $\operatorname{perm}_n$ denote the [[Chapter 2 - Alternating Multilinear Forms|set of all permutations]] of $(1, \dots, n)$.

Taking $n = 2$ and $A = \begin{pmatrix} 2 & 1 \\ 3 & 4 \end{pmatrix}$ supplies an explicit **Non-Vacuity Witness**: $\operatorname{perm}_2 = \{(1, 2), (2, 1)\}$ with $\operatorname{sign}(1, 2) = 1$ and $\operatorname{sign}(2, 1) = -1$, and the Leibniz sum evaluates to $(1)(2)(4) + (-1)(3)(1) = 5 = \det A$.

---
### Application of the Coordinate Expansion Formula
Define $\alpha : (\mathbb{F}^n)^n \to \mathbb{F}$ by
$$
\alpha(v_1, \dots, v_n) := \det(v_1 \ \cdots \ v_n)
$$
for all $v_1, \dots, v_n \in \mathbb{F}^n$. By [[Proof of Column-Alternating Multilinearity of the Matrix Determinant|column-alternating multilinearity of the matrix determinant]], $\alpha \in (\mathbb{F}^n)^{(n)}_{\mathrm{alt}}$.

For each $k \in \{1, \dots, n\}$, let $v_k := (A_{1,k}, \dots, A_{n,k})^t \in \mathbb{F}^n$ be the $k$-th column of $A$, so that $A = (v_1 \ \cdots \ v_n)$ and
$$
v_k = \sum_{j=1}^n A_{j,k} e_j.
$$
Because $\mathbb{F}^n$ is a finite-dimensional nonzero vector space over $\mathbb{F}$ with $\dim \mathbb{F}^n = n \ge 1$ and $(e_1, \dots, e_n)$ is a basis of $\mathbb{F}^n$, the [[Proof of Coordinate Expansion Formula for Top-Degree Alternating Forms|coordinate expansion formula for top-degree alternating forms]] applies to $\alpha \in (\mathbb{F}^n)^{(n)}_{\mathrm{alt}}$ with $b_{j,k} = A_{j,k}$, yielding
$$
\det A = \alpha(v_1, \dots, v_n) = \alpha(e_1, \dots, e_n) \sum_{(j_1, \dots, j_n) \in \operatorname{perm}_n} \operatorname{sign}(j_1, \dots, j_n)\, A_{j_1, 1} \cdots A_{j_n, n}. \tag{1}
$$

---
### Evaluation of $\alpha(e_1, \dots, e_n)$
The matrix $(e_1 \ \cdots \ e_n) \in \mathbb{F}^{n,n}$ is the $n$-by-$n$ identity matrix, whose [[Chapter 3 - Matrices|associated operator]] on $\mathbb{F}^n$ with respect to the standard basis $(e_1, \dots, e_n)$ is the identity operator $I_{\mathbb{F}^n} \in \mathcal{L}(\mathbb{F}^n)$. By definition of the matrix determinant and [[Proof of Elementary Scaling and Eigenbasis Identities for Operator Determinants|elementary scaling and eigenbasis identities for operator determinants]],
$$
\alpha(e_1, \dots, e_n) = \det(e_1 \ \cdots \ e_n) = \det I_{\mathbb{F}^n} = 1. \tag{2}
$$
Substituting step 2 into step 1 establishes
$$
\det A = \sum_{(j_1, \dots, j_n) \in \operatorname{perm}_n} \operatorname{sign}(j_1, \dots, j_n)\, A_{j_1, 1} \cdots A_{j_n, n}.
$$

$$
\textbf{Q.E.D.}
$$
