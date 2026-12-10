---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $p \in \mathcal{P}(\mathbb{F}) \setminus \{0_{\mathcal{P}(\mathbb{F})}\}$ with nonnegative integer [[Chapter 1 - Span and Linear Independence|degree]] $m := \deg p \ge 0$ in the [[Proof of Structure and Dimensionality of Polynomial Spaces|polynomial space]] $\mathcal{P}(\mathbb{F})$, and define $U := \{pq : q \in \mathcal{P}(\mathbb{F})\}$. Taking $p(z) := z^2 + 1_{\mathbb{F}}$ (so $m = 2$) gives $\dim(\mathcal{P}(\mathbb{F})/U) = 2$ with basis $1 + U,\, z + U$, supplying an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Verification that $U$ Is a Subspace of $\mathcal{P}(\mathbb{F})$ (Item 1)
The three conditions of the [[Proof of the Subspace Criterion|subspace criterion]] are checked for $U \subseteq \mathcal{P}(\mathbb{F})$:
1. **Additive Identity:** Taking $q := 0_{\mathcal{P}(\mathbb{F})} \in \mathcal{P}(\mathbb{F})$ gives $p \cdot 0_{\mathcal{P}(\mathbb{F})} = 0_{\mathcal{P}(\mathbb{F})} \in U$ by [[Proof of Degree Arithmetic and Integral-Domain Property of Polynomials|the degree arithmetic and integral-domain property of polynomials]].
2. **Closure under Addition:** For any $p q_1, p q_2 \in U$ with $q_1, q_2 \in \mathcal{P}(\mathbb{F})$, pointwise distributivity in $\mathbb{F}$ gives $p q_1 + p q_2 = p(q_1 + q_2) \in U$, since $q_1 + q_2 \in \mathcal{P}(\mathbb{F})$.
3. **Closure under Scalar Multiplication:** For any $\lambda \in \mathbb{F}$ and $p q \in U$ with $q \in \mathcal{P}(\mathbb{F})$, $\lambda(pq) = p(\lambda q) \in U$, since $\lambda q \in \mathcal{P}(\mathbb{F})$.

Thus $U$ is a subspace of $\mathcal{P}(\mathbb{F})$, so the [[Chapter 5 - Products and Quotients of Vector Spaces|quotient space]] $\mathcal{P}(\mathbb{F})/U$ is a well-defined [[Proof of Vector Space Structure of the Quotient Space|vector space over $\mathbb{F}$]] with additive identity $0_{\mathcal{P}(\mathbb{F})/U} = 0_{\mathcal{P}(\mathbb{F})} + U = U$.

---
### Boundary Case ($m = 0$, Item 3)
When $m = \deg p = 0$, $p(z) = c \in \mathbb{F} \setminus \{0_{\mathbb{F}}\}$ is a nonzero constant polynomial. Every $f \in \mathcal{P}(\mathbb{F})$ satisfies $f = p \cdot (c^{-1} f) \in U$, so $U = \mathcal{P}(\mathbb{F})$. By the [[Proof of Equality and Disjointness Criterion for Translates|equality and disjointness criterion for translates]], every translate $f + U$ satisfies $f + U = 0_{\mathcal{P}(\mathbb{F})} + U = U$, so $\mathcal{P}(\mathbb{F})/U = \{0_{\mathcal{P}(\mathbb{F})/U}\}$ is the zero vector space, whose unique basis is the empty list $()$ of length $0 = m$.

---
### General Case ($m \ge 1$, Items 2 and 4)
Assume henceforth that $m \ge 1$, and consider the length-$m$ list in $\mathcal{P}(\mathbb{F})/U$:
$$
\begin{gather}
1 + U,\; z + U,\; \dots,\; z^{m-1} + U. \tag{1}
\end{gather}
$$
1. **Spanning Property:** Let $f + U \in \mathcal{P}(\mathbb{F})/U$ be arbitrary, with representative $f \in \mathcal{P}(\mathbb{F})$. Because $p \neq 0_{\mathcal{P}(\mathbb{F})}$, the [[Proof of the Division Algorithm for Polynomials|division algorithm for polynomials]] yields unique polynomials $q, r \in \mathcal{P}(\mathbb{F})$ satisfying $f = pq + r$ and $\deg r < \deg p = m$. Because $\deg r \le m - 1$, $r \in \mathcal{P}_{m-1}(\mathbb{F})$ expands as $r = \sum_{k=0}^{m-1} a_k z^k$ for scalars $a_0, \dots, a_{m-1} \in \mathbb{F}$. Since $f - r = pq \in U$, the [[Proof of Equality and Disjointness Criterion for Translates|equality and disjointness criterion for translates]] together with the [[Chapter 5 - Products and Quotients of Vector Spaces|quotient-space operations]] gives:
$$
\begin{gather}
f + U = r + U = \left(\sum_{k=0}^{m-1} a_k z^k\right) + U = \sum_{k=0}^{m-1} a_k (z^k + U). \tag{2}
\end{gather}
   Step 2 shows that the list in step 1 spans $\mathcal{P}(\mathbb{F})/U$.
2. **Linear Independence:** Suppose scalars $c_0, \dots, c_{m-1} \in \mathbb{F}$ satisfy:
$$
\begin{gather}
\sum_{k=0}^{m-1} c_k (z^k + U) = 0_{\mathcal{P}(\mathbb{F})/U} = 0_{\mathcal{P}(\mathbb{F})} + U. \tag{3}
\end{gather}
   By definition of [[Chapter 5 - Products and Quotients of Vector Spaces|quotient-space addition and scalar multiplication]], the left-hand side of step 3 equals $r + U$ where $r(z) := \sum_{k=0}^{m-1} c_k z^k \in \mathcal{P}_{m-1}(\mathbb{F})$. By the [[Proof of Equality and Disjointness Criterion for Translates|equality and disjointness criterion for translates]], $r + U = 0_{\mathcal{P}(\mathbb{F})} + U$ implies $r \in U$, so there exists $q \in \mathcal{P}(\mathbb{F})$ with $r = pq$. Simultaneously, $r = p \cdot 0_{\mathcal{P}(\mathbb{F})} + r$ with $\deg r \le m - 1 < m = \deg p$, while $r = pq + 0_{\mathcal{P}(\mathbb{F})}$ with $\deg 0_{\mathcal{P}(\mathbb{F})} = -\infty < m$. Uniqueness in the [[Proof of the Division Algorithm for Polynomials|division algorithm for polynomials]] forces $r = 0_{\mathcal{P}(\mathbb{F})}$. [[Proof of Structure and Dimensionality of Polynomial Spaces|Coefficient uniqueness]] then forces $c_0 = \cdots = c_{m-1} = 0_{\mathbb{F}}$.

Thus $1 + U, z + U, \dots, z^{m-1} + U$ is linearly independent and spans $\mathcal{P}(\mathbb{F})/U$, making it a [[Chapter 2 - Bases|basis]] of $\mathcal{P}(\mathbb{F})/U$ of length $m = \deg p$. By the [[Proof of Invariance of Basis Length|invariance of basis length]], $\dim(\mathcal{P}(\mathbb{F})/U) = m = \deg p$.
$$\textbf{Q.E.D.}$$