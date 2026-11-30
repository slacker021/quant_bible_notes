---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $p \in \mathcal{P}(\mathbb{F}) \setminus \{0_{\mathcal{P}(\mathbb{F})}\}$ with nonnegative integer degree $m := \deg p \ge 0$ ([[Chapter 1 - Span and Linear Independence]], [[Proof of Structure and Dimensionality of Polynomial Spaces]]), and define $U := \{pq : q \in \mathcal{P}(\mathbb{F})\}$. Taking $p(z) := z^2 + 1_{\mathbb{F}}$ (so $m = 2$) gives $\dim(\mathcal{P}(\mathbb{F})/U) = 2$ with basis $1 + U,\, z + U$, supplying an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Verification that $U$ Is a Subspace of $\mathcal{P}(\mathbb{F})$ (Item 1)
The three conditions of [[Proof of the Subspace Criterion]] are checked for $U \subseteq \mathcal{P}(\mathbb{F})$:
1. **Additive Identity:** Taking $q := 0_{\mathcal{P}(\mathbb{F})} \in \mathcal{P}(\mathbb{F})$ gives $p \cdot 0_{\mathcal{P}(\mathbb{F})} = 0_{\mathcal{P}(\mathbb{F})} \in U$ by item 4 of [[Proof of Degree Arithmetic and Integral-Domain Property of Polynomials]].
2. **Closure under Addition:** For any $p q_1, p q_2 \in U$ with $q_1, q_2 \in \mathcal{P}(\mathbb{F})$, pointwise distributivity in $\mathbb{F}$ gives $p q_1 + p q_2 = p(q_1 + q_2) \in U$, since $q_1 + q_2 \in \mathcal{P}(\mathbb{F})$.
3. **Closure under Scalar Multiplication:** For any $\lambda \in \mathbb{F}$ and $p q \in U$ with $q \in \mathcal{P}(\mathbb{F})$, $\lambda(pq) = p(\lambda q) \in U$, since $\lambda q \in \mathcal{P}(\mathbb{F})$.

Thus $U$ is a subspace of $\mathcal{P}(\mathbb{F})$, so the quotient space $\mathcal{P}(\mathbb{F})/U$ is a well-defined vector space over $\mathbb{F}$ with additive identity $0_{\mathcal{P}(\mathbb{F})/U} = 0_{\mathcal{P}(\mathbb{F})} + U = U$ ([[Chapter 5 - Products and Quotients of Vector Spaces]], [[Proof of Vector Space Structure of the Quotient Space]]).

---
### Boundary Case ($m = 0$, Item 3)
When $m = \deg p = 0$, $p(z) = c \in \mathbb{F} \setminus \{0_{\mathbb{F}}\}$ is a nonzero constant polynomial. Every $f \in \mathcal{P}(\mathbb{F})$ satisfies $f = p \cdot (c^{-1} f) \in U$, so $U = \mathcal{P}(\mathbb{F})$. By [[Proof of Equality and Disjointness Criterion for Translates]], every translate $f + U$ satisfies $f + U = 0_{\mathcal{P}(\mathbb{F})} + U = U$, so $\mathcal{P}(\mathbb{F})/U = \{0_{\mathcal{P}(\mathbb{F})/U}\}$ is the zero vector space, whose unique basis is the empty list $()$ of length $0 = m$.

---
### General Case ($m \ge 1$, Items 2 and 4)
Assume henceforth that $m \ge 1$, and consider the length-$m$ list in $\mathcal{P}(\mathbb{F})/U$:
$$
\begin{gather}
1 + U,\; z + U,\; \dots,\; z^{m-1} + U. \tag{1}
\end{gather}
$$
1. **Spanning Property:** Let $f + U \in \mathcal{P}(\mathbb{F})/U$ be arbitrary, with representative $f \in \mathcal{P}(\mathbb{F})$. Because $p \neq 0_{\mathcal{P}(\mathbb{F})}$, [[Proof of the Division Algorithm for Polynomials]] yields unique polynomials $q, r \in \mathcal{P}(\mathbb{F})$ satisfying $f = pq + r$ and $\deg r < \deg p = m$. Because $\deg r \le m - 1$, $r \in \mathcal{P}_{m-1}(\mathbb{F})$ expands as $r = \sum_{k=0}^{m-1} a_k z^k$ for scalars $a_0, \dots, a_{m-1} \in \mathbb{F}$. Since $f - r = pq \in U$, [[Proof of Equality and Disjointness Criterion for Translates]] together with the quotient-space operations ([[Chapter 5 - Products and Quotients of Vector Spaces]]) gives:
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
   By definition of quotient-space addition and scalar multiplication ([[Chapter 5 - Products and Quotients of Vector Spaces]]), the left-hand side of step 3 equals $r + U$ where $r(z) := \sum_{k=0}^{m-1} c_k z^k \in \mathcal{P}_{m-1}(\mathbb{F})$. By [[Proof of Equality and Disjointness Criterion for Translates]], $r + U = 0_{\mathcal{P}(\mathbb{F})} + U$ implies $r \in U$, so there exists $q \in \mathcal{P}(\mathbb{F})$ with $r = pq$. Simultaneously, $r = p \cdot 0_{\mathcal{P}(\mathbb{F})} + r$ with $\deg r \le m - 1 < m = \deg p$, while $r = pq + 0_{\mathcal{P}(\mathbb{F})}$ with $\deg 0_{\mathcal{P}(\mathbb{F})} = -\infty < m$. Uniqueness in [[Proof of the Division Algorithm for Polynomials]] forces $r = 0_{\mathcal{P}(\mathbb{F})}$. Coefficient uniqueness (Proposition 2 of [[Proof of Structure and Dimensionality of Polynomial Spaces]]) then forces $c_0 = \cdots = c_{m-1} = 0_{\mathbb{F}}$.

Thus $1 + U, z + U, \dots, z^{m-1} + U$ is linearly independent and spans $\mathcal{P}(\mathbb{F})/U$, making it a basis of $\mathcal{P}(\mathbb{F})/U$ ([[Chapter 2 - Bases]]) of length $m = \deg p$. By [[Proof of Invariance of Basis Length]], $\dim(\mathcal{P}(\mathbb{F})/U) = m = \deg p$.
$$\textbf{Q.E.D.}$$