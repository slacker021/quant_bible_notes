---
dg-publish: true
---
Let $\mathcal{P}(\mathbb{C})$ be the [[Proof of Structure and Dimensionality of Polynomial Spaces|complex vector space of all complex polynomials]] with pointwise operations and additive identity $0_{\mathcal{P}(\mathbb{C})}$. Define $T : \mathcal{P}(\mathbb{C}) \to \mathcal{P}(\mathbb{C})$ by:
$$
\begin{gather}
(Tp)(z) := z p(z) \qquad \text{for all } p \in \mathcal{P}(\mathbb{C}) \text{ and } z \in \mathbb{C}. \tag{1}
\end{gather}
Multiplying any polynomial $p \in \mathcal{P}(\mathbb{C})$ by the polynomial $z$ produces a [[Chapter 1 - Polynomials and Factorization|polynomial]] $Tp \in \mathcal{P}(\mathbb{C})$. Taking $p_0(z) := 1_{\mathbb{C}}$—for which $(Tp_0)(z) = z \neq \lambda \cdot 1_{\mathbb{C}}$ for every $\lambda \in \mathbb{C}$—supplies an explicit non-degenerate witness illustrating the degree-shift obstruction.

---
### Step 1 (Verify Linearity of $T$)
Let $p, q \in \mathcal{P}(\mathbb{C})$ and $c \in \mathbb{C}$ be arbitrary. For every $z \in \mathbb{C}$, step 1 and the [[Proof of Structure and Dimensionality of Polynomial Spaces|pointwise vector space operations]] in $\mathcal{P}(\mathbb{C})$ together with [[Chapter 1 - Scalar Fields and Coordinate Spaces|field distributivity and commutativity]] in $\mathbb{C}$ yield:
$$
\begin{align}
\big(T(p + q)\big)(z) &= z(p + q)(z) = z\big(p(z) + q(z)\big) = z p(z) + z q(z) = (Tp)(z) + (Tq)(z), \tag{2} \\[2mm]
\big(T(cp)\big)(z) &= z(cp)(z) = z\big(c\, p(z)\big) = c\big(z p(z)\big) = c(Tp)(z). \tag{3}
\end{align}
$$
By function equality, step 2 and step 3 establish $T(p + q) = Tp + Tq$ and $T(cp) = c(Tp)$, confirming that $T$ is a [[Chapter 1 - Vector Space of Linear Maps|linear map]] $T \in \mathcal{L}\big(\mathcal{P}(\mathbb{C})\big)$.

---
### Step 2 (Prove $\sigma(T) = \emptyset$ by Degree Comparison)
Suppose for the sake of contradiction that $T$ has an eigenvalue $\lambda \in \mathbb{C}$. By the [[Chapter 1 - Invariant Subspaces|Eigenvalue and Eigenvector of a Linear Operator]] definition, there exists a nonzero polynomial $p \in \mathcal{P}(\mathbb{C}) \setminus \{0_{\mathcal{P}(\mathbb{C})}\}$ such that:
$$
\begin{gather}
Tp = \lambda p. \tag{4}
\end{gather}
Because $p \neq 0_{\mathcal{P}(\mathbb{C})}$, $p$ has a well-defined nonnegative integer degree $m := \deg p \ge 0$, and [[Proof of Structure and Dimensionality of Polynomial Spaces|the polynomial degree representation]] yields a unique expression $p(z) = \sum_{k=0}^m a_k z^k$ with $a_0, \dots, a_m \in \mathbb{C}$ and $a_m \neq 0_{\mathbb{C}}$. Applying [[Proof of Degree Arithmetic and Integral-Domain Property of Polynomials|degree arithmetic and the integral-domain property]] to the product of the degree-$1$ polynomial $z$ and the degree-$m$ polynomial $p$ gives $Tp \neq 0_{\mathcal{P}(\mathbb{C})}$ and:
$$
\begin{gather}
\deg(Tp) = 1 + \deg p = m + 1. \tag{5}
\end{gather}
On the other hand, consider $\lambda p$ in step 4:
- If $\lambda = 0_{\mathbb{C}}$, then [[Proof of Elementary Arithmetic Properties of Vector Spaces|scalar multiplication by zero]] gives $\lambda p = 0_{\mathcal{P}(\mathbb{C})}$, whereas $Tp \neq 0_{\mathcal{P}(\mathbb{C})}$, contradicting step 4.
- If $\lambda \neq 0_{\mathbb{C}}$, then $\lambda p$ has leading term $\lambda a_m z^m$ with $\lambda a_m \neq 0_{\mathbb{C}}$ (zero-product property of the field $\mathbb{C}$), so $\deg(\lambda p) = m$. Step 4 would then force $\deg(Tp) = \deg(\lambda p) = m$, contradicting step 5 ($\deg(Tp) = m + 1$).

In either case, a contradiction is reached. Therefore $T$ has no eigenvalues, so $\sigma(T) = \emptyset$.
$$\textbf{Q.E.D.}$$
