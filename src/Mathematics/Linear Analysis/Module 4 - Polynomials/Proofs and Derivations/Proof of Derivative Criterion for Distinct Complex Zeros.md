---
dg-publish: true
---
Let $m \in \mathbb{N}$ ($m \ge 1$) be a positive integer, and let $p \in \mathcal{P}(\mathbb{C})$ be a [[Chapter 1 - Span and Linear Independence|polynomial]] of [[Proof of Structure and Dimensionality of Polynomial Spaces|degree]] $\deg p = m$, with formal derivative $p' \in \mathcal{P}(\mathbb{C})$. Taking $m = 2$ and $p(z) := z^2 - 1 = (z - 1)(z + 1)$—which has $2$ distinct zeros $\pm 1$ and $p'(z) = 2z$, sharing no common zero with $p$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

By [[Proof of Unique Linear Factorization of Complex Polynomials|unique linear factorization of complex polynomials]], $p$ admits a unique complex linear factorization:
$$
\begin{gather}
p(z) = c(z - \lambda_1)(z - \lambda_2)\cdots(z - \lambda_m) \qquad \forall z \in \mathbb{C}, \tag{1}
\end{gather}
$$
where $c \in \mathbb{C} \setminus \{0\}$ and $\lambda_1, \dots, \lambda_m \in \mathbb{C}$.

---
### Derivative Evaluation at a Root of $p$
First compute $p'(\lambda)$ for any zero $\lambda \in \mathbb{C}$ of $p$. Because $p(\lambda) = 0$, the product in step 1 contains at least one index $j$ with $\lambda_j = \lambda$. Let $k := m_p(\lambda) \in \{1, \dots, m\}$ denote the algebraic multiplicity of $\lambda$ (the count of indices $j$ with $\lambda_j = \lambda$). Reordering the factors in step 1 places the $k$ copies of $(z - \lambda)$ first:
$$
\begin{gather}
p(z) = (z - \lambda)^k q(z) \qquad \forall z \in \mathbb{C}, \tag{2}
\end{gather}
$$
where $q(z) := c \prod_{\lambda_j \neq \lambda} (z - \lambda_j) \in \mathcal{P}(\mathbb{C})$ (taking $q(z) := c$ if $k = m$). Crucially, every factor of $q$ is nonzero at $z = \lambda$, so $q(\lambda) \neq 0$.

A short induction on $k \ge 1$ using the [[Proof of Linearity and Product Rule for Formal Polynomial Differentiation|product rule]] and $(z - \lambda)' = 1$ gives $\big((z - \lambda)^k\big)' = k(z - \lambda)^{k-1}$ for all $k \ge 1$ (with $(z - \lambda)^0 := 1$). Applying the product rule to step 2 therefore yields:
$$
\begin{gather}
p'(z) = k(z - \lambda)^{k-1} q(z) + (z - \lambda)^k q'(z) \qquad \forall z \in \mathbb{C}. \tag{3}
\end{gather}
$$
- **Case $k = 1$ (Simple Zero):** Step 3 reads $p'(z) = q(z) + (z - \lambda)q'(z)$, so evaluating at $z = \lambda$ gives $p'(\lambda) = q(\lambda) \neq 0$.
- **Case $k \ge 2$ (Multiple Zero):** Because $k - 1 \ge 1$ and $k \ge 2$, evaluating step 3 at $z = \lambda$ makes both terms vanish, giving $p'(\lambda) = 0$.

Hence for any zero $\lambda \in \mathbb{C}$ of $p$, $p'(\lambda) = 0$ if and only if $m_p(\lambda) \ge 2$.

---
### Equivalence of $m$ Distinct Zeros and Disjoint Zero Sets
- **Forward Direction ($p$ has $m$ distinct zeros $\implies$ no common zero):** Suppose $p$ has $m$ distinct zeros in $\mathbb{C}$. Because the $m$ zeros of $p$ in step 1 are $\lambda_1, \dots, \lambda_m$, all $m$ scalars $\lambda_1, \dots, \lambda_m$ must be pairwise distinct, so $m_p(\lambda_j) = 1$ for every $j \in \{1, \dots, m\}$. By the root-derivative characterization above, $p'(\lambda_j) \neq 0$ for every $j \in \{1, \dots, m\}$. Since every zero of $p$ is one of $\lambda_1, \dots, \lambda_m$, $p$ and $p'$ share no zero in common.
- **Reverse Direction (no common zero $\implies p$ has $m$ distinct zeros):** Suppose $p$ and $p'$ have no zeros in common in $\mathbb{C}$. Then for every $j \in \{1, \dots, m\}$, because $p(\lambda_j) = 0$, necessarily $p'(\lambda_j) \neq 0$. By the root-derivative characterization above, this forces $m_p(\lambda_j) = 1$ for every $j \in \{1, \dots, m\}$. Consequently, no scalar appears more than once in the list $\lambda_1, \dots, \lambda_m$, meaning $\lambda_1, \dots, \lambda_m$ are $m$ distinct zeros of $p$ in $\mathbb{C}$.
$$\textbf{Q.E.D.}$$