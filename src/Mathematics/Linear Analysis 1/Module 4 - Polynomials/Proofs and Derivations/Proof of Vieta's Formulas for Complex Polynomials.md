---
dg-publish: true
---
Let $p(z) = \sum_{k=0}^m a_k z^k \in \mathcal{P}(\mathbb{C})$ have [[Chapter 1 - Span and Linear Independence|degree]] $m \in \mathbb{N}$ ($m \ge 1$), so $a_m \neq 0$ by the [[Proof of Structure and Dimensionality of Polynomial Spaces|structure of polynomial spaces]]. By [[Proof of Unique Linear Factorization of Complex Polynomials|unique linear factorization of complex polynomials]], $p$ admits the unique factorization $p(z) = a_m \prod_{j=1}^m (z - \lambda_j)$ with $\lambda_1, \dots, \lambda_m \in \mathbb{C}$. Taking $m = 2$, $p(z) = 2z^2 - 10z + 12 = 2(z - 2)(z - 3)$—where $\lambda_1 + \lambda_2 = 5 = -(-10)/2$ and $\lambda_1 \lambda_2 = 6 = 12/2$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Inductive Polynomial Expansion of $\prod_{j=1}^m (z - \lambda_j)$
For each integer $r \in \{1, \dots, m\}$ and each $k \in \{0, 1, \dots, r\}$, define the $k$-th elementary symmetric sum on $(\lambda_1, \dots, \lambda_r)$ by $e_{0, r} := 1$ and, for $1 \le k \le r$:
$$
\begin{gather}
e_{k, r} := \sum_{1 \le j_1 < j_2 < \cdots < j_k \le r} \lambda_{j_1} \lambda_{j_2} \cdots \lambda_{j_k}. \tag{1}
\end{gather}
$$
It is proved by [[Proof that Induction Works|mathematical induction]] on $r \in \{1, \dots, m\}$ that:
$$
\begin{gather}
\prod_{j=1}^r (z - \lambda_j) = \sum_{k=0}^r (-1)^k e_{k, r} z^{r - k} \qquad \forall z \in \mathbb{C}. \tag{2}
\end{gather}
$$
- **Base Case ($r = 1$):** Step 2 reads $z - \lambda_1 = (-1)^0 e_{0, 1} z^1 + (-1)^1 e_{1, 1} z^0 = z - \lambda_1$, which holds identically.
- **Inductive Step ($2 \le r \le m$):** Assume step 2 holds for $r - 1$. Multiplying by $(z - \lambda_r)$ gives for all $z \in \mathbb{C}$:
$$
\begin{align}
\prod_{j=1}^r (z - \lambda_j) &= (z - \lambda_r) \sum_{k=0}^{r-1} (-1)^k e_{k, r-1} z^{r - 1 - k} \nonumber \\[2mm]
&= \sum_{k=0}^{r-1} (-1)^k e_{k, r-1} z^{r - k} + \sum_{k=0}^{r-1} (-1)^{k+1} \lambda_r e_{k, r-1} z^{r - 1 - k}. \tag{3}
\end{align}
$$
  Reindexing the second sum in step 3 by $s = k + 1$ (so $s$ runs from $1$ to $r$) and isolating the boundary terms $k = 0$ and $s = r$ yields:
$$
\begin{gather}
\prod_{j=1}^r (z - \lambda_j) = z^r + \sum_{k=1}^{r-1} (-1)^k (e_{k, r-1} + \lambda_r e_{k-1, r-1}) z^{r - k} + (-1)^r \lambda_r e_{r-1, r-1}. \tag{4}
\end{gather}
$$
  In step 1, every $k$-element subset of $\{1, \dots, r\}$ either excludes $r$ (contributing to $e_{k, r-1}$) or includes $r$ (contributing $\lambda_r$ times a $(k-1)$-element subset of $\{1, \dots, r-1\}$, yielding $\lambda_r e_{k-1, r-1}$), giving the recurrence $e_{k, r} = e_{k, r-1} + \lambda_r e_{k-1, r-1}$ for $1 \le k \le r - 1$, while $\lambda_r e_{r-1, r-1} = \lambda_1 \cdots \lambda_r = e_{r, r}$. Substituting these identities into step 4 verifies step 2 for $r$.

---
### Coefficient Matching
Setting $r = m$ in step 2 and multiplying by $a_m \neq 0$ produces:
$$
\begin{gather}
p(z) = a_m \prod_{j=1}^m (z - \lambda_j) = \sum_{k=0}^m (-1)^k a_m e_{k, m} z^{m - k} \qquad \forall z \in \mathbb{C}. \tag{5}
\end{gather}
$$
Comparing step 5 with $p(z) = \sum_{k=0}^m a_{m-k} z^{m-k}$ via [[Proof of Structure and Dimensionality of Polynomial Spaces|coefficient uniqueness]] equates the coefficients of $z^{m-k}$ for every $k \in \{1, \dots, m\}$:
$$
\begin{gather}
(-1)^k a_m e_{k, m} = a_{m - k} \implies e_{k, m} = (-1)^k \frac{a_{m - k}}{a_m}, \tag{6}
\end{gather}
$$
since $(-1)^{2k} = 1$ and $a_m \neq 0$. Specializing step 6 to $k = 1$ and $k = m$ gives $\sum_{j=1}^m \lambda_j = -\frac{a_{m-1}}{a_m}$ and $\prod_{j=1}^m \lambda_j = (-1)^m \frac{a_0}{a_m}$.
$$\textbf{Q.E.D.}$$