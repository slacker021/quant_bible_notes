---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, and let $\mathcal{P}(\mathbb{F})$ denote the [[Proof of Structure and Dimensionality of Polynomial Spaces|polynomial space]] over $\mathbb{F}$ (see also [[Chapter 1 - Span and Linear Independence|span and linear independence]]). Taking $m = 2$ and $p(z) := z^2 - 1_{\mathbb{F}} \in \mathcal{P}(\mathbb{F})$—which has degree $2$ and exactly the two zeros $\pm 1_{\mathbb{F}}$ in $\mathbb{F}$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

The claim is established by [[Proof that Induction Works|induction]] on the degree $m \in \mathbb{N}$.

---
### Base Case ($m = 1$)
Suppose $p \in \mathcal{P}(\mathbb{F})$ satisfies $\deg p = 1$. By [[Proof of Structure and Dimensionality of Polynomial Spaces|unique coefficient representation]], there exist unique scalars $a_0, a_1 \in \mathbb{F}$ with $a_1 \neq 0_{\mathbb{F}}$ such that $p(z) = a_0 + a_1 z$ for all $z \in \mathbb{F}$. For any $\lambda \in \mathbb{F}$:
$$
\begin{gather}
p(\lambda) = 0_{\mathbb{F}} \iff a_0 + a_1 \lambda = 0_{\mathbb{F}} \iff a_1 \lambda = -a_0 \iff \lambda = -a_1^{-1} a_0, \tag{1}
\end{gather}
$$
where the final equivalence is licensed by [[Chapter 1 - Scalar Fields and Coordinate Spaces|existence of the multiplicative inverse]] $a_1^{-1} \in \mathbb{F}$. Step 1 demonstrates that $p$ has exactly one zero in $\mathbb{F}$, which is at most $1$.

---
### Inductive Step ($m \ge 2$)
Fix an integer $m \ge 2$, and assume as the induction hypothesis that every polynomial in $\mathcal{P}(\mathbb{F})$ of degree $m - 1$ has at most $m - 1$ distinct zeros in $\mathbb{F}$. Let $p \in \mathcal{P}(\mathbb{F})$ satisfy $\deg p = m$.

- **Case 1 ($p$ has no zeros in $\mathbb{F}$):** The number of zeros of $p$ in $\mathbb{F}$ is $0 < m$, satisfying the desired bound directly.
- **Case 2 ($p$ has at least one zero $\lambda \in \mathbb{F}$):** Fix a zero $\lambda \in \mathbb{F}$ of $p$, so $p(\lambda) = 0_{\mathbb{F}}$. Because $m \ge 2 \ge 1$ and $\deg p = m$, the [[Proof of the Factor Theorem|Factor Theorem]] supplies a polynomial $q \in \mathcal{P}(\mathbb{F})$ with $\deg q = m - 1$ such that:
$$
\begin{gather}
p(z) = (z - \lambda) q(z) \qquad \forall z \in \mathbb{F}. \tag{2}
\end{gather}
$$
  Let $\mu \in \mathbb{F}$ be an arbitrary zero of $p$, so $p(\mu) = 0_{\mathbb{F}}$. Evaluating step 2 at $z = \mu$ gives $(\mu - \lambda) q(\mu) = 0_{\mathbb{F}}$ in the field $\mathbb{F}$. Because a field has no zero divisors (if $\mu - \lambda \neq 0_{\mathbb{F}}$, multiplying by $(\mu - \lambda)^{-1}$ forces $q(\mu) = 0_{\mathbb{F}}$), either $\mu = \lambda$ or $q(\mu) = 0_{\mathbb{F}}$. Conversely, $p(\lambda) = 0_{\mathbb{F}}$, and if $q(\mu) = 0_{\mathbb{F}}$ then step 2 gives $p(\mu) = (\mu - \lambda) \cdot 0_{\mathbb{F}} = 0_{\mathbb{F}}$. Thus the zero set $Z(p) := \{\mu \in \mathbb{F} : p(\mu) = 0_{\mathbb{F}}\}$ satisfies:
$$
\begin{gather}
Z(p) = \{\lambda\} \cup Z(q), \tag{3}
\end{gather}
$$
  where $Z(q) := \{\mu \in \mathbb{F} : q(\mu) = 0_{\mathbb{F}}\}$. Because $\deg q = m - 1$, the induction hypothesis guarantees $|Z(q)| \le m - 1$. Hence step 3 implies:
$$
\begin{gather}
|Z(p)| \le 1 + |Z(q)| \le 1 + (m - 1) = m. \tag{4}
\end{gather}
$$
By [[Proof that Induction Works|induction]], every polynomial of positive integer degree $m$ in $\mathcal{P}(\mathbb{F})$ has at most $m$ distinct zeros in $\mathbb{F}$.
$$\textbf{Q.E.D.}$$