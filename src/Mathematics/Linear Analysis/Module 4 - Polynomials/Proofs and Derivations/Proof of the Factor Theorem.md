---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $m \in \mathbb{N}$ be a positive integer, let $p \in \mathcal{P}(\mathbb{F})$ be a [[Proof of Structure and Dimensionality of Polynomial Spaces|polynomial]] of [[Chapter 1 - Span and Linear Independence|degree]] $\deg p = m$, and let $\lambda \in \mathbb{F}$ be an arbitrary scalar. Taking $m = 2$, $p(z) := z^2 - 1_{\mathbb{F}}$, and $\lambda := 1_{\mathbb{F}}$—where $p(1_{\mathbb{F}}) = 0_{\mathbb{F}}$ and $p(z) = (z - 1_{\mathbb{F}})(z + 1_{\mathbb{F}})$ with $\deg(z + 1_{\mathbb{F}}) = 1 = m - 1$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Forward Direction ($p(\lambda) = 0_{\mathbb{F}} \implies p(z) = (z - \lambda)q(z)$)
Assume $p(\lambda) = 0_{\mathbb{F}}$. Because $\deg p = m \ge 1$, the [[Proof of Structure and Dimensionality of Polynomial Spaces|unique-representation property of polynomials]] provides unique coefficients $a_0, a_1, \dots, a_m \in \mathbb{F}$ with $a_m \neq 0_{\mathbb{F}}$ such that:
$$
\begin{gather}
p(z) = \sum_{k=0}^m a_k z^k \qquad \forall z \in \mathbb{F}. \tag{1}
\end{gather}
$$
Subtracting $0_{\mathbb{F}} = p(\lambda) = \sum_{k=0}^m a_k \lambda^k$ from step 1 cancels the constant term $a_0$ and groups terms pairwise:
$$
\begin{gather}
p(z) = p(z) - p(\lambda) = \sum_{k=1}^m a_k (z^k - \lambda^k) \qquad \forall z \in \mathbb{F}. \tag{2}
\end{gather}
$$
For every integer $k \in \{1, \dots, m\}$ and every $z \in \mathbb{F}$, expanding the telescoping sum via distributivity in $\mathbb{F}$ (with $z^0 := 1_{\mathbb{F}}$ and $\lambda^0 := 1_{\mathbb{F}}$) yields:
$$
\begin{align}
(z - \lambda)\sum_{j=1}^k \lambda^{j-1} z^{k-j} &= \sum_{j=1}^k \lambda^{j-1} z^{k-j+1} - \sum_{j=1}^k \lambda^j z^{k-j} \nonumber \\[2mm]
&= z^k + \sum_{j=2}^k \lambda^{j-1} z^{k-j+1} - \sum_{r=1}^{k-1} \lambda^r z^{k-r} - \lambda^k = z^k - \lambda^k, \tag{3}
\end{align}
$$
where the intermediate sums cancel identically under the reindexing $r = j - 1$. Substituting step 3 into step 2 and factoring out $(z - \lambda)$ gives:
$$
\begin{gather}
p(z) = (z - \lambda) q(z) \qquad \forall z \in \mathbb{F}, \qquad \text{where } q(z) := \sum_{k=1}^m a_k \sum_{j=1}^k \lambda^{j-1} z^{k-j}. \tag{4}
\end{gather}
$$
Because $\mathcal{P}(\mathbb{F})$ is a [[Proof of Structure and Dimensionality of Polynomial Spaces|vector space over $\mathbb{F}$]], each inner sum $\sum_{j=1}^k \lambda^{j-1} z^{k-j}$ belongs to $\mathcal{P}(\mathbb{F})$ and hence $q \in \mathcal{P}(\mathbb{F})$. Specifically, in the $k = m$ term of step 4, the $j = 1$ summand produces $a_m z^{m-1}$, while every other summand ($1 \le k \le m - 1$, or $k = m$ with $j \ge 2$) involves only powers $z^s$ with $s \le m - 2$; hence the coefficient of $z^{m-1}$ in $q$ equals $a_m \neq 0_{\mathbb{F}}$ and no higher power occurs, giving $\deg q = m - 1$ (equivalently, $\deg(z - \lambda) = 1$ and [[Proof of Degree Arithmetic and Integral-Domain Property of Polynomials|degree arithmetic for polynomial products]] force $m = \deg p = 1 + \deg q$, so $\deg q = m - 1$).

---
### Reverse Direction ($p(z) = (z - \lambda)q(z) \implies p(\lambda) = 0_{\mathbb{F}}$)
Assume there exists $q \in \mathcal{P}(\mathbb{F})$ with $\deg q = m - 1$ such that $p(z) = (z - \lambda)q(z)$ for every $z \in \mathbb{F}$. Evaluating this identity at $z = \lambda \in \mathbb{F}$ yields:
$$
\begin{gather}
p(\lambda) = (\lambda - \lambda) q(\lambda) = 0_{\mathbb{F}} \cdot q(\lambda) = 0_{\mathbb{F}}, \tag{5}
\end{gather}
$$
completing the equivalence.
$$\textbf{Q.E.D.}$$