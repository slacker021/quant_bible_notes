---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, and let $p, s \in \mathcal{P}(\mathbb{F})$ be [[Chapter 1 - Span and Linear Independence|polynomials]] in the [[Proof of Structure and Dimensionality of Polynomial Spaces|polynomial space]] with $s \neq 0_{\mathcal{P}(\mathbb{F})}$. Taking $p(z) := z^3 + 1_{\mathbb{F}}$ and $s(z) := z^2 + 1_{\mathbb{F}}$—where $p(z) = s(z) \cdot z + (1_{\mathbb{F}} - z)$ with $\deg(1_{\mathbb{F}} - z) = 1 < 2 = \deg s$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

Because $s \neq 0_{\mathcal{P}(\mathbb{F})}$, the [[Proof of Structure and Dimensionality of Polynomial Spaces|degree-dimension property of polynomial spaces]] assigns a well-defined nonnegative integer $m := \deg s \ge 0$, while $n := \deg p \in \{-\infty\} \cup \{0, 1, 2, \dots\}$.

---
### Boundary Case ($\deg p < \deg s$)
Suppose $n < m$ (which includes $p = 0_{\mathcal{P}(\mathbb{F})}$, since $-\infty < m$).
- **Existence:** Setting $q := 0_{\mathcal{P}(\mathbb{F})}$ and $r := p$ satisfies $sq + r = s \cdot 0_{\mathcal{P}(\mathbb{F})} + p = p$ and $\deg r = \deg p < \deg s$.
- **Uniqueness:** Suppose $q_1, r_1 \in \mathcal{P}(\mathbb{F})$ also satisfy $p = s q_1 + r_1$ with $\deg r_1 < m$. If $q_1 \neq 0_{\mathcal{P}(\mathbb{F})}$, then the [[Proof of Degree Arithmetic and Integral-Domain Property of Polynomials|degree of a product formula]] gives $\deg(s q_1) = m + \deg q_1 \ge m$, whereas $\deg(p - r_1) \le \max(\deg p, \deg r_1) < m$ by the [[Proof of Degree Arithmetic and Integral-Domain Property of Polynomials|degree bounds for sums and scalar multiples]], contradicting $s q_1 = p - r_1$. Hence $q_1 = 0_{\mathcal{P}(\mathbb{F})}$, which forces $r_1 = p$.

---
### General Case ($\deg p \ge \deg s$)
Assume henceforth that $n = \deg p \ge m = \deg s \ge 0$, so $p \in \mathcal{P}_n(\mathbb{F})$.
- **Boundary Subcase ($m = 0$):** When $\deg s = 0$, $s(z) = c \in \mathbb{F} \setminus \{0_{\mathbb{F}}\}$ is a nonzero constant. For any $q, r \in \mathcal{P}(\mathbb{F})$ satisfying $p = sq + r$ with $\deg r < 0$, the condition $\deg r < 0$ forces $r = 0_{\mathcal{P}(\mathbb{F})}$, and then $p = c q$ forces $q = c^{-1} p$ uniquely; conversely, $q := c^{-1} p$ and $r := 0_{\mathcal{P}(\mathbb{F})}$ satisfy $p = sq + r$ and $\deg r = -\infty < 0$.
- **Main Subcase ($m \ge 1$):** Consider the finite list of $n + 1$ polynomials in $\mathcal{P}_n(\mathbb{F})$:
$$
\begin{gather}
1,\; z,\; \dots,\; z^{m-1},\; s,\; zs,\; \dots,\; z^{n-m}s. \tag{1}
\end{gather}
$$
  For each $k \in \{0, \dots, m - 1\}$, $\deg(z^k) = k$. For each $j \in \{0, \dots, n - m\}$, the [[Proof of Degree Arithmetic and Integral-Domain Property of Polynomials|degree of a product formula]] gives $\deg(z^j s) = j + m$, spanning every integer from $m$ through $n$. Thus the $n + 1$ polynomials of step 1 possess the exact degrees $0, 1, \dots, n$ in order. By the [[Proof of Graded-Degree Basis Criterion for Polynomial Spaces|graded-degree basis criterion]], step 1 is a basis of $\mathcal{P}_n(\mathbb{F})$.

  Because $p \in \mathcal{P}_n(\mathbb{F})$, the [[Proof of the Unique Representation Criterion for a Basis|unique representation criterion for a basis]] guarantees the existence of unique scalars $a_0, \dots, a_{m-1} \in \mathbb{F}$ and $b_0, \dots, b_{n-m} \in \mathbb{F}$ such that:
$$
\begin{gather}
p = (a_0 + a_1 z + \cdots + a_{m-1} z^{m-1}) + s(b_0 + b_1 z + \cdots + b_{n-m} z^{n-m}). \tag{2}
\end{gather}
$$
  Defining $r := a_0 + a_1 z + \cdots + a_{m-1} z^{m-1} \in \mathcal{P}_{m-1}(\mathbb{F})$ and $q := b_0 + b_1 z + \cdots + b_{n-m} z^{n-m} \in \mathcal{P}_{n-m}(\mathbb{F})$ gives $p = sq + r$ with $\deg r \le m - 1 < m = \deg s$, proving existence.

  To verify uniqueness across all of $\mathcal{P}(\mathbb{F})$ (without restricting $q, r$ in advance to $\mathcal{P}_{n-m}(\mathbb{F})$ and $\mathcal{P}_{m-1}(\mathbb{F})$), suppose $q_1, r_1 \in \mathcal{P}(\mathbb{F})$ and $q_2, r_2 \in \mathcal{P}(\mathbb{F})$ satisfy $p = s q_1 + r_1 = s q_2 + r_2$ with $\deg r_1 < m$ and $\deg r_2 < m$. Rearranging gives:
$$
\begin{gather}
s(q_1 - q_2) = r_2 - r_1. \tag{3}
\end{gather}
$$
  By the [[Proof of Degree Arithmetic and Integral-Domain Property of Polynomials|degree bounds for sums and scalar multiples]], $\deg(r_2 - r_1) \le \max(\deg r_2, \deg r_1) < m$. If $q_1 - q_2 \neq 0_{\mathcal{P}(\mathbb{F})}$, the [[Proof of Degree Arithmetic and Integral-Domain Property of Polynomials|degree of a product formula]] gives $\deg\big(s(q_1 - q_2)\big) = m + \deg(q_1 - q_2) \ge m$, contradicting step 3. Therefore $q_1 - q_2 = 0_{\mathcal{P}(\mathbb{F})}$, forcing $q_1 = q_2$ and hence $r_1 = r_2$ by step 3.
$$\textbf{Q.E.D.}$$