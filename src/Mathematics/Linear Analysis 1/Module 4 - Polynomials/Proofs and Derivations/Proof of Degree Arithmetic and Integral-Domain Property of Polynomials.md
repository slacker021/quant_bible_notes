---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, and let $\mathcal{P}(\mathbb{F}) \subseteq \mathbb{F}^{\mathbb{F}}$ denote the [[Chapter 1 - Span and Linear Independence|polynomial vector space]] over $\mathbb{F}$ with additive identity $0_{\mathcal{P}(\mathbb{F})}$ and [[Proof of Structure and Dimensionality of Polynomial Spaces|degree function]] $\deg : \mathcal{P}(\mathbb{F}) \to \{-\infty\} \cup \{0, 1, 2, \dots\}$. Recall that by [[Proof of Structure and Dimensionality of Polynomial Spaces|coefficient uniqueness and degree well-definedness]], every $p \in \mathcal{P}(\mathbb{F})$ has unique coefficients $a_0, \dots, a_m \in \mathbb{F}$ and a uniquely defined degree $\deg p$ satisfying $\deg 0_{\mathcal{P}(\mathbb{F})} := -\infty$ with extended-integer conventions $-\infty < k$, $-\infty + k = -\infty$, and $(-\infty) + (-\infty) = -\infty$ for all $k \in \mathbb{Z}$. Let $p, q \in \mathcal{P}(\mathbb{F})$ and $\lambda \in \mathbb{F}$ be arbitrary. Taking $p(z) := 1_{\mathbb{F}} + z^2$ ($\deg p = 2$), $q(z) := z^3 - z$ ($\deg q = 3$), and $\lambda := 2 \in \mathbb{F} \setminus \{0_{\mathbb{F}}\}$—where $\deg(\lambda p) = 2$, $\deg(p + q) = 3 = \max(2, 3)$, $\deg(pq) = 5 = 2 + 3$, and $pq \neq 0_{\mathcal{P}(\mathbb{F})}$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Scaling Property (Item 1)
If $\lambda = 0_{\mathbb{F}}$, then [[Proof of Elementary Arithmetic Properties of Vector Spaces|the zero-scalar product property]] yields $0_{\mathbb{F}} p = 0_{\mathcal{P}(\mathbb{F})}$, whence $\deg(0_{\mathbb{F}} p) = \deg 0_{\mathcal{P}(\mathbb{F})} = -\infty$.

Assume now that $\lambda \neq 0_{\mathbb{F}}$.
- **Subcase $p = 0_{\mathcal{P}(\mathbb{F})}$:** By [[Proof of Elementary Arithmetic Properties of Vector Spaces|the zero-vector scaling property]], $\lambda 0_{\mathcal{P}(\mathbb{F})} = 0_{\mathcal{P}(\mathbb{F})}$, so $\deg(\lambda p) = -\infty = \deg p$.
- **Subcase $p \neq 0_{\mathcal{P}(\mathbb{F})}$:** Write $p(z) = \sum_{k=0}^m a_k z^k$ with $m = \deg p \ge 0$ and $a_m \neq 0_{\mathbb{F}}$. For every $z \in \mathbb{F}$, $(\lambda p)(z) = \sum_{k=0}^m (\lambda a_k) z^k$. Because $\mathbb{F}$ is a [[Chapter 1 - Scalar Fields and Coordinate Spaces|field]] and both $\lambda \neq 0_{\mathbb{F}}$ and $a_m \neq 0_{\mathbb{F}}$, multiplying by $\lambda^{-1}$ and $a_m^{-1}$ forces $\lambda a_m \neq 0_{\mathbb{F}}$, so $\deg(\lambda p) = m = \deg p$.

---
### Sum Degree Bound (Item 2)
- **Boundary Case ($p = 0_{\mathcal{P}(\mathbb{F})}$ or $q = 0_{\mathcal{P}(\mathbb{F})}$):** If $p = 0_{\mathcal{P}(\mathbb{F})}$, then $p + q = q$ and $\deg(p + q) = \deg q = \max(-\infty, \deg q)$, with equality holding unconditionally (and in particular whenever $\deg p \neq \deg q$). The case $q = 0_{\mathcal{P}(\mathbb{F})}$ is symmetric.
- **General Case ($p \neq 0_{\mathcal{P}(\mathbb{F})}$ and $q \neq 0_{\mathcal{P}(\mathbb{F})}$):** Let $m := \deg p \ge 0$ and $n := \deg q \ge 0$, and write $p(z) = \sum_{k=0}^m a_k z^k$ ($a_m \neq 0_{\mathbb{F}}$) and $q(z) = \sum_{k=0}^n b_k z^k$ ($b_n \neq 0_{\mathbb{F}}$). Setting $N := \max(m, n)$ and padding $a_k := 0_{\mathbb{F}}$ for $k > m$ and $b_k := 0_{\mathbb{F}}$ for $k > n$ gives:
$$
\begin{gather}
(p + q)(z) = \sum_{k=0}^N (a_k + b_k) z^k \qquad \forall z \in \mathbb{F}. \tag{1}
\end{gather}
$$
  By definition of degree, step 1 places $p + q \in \mathcal{P}_N(\mathbb{F})$, so $\deg(p + q) \le N = \max(\deg p, \deg q)$ (including the case $p + q = 0_{\mathcal{P}(\mathbb{F})}$, where $-\infty \le N$). Moreover, if $\deg p \neq \deg q$, without loss of generality suppose $m > n$ (exchanging $p$ and $q$ if $n > m$). Then $N = m$ and $b_m = 0_{\mathbb{F}}$, so the coefficient of $z^m$ in step 1 is $a_m + b_m = a_m \neq 0_{\mathbb{F}}$. By [[Proof of Structure and Dimensionality of Polynomial Spaces|coefficient uniqueness]], $\deg(p + q) = m = \max(\deg p, \deg q)$.

---
### Product Additivity and the Integral-Domain Property (Items 3–4)
First verify that $pq \in \mathcal{P}(\mathbb{F})$ whenever $p, q \in \mathcal{P}(\mathbb{F})$.
- **Boundary Case ($p = 0_{\mathcal{P}(\mathbb{F})}$ or $q = 0_{\mathcal{P}(\mathbb{F})}$):** If $p = 0_{\mathcal{P}(\mathbb{F})}$, then for every $z \in \mathbb{F}$, $(pq)(z) = p(z)q(z) = 0_{\mathbb{F}} q(z) = 0_{\mathbb{F}}$, so $pq = 0_{\mathcal{P}(\mathbb{F})} \in \mathcal{P}(\mathbb{F})$ and $\deg(pq) = -\infty = (-\infty) + \deg q = \deg p + \deg q$. The case $q = 0_{\mathcal{P}(\mathbb{F})}$ is symmetric.
- **General Case ($p \neq 0_{\mathcal{P}(\mathbb{F})}$ and $q \neq 0_{\mathcal{P}(\mathbb{F})}$):** Let $m := \deg p \ge 0$ and $n := \deg q \ge 0$, with $p(z) = \sum_{j=0}^m a_j z^j$ ($a_m \neq 0_{\mathbb{F}}$) and $q(z) = \sum_{k=0}^n b_k z^k$ ($b_n \neq 0_{\mathbb{F}}$). Expanding the pointwise product via distributivity, field commutativity and associativity, the convention $z^0 := 1_{\mathbb{F}}$ (covering $j = 0$ or $k = 0$), and [[Proof of Positive Integer Exponent Laws in F|the positive integer exponent laws]] in $\mathbb{F}$ (for $j, k \ge 1$), and grouping terms by total exponent $r = j + k$ gives for all $z \in \mathbb{F}$:
$$
\begin{gather}
(pq)(z) = \left(\sum_{j=0}^m a_j z^j\right)\left(\sum_{k=0}^n b_k z^k\right) = \sum_{r=0}^{m+n} \left(\sum_{\substack{0 \le j \le m \\ 0 \le k \le n \\ j + k = r}} a_j b_k\right) z^r = \sum_{r=0}^{m+n-1} c_r z^r + (a_m b_n) z^{m+n}, \tag{2}
\end{gather}
$$
  where $c_r := \sum_{\substack{0 \le j \le m,\, 0 \le k \le n \\ j + k = r}} a_j b_k \in \mathbb{F}$ (the sum $\sum_{r=0}^{m+n-1}$ being empty when $m = n = 0$). Step 2 places $pq \in \mathcal{P}(\mathbb{F})$. Because $\mathbb{F}$ is a field and both $a_m \neq 0_{\mathbb{F}}$ and $b_n \neq 0_{\mathbb{F}}$, the product $a_m b_n$ is nonzero in $\mathbb{F}$ (otherwise multiplying by $a_m^{-1} b_n^{-1}$ would yield $1_{\mathbb{F}} = 0_{\mathbb{F}}$). By [[Proof of Structure and Dimensionality of Polynomial Spaces|coefficient uniqueness]], step 2 forces $pq \neq 0_{\mathcal{P}(\mathbb{F})}$ and $\deg(pq) = m + n = \deg p + \deg q$.

Finally, for item 4, if $p = 0_{\mathcal{P}(\mathbb{F})}$ or $q = 0_{\mathcal{P}(\mathbb{F})}$, the boundary case above shows $pq = 0_{\mathcal{P}(\mathbb{F})}$. Conversely, if $p \neq 0_{\mathcal{P}(\mathbb{F})}$ and $q \neq 0_{\mathcal{P}(\mathbb{F})}$, then $\deg p \ge 0$ and $\deg q \ge 0$, so item 3 gives $\deg(pq) = \deg p + \deg q \ge 0 > -\infty = \deg 0_{\mathcal{P}(\mathbb{F})}$, forcing $pq \neq 0_{\mathcal{P}(\mathbb{F})}$.
$$\textbf{Q.E.D.}$$