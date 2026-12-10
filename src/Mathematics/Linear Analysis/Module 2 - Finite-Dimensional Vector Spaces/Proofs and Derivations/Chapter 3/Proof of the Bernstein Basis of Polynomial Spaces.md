---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, and let $m \ge 0$ be a nonnegative integer. By [[Proof of Structure and Dimensionality of Polynomial Spaces|the structure and dimensionality of polynomial spaces]], $\mathcal{P}_m(\mathbb{F}) = \operatorname{span}(1, x, \dots, x^m)$ is a finite-dimensional vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_{\mathcal{P}_m(\mathbb{F})}$, and by [[Proof of Structure and Dimensionality of Polynomial Spaces|the linear independence of the standard monomials]], the standard monomial list $1, x, \dots, x^m$ is linearly independent and hence a basis of $\mathcal{P}_m(\mathbb{F})$ of length $m + 1$, giving $\dim \mathcal{P}_m(\mathbb{F}) = m + 1$ by [[Proof of Invariance of Basis Length|the invariance of basis length]]. For each $k \in \{0, 1, \dots, m\}$, define $p_k : \mathbb{F} \to \mathbb{F}$ by $p_k(x) := x^k (1_{\mathbb{F}} - x)^{m-k}$ and $B_{k,m}(x) := \binom{m}{k} p_k(x)$ (under the convention $u^0 := 1_{\mathbb{F}}$ for all $u \in \mathbb{F}$). Taking $m = 2$ over $\mathbb{F}$ produces $p_0(x) = (1_{\mathbb{F}} - x)^2$, $p_1(x) = x(1_{\mathbb{F}} - x)$, $p_2(x) = x^2$ and $B_{0,2} = p_0$, $B_{1,2} = 2p_1$, $B_{2,2} = p_2$, supplying an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Case ($m = 0$)
When $m = 0$, $\dim \mathcal{P}_0(\mathbb{F}) = 1$, and $p_0(x) = x^0 (1_{\mathbb{F}} - x)^0 = 1_{\mathbb{F}}$ for all $x \in \mathbb{F}$, while $\binom{0}{0} = 1$ by [[Proof of the Binomial Theorem|the binomial coefficient definition]] gives $B_{0,0}(x) = 1_{\mathbb{F}}$. Thus $p_0 = B_{0,0} \in \mathcal{P}_0(\mathbb{F})$ equals the nonzero constant polynomial $1_{\mathbb{F}} \neq 0_{\mathcal{P}_0(\mathbb{F})}$. By [[Proof of Elementary Characterizations of Linear Independence|elementary characterizations of linear independence]], the length-$1$ list $p_0$ is linearly independent, and because its length equals $\dim \mathcal{P}_0(\mathbb{F}) = 1$, [[Proof that a Linearly Independent List of Full Dimension is a Basis|the full-dimension basis criterion]] confirms that $p_0$ (equivalently $B_{0,0}$) is a basis of $\mathcal{P}_0(\mathbb{F})$.

---
### Polynomial Membership and Lowest-Degree Structure ($m \ge 1$)
Assume henceforth that $m \ge 1$. First verify the binomial expansion of $(1_{\mathbb{F}} - x)^r$ for every integer $r \ge 0$ and every $x \in \mathbb{F}$:
$$
\begin{gather}
(1_{\mathbb{F}} - x)^r = \sum_{j=0}^r \binom{r}{j} (-1_{\mathbb{F}})^j x^j \tag{1}
\end{gather}
$$
When $\mathbb{F} = \mathbb{R}$, step 1 follows directly by applying [[Proof of the Binomial Theorem|the binomial theorem]] to $(1 + (-x))^r$. Because the inductive argument of [[Proof of the Binomial Theorem|the binomial theorem]] relies exclusively on field commutativity, associativity, distributivity, and [[Proof of the Binomial Theorem|Pascal's Rule]], step 1 holds verbatim over $\mathbb{C}$ as well: directly at $r = 0$ ($1_{\mathbb{F}} = \binom{0}{0}(-1_{\mathbb{F}})^0 x^0$) and $r = 1$ ($1_{\mathbb{F}} - x = \binom{1}{0}1_{\mathbb{F}} + \binom{1}{1}(-1_{\mathbb{F}})x$), while for any $r \in \mathbb{N}$ satisfying step 1, multiplying by $(1_{\mathbb{F}} - x)$ via distributivity, re-indexing the second sum via $s = j + 1$, and applying [[Proof of the Binomial Theorem|Pascal's Rule]] $\binom{r}{s} + \binom{r}{s-1} = \binom{r+1}{s}$ yields step 1 at $r + 1$, establishing step 1 for all $r \ge 0$ and $x \in \mathbb{F}$ via [[Proof that Induction Works|mathematical induction]].

Fix any $k \in \{0, 1, \dots, m\}$. Applying step 1 with $r = m - k \ge 0$ and using [[Proof of Positive Integer Exponent Laws in F|the positive integer exponent laws]] (together with $x^0 = 1_{\mathbb{F}}$) gives, for all $x \in \mathbb{F}$:
$$
\begin{gather}
p_k(x) = x^k \sum_{j=0}^{m-k} \binom{m - k}{j} (-1_{\mathbb{F}})^j x^j = \sum_{s=k}^m \binom{m - k}{s - k} (-1_{\mathbb{F}})^{s-k} x^s \tag{2}
\end{gather}
$$
Because every exponent $s$ in step 2 lies in $\{k, \dots, m\} \subseteq \{0, \dots, m\}$, step 2 expresses $p_k$ as a linear combination of $1, x, \dots, x^m$, placing $p_k \in \mathcal{P}_m(\mathbb{F})$ by [[Proof of Structure and Dimensionality of Polynomial Spaces|the polynomial space structure]]. Moreover, step 2 reveals two structural features:
- Every polynomial $p_k$ has top coefficient $\binom{m-k}{m-k}(-1_{\mathbb{F}})^{m-k} = (-1_{\mathbb{F}})^{m-k} \neq 0_{\mathbb{F}}$ at $x^m$, so $\deg p_k = m$ for every $k \in \{0, 1, \dots, m\}$ (precluding any graded-degree separation by highest powers).
- By contrast, $p_k$ has zero coefficients on $1, x, \dots, x^{k-1}$ and lowest-degree coefficient $\binom{m-k}{0}(-1_{\mathbb{F}})^0 = 1_{\mathbb{F}}$ at $x^k$.

---
### Basis Property of $p_0, p_1, \dots, p_m$ ($m \ge 1$)
Suppose scalars $c_0, c_1, \dots, c_m \in \mathbb{F}$ satisfy:
$$
\begin{gather}
c_0 p_0 + c_1 p_1 + \cdots + c_m p_m = 0_{\mathcal{P}_m(\mathbb{F})} \tag{3}
\end{gather}
$$
Assume for contradiction that the index set $S := \{k \in \{0, 1, \dots, m\} : c_k \neq 0_{\mathbb{F}}\}$ is non-empty. Then $\{k + 1 : k \in S\}$ is a non-empty subset of $\mathbb{N}$, which possesses a least element by [[Proof of the Properties of Natural Numbers|the well-ordering of natural numbers]]; hence $S$ has a minimum element $r := \min S \in \{0, 1, \dots, m\}$, satisfying $c_r \neq 0_{\mathbb{F}}$ and $c_k = 0_{\mathbb{F}}$ for all $0 \le k < r$.

Applying [[Proof of Elementary Arithmetic Properties of Vector Spaces|the zero-scalar multiplication property]] ($0_{\mathbb{F}} p_k = 0_{\mathcal{P}_m(\mathbb{F})}$) eliminates all terms with $k < r$ in step 3. Substituting step 2 for $r \le k \le m$ yields, for every $x \in \mathbb{F}$:
$$
\begin{gather}
0_{\mathbb{F}} = \sum_{k=r}^m c_k p_k(x) = c_r x^r + \sum_{s=r+1}^m \left(\sum_{k=r}^s c_k \binom{m - k}{s - k} (-1_{\mathbb{F}})^{s-k}\right) x^s \tag{4}
\end{gather}
$$
(where the sum $\sum_{s=r+1}^m$ is empty when $r = m$, leaving $c_m x^m = 0_{\mathbb{F}}$). Applying [[Proof of Structure and Dimensionality of Polynomial Spaces|coefficient uniqueness for the zero polynomial]] to step 4 forces the coefficient of $x^r$ to vanish: $c_r = 0_{\mathbb{F}}$, contradicting $c_r \neq 0_{\mathbb{F}}$.

Hence $S = \emptyset$, so $c_0 = c_1 = \cdots = c_m = 0_{\mathbb{F}}$, proving that $p_0, p_1, \dots, p_m$ is linearly independent in $\mathcal{P}_m(\mathbb{F})$. Because its length $m + 1$ equals $\dim \mathcal{P}_m(\mathbb{F})$, [[Proof that a Linearly Independent List of Full Dimension is a Basis|the full-dimension basis criterion]] guarantees that $p_0, p_1, \dots, p_m$ is a basis of $\mathcal{P}_m(\mathbb{F})$.

---
### Basis Property of the Normalized Bernstein Polynomials $B_{0,m}, \dots, B_{m,m}$
For every $k \in \{0, 1, \dots, m\}$, [[Proof of the Binomial Theorem|the binomial coefficient definition]] gives $\binom{m}{k} = \frac{m!}{k!(m - k)!}$, where $0! = 1$ and $j! = \prod_{i=1}^j i \ge 1$ for every $j \in \mathbb{N}$ (inductively positive by [[Proof of the Properties of Natural Numbers|the properties of natural numbers]] and [[Proof that Induction Works|mathematical induction]]). Hence each binomial coefficient satisfies $\binom{m}{k} > 0$ in $\mathbb{R}$, so $\binom{m}{k} \in \mathbb{F} \setminus \{0_{\mathbb{F}}\}$. Moreover, because $\mathcal{P}_m(\mathbb{F})$ is a vector space over $\mathbb{F}$ containing $p_k$, closure under scalar multiplication places $B_{k,m} = \binom{m}{k} p_k \in \mathcal{P}_m(\mathbb{F})$ for every $k \in \{0, 1, \dots, m\}$.

Because $p_0, p_1, \dots, p_m$ is linearly independent in $\mathcal{P}_m(\mathbb{F})$ and $\binom{m}{0}, \binom{m}{1}, \dots, \binom{m}{m} \in \mathbb{F} \setminus \{0_{\mathbb{F}}\}$, [[Proof of Elementary Characterizations of Linear Independence|scaling invariance of linear independence]] guarantees that $B_{0,m}, B_{1,m}, \dots, B_{m,m}$ is linearly independent in $\mathcal{P}_m(\mathbb{F})$. Because this list has length $m + 1 = \dim \mathcal{P}_m(\mathbb{F})$, [[Proof that a Linearly Independent List of Full Dimension is a Basis|the full-dimension basis criterion]] concludes that $B_{0,m}, B_{1,m}, \dots, B_{m,m}$ is a basis of $\mathcal{P}_m(\mathbb{F})$.
$$\textbf{Q.E.D.}$$