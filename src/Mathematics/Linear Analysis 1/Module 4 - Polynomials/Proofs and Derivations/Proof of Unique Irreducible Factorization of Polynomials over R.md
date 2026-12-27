---
dg-publish: true
---
Let $p \in \mathcal{P}(\mathbb{R})$ be a nonconstant [[Chapter 1 - Span and Linear Independence|polynomial]] with real coefficients of [[Proof of Structure and Dimensionality of Polynomial Spaces|degree]] $n := \deg p \in \mathbb{N}$ ($n \ge 1$). Write $p(x) = \sum_{j=0}^n a_j x^j$ with unique real coefficients $a_0, \dots, a_n \in \mathbb{R}$ ($a_n \neq 0$), and denote by $p_{\mathbb{C}} \in \mathcal{P}(\mathbb{C})$ its canonical extension $p_{\mathbb{C}}(z) := \sum_{j=0}^n a_j z^j$ for $z \in \mathbb{C}$ (identifying $\mathbb{R} \subseteq \mathbb{C}$ as in [[Chapter 5 - Complex Numbers and Elementary Functions|the complex numbers]]). Taking $n = 3$ and $p(x) := 2(x - 1)(x^2 + 2x + 5) \in \mathcal{P}(\mathbb{R})$—where $c = 2$, $m = 1$, $M = 1$, $\lambda_1 = 1$, $(b_1, c_1) = (2, 5)$, and $b_1^2 = 4 < 20 = 4c_1$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Existence via Strong Induction on $n = \deg p$
Existence is proved by [[Proof that Induction Works|strong induction]] on $n \ge 1$.
- **Base Case ($n = 1$):** Here $p(x) = a_0 + a_1 x$ with $a_1 \in \mathbb{R} \setminus \{0\}$. Setting $c := a_1$, $\lambda_1 := -a_0 / a_1 \in \mathbb{R}$, $m := 1$, and $M := 0$ gives $p(x) = c(x - \lambda_1)$ with $m + 2M = 1$.
- **Inductive Step ($n \ge 2$):** Assume every real polynomial of degree $d \in \{1, \dots, n - 1\}$ admits a factorization of the stated form, and let $p \in \mathcal{P}(\mathbb{R})$ satisfy $\deg p = n$. By the [[Proof of the Fundamental Theorem of Algebra (Minimum Modulus Principle)|Fundamental Theorem of Complex Algebra]] (see [[Chapter 5 - Complex Numbers and Elementary Functions|complex numbers]]), $p_{\mathbb{C}}$ has at least one zero $\lambda \in \mathbb{C}$.
  - **Subcase A ($\lambda \in \mathbb{R}$):** Because $p(\lambda) = p_{\mathbb{C}}(\lambda) = 0$, the [[Proof of the Factor Theorem|Factor Theorem]] over $\mathbb{R}$ supplies $q \in \mathcal{P}(\mathbb{R})$ of degree $n - 1 \ge 1$ such that $p(x) = (x - \lambda)q(x)$ for all $x \in \mathbb{R}$. Applying the induction hypothesis to $q$ produces $c \in \mathbb{R} \setminus \{0\}$, $m' \ge 0$, $M \ge 0$ with $m' + 2M = n - 1$, real zeros $\lambda_2, \dots, \lambda_{m'+1}$, and irreducible quadratics $x^2 + b_k x + c_k$ ($b_k^2 < 4c_k$). Prepending $(x - \lambda)$ gives the required factorization of $p$ with $m := m' + 1$ and $m + 2M = n$.
  - **Subcase B ($\lambda \in \mathbb{C} \setminus \mathbb{R}$):** Because $\lambda \notin \mathbb{R}$, item 5 of the [[Proof of Algebraic and Modulus Identities for Complex Conjugation|complex conjugation identities]] gives $\overline{\lambda} \neq \lambda$ and $\operatorname{Im}(\lambda) \neq 0$. By [[Proof of Conjugate-Pair Symmetry of Nonreal Zeros|conjugate-pair symmetry of nonreal zeros]], $\overline{\lambda}$ is also a zero of $p_{\mathbb{C}}$. Applying the [[Proof of the Factor Theorem|Factor Theorem]] over $\mathbb{C}$ to $p_{\mathbb{C}}$ at $\lambda$ gives $p_{\mathbb{C}}(z) = (z - \lambda) h(z)$ for some $h \in \mathcal{P}(\mathbb{C})$ with $\deg h = n - 1$. Evaluating at $\overline{\lambda}$ gives $0 = p_{\mathbb{C}}(\overline{\lambda}) = (\overline{\lambda} - \lambda) h(\overline{\lambda})$; since $\overline{\lambda} - \lambda \neq 0$, $h(\overline{\lambda}) = 0$. Because $n - 1 \ge 1$, applying the [[Proof of the Factor Theorem|Factor Theorem]] to $h$ at $\overline{\lambda}$ gives $h(z) = (z - \overline{\lambda}) q(z)$ for some $q \in \mathcal{P}(\mathbb{C})$ with $\deg q = n - 2 \ge 0$. Defining $b := -2\operatorname{Re}(\lambda) \in \mathbb{R}$ and $c_0 := |\lambda|^2 \in \mathbb{R}$, items 1 and 3 of the [[Proof of Algebraic and Modulus Identities for Complex Conjugation|complex conjugation identities]] yield:
$$
\begin{gather}
(z - \lambda)(z - \overline{\lambda}) = z^2 - (\lambda + \overline{\lambda})z + \lambda\overline{\lambda} = z^2 + bz + c_0, \tag{1}
\end{gather}
$$
    whence $p_{\mathbb{C}}(z) = (z^2 + bz + c_0) q(z)$ for all $z \in \mathbb{C}$. Moreover, since $\operatorname{Im}(\lambda) \neq 0$:
$$
\begin{gather}
b^2 - 4c_0 = 4(\operatorname{Re}(\lambda))^2 - 4\big((\operatorname{Re}(\lambda))^2 + (\operatorname{Im}(\lambda))^2\big) = -4(\operatorname{Im}(\lambda))^2 < 0, \tag{2}
\end{gather}
$$
    so $b^2 < 4c_0$. By the [[Proof of Discriminant Criterion for Real Quadratic Factorization|discriminant criterion for real quadratic factorization]] (step 2), $x^2 + bx + c_0 > 0$ for every $x \in \mathbb{R}$. Consequently, for every $x \in \mathbb{R}$, $q(x) = \frac{p(x)}{x^2 + bx + c_0} \in \mathbb{R}$. Writing $q(z) = \sum_{j=0}^{n-2} d_j z^j$ ($d_j \in \mathbb{C}$) gives $\sum_{j=0}^{n-2} \operatorname{Im}(d_j) x^j = \operatorname{Im}(q(x)) = 0$ for all $x \in \mathbb{R}$, so [[Proof of Structure and Dimensionality of Polynomial Spaces|uniqueness of polynomial coefficients]] (Proposition 2) over $\mathbb{R}$ forces $\operatorname{Im}(d_j) = 0$, that is, $d_j \in \mathbb{R}$ for every $j$. Thus $q|_{\mathbb{R}} \in \mathcal{P}(\mathbb{R})$ has degree $n - 2$.
    - If $n = 2$, then $q(x) = c \in \mathbb{R} \setminus \{0\}$ is constant, giving $p(x) = c(x^2 + bx + c_0)$ ($m = 0$, $M = 1$).
    - If $n \ge 3$, applying the strong induction hypothesis to $q|_{\mathbb{R}}$ (of degree $n - 2 \ge 1$) and multiplying by $x^2 + bx + c_0$ produces the stated factorization of $p$ with $m + 2M = (n - 2) + 2 = n$.

---
### Uniqueness via Extension to $\mathcal{P}(\mathbb{C})$
Suppose $p \in \mathcal{P}(\mathbb{R})$ admits two real factorizations of the stated form:
$$
\begin{align}
p(x) &= c \prod_{j=1}^m (x - \lambda_j) \prod_{k=1}^M (x^2 + b_k x + c_k) \tag{3} \\[2mm]
     &= \tilde{c} \prod_{j=1}^{\tilde{m}} (x - \tilde{\lambda}_j) \prod_{k=1}^{\tilde{M}} (x^2 + \tilde{b}_k x + \tilde{c}_k) \qquad \forall x \in \mathbb{R}, \tag{4}
\end{align}
$$
where $c, \tilde{c} \in \mathbb{R} \setminus \{0\}$, $\lambda_j, \tilde{\lambda}_j \in \mathbb{R}$, $b_k^2 < 4c_k$, and $\tilde{b}_k^2 < 4\tilde{c}_k$.

For each $k \in \{1, \dots, M\}$, because $4c_k - b_k^2 > 0$, define the upper-half-plane complex number:
$$
\begin{gather}
\mu_k := -\frac{b_k}{2} + i\frac{\sqrt{4c_k - b_k^2}}{2} \in \mathbb{C}, \qquad \text{satisfying } \operatorname{Im}(\mu_k) > 0. \tag{5}
\end{gather}
$$
Direct verification using $\operatorname{Re}(\mu_k) = -\frac{b_k}{2}$ and $|\mu_k|^2 = \frac{b_k^2 + (4c_k - b_k^2)}{4} = c_k$ gives $(z - \mu_k)(z - \overline{\mu_k}) = z^2 + b_k z + c_k$ for all $z \in \mathbb{C}$. Define $\tilde{\mu}_k$ identically from $(\tilde{b}_k, \tilde{c}_k)$ for $1 \le k \le \tilde{M}$.

Replacing $x \in \mathbb{R}$ by $z \in \mathbb{C}$ in step 3 and step 4 defines two polynomials in $\mathcal{P}_n(\mathbb{C})$ that agree with $p_{\mathbb{C}}$ at every $x \in \mathbb{R}$ (in particular at $n + 1$ distinct points). By the [[Proof of Finite-Point Polynomial Identity Principle|finite-point polynomial identity principle]], both complex extensions equal $p_{\mathbb{C}}$ identically on $\mathbb{C}$:
$$
\begin{gather}
c \prod_{j=1}^m (z - \lambda_j) \prod_{k=1}^M (z - \mu_k)(z - \overline{\mu_k}) = \tilde{c} \prod_{j=1}^{\tilde{m}} (z - \tilde{\lambda}_j) \prod_{k=1}^{\tilde{M}} (z - \tilde{\mu}_k)(z - \overline{\tilde{\mu}_k}) \qquad \forall z \in \mathbb{C}. \tag{6}
\end{gather}
$$
By uniqueness in [[Proof of Unique Linear Factorization of Complex Polynomials|unique linear factorization of complex polynomials]] applied to step 6:
1. The leading constants coincide: $c = \tilde{c}$.
2. The complete list of $n$ complex roots on the left-hand side of step 6 is a permutation of the complete list of $n$ complex roots on the right-hand side.

Every entry in this common multiset of $n$ roots is classified uniquely by the sign of its imaginary part:
- **Real Roots ($\operatorname{Im}(z) = 0$):** Because $\operatorname{Im}(\mu_k) > 0$, $\operatorname{Im}(\overline{\mu_k}) < 0$, $\operatorname{Im}(\tilde{\mu}_k) > 0$, and $\operatorname{Im}(\overline{\tilde{\mu}_k}) < 0$, the only real entries on the left are $\lambda_1, \dots, \lambda_m$ and on the right are $\tilde{\lambda}_1, \dots, \tilde{\lambda}_{\tilde{m}}$. Permutation equality therefore forces $m = \tilde{m}$ and $(\tilde{\lambda}_1, \dots, \tilde{\lambda}_{\tilde{m}})$ to be a permutation of $(\lambda_1, \dots, \lambda_m)$.
- **Upper-Half-Plane Roots ($\operatorname{Im}(z) > 0$):** Similarly, the only entries with strictly positive imaginary part on the left are $\mu_1, \dots, \mu_M$ and on the right are $\tilde{\mu}_1, \dots, \tilde{\mu}_{\tilde{M}}$. Permutation equality forces $M = \tilde{M}$ and, after permuting indices, $\tilde{\mu}_k = \mu_k$ for all $k \in \{1, \dots, M\}$. Because $b_k = -2\operatorname{Re}(\mu_k)$ and $c_k = |\mu_k|^2$ are uniquely determined by $\mu_k$, it follows that $(\tilde{b}_k, \tilde{c}_k) = (b_k, c_k)$ for all $k \in \{1, \dots, M\}$ up to permutation.
$$\textbf{Q.E.D.}$$