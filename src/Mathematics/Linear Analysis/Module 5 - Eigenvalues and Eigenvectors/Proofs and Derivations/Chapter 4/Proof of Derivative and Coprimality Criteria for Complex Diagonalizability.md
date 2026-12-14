---
dg-publish: true
---
Let $V$ be a finite-dimensional nonzero complex vector space with $n := \dim V \ge 1$ and [[Proof of Uniqueness of Additive Identity and Inverses|additive identity]] $0_V \in V$, let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]] on $V$, and let $p := p_T \in \mathcal{P}(\mathbb{C})$ be the [[Proof of Existence, Uniqueness, and Degree Bound of the Minimal Polynomial|minimal polynomial]] of $T$ with [[Chapter 1 - Polynomials and Factorization|formal derivative]] $p' \in \mathcal{P}(\mathbb{C})$. Because $\dim V \ge 1$, $I_V \neq 0_{\mathcal{L}(V)}$ forces $m := \deg p \ge 1$. Taking $V = \mathbb{C}^2$ with $T(z_1, z_2) := (2z_1, 3z_2)$—where $p_T(z) = (z - 2)(z - 3) = z^2 - 5z + 6$ is diagonalizable with no squared linear factor, $p_T'(z) = 2z - 5$ shares no zeros with $p_T$, and $(-4)p_T(z) + (2z - 5)p_T'(z) = 1$ yields $\gcd(p_T, p_T') = 1$—supplies an explicit non-degenerate witness satisfying all four conditions simultaneously.

---
### Equivalence of (a) and (b)
By [[Proof of Unique Linear Factorization of Complex Polynomials|unique linear factorization of complex polynomials]], because $p \in \mathcal{P}(\mathbb{C})$ is monic of degree $m \ge 1$, $p$ admits a factorization unique up to permutation:
$$
\begin{gather}
p(z) = (z - \mu_1)(z - \mu_2)\cdots(z - \mu_m) \qquad (z \in \mathbb{C}) \tag{1}
\end{gather}
$$
for scalars $\mu_1, \dots, \mu_m \in \mathbb{C}$.

- If (a) holds, then by [[Proof of Minimal-Polynomial Characterization of Diagonalizability|the minimal-polynomial characterization of diagonalizability]], $p$ equals $(z - \lambda_1)\cdots(z - \lambda_r)$ for distinct scalars $\lambda_1, \dots, \lambda_r \in \mathbb{C}$. By [[Proof of Unique Linear Factorization of Complex Polynomials|uniqueness of linear factorization]], $\mu_1, \dots, \mu_m$ are pairwise distinct. If $(z - \lambda)^2$ divided $p(z)$ for some $\lambda \in \mathbb{C}$, writing $p(z) = (z - \lambda)^2 q(z)$ and factoring $q$ via [[Proof of Unique Linear Factorization of Complex Polynomials|unique linear factorization]] would produce two equal factors $(z - \lambda)$ in step 1, contradicting distinctness of $\mu_1, \dots, \mu_m$. Thus (b) holds.
- Conversely, if (b) holds, then no scalar $\lambda \in \mathbb{C}$ appears twice among $\mu_1, \dots, \mu_m$ in step 1 (otherwise $(z - \lambda)^2$ would divide $p(z)$). Hence $\mu_1, \dots, \mu_m$ are pairwise distinct, and [[Proof of Minimal-Polynomial Characterization of Diagonalizability|the minimal-polynomial characterization of diagonalizability]] proves that $T$ is diagonalizable, establishing (a).

---
### Equivalence of (b) and (c)
In step 1, the scalars $\mu_1, \dots, \mu_m$ are pairwise distinct if and only if $p$ has $m = \deg p$ distinct zeros in $\mathbb{C}$ (by [[Proof of Degree Upper Bound on Polynomial Zeros|the degree upper bound on polynomial zeros]] and [[Proof of the Factor Theorem|the Factor Theorem]], any zero of $p$ must appear among $\mu_1, \dots, \mu_m$). As shown above, distinctness of $\mu_1, \dots, \mu_m$ is equivalent to (b). By [[Proof of Derivative Criterion for Distinct Complex Zeros|the derivative criterion for distinct complex zeros]] (applicable since $m = \deg p \ge 1$), $p$ has $m$ distinct zeros in $\mathbb{C}$ if and only if $p$ and $p'$ have no zeros in common in $\mathbb{C}$. Thus (b) holds if and only if (c) holds.

---
### Equivalence of (c) and (d)
Recall that a monic polynomial $g \in \mathcal{P}(\mathbb{C})$ is a common divisor of $p$ and $p'$ if and only if $p = g f_1$ and $p' = g f_2$ for some $f_1, f_2 \in \mathcal{P}(\mathbb{C})$, and $\gcd(p, p')$ is the unique monic common divisor of $p$ and $p'$ of largest degree.

- **Implication (c) $\implies$ (d):** Assume $p$ and $p'$ have no zeros in common in $\mathbb{C}$.
  - If $m = 1$, then $p(z) = z - \mu_1$ and $p'(z) = 1_{\mathbb{C}}$ (by the [[Chapter 1 - Polynomials and Factorization|Formal Derivative of a Polynomial]]). Taking $r(z) := 0_{\mathbb{C}}$ and $s(z) := 1_{\mathbb{C}}$ satisfies $rp + sp' = 1_{\mathbb{C}}$. Moreover, any monic divisor $g$ of $p' = 1_{\mathbb{C}}$ satisfies $\deg g \le \deg 1_{\mathbb{C}} = 0$ by [[Proof of Degree Arithmetic and Integral-Domain Property of Polynomials|degree arithmetic for polynomials]], forcing $g = 1_{\mathbb{C}}$ and hence $\gcd(p, p') = 1_{\mathbb{C}}$.
  - If $m \ge 2$, then $\deg p = m \ge 1$ and $\deg p' = m - 1 \ge 1$ (since $p$ is monic, the coefficient of $z^{m-1}$ in $p'$ is $m \neq 0_{\mathbb{C}}$). Because $p$ and $p'$ are nonconstant complex polynomials with no zeros in common, [[Proof of Bezout's Identity for Coprime Complex Polynomials|Bézout's identity for coprime complex polynomials]] yields unique polynomials $r \in \mathcal{P}_{m-2}(\mathbb{C})$ and $s \in \mathcal{P}_{m-1}(\mathbb{C})$ satisfying:
$$
\begin{gather}
r(z) p(z) + s(z) p'(z) = 1_{\mathbb{C}} \qquad (z \in \mathbb{C}). \tag{2}
\end{gather}
$$
    Let $g \in \mathcal{P}(\mathbb{C})$ be any monic common divisor of $p$ and $p'$, so $p = g f_1$ and $p' = g f_2$ ($f_1, f_2 \in \mathcal{P}(\mathbb{C})$). Substituting into step 2 yields $g(r f_1 + s f_2) = 1_{\mathbb{C}}$. By [[Proof of Degree Arithmetic and Integral-Domain Property of Polynomials|degree arithmetic for polynomials]], $\deg g + \deg(r f_1 + s f_2) = \deg 1_{\mathbb{C}} = 0$, forcing $\deg g = 0$ and hence $g = 1_{\mathbb{C}}$ (as $g$ is monic). Since $1_{\mathbb{C}}$ divides both $p$ and $p'$, $\gcd(p, p') = 1_{\mathbb{C}}$ (and step 2 gives $rp + sp' = 1_{\mathbb{C}}$).

- **Implication (d) $\implies$ (c):** Assume $\gcd(p, p') = 1_{\mathbb{C}}$ (or equivalently, assume there exist $r, s \in \mathcal{P}(\mathbb{C})$ satisfying step 2). Suppose for contradiction that $p$ and $p'$ share a common zero $\lambda \in \mathbb{C}$, so $p(\lambda) = 0_{\mathbb{C}}$ and $p'(\lambda) = 0_{\mathbb{C}}$. By [[Proof of the Factor Theorem|the Factor Theorem]], $z - \lambda$ divides $p$; if $p' = 0_{\mathcal{P}(\mathbb{C})}$, then $z - \lambda$ divides $p' = (z - \lambda)\cdot 0_{\mathcal{P}(\mathbb{C})}$, and if $p' \neq 0_{\mathcal{P}(\mathbb{C})}$ (so $\deg p' \ge 1$ because $p'(\lambda) = 0_{\mathbb{C}}$), [[Proof of the Factor Theorem|the Factor Theorem]] also shows $z - \lambda$ divides $p'$. Hence $z - \lambda$ is a monic common divisor of $p$ and $p'$ of degree $1 > 0 = \deg 1_{\mathbb{C}}$, contradicting $\gcd(p, p') = 1_{\mathbb{C}}$ (and likewise evaluating step 2 at $\lambda$ yields $0_{\mathbb{C}} = 1_{\mathbb{C}}$, a contradiction). Thus $p$ and $p'$ have no zeros in common, establishing (c).

Combining $(a) \iff (b)$, $(b) \iff (c)$, and $(c) \iff (d)$ proves that all four conditions are equivalent.
$$\textbf{Q.E.D.}$$