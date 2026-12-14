---
dg-publish: true
---
Let $p, q \in \mathcal{P}(\mathbb{C})$ be nonconstant polynomials over $\mathbb{C}$ with [[Proof of Structure and Dimensionality of Polynomial Spaces|degrees]] $m := \deg p \ge 1$ and $n := \deg q \ge 1$ (see [[Chapter 1 - Span and Linear Independence|the span and linear independence chapter]]), and suppose $p$ and $q$ have no zeros in common in $\mathbb{C}$. Taking $p(z) := z^2 + 1$ ($m = 2$) and $q(z) := z - 2$ ($n = 1$)—which share no common zero and satisfy $\frac{1}{5} p(z) + \big(-\frac{1}{5}z - \frac{2}{5}\big) q(z) = 1$ with $\frac{1}{5} \in \mathcal{P}_0(\mathbb{C})$ and $-\frac{1}{5}z - \frac{2}{5} \in \mathcal{P}_1(\mathbb{C})$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Construction and Equidimensionality of the Multiplier Map $T$
Consider the [[Chapter 5 - Products and Quotients of Vector Spaces|product]] [[Proof of Vector Space Structure of the Product of Vector Spaces|vector space]] $\mathcal{P}_{n-1}(\mathbb{C}) \times \mathcal{P}_{m-1}(\mathbb{C})$ and the codomain $\mathcal{P}_{m+n-1}(\mathbb{C})$. Define $T : \mathcal{P}_{n-1}(\mathbb{C}) \times \mathcal{P}_{m-1}(\mathbb{C}) \to \mathcal{P}_{m+n-1}(\mathbb{C})$ by:
$$
\begin{gather}
T(r, s) := rp + sq \qquad \forall (r, s) \in \mathcal{P}_{n-1}(\mathbb{C}) \times \mathcal{P}_{m-1}(\mathbb{C}). \tag{1}
\end{gather}
$$
1. **Well-Definedness of $T$:** For any $r \in \mathcal{P}_{n-1}(\mathbb{C})$ and $s \in \mathcal{P}_{m-1}(\mathbb{C})$, the [[Proof of Degree Arithmetic and Integral-Domain Property of Polynomials|degree of a product]] gives $\deg(rp) = \deg r + m \le (n - 1) + m = m + n - 1$ and $\deg(sq) = \deg s + n \le (m - 1) + n = m + n - 1$. By the [[Proof of Degree Arithmetic and Integral-Domain Property of Polynomials|degree of a sum]], $\deg(rp + sq) \le m + n - 1$, placing $T(r, s) \in \mathcal{P}_{m+n-1}(\mathbb{C})$.
2. **Linearity of $T$:** For any $(r_1, s_1), (r_2, s_2) \in \mathcal{P}_{n-1}(\mathbb{C}) \times \mathcal{P}_{m-1}(\mathbb{C})$ and $\lambda \in \mathbb{C}$, distributivity in $\mathcal{P}(\mathbb{C})$ yields:
$$
\begin{align}
T\big((r_1, s_1) + (r_2, s_2)\big) &= (r_1 + r_2)p + (s_1 + s_2)q = (r_1 p + s_1 q) + (r_2 p + s_2 q) = T(r_1, s_1) + T(r_2, s_2), \tag{2} \\[2mm]
T\big(\lambda(r_1, s_1)\big) &= (\lambda r_1)p + (\lambda s_1)q = \lambda(r_1 p + s_1 q) = \lambda T(r_1, s_1), \tag{3}
\end{align}
$$
   establishing that $T$ is a [[Chapter 1 - Vector Space of Linear Maps|linear map]] in $\mathcal{L}\big(\mathcal{P}_{n-1}(\mathbb{C}) \times \mathcal{P}_{m-1}(\mathbb{C}), \mathcal{P}_{m+n-1}(\mathbb{C})\big)$.
3. **Equal Dimensions:** Because $\dim \mathcal{P}_k(\mathbb{C}) = k + 1$ for every integer $k \ge 0$ by [[Proof of Structure and Dimensionality of Polynomial Spaces|the dimension of polynomial spaces]] and [[Proof of Invariance of Basis Length|invariance of basis length]], the [[Proof of Dimension of a Product of Vector Spaces|dimension of a product space]] yields:
$$
\begin{gather}
\dim\big(\mathcal{P}_{n-1}(\mathbb{C}) \times \mathcal{P}_{m-1}(\mathbb{C})\big) = \dim \mathcal{P}_{n-1}(\mathbb{C}) + \dim \mathcal{P}_{m-1}(\mathbb{C}) = n + m = \dim \mathcal{P}_{m+n-1}(\mathbb{C}). \tag{4}
\end{gather}
$$

---
### Injectivity of $T$
Let $(r, s) \in \operatorname{null} T$, so $r \in \mathcal{P}_{n-1}(\mathbb{C})$, $s \in \mathcal{P}_{m-1}(\mathbb{C})$, and:
$$
\begin{gather}
rp + sq = 0_{\mathcal{P}(\mathbb{C})}. \tag{5}
\end{gather}
$$
Suppose for contradiction that $r \neq 0_{\mathcal{P}(\mathbb{C})}$. By [[Proof of Unique Linear Factorization of Complex Polynomials|unique linear factorization over $\mathbb{C}$]], $q$ factors over $\mathbb{C}$ as:
$$
\begin{gather}
q(z) = d \prod_{j=1}^n (z - \mu_j) \qquad \forall z \in \mathbb{C}, \tag{6}
\end{gather}
$$
for some $d \in \mathbb{C} \setminus \{0\}$ and $\mu_1, \dots, \mu_n \in \mathbb{C}$. It is proved by [[Proof that Induction Works|mathematical induction]] on $k \in \{0, 1, \dots, n\}$ that there exists $h_k \in \mathcal{P}(\mathbb{C}) \setminus \{0_{\mathcal{P}(\mathbb{C})}\}$ such that $r(z) = h_k(z)\prod_{j=1}^k (z - \mu_j)$ for all $z \in \mathbb{C}$ (with empty product $1$ at $k = 0$):
- **Base Case ($k = 0$):** Set $h_0 := r \neq 0_{\mathcal{P}(\mathbb{C})}$.
- **Inductive Step ($1 \le k \le n$):** Assume $r(z) = h_{k-1}(z)\prod_{j=1}^{k-1}(z - \mu_j)$ with $h_{k-1} \in \mathcal{P}(\mathbb{C}) \setminus \{0_{\mathcal{P}(\mathbb{C})}\}$. Substituting into step 5 and using step 6 gives:
$$
\begin{gather}
\left(h_{k-1}(z) p(z) + d s(z) \prod_{j=k}^n (z - \mu_j)\right) \prod_{j=1}^{k-1} (z - \mu_j) = 0 \qquad \forall z \in \mathbb{C}. \tag{7}
\end{gather}
$$
  Because $\prod_{j=1}^{k-1} (z - \mu_j)$ is nonzero in $\mathcal{P}(\mathbb{C})$ (of degree $k - 1 \ge 0$), the [[Proof of Degree Arithmetic and Integral-Domain Property of Polynomials|integral-domain property of polynomials]] applied to step 7 forces:
$$
\begin{gather}
h_{k-1}(z) p(z) = -d s(z) \prod_{j=k}^n (z - \mu_j) \qquad \forall z \in \mathbb{C}. \tag{8}
\end{gather}
$$
  Evaluating step 8 at $z = \mu_k$ yields $h_{k-1}(\mu_k) p(\mu_k) = 0$. Because $q(\mu_k) = 0$ and $p, q$ share no common zero, $p(\mu_k) \neq 0$, whence $h_{k-1}(\mu_k) = 0$. Since $h_{k-1} \neq 0_{\mathcal{P}(\mathbb{C})}$ vanishes at $\mu_k$, $\deg h_{k-1}$ cannot be $0$ and therefore satisfies $\deg h_{k-1} \ge 1$. Applying [[Proof of the Factor Theorem|the Factor Theorem]] to $h_{k-1}$ at $\mu_k$ produces $h_k \in \mathcal{P}(\mathbb{C})$ (necessarily nonzero because $h_{k-1} \neq 0_{\mathcal{P}(\mathbb{C})}$) such that $h_{k-1}(z) = (z - \mu_k) h_k(z)$, completing the induction.

At $k = n$, $r(z) = h_n(z)\prod_{j=1}^n (z - \mu_j)$ with $h_n \neq 0_{\mathcal{P}(\mathbb{C})}$. By the [[Proof of Degree Arithmetic and Integral-Domain Property of Polynomials|degree of a product]], $\deg r = \deg h_n + n \ge n$, contradicting $r \in \mathcal{P}_{n-1}(\mathbb{C})$.

Therefore $r = 0_{\mathcal{P}(\mathbb{C})}$. Substituting $r = 0_{\mathcal{P}(\mathbb{C})}$ into step 5 yields $sq = 0_{\mathcal{P}(\mathbb{C})}$; because $q \neq 0_{\mathcal{P}(\mathbb{C})}$, the [[Proof of Degree Arithmetic and Integral-Domain Property of Polynomials|integral-domain property of polynomials]] forces $s = 0_{\mathcal{P}(\mathbb{C})}$. Hence $\operatorname{null} T = \{(0_{\mathcal{P}_{n-1}(\mathbb{C})}, 0_{\mathcal{P}_{m-1}(\mathbb{C})})\}$, so $T$ is injective by the [[Proof of Null-Space Criterion for Injectivity|null-space criterion for injectivity]].

---
### Surjectivity and Unique Existence of Bézout Multipliers
Because $T \in \mathcal{L}\big(\mathcal{P}_{n-1}(\mathbb{C}) \times \mathcal{P}_{m-1}(\mathbb{C}), \mathcal{P}_{m+n-1}(\mathbb{C})\big)$ is injective between finite-dimensional spaces of equal dimension (step 4), the [[Proof of Equivalence of Invertibility Injectivity and Surjectivity on Equidimensional Spaces|equivalence of injectivity and invertibility on equidimensional spaces]] implies that $T$ is invertible (bijective). Because $m + n - 1 \ge 1 + 1 - 1 = 1 > 0$, the constant polynomial $1 \in \mathcal{P}_0(\mathbb{C}) \subseteq \mathcal{P}_{m+n-1}(\mathbb{C})$ lies in the codomain of $T$. By bijectivity of $T$, there exists a unique pair $(r, s) \in \mathcal{P}_{n-1}(\mathbb{C}) \times \mathcal{P}_{m-1}(\mathbb{C})$ satisfying $T(r, s) = rp + sq = 1$.
$$\textbf{Q.E.D.}$$