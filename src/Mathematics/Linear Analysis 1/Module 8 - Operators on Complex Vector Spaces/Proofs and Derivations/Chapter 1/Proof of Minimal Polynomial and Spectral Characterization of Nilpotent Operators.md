---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]) with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional nonzero vector space over $\mathbb{F}$ with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and dimension $n := \dim V \ge 1$ ([[Chapter 3 - Dimension]]), and let $N \in \mathcal{L}(V)$ be a linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]). Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $N(x_1, x_2) := (x_2, 0_{\mathbb{F}})$—where $N \neq 0_{\mathcal{L}(V)}$ and $N^2 = 0_{\mathcal{L}(V)}$ (index of nilpotency $m = 2$), $p_N(z) = z^2$, and $\sigma(N) = \{0_{\mathbb{C}}\}$ when $\mathbb{F} = \mathbb{C}$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
# Proposition 1
By [[Proof of Existence, Uniqueness, and Degree Bound of the Minimal Polynomial|existence, uniqueness, and degree bound of the minimal polynomial]], the minimal polynomial $p_N \in \mathcal{P}(\mathbb{F})$ exists uniquely, is monic, and satisfies $\deg p_N \le n$. Moreover, because $\dim V \ge 1$, there exists a nonzero vector $v \in V \setminus \{0_V\}$, so $1_{\mathbb{F}}(N)v = I_V v = v \neq 0_V$ shows $1_{\mathbb{F}}(N) \neq 0_{\mathcal{L}(V)}$. Thus the constant monic polynomial $1_{\mathbb{F}}$ cannot annihilate $N$, forcing $1 \le \deg p_N \le n$.

First, suppose $N$ is nilpotent with index of nilpotency $m \ge 1$, so $N^m = 0_{\mathcal{L}(V)}$ and $N^j \neq 0_{\mathcal{L}(V)}$ for every integer $1 \le j < m$. (By [[Proof of Dimension Bound on Nilpotency Index|the dimension bound on the nilpotency index]], $1 \le m \le n$.) Because the monic polynomial $q(z) := z^m \in \mathcal{P}(\mathbb{F})$ satisfies $q(N) = N^m = 0_{\mathcal{L}(V)}$, [[Proof of Divisibility Characterization of Annihilating Polynomials|the divisibility characterization of annihilating polynomials]] yields a polynomial $s \in \mathcal{P}(\mathbb{F})$ such that:
$$
\begin{gather}
z^m = p_N(z) s(z). \tag{1}
\end{gather}
$$
Because $z^m \neq 0_{\mathcal{P}(\mathbb{F})}$, neither $p_N$ nor $s$ is the zero polynomial. Set $k := \deg p_N \in \{1, \dots, n\}$ and $d := \deg s \ge 0$. Applying [[Proof of Degree Arithmetic and Integral-Domain Property of Polynomials|degree arithmetic for polynomials]] to step 1 gives $k + d = m$, and in particular $k \le m$. Let $j \in \{0, \dots, k\}$ and $\ell \in \{0, \dots, d\}$ denote the smallest indices of nonzero coefficients of $p_N$ and $s$, respectively, so that:
$$
\begin{gather}
p_N(z) = \sum_{r=j}^{k} a_r z^r \qquad \text{and} \qquad s(z) = \sum_{t=\ell}^{d} b_t z^t, \tag{2}
\end{gather}
$$
with $a_j \neq 0_{\mathbb{F}}$ and $b_\ell \neq 0_{\mathbb{F}}$. Expanding the product in step 1 via step 2, every term has degree $r + t \ge j + \ell$, with equality only for $(r, t) = (j, \ell)$, so the coefficient of $z^{j+\ell}$ in $p_N(z)s(z)$ is $a_j b_\ell$. Because $\mathbb{F}$ is a field (no zero divisors), $a_j b_\ell \neq 0_{\mathbb{F}}$. Comparing coefficients with $z^m$ via [[Proof of Structure and Dimensionality of Polynomial Spaces|uniqueness of polynomial coefficients]] therefore forces $j + \ell = m = k + d$. Because $j \le k$ and $\ell \le d$, this equality yields $j = k$ (and $\ell = d$). Because $p_N$ is monic ($a_k = 1_{\mathbb{F}}$), step 2 reduces to $p_N(z) = z^k$. Finally, $N^k = p_N(N) = 0_{\mathcal{L}(V)}$ implies $m \le k$ by the minimality of the index of nilpotency $m$; combined with $k \le m$, this forces $k = m$, and hence $p_N(z) = z^m$.

Conversely, suppose $p_N(z) = z^m$ for some integer $m \ge 1$ (so $m = \deg p_N \le n$). By the defining annihilating property of the minimal polynomial ([[Chapter 2 - The Minimal Polynomial]]), $N^m = p_N(N) = 0_{\mathcal{L}(V)}$, so $N$ is nilpotent. Moreover, for every integer $j$ satisfying $1 \le j < m$, the monic polynomial $z^j \in \mathcal{P}(\mathbb{F})$ has degree $j < m = \deg p_N$; by the minimality of $\deg p_N$ among monic polynomials annihilating $N$, it follows that $N^j \neq 0_{\mathcal{L}(V)}$. Therefore $m$ is the smallest positive integer such that $N^m = 0_{\mathcal{L}(V)}$, establishing that $N$ has index of nilpotency $m$.

---
# Proposition 2
Assume $\mathbb{F} = \mathbb{C}$. First, suppose $N$ is nilpotent with index of nilpotency $m \ge 1$. By Proposition 1, $p_N(z) = z^m$. Applying part (a) of [[Proof of Identification of Eigenvalues with Zeros of the Minimal Polynomial|the identification of eigenvalues with zeros of the minimal polynomial]] yields:
$$
\begin{gather}
\sigma(N) = \{\lambda \in \mathbb{C} : p_N(\lambda) = 0_{\mathbb{C}}\} = \{\lambda \in \mathbb{C} : \lambda^m = 0_{\mathbb{C}}\} = \{0_{\mathbb{C}}\}, \tag{3}
\end{gather}
$$
where the last equality holds because $m \ge 1$ and $\mathbb{C}$ is a field (so $\lambda^m = 0_{\mathbb{C}}$ if and only if $\lambda = 0_{\mathbb{C}}$).

Conversely, suppose $\sigma(N) = \{0_{\mathbb{C}}\}$. As established in Proposition 1, $p_N \in \mathcal{P}(\mathbb{C})$ is monic with $m := \deg p_N \in \{1, \dots, n\}$. By [[Proof of Unique Linear Factorization of Complex Polynomials|unique linear factorization of complex polynomials]], there exist scalars $\lambda_1, \dots, \lambda_m \in \mathbb{C}$ such that:
$$
\begin{gather}
p_N(z) = \prod_{j=1}^m (z - \lambda_j). \tag{4}
\end{gather}
$$
For every $j \in \{1, \dots, m\}$, step 4 gives $p_N(\lambda_j) = 0_{\mathbb{C}}$, so part (a) of [[Proof of Identification of Eigenvalues with Zeros of the Minimal Polynomial|the identification of eigenvalues with zeros of the minimal polynomial]] gives $\lambda_j \in \sigma(N) = \{0_{\mathbb{C}}\}$, forcing $\lambda_j = 0_{\mathbb{C}}$. Substituting $\lambda_1 = \cdots = \lambda_m = 0_{\mathbb{C}}$ into step 4 yields $p_N(z) = z^m$ with $m \ge 1$. By Proposition 1, $N$ is nilpotent (with index of nilpotency $m$).
$$\textbf{Q.E.D.}$$