---
dg-publish: true
---
Let $V$ be a finite-dimensional nonzero vector space over $\mathbb{C}$ with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and dimension $n := \dim V \ge 1$ ([[Chapter 3 - Dimension]]), and let $N \in \mathcal{L}(V)$ be a complex-linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]). Taking $V = \mathbb{C}^2$ over $\mathbb{C}$ ([[Proof of Algebraic Properties of Fn]]) with $N(z_1, z_2) := (z_2, 0_{\mathbb{C}})$—where $N^2 = 0_{\mathcal{L}(V)}$, $p_N(z) = z^2$, and $\sigma(N) = \{0_{\mathbb{C}}\}$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Equivalence of Nilpotency and Minimal Polynomial Form
First, suppose $N$ is nilpotent. By [[Proof of Dimension Bound on Nilpotency Index]], $N^n = 0_{\mathcal{L}(V)}$, so the monic polynomial $q(z) := z^n \in \mathcal{P}(\mathbb{C})$ satisfies $q(N) = 0_{\mathcal{L}(V)}$. Because $V \neq \{0_V\}$, [[Proof of Existence, Uniqueness, and Degree Bound of the Minimal Polynomial]] guarantees that the minimal polynomial $p_N \in \mathcal{P}(\mathbb{C})$ exists uniquely, is monic, and satisfies $1 \le \deg p_N \le n$. By [[Proof of Divisibility Characterization of Annihilating Polynomials]], $p_N$ divides $q(z) = z^n$ in $\mathcal{P}(\mathbb{C})$, so there exists $s \in \mathcal{P}(\mathbb{C})$ such that:
$$
\begin{gather}
z^n = p_N(z) s(z). \tag{1}
\end{gather}
$$
Because $p_N$ is monic of degree $k := \deg p_N \in \{1, \dots, n\}$ and $\mathcal{P}(\mathbb{C})$ has unique factorization into monic linear factors ([[Proof of Unique Linear Factorization of Complex Polynomials]]), every linear factor of $p_N$ must divide $z^n$ and therefore equals $z$. Hence $p_N(z) = z^k$ for some integer $k \in \{1, \dots, n\}$.

Conversely, if $p_N(z) = z^k$ for some integer $k \in \{1, \dots, n\}$, then $N^k = p_N(N) = 0_{\mathcal{L}(V)}$ by the defining annihilating property of the minimal polynomial ([[Chapter 2 - The Minimal Polynomial]]), so $N$ is nilpotent.

---
### Equivalence with $\sigma(N) = \{0_{\mathbb{C}}\}$
Suppose $p_N(z) = z^k$ for some integer $k \in \{1, \dots, n\}$. By [[Proof of Identification of Eigenvalues with Zeros of the Minimal Polynomial]], the eigenvalues of $N$ are precisely the zeros of $p_N$:
$$
\begin{gather}
\sigma(N) = \{\lambda \in \mathbb{C} : p_N(\lambda) = 0_{\mathbb{C}}\} = \{\lambda \in \mathbb{C} : \lambda^k = 0_{\mathbb{C}}\} = \{0_{\mathbb{C}}\}. \tag{2}
\end{gather}
$$

Conversely, suppose $\sigma(N) = \{0_{\mathbb{C}}\}$. Because $V \neq \{0_V\}$, [[Proof of Existence, Uniqueness, and Degree Bound of the Minimal Polynomial]] yields $k := \deg p_N \in \{1, \dots, n\}$. By [[Proof of Unique Linear Factorization of Complex Polynomials]], the monic polynomial $p_N \in \mathcal{P}(\mathbb{C})$ factors as:
$$
\begin{gather}
p_N(z) = \prod_{j=1}^k (z - \lambda_j) \tag{3}
\end{gather}
$$
for scalars $\lambda_1, \dots, \lambda_k \in \mathbb{C}$. For every $j \in \{1, \dots, k\}$, $p_N(\lambda_j) = 0_{\mathbb{C}}$, so [[Proof of Identification of Eigenvalues with Zeros of the Minimal Polynomial]] gives $\lambda_j \in \sigma(N) = \{0_{\mathbb{C}}\}$, forcing $\lambda_j = 0_{\mathbb{C}}$. Substituting $\lambda_1 = \cdots = \lambda_k = 0_{\mathbb{C}}$ into step 3 yields $p_N(z) = z^k$ with $1 \le k \le n$.
$$\textbf{Q.E.D.}$$