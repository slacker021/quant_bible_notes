---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be a finite-dimensional nonzero vector space over $\mathbb{F}$ with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and dimension $n := \dim V \ge 1$ ([[Chapter 3 - Dimension]]), and let $N \in \mathcal{L}(V)$ be a nilpotent operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]). Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $N(x_1, x_2) := (x_2, 0_{\mathbb{F}})$ and standard basis $(e_1, e_2)$—where $\mathcal{M}(N, (e_1, e_2)) = \begin{pmatrix} 0_{\mathbb{F}} & 1_{\mathbb{F}} \\ 0_{\mathbb{F}} & 0_{\mathbb{F}} \end{pmatrix}$ is strictly upper-triangular—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Step 1 (Minimal Polynomial Splitting over $\mathbb{F}$)
Because $N$ is nilpotent, [[Proof of Dimension Bound on Nilpotency Index]] guarantees $N^n = 0_{\mathcal{L}(V)}$, so the polynomial $q(z) := z^n \in \mathcal{P}(\mathbb{F})$ annihilates $N$. Because $V \neq \{0_V\}$, [[Proof of Existence, Uniqueness, and Degree Bound of the Minimal Polynomial]] yields the unique monic minimal polynomial $p_N \in \mathcal{P}(\mathbb{F})$ with $1 \le \deg p_N \le n$, and [[Proof of Divisibility Characterization of Annihilating Polynomials]] ensures that $p_N$ divides $z^n$ in $\mathcal{P}(\mathbb{F})$.

Because every nonconstant divisor of $z^n$ in $\mathcal{P}(\mathbb{F})$ has $0_{\mathbb{F}}$ as its sole root (if $\lambda \in \mathbb{F}$ satisfies $p_N(\lambda) = 0_{\mathbb{F}}$, then $\lambda^n = 0_{\mathbb{F}}$, forcing $\lambda = 0_{\mathbb{F}}$) and $\mathcal{P}(\mathbb{F})$ is a unique factorization domain ([[Chapter 1 - Polynomials and Factorization]]), the monic polynomial $p_N$ equals $z^k$ for some integer $k \in \{1, \dots, n\}$. In particular, $p_N$ factors completely into linear factors over $\mathbb{F}$:
$$
\begin{gather}
p_N(z) = \underbrace{z \cdot z \cdots z}_{k \text{ factors}}. \tag{1}
\end{gather}
$$

---
### Step 2 (Upper-Triangularization and Vanishing of Diagonal Entries)
Because $p_N$ splits into linear factors over $\mathbb{F}$ by step 1, [[Proof of Minimal-Polynomial Splitting Criterion for Upper-Triangularizability]] guarantees the existence of a basis $(v_1, \dots, v_n)$ of $V$ with respect to which the matrix $\mathcal{M}(N, (v_1, \dots, v_n))$ is upper-triangular.

By [[Proof of Determination of Eigenvalues from an Upper-Triangular Matrix]], the eigenvalues $\sigma(N)$ are precisely the diagonal entries of $\mathcal{M}(N, (v_1, \dots, v_n))$. On the other hand, by [[Proof of Identification of Eigenvalues with Zeros of the Minimal Polynomial]] and step 1:
$$
\begin{gather}
\sigma(N) = \{\lambda \in \mathbb{F} : p_N(\lambda) = 0_{\mathbb{F}}\} = \{\lambda \in \mathbb{F} : \lambda^k = 0_{\mathbb{F}}\} = \{0_{\mathbb{F}}\}. \tag{2}
\end{gather}
$$
Consequently, every diagonal entry of the upper-triangular matrix $\mathcal{M}(N, (v_1, \dots, v_n))$ equals $0_{\mathbb{F}}$. Thus $\mathcal{M}(N, (v_1, \dots, v_n))$ is strictly upper-triangular.
$$\textbf{Q.E.D.}$$