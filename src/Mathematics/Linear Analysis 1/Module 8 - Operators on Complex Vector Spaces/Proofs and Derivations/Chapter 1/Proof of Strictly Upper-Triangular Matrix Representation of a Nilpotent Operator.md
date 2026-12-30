---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional nonzero vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|additive identity]] $0_V \in V$ and [[Chapter 3 - Dimension|dimension]] $n := \dim V \ge 1$, and let $N \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]] on $V$. Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $N(x_1, x_2) := (x_2, 0_{\mathbb{F}})$ and standard basis $(e_1, e_2)$ supplies an explicit non-degenerate witness satisfying all three conditions simultaneously: $N \neq 0_{\mathcal{L}(V)}$ yet $N^2(x_1, x_2) = N(x_2, 0_{\mathbb{F}}) = (0_{\mathbb{F}}, 0_{\mathbb{F}})$, so $N$ is nilpotent; the matrix $\mathcal{M}\big(N, (e_1, e_2)\big) = \begin{pmatrix} 0_{\mathbb{F}} & 1_{\mathbb{F}} \\ 0_{\mathbb{F}} & 0_{\mathbb{F}} \end{pmatrix}$ is strictly upper triangular; and $N e_1 = 0_V$ while $N e_2 = e_1 \in \operatorname{span}(e_1)$.

---
### Implication (a) $\implies$ (b)
Assume $N$ is nilpotent. By the [[Proof of Dimension Bound on Nilpotency Index|dimension bound on nilpotency index]], $N^n = 0_{\mathcal{L}(V)}$, so the monic polynomial $q(z) := z^n \in \mathcal{P}(\mathbb{F})$ annihilates $N$. By the [[Proof of Existence, Uniqueness, and Degree Bound of the Minimal Polynomial|existence, uniqueness, and degree bound of the minimal polynomial]], $N$ has a unique monic minimal polynomial $p_N \in \mathcal{P}(\mathbb{F})$ with $0 \le \deg p_N \le n$; moreover, because $V \neq \{0_V\}$, $I_V \neq 0_{\mathcal{L}(V)}$, so $1_{\mathbb{F}}(N) = I_V \neq 0_{\mathcal{L}(V)}$ forces $k := \deg p_N \in \{1, \dots, n\}$. By the [[Proof of Divisibility Characterization of Annihilating Polynomials|divisibility characterization of annihilating polynomials]], $p_N$ divides $q(z) = z^n$ in $\mathcal{P}(\mathbb{F})$, so there exists $s \in \mathcal{P}(\mathbb{F})$ such that:
$$
\begin{gather}
z^n = s(z)\, p_N(z) \qquad \text{for all } z \in \mathbb{F}. \tag{1}
\end{gather}
Because $z^n$ and $p_N$ are monic (in particular nonzero), [[Proof of Degree Arithmetic and Integral-Domain Property of Polynomials|degree arithmetic and leading-coefficient comparison]] applied to step 1 show that $s$ is also monic with $\deg s = n - k$. If $\deg s = 0$, then $s = 1_{\mathbb{F}}$ and step 1 immediately gives $p_N(z) = z^n$ (with $k = n$). If $\deg s \ge 1$, then both $p_N$ and $s$ are nonconstant monic polynomials:

- When $\mathbb{F} = \mathbb{C}$, [[Proof of Unique Linear Factorization of Complex Polynomials|unique linear factorization of complex polynomials]] factors $p_N$ and $s$ into monic linear factors. Multiplying those factorizations yields a monic linear factorization of $z^n = z \cdots z$, so by uniqueness every linear factor of $p_N$ equals $z$.
- When $\mathbb{F} = \mathbb{R}$, [[Proof of Unique Irreducible Factorization of Polynomials over R|unique irreducible factorization over R]] factors $p_N$ and $s$ into monic degree-$1$ factors and monic irreducible quadratic factors over $\mathbb{R}$. Multiplying those factorizations yields a monic irreducible factorization of $z^n = z \cdots z$ over $\mathbb{R}$; by uniqueness, $z^n$ has no irreducible quadratic factors and no linear factor other than $z$, so neither can $p_N$.

In every case, the monic minimal polynomial $p_N$ equals:
$$
\begin{gather}
p_N(z) = z^k = \underbrace{(z - 0_{\mathbb{F}})(z - 0_{\mathbb{F}}) \cdots (z - 0_{\mathbb{F}})}_{k \text{ factors}}, \tag{2}
\end{gather}
$$
with $k \in \{1, \dots, n\}$.

Because step 2 shows that $p_N$ splits completely into linear factors over $\mathbb{F}$, the [[Proof of Minimal-Polynomial Splitting Criterion for Upper-Triangularizability|minimal-polynomial splitting criterion for upper-triangularizability]] guarantees the existence of a basis $v_1, \dots, v_n$ of $V$ with respect to which the matrix $A := \mathcal{M}\big(N, (v_1, \dots, v_n)\big) \in \mathbb{F}^{n, n}$ is upper triangular, so $A_{j, r} = 0_{\mathbb{F}}$ whenever $1 \le r < j \le n$. By the [[Proof of Determination of Eigenvalues from an Upper-Triangular Matrix|determination of eigenvalues from an upper-triangular matrix]], $\sigma(N) = \{A_{1, 1}, \dots, A_{n, n}\}$. On the other hand, by part (a) of the [[Proof of Identification of Eigenvalues with Zeros of the Minimal Polynomial|identification of eigenvalues with zeros of the minimal polynomial]], step 2, and the zero-product property of $\mathbb{F}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]) with $k \ge 1$:
$$
\begin{gather}
\sigma(N) = \{\lambda \in \mathbb{F} : p_N(\lambda) = 0_{\mathbb{F}}\} = \{\lambda \in \mathbb{F} : \lambda^k = 0_{\mathbb{F}}\} = \{0_{\mathbb{F}}\}. \tag{3}
\end{gather}
$$
Step 3 forces $A_{r, r} \in \{0_{\mathbb{F}}\}$, hence $A_{r, r} = 0_{\mathbb{F}}$, for every $r \in \{1, \dots, n\}$. Together with $A_{j, r} = 0_{\mathbb{F}}$ for $1 \le r < j \le n$, this gives $A_{j, r} = 0_{\mathbb{F}}$ whenever $1 \le r \le j \le n$, proving that $\mathcal{M}\big(N, (v_1, \dots, v_n)\big)$ is strictly upper triangular.

---
### Implication (b) $\implies$ (c)
Assume there exists a [[Chapter 2 - Bases|basis]] $v_1, \dots, v_n$ of $V$ with respect to which $A := \mathcal{M}\big(N, (v_1, \dots, v_n)\big) \in \mathbb{F}^{n, n}$ is strictly upper triangular, so $A_{j, k} = 0_{\mathbb{F}}$ whenever $1 \le k \le j \le n$. By the definition of the [[Chapter 3 - Upper-Triangular Matrices|matrix of a linear operator]], each $k \in \{1, \dots, n\}$ satisfies:
$$
\begin{gather}
N v_k = \sum_{j=1}^n A_{j, k} v_j. \tag{4}
\end{gather}
$$
For $k = 1$, every index $j \in \{1, \dots, n\}$ satisfies $1 = k \le j \le n$, so $A_{j, 1} = 0_{\mathbb{F}}$ and step 4 reduces to $N v_1 = \sum_{j=1}^n 0_{\mathbb{F}} v_j = 0_V$. For each $k \in \{2, \dots, n\}$ (vacuous when $n = 1$), every index $j \in \{k, \dots, n\}$ satisfies $1 \le k \le j \le n$, so $A_{j, k} = 0_{\mathbb{F}}$ and step 4 reduces to:
$$
\begin{gather}
N v_k = \sum_{j=1}^{k-1} A_{j, k} v_j \in \operatorname{span}(v_1, \dots, v_{k-1}). \tag{5}
\end{gather}
$$
Thus $N v_1 = 0_V$ and step 5 holds for all $k \in \{2, \dots, n\}$, establishing (c).

---
### Implication (c) $\implies$ (a)
Assume there exists a [[Chapter 2 - Bases|basis]] $v_1, \dots, v_n$ of $V$ such that $N v_1 = 0_V$ and $N v_k \in \operatorname{span}(v_1, \dots, v_{k-1})$ for all $k \in \{2, \dots, n\}$. Prove by induction on $k \in \{1, \dots, n\}$ that $N^k v_j = 0_V$ for every $j \in \{1, \dots, k\}$.

- *Base Case ($k = 1$):* The sole index $j = 1$ satisfies $N^1 v_1 = N v_1 = 0_V$ by hypothesis.
- *Inductive Step:* Fix $k \in \{1, \dots, n - 1\}$ (when $n \ge 2$) and assume $N^k v_i = 0_V$ for all $i \in \{1, \dots, k\}$. Let $j \in \{1, \dots, k + 1\}$. By the [[Proof of Exponent Laws for Linear Operators|exponent laws for linear operators]], $N^{k+1} = N N^k = N^k N$ and $N^k \in \mathcal{L}(V)$.
  - If $j \le k$, then the inductive hypothesis and [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]] yield $N^{k+1} v_j = N(N^k v_j) = N(0_V) = 0_V$.
  - If $j = k + 1$, then $k + 1 \ge 2$, so by hypothesis $N v_{k+1} \in \operatorname{span}(v_1, \dots, v_k)$ ([[Chapter 1 - Span and Linear Independence]]); hence there exist scalars $c_1, \dots, c_k \in \mathbb{F}$ such that $N v_{k+1} = \sum_{i=1}^k c_i v_i$. By [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|linearity]] of $N^k$ and the inductive hypothesis:
$$
\begin{gather}
N^{k+1} v_{k+1} = N^k(N v_{k+1}) = N^k\!\left(\sum_{i=1}^k c_i v_i\right) = \sum_{i=1}^k c_i (N^k v_i) = \sum_{i=1}^k c_i 0_V = 0_V. \tag{6}
\end{gather}
$$
  Thus $N^{k+1} v_j = 0_V$ for all $j \in \{1, \dots, k + 1\}$, closing the induction.

Setting $k = n$ yields $N^n v_j = 0_V$ for every $j \in \{1, \dots, n\}$. For an arbitrary vector $v \in V$, expanding $v = \sum_{j=1}^n a_j v_j$ ($a_j \in \mathbb{F}$) in the basis $v_1, \dots, v_n$ and applying [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|linearity]] of $N^n$ gives $N^n v = \sum_{j=1}^n a_j (N^n v_j) = \sum_{j=1}^n a_j 0_V = 0_V$. Therefore $N^n = 0_{\mathcal{L}(V)}$. Because $n \ge 1$, $N$ is nilpotent.

Combining (a) $\implies$ (b) $\implies$ (c) $\implies$ (a) establishes the equivalence of all three conditions.
$$\textbf{Q.E.D.}$$