---
dg-publish: true
---
Let $V$ be a finite-dimensional nonzero vector space over $\mathbb{C}$ with [[Proof of Uniqueness of Additive Identity and Inverses|additive identity]] $0_V \in V$ and [[Chapter 3 - Dimension|dimension]] $n := \dim V \ge 1$, and let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|complex-linear operator]] on $V$. Taking $V = \mathbb{C}$ over [[Proof of Algebraic Properties of Fn|$\mathbb{C}$]] with $T(z) := z$—where $\dim_{\mathbb{C}} \mathbb{C} = 1 \ge 1$ and $1_{\mathbb{C}} \in \sigma(T)$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Step 1 (Construct a Minimal-Degree Annihilating Polynomial for a Nonzero Vector)
Because $\dim V = n \ge 1$, $V \neq \{0_V\}$ by [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|the existence of a basis]], so there exists a nonzero vector $v \in V \setminus \{0_V\}$. Consider the list of $n + 1$ vectors in $V$:
$$
\begin{gather}
v,\; Tv,\; T^2 v,\; \dots,\; T^n v. \tag{1}
\end{gather}
$$
Because the list in step 1 has length $n + 1 > n = \dim V$, the [[Chapter 1 - Span and Linear Independence|Length of a Linearly Independent List Bounds the Length of a Spanning List]] result (together with [[Proof of Invariance of Basis Length|the invariance of basis length]]) forces the list in step 1 to be linearly dependent. Thus there exist scalars $a_0, a_1, \dots, a_n \in \mathbb{C}$, not all equal to $0_{\mathbb{C}}$, such that:
$$
\begin{gather}
a_0 v + a_1 Tv + a_2 T^2 v + \cdots + a_n T^n v = 0_V. \tag{2}
\end{gather}
Define $q \in \mathcal{P}(\mathbb{C})$ by $q(z) := \sum_{k=0}^n a_k z^k$, so step 2 reads [[Chapter 1 - Invariant Subspaces|$q(T)v = 0_V$]]. If $a_1 = a_2 = \cdots = a_n = 0_{\mathbb{C}}$, then step 2 reduces to $a_0 v = 0_V$; because $v \neq 0_V$, [[Proof of Elementary Arithmetic Properties of Vector Spaces|elementary arithmetic properties of vector spaces]] would force $a_0 = 0_{\mathbb{C}}$, contradicting that not all coefficients $a_0, \dots, a_n$ are $0_{\mathbb{C}}$. Hence at least one $a_k$ with $k \ge 1$ is nonzero, so $\deg q \ge 1$.

Consequently, the set $\mathcal{S} := \{r \in \mathcal{P}(\mathbb{C}) : \deg r \ge 1 \text{ and } r(T)v = 0_V\}$ is nonempty (since $q \in \mathcal{S}$). By the well-ordering property of the positive integers, there exists a polynomial $p \in \mathcal{S}$ of smallest degree $m := \deg p \ge 1$, satisfying:
$$
\begin{gather}
p(T)v = 0_V \qquad \text{and} \qquad m = \deg p \ge 1. \tag{3}
\end{gather}

---
### Step 2 (Factor Out a Complex Zero via the Fundamental Theorem of Algebra)
Because $p \in \mathcal{P}(\mathbb{C})$ is nonconstant ($\deg p = m \ge 1$), the [[Proof of Unique Linear Factorization of Complex Polynomials|Fundamental Theorem of Algebra]] guarantees the existence of a scalar $\lambda \in \mathbb{C}$ such that $p(\lambda) = 0_{\mathbb{C}}$. By [[Proof of the Factor Theorem|the Factor Theorem]], there exists a polynomial $s \in \mathcal{P}(\mathbb{C})$ such that:
$$
\begin{gather}
p(z) = (z - \lambda)s(z) \qquad \text{for all } z \in \mathbb{C}. \tag{4}
\end{gather}
Because $p \neq 0_{\mathcal{P}(\mathbb{C})}$, [[Proof of Degree Arithmetic and Integral-Domain Property of Polynomials|degree arithmetic for polynomials]] yields $s \neq 0_{\mathcal{P}(\mathbb{C})}$ and:
$$
\begin{gather}
\deg s = \deg p - \deg(z - \lambda) = m - 1. \tag{5}
\end{gather}

---
### Step 3 (Exhibit an Eigenvector for $\lambda$)
Evaluating the polynomial identity in step 4 at the operator $T$ via [[Proof of Algebraic Properties of Operator Polynomial Evaluation|the multiplicativity of operator polynomial evaluation]] and applying the result to $v$, step 3 gives:
$$
\begin{gather}
0_V = p(T)v = (T - \lambda I_V)\big(s(T)v\big). \tag{6}
\end{gather}
Set $w := s(T)v \in V$. To verify $w \neq 0_V$, examine the two possible values of $m$ from step 3 and step 5:
- If $m = 1$, then $\deg s = 0$, so $s(z) = c$ for some nonzero scalar $c \in \mathbb{C} \setminus \{0_{\mathbb{C}}\}$. Then $w = s(T)v = c I_V v = c v \neq 0_V$ by [[Proof of Elementary Arithmetic Properties of Vector Spaces|elementary arithmetic properties of vector spaces]], since $c \neq 0_{\mathbb{C}}$ and $v \neq 0_V$.
- If $m \ge 2$, then $\deg s = m - 1 \ge 1$. If $w = s(T)v = 0_V$, then $s$ would belong to $\mathcal{S}$ with $\deg s = m - 1 < m = \deg p$, contradicting the minimality of $\deg p$ among elements of $\mathcal{S}$. Thus $w \neq 0_V$.

In both cases, $w \neq 0_V$ and step 6 gives $(T - \lambda I_V)w = 0_V$, whence $Tw = \lambda w$. Therefore $\lambda \in \mathbb{C}$ is an eigenvalue of $T$ with eigenvector $w$, proving $\sigma(T) \neq \emptyset$.
$$\textbf{Q.E.D.}$$
