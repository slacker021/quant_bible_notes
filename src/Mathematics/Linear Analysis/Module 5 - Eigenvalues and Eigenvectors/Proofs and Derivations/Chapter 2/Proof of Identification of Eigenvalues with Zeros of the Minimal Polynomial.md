---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), and let $T \in \mathcal{L}(V)$ be a linear operator on $V$ with minimal polynomial $p_T \in \mathcal{P}(\mathbb{F})$ ([[Proof of Existence, Uniqueness, and Degree Bound of the Minimal Polynomial]]). Taking $V = \mathbb{C}^2$ over $\mathbb{C}$ ([[Proof of Algebraic Properties of Fn]]) with $T(z_1, z_2) := (2z_1 + z_2, 2z_2)$—where $p_T(z) = (z - 2)^2$ and $\sigma(T) = \{2\}$—supplies an explicit non-degenerate witness satisfying both parts simultaneously.

---
### Part (a) (Eigenvalues of $T$ Equal the Zeros of $p_T$ in $\mathbb{F}$)
Consider first the boundary case $\dim V = 0$. Then $V = \{0_V\}$ ([[Proof of Uniqueness of Basis Classification]]), so $V$ contains no nonzero vector and $\sigma(T) = \emptyset$. Simultaneously, $I_V = 0_{\mathcal{L}(V)}$ gives $p_T = 1_{\mathbb{F}}$, which satisfies $p_T(\lambda) = 1_{\mathbb{F}} \neq 0_{\mathbb{F}}$ for all $\lambda \in \mathbb{F}$. Thus both sets $\sigma(T)$ and $\{\lambda \in \mathbb{F} : p_T(\lambda) = 0_{\mathbb{F}}\}$ are empty, establishing part (a) when $\dim V = 0$.

Assume henceforth that $\dim V \ge 1$. Because $V \neq \{0_V\}$ ([[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces]]), $I_V \neq 0_{\mathcal{L}(V)}$; hence any monic constant polynomial $1_{\mathbb{F}}$ satisfies $1_{\mathbb{F}}(T) = I_V \neq 0_{\mathcal{L}(V)}$, forcing $m := \deg p_T \ge 1$.

1. **Forward Direction ($\lambda \in \sigma(T) \implies p_T(\lambda) = 0_{\mathbb{F}}$):** Suppose $\lambda \in \sigma(T)$. Because $p_T(T) = 0_{\mathcal{L}(V)}$, item 3 of [[Proof of Invariance of Null Spaces, Ranges, and Subspaces under Operator Polynomials]] immediately yields $p_T(\lambda) = 0_{\mathbb{F}}$.
2. **Converse Direction ($p_T(\lambda) = 0_{\mathbb{F}} \implies \lambda \in \sigma(T)$):** Suppose $\lambda \in \mathbb{F}$ satisfies $p_T(\lambda) = 0_{\mathbb{F}}$. By [[Proof of the Factor Theorem]], there exists a polynomial $q \in \mathcal{P}(\mathbb{F})$ such that:
$$
\begin{gather}
p_T(z) = (z - \lambda)q(z) \qquad \text{for all } z \in \mathbb{F}. \tag{1}
\end{gather}
   Because $p_T$ is monic of degree $m \ge 1$, [[Proof of Degree Arithmetic and Integral-Domain Property of Polynomials]] ensures that $q \neq 0_{\mathcal{P}(\mathbb{F})}$, that $q$ has leading coefficient $1_{\mathbb{F}}$ (so $q$ is monic), and that $\deg q = m - 1 < m = \deg p_T$. By the minimality of $\deg p_T$ among monic polynomials annihilating $T$, $q(T) \neq 0_{\mathcal{L}(V)}$. Hence there exists at least one vector $v \in V$ such that $w := q(T)v \neq 0_V$.

   Evaluating step 1 at $T$ via part 2 of [[Proof of Algebraic Properties of Operator Polynomial Evaluation]] and applying the result to $v$ yields:
$$
\begin{gather}
(T - \lambda I_V)w = (T - \lambda I_V)\big(q(T)v\big) = p_T(T)v = 0_{\mathcal{L}(V)}v = 0_V. \tag{2}
\end{gather}
   Because $w \neq 0_V$, step 2 gives $Tw = \lambda w$, proving $\lambda \in \sigma(T)$.

---
### Part (b) (Linear Factorization of $p_T$ Over $\mathbb{C}$)
Assume $\mathbb{F} = \mathbb{C}$ and $\dim V \ge 1$. As established above, $m := \deg p_T \ge 1$ and $p_T \in \mathcal{P}(\mathbb{C})$ is monic. By [[Proof of Unique Linear Factorization of Complex Polynomials]] (second version of the Fundamental Theorem of Algebra), there exist unique (up to permutation) complex scalars $\lambda_1, \dots, \lambda_m \in \mathbb{C}$ such that:
$$
\begin{gather}
p_T(z) = 1_{\mathbb{C}} \cdot (z - \lambda_1)(z - \lambda_2)\cdots(z - \lambda_m) \qquad \text{for all } z \in \mathbb{C}. \tag{3}
\end{gather}
For each $k \in \{1, \dots, m\}$, step 3 gives $p_T(\lambda_k) = 0_{\mathbb{C}}$, so part (a) guarantees $\lambda_k \in \sigma(T)$. Conversely, for every $\lambda \in \sigma(T)$, part (a) and step 3 yield:
$$
\begin{gather}
0_{\mathbb{C}} = p_T(\lambda) = (\lambda - \lambda_1)(\lambda - \lambda_2)\cdots(\lambda - \lambda_m). \tag{4}
\end{gather}
By the zero-product property of the field $\mathbb{C}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), step 4 forces $\lambda = \lambda_k$ for at least one index $k \in \{1, \dots, m\}$. Therefore $\lambda_1, \dots, \lambda_m$ is a list of all eigenvalues of $T$, possibly with repetitions.
$$\textbf{Q.E.D.}$$
