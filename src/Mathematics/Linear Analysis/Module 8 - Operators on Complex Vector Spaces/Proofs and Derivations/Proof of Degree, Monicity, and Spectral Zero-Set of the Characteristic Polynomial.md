---
dg-publish: true
---
Let $V$ be a finite-dimensional vector space over the complex field $\mathbb{C}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]) with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and dimension $n := \dim V \ge 0$ ([[Chapter 3 - Dimension]]), let $T \in \mathcal{L}(V)$ be a linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]), and let $\lambda_1, \dots, \lambda_m \in \mathbb{C}$ be the distinct eigenvalues of $T$ (with $m = 0$ if $n = 0$), with algebraic multiplicities $d_j := \dim G(\lambda_j, T)$ for $j \in \{1, \dots, m\}$. The characteristic polynomial of $T$ is defined by
$$
\begin{gather}
\chi_T(z) := \prod_{j=1}^m (z - \lambda_j)^{d_j} \in \mathcal{P}(\mathbb{C}), \tag{1}
\end{gather}
$$
where the empty product ($m = 0$) denotes the constant polynomial $1$. Taking $V = \mathbb{C}^2$ ($n = 2$) over $\mathbb{C}$ ([[Proof of Algebraic Properties of Fn]]) with $T(x_1, x_2) := (x_1 + x_2, 2x_2)$—whose eigenvalues are $\lambda_1 = 1$ ($d_1 = 1$) and $\lambda_2 = 2$ ($d_2 = 1$), giving $\chi_T(z) = (z - 1)(z - 2) = z^2 - 3z + 2$, which is monic of degree $2$ with zero-set $\{1, 2\} = \sigma(T)$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Part 1 (Degree and Monicity)
First consider the boundary case $n = 0$, so $V = \{0_V\}$ ([[Chapter 3 - Dimension]]). Because $V$ contains no nonzero vectors, $\sigma(T) = \emptyset$ ($m = 0$), and step 1 gives $\chi_T(z) = 1$, which is a monic polynomial of degree $0 = \dim V$ ([[Chapter 1 - Polynomials and Factorization]]).

Assume now that $n \ge 1$. By [[Proof of Existence of Eigenvalues on Finite-Dimensional Complex Vector Spaces]] and [[Proof of Finite-Dimensional Upper Bound on Distinct Eigenvalues]], $m \ge 1$ is finite. For each $j \in \{1, \dots, m\}$, because $\lambda_j$ is an eigenvalue of $T$, Part 3 of [[Proof of Invariance, Stabilization, and Maximal-Exponent Characterization of Generalized Eigenspaces]] ensures $G(\lambda_j, T) \neq \{0_V\}$, whence $d_j = \dim G(\lambda_j, T) \ge 1$. Because $z - \lambda_j \in \mathcal{P}(\mathbb{C})$ is monic of degree $1$, the multiplicative degree and leading-coefficient rules in $\mathcal{P}(\mathbb{C})$ ([[Chapter 1 - Polynomials and Factorization]]) imply that $(z - \lambda_j)^{d_j}$ is monic of degree $d_j$ for every $j \in \{1, \dots, m\}$, and hence their product $\chi_T(z)$ in step 1 is monic of degree
$$
\begin{gather}
\deg \chi_T = \sum_{j=1}^m d_j. \tag{2}
\end{gather}
$$
Applying [[Proof of Sum of Algebraic Multiplicities Equals Ambient Dimension]] to step 2 yields $\deg \chi_T = \dim V = n$. Thus $\chi_T$ is a monic polynomial of degree $n = \dim V$.

---
### Part 2 (Spectral Zero-Set)
Let $\lambda \in \mathbb{C}$ be arbitrary. If $n = 0$, then $\chi_T(\lambda) = 1 \neq 0$ for every $\lambda \in \mathbb{C}$, so the zero-set of $\chi_T$ in $\mathbb{C}$ is $\emptyset = \sigma(T)$.

Assume now that $n \ge 1$, so $m \ge 1$ and $d_j \ge 1$ for every $j \in \{1, \dots, m\}$. Evaluating step 1 at $\lambda$ gives
$$
\begin{gather}
\chi_T(\lambda) = \prod_{j=1}^m (\lambda - \lambda_j)^{d_j}. \tag{3}
\end{gather}
$$
Because $\mathbb{C}$ is a field and therefore has no zero divisors ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), the finite product in step 3 equals $0$ if and only if $(\lambda - \lambda_j)^{d_j} = 0$ for at least one index $j \in \{1, \dots, m\}$. Since $d_j \ge 1$, $(\lambda - \lambda_j)^{d_j} = 0$ if and only if $\lambda - \lambda_j = 0$, that is, $\lambda = \lambda_j$. Therefore, $\chi_T(\lambda) = 0$ if and only if $\lambda \in \{\lambda_1, \dots, \lambda_m\} = \sigma(T)$.
$$\textbf{Q.E.D.}$$
