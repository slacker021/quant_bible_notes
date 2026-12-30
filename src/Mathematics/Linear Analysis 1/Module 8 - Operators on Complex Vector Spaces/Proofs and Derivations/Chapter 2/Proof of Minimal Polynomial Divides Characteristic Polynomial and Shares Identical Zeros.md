---
dg-publish: true
---
Let $V$ be a finite-dimensional nonzero vector space over $\mathbb{C}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]) with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and dimension $n := \dim V \ge 1$ ([[Chapter 3 - Dimension]]), and let $T \in \mathcal{L}(V)$ be a complex-linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]). Because $V \neq \{0_V\}$ is finite-dimensional over $\mathbb{C}$, [[Proof of Existence of Eigenvalues on Finite-Dimensional Complex Vector Spaces]] and [[Proof of Finite-Dimensional Upper Bound on Distinct Eigenvalues]] guarantee that the spectrum $\sigma(T)$ is nonempty and finite; let $\lambda_1, \dots, \lambda_m \in \mathbb{C}$ ($m \ge 1$) be the distinct eigenvalues of $T$, so $\sigma(T) = \{\lambda_1, \dots, \lambda_m\}$. For each $j \in \{1, \dots, m\}$, $G(\lambda_j, T)$ is a finite-dimensional nonzero subspace of $V$ (by Parts 2 and 3 of [[Proof of Invariance, Stabilization, and Maximal-Exponent Characterization of Generalized Eigenspaces]] together with [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional]]), so its algebraic multiplicity satisfies $d_j := m_a(\lambda_j, T) = \dim G(\lambda_j, T) \ge 1$. Taking $V = \mathbb{C}^3$ ($n = 3$) over $\mathbb{C}$ ([[Proof of Algebraic Properties of Fn]]) with $T(z_1, z_2, z_3) := (z_1 + z_2, z_2, z_3)$—where $\sigma(T) = \{1_{\mathbb{C}}\}$, $G(1_{\mathbb{C}}, T) = \mathbb{C}^3$ ($d_1 = 3$), $(T - I_V)|_{G(1_{\mathbb{C}}, T)}$ has index of nilpotency (ascent) $r_1 = 2$ since $(T - I_V)(0_{\mathbb{C}}, 1_{\mathbb{C}}, 0_{\mathbb{C}}) = (1_{\mathbb{C}}, 0_{\mathbb{C}}, 0_{\mathbb{C}}) \neq 0_V$ and $(T - I_V)^2 = 0_{\mathcal{L}(V)}$, $p_T(z) = (z - 1_{\mathbb{C}})^2$ divides $\chi_T(z) = (z - 1_{\mathbb{C}})^3$, both polynomials share the zero set $\{1_{\mathbb{C}}\}$, $\deg p_T = 2 \le 3 = \deg \chi_T = \dim V$, and $1 \le r_1 = 2 \le 3 = d_1$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
# Part 1
Because $V \neq \{0_V\}$ is finite-dimensional, [[Proof of Existence, Uniqueness, and Degree Bound of the Minimal Polynomial]] guarantees that the minimal polynomial $p_T \in \mathcal{P}(\mathbb{C})$ exists uniquely, is monic, and satisfies $\deg p_T \ge 1$. (Indeed, the constant monic polynomial $1_{\mathbb{C}}$ satisfies $1_{\mathbb{C}}(T) = I_V \neq 0_{\mathcal{L}(V)}$ since $V \neq \{0_V\}$.) By [[Proof of The Cayley-Hamilton Theorem]], $\chi_T(T) = 0_{\mathcal{L}(V)}$, so $\chi_T$ is an annihilating polynomial of $T$ in $\mathcal{P}(\mathbb{C})$. Applying [[Proof of Divisibility Characterization of Annihilating Polynomials]] establishes that $p_T$ divides $\chi_T$ in $\mathcal{P}(\mathbb{C})$; that is, there exists $q \in \mathcal{P}(\mathbb{C})$ such that
$$
\begin{gather}
\chi_T(z) = p_T(z) q(z). \tag{1}
\end{gather}
$$
By Proposition 1 of [[Proof of Degree, Monicity, and Spectral Zero-Set of the Characteristic Polynomial]], $\chi_T$ is monic of degree $\deg \chi_T = \dim V = n \ge 1$, so in particular $\chi_T \neq 0_{\mathcal{P}(\mathbb{C})}$. By step 1, $q \neq 0_{\mathcal{P}(\mathbb{C})}$ (since $q = 0_{\mathcal{P}(\mathbb{C})}$ would yield $\chi_T = 0_{\mathcal{P}(\mathbb{C})}$), whence $\deg q \ge 0$. Applying [[Proof of Degree Arithmetic and Integral-Domain Property of Polynomials]] to step 1 therefore gives
$$
\begin{gather}
\deg p_T \le \deg p_T + \deg q = \deg \chi_T = \dim V. \tag{2}
\end{gather}
$$

---
# Part 2
Let $Z(p_T) := \{\lambda \in \mathbb{C} : p_T(\lambda) = 0_{\mathbb{C}}\}$ and $Z(\chi_T) := \{\lambda \in \mathbb{C} : \chi_T(\lambda) = 0_{\mathbb{C}}\}$. By Part (a) of [[Proof of Identification of Eigenvalues with Zeros of the Minimal Polynomial]], $Z(p_T) = \sigma(T)$. By Proposition 2 of [[Proof of Degree, Monicity, and Spectral Zero-Set of the Characteristic Polynomial]], $Z(\chi_T) = \sigma(T)$. Combining these equalities yields
$$
\begin{gather}
Z(p_T) = Z(\chi_T) = \sigma(T) = \{\lambda_1, \dots, \lambda_m\}, \tag{3}
\end{gather}
$$
establishing that $p_T$ and $\chi_T$ have the exact same zeros in $\mathbb{C}$.

By definition, $\chi_T(z) = \prod_{j=1}^m (z - \lambda_j)^{d_j}$ with integers $d_j \ge 1$. Similarly, because $p_T \in \mathcal{P}(\mathbb{C})$ is monic with $\deg p_T \ge 1$, Part (b) of [[Proof of Identification of Eigenvalues with Zeros of the Minimal Polynomial]] and step 3 express $p_T$ as a monic product of linear factors whose distinct roots are precisely $\lambda_1, \dots, \lambda_m$. Grouping equal linear factors produces integers $r_1, \dots, r_m \ge 1$ such that
$$
\begin{gather}
p_T(z) = \prod_{j=1}^m (z - \lambda_j)^{r_j}. \tag{4}
\end{gather}
$$
By [[Proof of Unique Linear Factorization of Complex Polynomials]], the multiset of roots in any monic linear factorization of a nonconstant polynomial in $\mathcal{P}(\mathbb{C})$ is uniquely determined. Because $\lambda_1, \dots, \lambda_m$ are pairwise distinct, the exponents $r_1, \dots, r_m$ in step 4 and the exponents $d_1, \dots, d_m$ in $\chi_T(z) = \prod_{j=1}^m (z - \lambda_j)^{d_j}$ are uniquely determined, so both factorizations are unique (up to factor order).

Fix $j \in \{1, \dots, m\}$, set $S_j := T - \lambda_j I_V \in \mathcal{L}(V)$, and define $q_j \in \mathcal{P}(\mathbb{C})$ by $q_j(z) := \prod_{k \neq j} (z - \lambda_k)^{r_k}$ (with the empty product $q_1(z) := 1_{\mathbb{C}}$ when $m = 1$). Then step 4 takes the form
$$
\begin{gather}
p_T(z) = (z - \lambda_j)^{r_j} q_j(z). \tag{5}
\end{gather}
$$
Because $\lambda_1, \dots, \lambda_m$ are pairwise distinct, every factor $\lambda_j - \lambda_k$ ($k \neq j$) is nonzero in the field $\mathbb{C}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), so $q_j(\lambda_j) \neq 0_{\mathbb{C}}$ (and $q_1(\lambda_1) = 1_{\mathbb{C}} \neq 0_{\mathbb{C}}$ when $m = 1$). Thus $r_j$ is the multiplicity of $\lambda_j$ as a zero of $p_T$. Because $n \ge 1$ and $q_j(\lambda_j) \neq 0_{\mathbb{C}}$, Part 5 of [[Proof of Invariance, Stabilization, and Maximal-Exponent Characterization of Generalized Eigenspaces]] applied to step 5 establishes that $r_j$ is the ascent of $S_j$—that is, the smallest nonnegative integer satisfying $\operatorname{null} S_j^{r_j} = \operatorname{null} S_j^{r_j + 1}$—and yields
$$
\begin{gather}
G(\lambda_j, T) = \operatorname{null} S_j^{r_j}. \tag{6}
\end{gather}
$$

Set $N_j := S_j|_{G(\lambda_j, T)} \in \mathcal{L}\big(G(\lambda_j, T)\big)$. By Part 1 of [[Proof of Restriction of Shifted Operators to Generalized Eigenspaces]], $N_j$ is nilpotent and satisfies $N_j^k v = S_j^k v$ for every $v \in G(\lambda_j, T)$ and every integer $k \ge 0$. For every $v \in G(\lambda_j, T)$, step 6 gives $N_j^{r_j} v = S_j^{r_j} v = 0_V$, so $N_j^{r_j} = 0_{\mathcal{L}(G(\lambda_j, T))}$. Conversely, suppose $r_j \ge 2$ and let $k$ be any integer with $1 \le k < r_j$. By [[Proof of Increasing Chain of Null Spaces of Operator Powers]], $\operatorname{null} S_j^k \subseteq \operatorname{null} S_j^{k+1} \subseteq \operatorname{null} S_j^{r_j}$; equality $\operatorname{null} S_j^k = \operatorname{null} S_j^{r_j}$ would force $\operatorname{null} S_j^k = \operatorname{null} S_j^{k+1}$, contradicting the minimality of the ascent $r_j$. Hence $\operatorname{null} S_j^k \subsetneq \operatorname{null} S_j^{r_j} = G(\lambda_j, T)$ by step 6, so there exists $v \in G(\lambda_j, T) \setminus \operatorname{null} S_j^k$, which satisfies $N_j^k v = S_j^k v \neq 0_V$ and therefore $N_j^k \neq 0_{\mathcal{L}(G(\lambda_j, T))}$. Since $r_j \ge 1$, $N_j^{r_j} = 0_{\mathcal{L}(G(\lambda_j, T))}$, and $N_j^k \neq 0_{\mathcal{L}(G(\lambda_j, T))}$ for every integer $k$ with $1 \le k < r_j$, the integer $r_j$ is the index of nilpotency of $N_j$.

Finally, because $G(\lambda_j, T)$ is finite-dimensional of dimension $d_j = \dim G(\lambda_j, T) \ge 1$ and $N_j \in \mathcal{L}\big(G(\lambda_j, T)\big)$ is nilpotent, Part 2 of [[Proof of Dimension Bound on Nilpotency Index]] guarantees that the index of nilpotency $r_j$ equals the ascent of $N_j$ and satisfies $1 \le r_j \le d_j = \dim G(\lambda_j, T)$. Because $j \in \{1, \dots, m\}$ was arbitrary, this holds for every $j \in \{1, \dots, m\}$.
$$\textbf{Q.E.D.}$$
