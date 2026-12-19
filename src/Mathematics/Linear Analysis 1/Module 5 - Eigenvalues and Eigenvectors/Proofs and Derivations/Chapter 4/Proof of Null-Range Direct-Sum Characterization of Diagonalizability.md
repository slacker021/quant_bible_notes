---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote [[Chapter 1 - Scalar Fields and Coordinate Spaces|the scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with $n := \dim V \ge 0$ and [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, and let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]] on $V$. Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ (the [[Proof of Algebraic Properties of Fn|coordinate space $\mathbb{F}^2$]]) with $T(x, y) := (0_{\mathbb{F}}, 3y)$—where $T$ is diagonalizable, $\operatorname{null} T = \operatorname{span}(e_1)$, $\operatorname{range} T = \operatorname{span}(e_2)$, and $\mathbb{F}^2 = \operatorname{null}(T - \lambda I_{\mathbb{F}^2}) \oplus \operatorname{range}(T - \lambda I_{\mathbb{F}^2})$ holds for every $\lambda \in \mathbb{F}$—supplies an explicit non-degenerate witness satisfying all three parts simultaneously.

---
### Part 1 (Equivalence of $V = \operatorname{null} T \oplus \operatorname{range} T$, $V = \operatorname{null} T + \operatorname{range} T$, and $\operatorname{null} T \cap \operatorname{range} T = \{0_V\}$)
Both $\operatorname{null} T$ and $\operatorname{range} T$ are [[Proof that the Null Space Is a Subspace|subspaces]] of the finite-dimensional space $V$ ([[Proof that the Range Is a Subspace|for the range as well]]), hence [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional|finite-dimensional]]. By the [[Proof of the Fundamental Theorem of Linear Maps|Fundamental Theorem of Linear Maps]]:
$$
\begin{gather}
\dim \operatorname{null} T + \dim \operatorname{range} T = \dim V. \tag{1}
\end{gather}
$$
Applying the [[Proof of the Dimension Formula for the Sum of Two Subspaces|dimension formula for the sum of two subspaces]] to $\operatorname{null} T$ and $\operatorname{range} T$ and substituting step 1 produces:
$$
\begin{gather}
\dim(\operatorname{null} T + \operatorname{range} T) = \dim \operatorname{null} T + \dim \operatorname{range} T - \dim(\operatorname{null} T \cap \operatorname{range} T) = \dim V - \dim(\operatorname{null} T \cap \operatorname{range} T). \tag{2}
\end{gather}
$$
Now establish the equivalences among (a) $V = \operatorname{null} T \oplus \operatorname{range} T$, (b) $V = \operatorname{null} T + \operatorname{range} T$, and (c) $\operatorname{null} T \cap \operatorname{range} T = \{0_V\}$:
- **(a) $\implies$ (b) and (a) $\implies$ (c):** By the [[Proof of Intersection Criterion for Direct Sums of Two Subspaces|intersection criterion for direct sums of two subspaces]], $V = \operatorname{null} T \oplus \operatorname{range} T$ holds if and only if $V = \operatorname{null} T + \operatorname{range} T$ and $\operatorname{null} T \cap \operatorname{range} T = \{0_V\}$.
- **(b) $\iff$ (c):** Because [[Proof that a Subspace of Full Dimension Equals the Ambient Space|a subspace of full dimension equals the ambient space]], $V = \operatorname{null} T + \operatorname{range} T$ holds if and only if $\dim(\operatorname{null} T + \operatorname{range} T) = \dim V$. By step 2, this equality holds if and only if $\dim(\operatorname{null} T \cap \operatorname{range} T) = 0$. By [[Proof of Uniqueness of Basis Classification|the dimension-zero criterion]], $\dim(\operatorname{null} T \cap \operatorname{range} T) = 0$ holds if and only if $\operatorname{null} T \cap \operatorname{range} T = \{0_V\}$.
- **(b) and (c) $\implies$ (a):** Because (b) and (c) are equivalent, either one implies both, which yields (a) by the [[Proof of Intersection Criterion for Direct Sums of Two Subspaces|intersection criterion for direct sums]].

Hence (a), (b), and (c) are equivalent.

---
### Part 2 (Diagonalizable Implies Null-Range Direct Sum at Every Scalar)
Suppose $T \in \mathcal{L}(V)$ is diagonalizable over $\mathbb{F}$. If $\dim V = 0$, then $V = \{0_V\} = \{0_V\} \oplus \{0_V\} = \operatorname{null}(T - \lambda I_V) \oplus \operatorname{range}(T - \lambda I_V)$ holds automatically for every $\lambda \in \mathbb{F}$. Assume henceforth that $n := \dim V \ge 1$. By the [[Proof of Equivalent Geometric Characterizations of Diagonalizability|equivalent geometric characterizations of diagonalizability]], $V$ has a basis $v_1, \dots, v_n$ consisting of eigenvectors of $T$, say $T v_j = \mu_j v_j$ ($\mu_j \in \mathbb{F}$) for each $j \in \{1, \dots, n\}$.

Fix any $\lambda \in \mathbb{F}$ and define $S := T - \lambda I_V \in \mathcal{L}(V)$. By Part 1 applied to $S$, to prove $V = \operatorname{null} S \oplus \operatorname{range} S$ it suffices to prove $\operatorname{null} S \cap \operatorname{range} S = \{0_V\}$. Let $u \in \operatorname{null} S \cap \operatorname{range} S$. Since $u \in \operatorname{range} S$, there exists $v \in V$ such that $u = Sv$. Expand $v = \sum_{j=1}^n c_j v_j$ with [[Proof of the Unique Representation Criterion for a Basis|unique scalars]] $c_1, \dots, c_n \in \mathbb{F}$. Because $S v_j = (T - \lambda I_V)v_j = (\mu_j - \lambda)v_j$ for each $j$, linearity yields:
$$
\begin{gather}
u = Sv = \sum_{j=1}^n c_j (\mu_j - \lambda) v_j. \tag{3}
\end{gather}
$$
Because $u \in \operatorname{null} S$, applying $S$ to step 3 gives:
$$
\begin{gather}
0_V = Su = \sum_{j=1}^n c_j (\mu_j - \lambda)^2 v_j. \tag{4}
\end{gather}
$$
Linear independence of $v_1, \dots, v_n$ forces $c_j (\mu_j - \lambda)^2 = 0_{\mathbb{F}}$ in step 4 for every $j \in \{1, \dots, n\}$. In the field $\mathbb{F}$, $c_j (\mu_j - \lambda)^2 = 0_{\mathbb{F}}$ implies either $c_j = 0_{\mathbb{F}}$ or $\mu_j - \lambda = 0_{\mathbb{F}}$; in either case, $c_j(\mu_j - \lambda) = 0_{\mathbb{F}}$ for all $j \in \{1, \dots, n\}$. Substituting into step 3 yields $u = 0_V$. Thus $\operatorname{null} S \cap \operatorname{range} S = \{0_V\}$, and Part 1 proves $V = \operatorname{null}(T - \lambda I_V) \oplus \operatorname{range}(T - \lambda I_V)$.

---
### Part 3 (Converse Over $\mathbb{C}$)
Suppose now that $\mathbb{F} = \mathbb{C}$ and that $V = \operatorname{null}(T - \lambda I_V) \oplus \operatorname{range}(T - \lambda I_V)$ for every $\lambda \in \mathbb{C}$ (by Part 1, this hypothesis is equivalent to $\operatorname{null}(T - \lambda I_V) \cap \operatorname{range}(T - \lambda I_V) = \{0_V\}$ for every $\lambda \in \mathbb{C}$). If $\dim V = 0$, then $T$ is [[Chapter 4 - Diagonalizable Operators|vacuously diagonalizable]].

Assume $n := \dim V \ge 1$, and suppose for contradiction that $T$ is not diagonalizable. By the [[Proof of Derivative and Coprimality Criteria for Complex Diagonalizability|derivative and coprimality criteria for complex diagonalizability]] (negation of (a) $\iff$ (b)), there exists $\lambda \in \mathbb{C}$ such that $(z - \lambda)^2$ divides the minimal polynomial $p_T(z)$ in $\mathcal{P}(\mathbb{C})$; that is, there exists $q \in \mathcal{P}(\mathbb{C})$ such that:
$$
\begin{gather}
p_T(z) = (z - \lambda)^2 q(z) \qquad (z \in \mathbb{C}). \tag{5}
\end{gather}
$$
Define $r(z) := (z - \lambda)q(z) \in \mathcal{P}(\mathbb{C})$. By [[Proof of Degree Arithmetic and Integral-Domain Property of Polynomials|degree arithmetic for polynomials]], $\deg r = \deg p_T - 1 < \deg p_T$, so $p_T$ cannot divide $r$ in $\mathcal{P}(\mathbb{C})$. By the [[Proof of Divisibility Characterization of Annihilating Polynomials|divisibility characterization of annihilating polynomials]], $r(T) \neq 0_{\mathcal{L}(V)}$, so there exists $v \in V$ such that:
$$
\begin{gather}
w := r(T)v \neq 0_V. \tag{6}
\end{gather}
$$
Using Part 2 of the [[Proof of Algebraic Properties of Operator Polynomial Evaluation|algebraic properties of operator polynomial evaluation]] and step 5:
- Writing $w = r(T)v = (T - \lambda I_V)\big(q(T)v\big)$ places $w \in \operatorname{range}(T - \lambda I_V)$.
- Applying $(T - \lambda I_V)$ to $w$ gives $(T - \lambda I_V)w = (T - \lambda I_V)r(T)v = p_T(T)v = 0_V$, placing $w \in \operatorname{null}(T - \lambda I_V)$.

Hence $w \in \operatorname{null}(T - \lambda I_V) \cap \operatorname{range}(T - \lambda I_V)$. By the [[Proof of Intersection Criterion for Direct Sums of Two Subspaces|intersection criterion for direct sums]] and the hypothesis $V = \operatorname{null}(T - \lambda I_V) \oplus \operatorname{range}(T - \lambda I_V)$, $\operatorname{null}(T - \lambda I_V) \cap \operatorname{range}(T - \lambda I_V) = \{0_V\}$, forcing $w = 0_V$ and contradicting step 6. Therefore $T$ is diagonalizable.
$$\textbf{Q.E.D.}$$