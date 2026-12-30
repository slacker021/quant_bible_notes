---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ of dimension $n := \dim V \ge 0$ ([[Chapter 3 - Dimension]]) with unique additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), let $T \in \mathcal{L}(V)$ be a linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]), and let $\lambda \in \mathbb{F}$ be a scalar. Set $S := T - \lambda I_V \in \mathcal{L}(V)$. Recall that the generalized eigenspace of $T$ corresponding to $\lambda$ is defined by
$$
\begin{gather}
G(\lambda, T) := \{v \in V : \exists k \in \mathbb{Z}_{\ge 1} \text{ such that } S^k v = 0_V\} = \bigcup_{k=1}^{\infty} \operatorname{null} S^k. \tag{1}
\end{gather}
$$
Taking $V = \mathbb{F}^3$ ($n = 3$) over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $T(x_1, x_2, x_3) := \big(\lambda x_1 + x_2,\, \lambda x_2,\, (\lambda + 1_{\mathbb{F}}) x_3\big)$—where $S(x_1, x_2, x_3) = (x_2, 0_{\mathbb{F}}, x_3)$ yields $E(\lambda, T) = \operatorname{span}(e_1) \subsetneq G(\lambda, T) = \operatorname{null} S^2 = \operatorname{null} S^3 = \operatorname{span}(e_1, e_2)$, $\operatorname{range} S^3 = \operatorname{span}(e_3) \neq \{0_{\mathbb{F}^3}\}$, $\mathbb{F}^3 = G(\lambda, T) \oplus \operatorname{range} S^3$, and $p_T(z) = (z - \lambda)^2\big(z - (\lambda + 1_{\mathbb{F}})\big)$ with ascent $r = 2 < 3 = n$ and nonconstant factor $q(z) = z - (\lambda + 1_{\mathbb{F}})$ satisfying $q(\lambda) = -1_{\mathbb{F}} \neq 0_{\mathbb{F}}$—supplies an explicit non-degenerate witness satisfying all five parts simultaneously.

---
# Part 1
First consider the boundary case $n = 0$, so $V = \{0_V\}$ ([[Chapter 3 - Dimension]]). For every integer $k \ge 0$, $\operatorname{null} S^k$ is a subspace of $V = \{0_V\}$ ([[Proof that the Null Space Is a Subspace]]), so $\operatorname{null} S^k = \{0_V\}$ (in particular, $S^0 = I_V$ satisfies $\operatorname{null} S^0 = \{0_V\}$; [[Proof of Exponent Laws for Linear Operators]]). Consequently, every term in the union of step 1 equals $\{0_V\}$, whence
$$
\begin{gather}
G(\lambda, T) = \{0_V\} = \operatorname{null} S^0 = \operatorname{null} S^k \qquad \text{for every integer } k \ge 0. \tag{2}
\end{gather}
$$

Assume henceforth that $n \ge 1$. Applying [[Proof of Increasing Chain of Null Spaces of Operator Powers]] to $S \in \mathcal{L}(V)$ yields
$$
\begin{gather}
\operatorname{null} S^1 \subseteq \operatorname{null} S^2 \subseteq \dots \subseteq \operatorname{null} S^n \subseteq \operatorname{null} S^{n+1} \subseteq \dots \tag{3}
\end{gather}
$$
Moreover, [[Proof of Stabilization of Null Spaces at Ambient Dimension]] applied to $S$ gives $\operatorname{null} S^k = \operatorname{null} S^n$ for every integer $k \ge n$. Combining this stabilization with the nested inclusions of step 3 shows that $\operatorname{null} S^k \subseteq \operatorname{null} S^n$ for every integer $k \ge 1$, while $n \ge 1$ ensures that $\operatorname{null} S^n$ appears among the terms of the union in step 1. Therefore,
$$
\begin{gather}
G(\lambda, T) = \bigcup_{k=1}^{\infty} \operatorname{null} S^k = \operatorname{null} S^n = \operatorname{null} S^k \qquad \text{for every integer } k \ge n. \tag{4}
\end{gather}
$$
Combining step 2 and step 4 establishes $G(\lambda, T) = \operatorname{null}(T - \lambda I_V)^n = \operatorname{null}(T - \lambda I_V)^k$ for all $k \ge n$ and all $n \ge 0$.

---
# Part 2
By Part 1, $G(\lambda, T) = \operatorname{null} S^n$. Applying [[Proof that the Null Space Is a Subspace]] to $S^n \in \mathcal{L}(V)$ shows that $G(\lambda, T)$ is a subspace of $V$.

Define the polynomial $p_1 \in \mathcal{P}(\mathbb{F})$ by $p_1(z) := z - \lambda$ ([[Chapter 1 - Polynomials and Factorization]]), so $p_1(T) = T - \lambda I_V = S$, and set $p(z) := (z - \lambda)^n \in \mathcal{P}(\mathbb{F})$. By induction on $j \ge 0$, $\big(p_1^j\big)(T) = S^j$: the base case $j = 0$ holds because $1_{\mathbb{F}}(T) = I_V = S^0$ ([[Proof of Exponent Laws for Linear Operators]]), and the inductive step uses multiplicativity of operator polynomial evaluation ([[Proof of Algebraic Properties of Operator Polynomial Evaluation]]) to give $\big(p_1^{j+1}\big)(T) = \big(p_1 \cdot p_1^j\big)(T) = p_1(T)\big(p_1^j\big)(T) = S S^j = S^{j+1}$. Taking $j = n$ yields $p(T) = S^n$, so Part 1 reads
$$
\begin{gather}
G(\lambda, T) = \operatorname{null} p(T). \tag{5}
\end{gather}
$$
Applying Part 1 of [[Proof of Invariance of Null Spaces, Ranges, and Subspaces under Operator Polynomials]] to $p \in \mathcal{P}(\mathbb{F})$ and step 5 shows that $G(\lambda, T)$ is invariant under $q(T)$ for every $q \in \mathcal{P}(\mathbb{F})$, and in particular under $T$ (taking $q(z) := z$).

Finally, taking $k = 1$ in step 1 places $E(\lambda, T) = \operatorname{null}(T - \lambda I_V) = \operatorname{null} S^1$ inside the union defining $G(\lambda, T)$, yielding $E(\lambda, T) \subseteq G(\lambda, T)$.

---
# Part 3
By [[Proof of Equivalent Conditions for Eigenvalues on Finite-Dimensional Spaces]] (which handles both $n = 0$ and $n \ge 1$), $\lambda \in \sigma(T)$ holds if and only if $E(\lambda, T) = \operatorname{null}(T - \lambda I_V) \neq \{0_V\}$.

- *Forward direction ($\lambda \in \sigma(T) \implies G(\lambda, T) \neq \{0_V\}$):* Suppose $\lambda \in \sigma(T)$. Then $E(\lambda, T) \neq \{0_V\}$, and the inclusion $E(\lambda, T) \subseteq G(\lambda, T)$ from Part 2 forces $G(\lambda, T) \neq \{0_V\}$.
- *Converse direction ($G(\lambda, T) \neq \{0_V\} \implies \lambda \in \sigma(T)$):* Suppose $G(\lambda, T) \neq \{0_V\}$ (which forces $n \ge 1$), and select $v \in G(\lambda, T) \setminus \{0_V\}$. By step 1, the set $\{k \in \mathbb{Z}_{\ge 1} : S^k v = 0_V\}$ is nonempty, so by the Well-Ordering Principle it possesses a least element $k_0 \ge 1$. Define $u := S^{k_0 - 1} v$ (with $S^0 = I_V$). By minimality of $k_0$, $u \neq 0_V$: if $k_0 = 1$, then $u = I_V v = v \neq 0_V$; if $k_0 > 1$, then $1 \le k_0 - 1 < k_0$, so $S^{k_0 - 1} v \neq 0_V$. Yet by [[Proof of Exponent Laws for Linear Operators]],
$$
\begin{gather}
(T - \lambda I_V)u = S\big(S^{k_0 - 1} v\big) = S^{k_0} v = 0_V, \tag{6}
\end{gather}
$$
so $u \in E(\lambda, T) \setminus \{0_V\}$, establishing $\lambda \in \sigma(T)$.

---
# Part 4
Applying [[Proof of Fitting Direct-Sum Decomposition of a Finite-Dimensional Space]] (specifically step 5 thereof) to the operator $S = T - \lambda I_V \in \mathcal{L}(V)$ yields
$$
\begin{gather}
V = \operatorname{null} S^n \oplus \operatorname{range} S^n. \tag{7}
\end{gather}
Substituting the identity $G(\lambda, T) = \operatorname{null} S^n$ from Part 1 into step 7 gives
$$
\begin{gather}
V = G(\lambda, T) \oplus \operatorname{range}(T - \lambda I_V)^n. \tag{8}
\end{gather}
$$

---
# Part 5
Assume $n \ge 1$. By [[Proof of Existence, Uniqueness, and Degree Bound of the Minimal Polynomial]], $T$ possesses a unique minimal polynomial $p_T \in \mathcal{P}(\mathbb{F})$. Suppose $p_T(z) = (z - \lambda)^r q(z)$ in $\mathcal{P}(\mathbb{F})$, where $r \ge 0$ is the multiplicity of $\lambda$ as a zero of $p_T$ and $q \in \mathcal{P}(\mathbb{F})$ satisfies $q(\lambda) \neq 0_{\mathbb{F}}$ (noting that $r = 0$ if and only if $p_T(\lambda) \neq 0_{\mathbb{F}}$, which by [[Proof of Identification of Eigenvalues with Zeros of the Minimal Polynomial]] holds if and only if $\lambda \notin \sigma(T)$).

Let $m \in \{0, 1, \dots, n\}$ be the ascent of $S$, that is, the smallest nonnegative integer satisfying $\operatorname{null} S^m = \operatorname{null} S^{m+1}$; this integer exists and satisfies $\operatorname{null} S^k = \operatorname{null} S^m$ for every integer $k \ge m$ by [[Proof of Stabilization of Null Spaces at Ambient Dimension]] and [[Proof of Strict Inclusion Until Stabilization of Null Spaces]]. In particular, because $n \ge m$, Part 1 yields
$$
\begin{gather}
G(\lambda, T) = \operatorname{null} S^n = \operatorname{null} S^m. \tag{9}
\end{gather}
$$
It remains to prove that $r = m$, which simultaneously establishes $r \le n$, identifies $r$ as the ascent of $S$, and transforms step 9 into $G(\lambda, T) = \operatorname{null} S^r$.

First consider the case $r = 0$. Then $\lambda \notin \sigma(T)$, so Part 3 gives $G(\lambda, T) = \{0_V\}$. Because $\{0_V\} = \operatorname{null} S^0 \subseteq \operatorname{null} S^1 \subseteq G(\lambda, T) = \{0_V\}$ (by [[Proof of Increasing Chain of Null Spaces of Operator Powers]] and Part 2), it follows that $\operatorname{null} S^0 = \operatorname{null} S^1 = \{0_V\}$. Hence $m = 0 = r \le n$ and $G(\lambda, T) = \{0_V\} = \operatorname{null} S^0 = \operatorname{null} S^r$.

Assume henceforth that $r \ge 1$.

**Proof that $m \le r$:** Let $v \in \operatorname{null} S^{r+1}$ be arbitrary, and define $u := S^r v \in V$. By [[Proof of Exponent Laws for Linear Operators]], $Su = S^{r+1} v = 0_V$, so $Tu = \lambda u$. If $u \neq 0_V$, then $u$ is an eigenvector of $T$ corresponding to $\lambda$, and Part 3 of [[Proof of Invariance of Null Spaces, Ranges, and Subspaces under Operator Polynomials]] gives $q(T)u = q(\lambda)u$; if $u = 0_V$, then $q(T)(0_V) = 0_V = q(\lambda)0_V$ by [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]] and [[Proof of Elementary Arithmetic Properties of Vector Spaces]]. Using the identity $\big((z - \lambda)^r\big)(T) = S^r$ from Part 2 together with multiplicativity and commutativity of operator polynomial evaluation ([[Proof of Algebraic Properties of Operator Polynomial Evaluation]]) yields
$$
\begin{gather}
q(\lambda) u = q(T) u = q(T)(S^r v) = \big(q(T) S^r\big) v = p_T(T) v = 0_{\mathcal{L}(V)} v = 0_V. \tag{10}
\end{gather}
$$
Because $q(\lambda) \neq 0_{\mathbb{F}}$, multiplying step 10 by $q(\lambda)^{-1}$ forces $S^r v = u = 0_V$, placing $v \in \operatorname{null} S^r$. Thus $\operatorname{null} S^{r+1} \subseteq \operatorname{null} S^r$. Combined with the reverse inclusion $\operatorname{null} S^r \subseteq \operatorname{null} S^{r+1}$ ([[Proof of Increasing Chain of Null Spaces of Operator Powers]]), this yields $\operatorname{null} S^r = \operatorname{null} S^{r+1}$. By minimality of the ascent $m$, $m \le r$.

**Proof that $r \le m$:** Set $U := \operatorname{null} S^m$ and $W := \operatorname{range} S^m$, both of which are subspaces of $V$ ([[Proof that the Null Space Is a Subspace]]; [[Proof that the Range Is a Subspace]]).
1. *Direct-sum splitting $V = U \oplus W$:* For any $w \in U \cap W$, write $w = S^m x$ for some $x \in V$; then $S^{2m} x = S^m w = 0_V$ ([[Proof of Exponent Laws for Linear Operators]]), so $x \in \operatorname{null} S^{2m} = \operatorname{null} S^m$ (since $2m \ge m$), giving $w = S^m x = 0_V$. Hence $U \cap W = \{0_V\}$. Applying [[Proof of the Dimension Formula for the Sum of Two Subspaces]] and [[Proof of the Fundamental Theorem of Linear Maps]] to $S^m$ yields $\dim(U + W) = \dim U + \dim W - 0 = \dim V$, so $U + W = V$ ([[Proof that a Subspace of Full Dimension Equals the Ambient Space]]), establishing $V = U \oplus W$ ([[Proof of Subadditivity of Dimension and Direct-Sum Equality Criterion]]).
2. *Invariance and injectivity on $W$:* Writing $S^m = h(T)$ for $h(z) := (z - \lambda)^m$ (as established in Part 2), Part 1 of [[Proof of Invariance of Null Spaces, Ranges, and Subspaces under Operator Polynomials]] shows that $W = \operatorname{range} h(T)$ is invariant under both $T$ and $S = T - \lambda I_V$, so $T|_W, S|_W \in \mathcal{L}(W)$ ([[Proof of Canonical Invariant Subspaces of a Linear Operator]]). Moreover, if $w \in W$ satisfies $(S|_W)w = 0_V$, write $w = S^m x$ ($x \in V$); then $S^{m+1} x = Sw = 0_V$, so $x \in \operatorname{null} S^{m+1} = \operatorname{null} S^m$, forcing $w = S^m x = 0_V$. Thus $\operatorname{null}(S|_W) = \{0_V\}$.
3. *Divisibility bound:* Let $p_{T|_W} \in \mathcal{P}(\mathbb{F})$ be the minimal polynomial of $T|_W \in \mathcal{L}(W)$ ([[Proof of Existence, Uniqueness, and Degree Bound of the Minimal Polynomial]]), and define $f(z) := (z - \lambda)^m p_{T|_W}(z) \in \mathcal{P}(\mathbb{F})$. By induction on $k \ge 0$, $(T|_W)^k w = T^k w$ for every $w \in W$ (the base case $k = 0$ holds because $I_W w = w = I_V w$, and the inductive step uses $T^k w \in W$ to give $(T|_W)^{k+1} w = (T|_W)(T^k w) = T(T^k w) = T^{k+1} w$); taking linear combinations yields $p_{T|_W}(T)w = p_{T|_W}(T|_W)w = 0_V$ for every $w \in W$. For an arbitrary $v \in V$, decompose $v = u + w$ with $u \in U = \operatorname{null} S^m$ and $w \in W$. Using linearity, commutativity, and multiplicativity of operator polynomial evaluation ([[Proof of Algebraic Properties of Operator Polynomial Evaluation]]) together with [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]] yields
$$
\begin{gather}
f(T)v = p_{T|_W}(T)(S^m u) + S^m\big(p_{T|_W}(T)w\big) = p_{T|_W}(T)(0_V) + S^m(0_V) = 0_V. \tag{11}
\end{gather}
$$
Step 11 establishes $f(T) = 0_{\mathcal{L}(V)}$. By [[Proof of Divisibility Characterization of Annihilating Polynomials]], $p_T$ divides $f$ in $\mathcal{P}(\mathbb{F})$, so there exists $g \in \mathcal{P}(\mathbb{F})$ such that
$$
\begin{gather}
(z - \lambda)^m p_{T|_W}(z) = g(z)\, p_T(z) = g(z)\, (z - \lambda)^r q(z). \tag{12}
\end{gather}
$$
Suppose for the sake of contradiction that $r > m$, so $r - m \ge 1$. Rearranging step 12 gives
$$
\begin{gather}
(z - \lambda)^m \Big(p_{T|_W}(z) - g(z)(z - \lambda)^{r - m} q(z)\Big) = 0_{\mathcal{P}(\mathbb{F})}. \tag{13}
\end{gather}
$$
Because $(z - \lambda)^m$ is monic of degree $m$, it is nonzero in $\mathcal{P}(\mathbb{F})$; hence the integral-domain property of polynomials ([[Proof of Degree Arithmetic and Integral-Domain Property of Polynomials]]) applied to step 13 yields $p_{T|_W}(z) = g(z)(z - \lambda)^{r - m} q(z)$. Evaluating at $z = \lambda$ (using $r - m \ge 1$) produces $p_{T|_W}(\lambda) = 0_{\mathbb{F}}$. By [[Proof of Identification of Eigenvalues with Zeros of the Minimal Polynomial]] applied to $T|_W \in \mathcal{L}(W)$, it follows that $\lambda \in \sigma(T|_W)$, meaning there exists $w \in W \setminus \{0_V\}$ with $T|_W w = \lambda w$, i.e., $(S|_W)w = 0_V$. (In particular, when $W = \{0_V\}$, $p_{T|_W} = 1_{\mathbb{F}}$ satisfies $p_{T|_W}(\lambda) = 1_{\mathbb{F}} \neq 0_{\mathbb{F}}$, which is already impossible.) This contradicts $\operatorname{null}(S|_W) = \{0_V\}$. Therefore $r \le m$.

Combining $m \le r$ and $r \le m$ yields $r = m \le n$. Thus $r$ is the ascent of $T - \lambda I_V$, and step 9 yields $G(\lambda, T) = \operatorname{null}(T - \lambda I_V)^r$.
$$\textbf{Q.E.D.}$$
