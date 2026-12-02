---
dg-publish: true
---
Let $V$ be a finite-dimensional vector space over the complex field $\mathbb{C}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]) with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and dimension $n := \dim V \ge 0$ ([[Chapter 3 - Dimension]]), let $T \in \mathcal{L}(V)$ be an invertible linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]], [[Chapter 4 - Invertibility and Isomorphisms]]), let $k \in \mathbb{Z}_{\ge 1}$ be a positive integer, and let $S \in \mathcal{L}(V)$ be a $k$-th root of $T$ constructed as in [[Proof of Existence of Arbitrary Positive Integer Roots of Invertible Complex Operators]] (or, for $k = 2$, [[Proof of Existence of Square Roots of Invertible Complex Operators]]). Taking $V = \mathbb{C}^2$ ($n = 2$) over $\mathbb{C}$ ([[Proof of Algebraic Properties of Fn]]) with $k = 2$ and $T(z_1, z_2) := (4z_1 + z_2, 4z_2)$—where the constructed square root $S(z_1, z_2) := (2z_1 + \frac{1}{4}z_2, 2z_2)$ satisfies $S = P(T)$ for $P(z) := 2 + \frac{1}{4}(z - 4) = \frac{1}{4}z + 1$ and commutes with every $R \in \mathcal{L}(V)$ satisfying $RT = TR$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Cases ($n = 0$ or $k = 1$)
If $n = 0$, then $V = \{0_V\}$ ([[Chapter 3 - Dimension]]) and $\mathcal{L}(V) = \{0_{\mathcal{L}(V)}\}$, so $S = I_V = P(T)$ for $P(z) := 1 \in \mathcal{P}(\mathbb{C})$, and every $R \in \mathcal{L}(V)$ satisfies $RS = 0_{\mathcal{L}(V)} = SR$. If $k = 1$, then $S = T = P(T)$ for $P(z) := z \in \mathcal{P}(\mathbb{C})$, and any $R \in \mathcal{L}(V)$ satisfying $RT = TR$ immediately satisfies $RS = SR$. Assume henceforth that $n \ge 1$ and $k \ge 2$.

---
### Part 1: Polynomial Expressibility
By [[Proof of Existence of Eigenvalues on Finite-Dimensional Complex Vector Spaces]] and [[Proof of Finite-Dimensional Upper Bound on Distinct Eigenvalues]], $T$ has finitely many distinct eigenvalues $\lambda_1, \dots, \lambda_m \in \mathbb{C}$ ($m \ge 1$), each nonzero because $T$ is invertible. By [[Proof of Generalized Eigenspace Decomposition on Complex Vector Spaces]],
$$
\begin{gather}
V = G(\lambda_1, T) \oplus \cdots \oplus G(\lambda_m, T), \tag{1}
\end{gather}
$$
with $d_j := \dim G(\lambda_j, T) \ge 1$ for every $j \in \{1, \dots, m\}$ (Part 3 of [[Proof of Invariance, Stabilization, and Maximal-Exponent Characterization of Generalized Eigenspaces]]). By construction in [[Proof of Existence of Arbitrary Positive Integer Roots of Invertible Complex Operators]], on each $T$-invariant subspace $G(\lambda_j, T)$ there exist $\mu_j \in \mathbb{C}$ with $\mu_j^k = \lambda_j$ and $p_{k, d_j} \in \mathcal{P}(\mathbb{C})$ such that
$$
\begin{gather}
S|_{G(\lambda_j, T)} = \mu_j \, p_{k, d_j}\!\left(\lambda_j^{-1}(T - \lambda_j I_V)|_{G(\lambda_j, T)}\right). \tag{2}
\end{gather}
$$
For each $j \in \{1, \dots, m\}$, define the polynomial $q_j \in \mathcal{P}(\mathbb{C})$ ([[Chapter 1 - Polynomials and Factorization]]) by
$$
\begin{gather}
q_j(z) := \mu_j \, p_{k, d_j}\!\left(\lambda_j^{-1}(z - \lambda_j)\right). \tag{3}
\end{gather}
$$
Because $G(\lambda_j, T)$ is $T$-invariant, [[Proof of Algebraic Properties of Operator Polynomial Evaluation]] ensures that $q_j(T)$ leaves $G(\lambda_j, T)$ invariant and satisfies
$$
\begin{gather}
q_j(T)v_j = q_j(T|_{G(\lambda_j, T)}) v_j = S v_j \qquad \text{for all } v_j \in G(\lambda_j, T). \tag{4}
\end{gather}
$$

Next, construct spectral projection polynomials $e_1, \dots, e_m \in \mathcal{P}(\mathbb{C})$:
1. If $m = 1$, set $e_1(z) := 1 \in \mathcal{P}(\mathbb{C})$, so $e_1(T) = I_V$ acts as the identity on $G(\lambda_1, T) = V$.
2. If $m \ge 2$, then for each $j \in \{1, \dots, m\}$ define $f_j(z) := (z - \lambda_j)^{d_j}$ and $g_j(z) := \prod_{i \neq j} (z - \lambda_i)^{d_i}$ in $\mathcal{P}(\mathbb{C})$. Because $\lambda_1, \dots, \lambda_m$ are distinct, $f_j$ and $g_j$ share no common linear factor ([[Proof of Unique Linear Factorization of Complex Polynomials]]). By [[Proof of Bezout's Identity for Coprime Complex Polynomials]], there exist $a_j, b_j \in \mathcal{P}(\mathbb{C})$ such that $a_j(z) f_j(z) + b_j(z) g_j(z) = 1$. Define $e_j(z) := b_j(z) g_j(z) \in \mathcal{P}(\mathbb{C})$. By [[Proof of Algebraic Properties of Operator Polynomial Evaluation]], $e_j(T) = I_V - a_j(T) f_j(T)$.
   - For every $v_j \in G(\lambda_j, T)$, [[Proof of Restriction of Shifted Operators to Generalized Eigenspaces]] and [[Proof of Dimension Bound on Nilpotency Index]] give $f_j(T) v_j = (T - \lambda_j I_V)^{d_j} v_j = 0_V$, whence $e_j(T) v_j = v_j$.
   - For every $v_i \in G(\lambda_i, T)$ with $i \neq j$, the factor $(z - \lambda_i)^{d_i}$ divides $g_j(z)$, so $g_j(T) v_i = 0_V$ and consequently $e_j(T) v_i = b_j(T) g_j(T) v_i = 0_V$.

In either case ($m = 1$ or $m \ge 2$), define $P \in \mathcal{P}(\mathbb{C})$ by
$$
\begin{gather}
P(z) := \sum_{j=1}^m q_j(z) e_j(z). \tag{5}
\end{gather}
$$
For any $v \in V$, step 1 and [[Proof of Zero-Representation Criterion for Direct Sums]] give a unique decomposition $v = \sum_{i=1}^m v_i$ with $v_i \in G(\lambda_i, T)$. Applying $P(T)$ via [[Proof of Algebraic Properties of Operator Polynomial Evaluation]] and step 4 gives
$$
\begin{gather}
P(T)v = \sum_{i=1}^m \sum_{j=1}^m q_j(T) e_j(T) v_i = \sum_{i=1}^m q_i(T) v_i = \sum_{i=1}^m S v_i = Sv. \tag{6}
\end{gather}
$$
Thus $S = P(T)$ for $P \in \mathcal{P}(\mathbb{C})$.

---
### Part 2: Commutativity with Operators Commuting with $T$
Let $R \in \mathcal{L}(V)$ be any linear operator satisfying $RT = TR$. By induction on $r \ge 0$, $R T^r = T^r R$ for every integer $r \ge 0$. Writing $P(z) = \sum_{r=0}^d c_r z^r \in \mathcal{P}(\mathbb{C})$ from step 5 and applying linearity of operator composition ([[Chapter 1 - Vector Space of Linear Maps]], [[Proof of Algebraic Properties of Operator Polynomial Evaluation]]) yields
$$
\begin{gather}
RS = R P(T) = R \left(\sum_{r=0}^d c_r T^r\right) = \sum_{r=0}^d c_r R T^r = \sum_{r=0}^d c_r T^r R = \left(\sum_{r=0}^d c_r T^r\right) R = P(T) R = SR. \tag{7}
\end{gather}
$$
In particular, taking $R := T$ (which satisfies $TT = TT$) yields $TS = ST$.
$$\textbf{Q.E.D.}$$
