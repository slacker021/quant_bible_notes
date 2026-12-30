---
dg-publish: true
---
Let $V$ be a finite-dimensional vector space over $\mathbb{C}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]) with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and dimension $n := \dim V \ge 0$ ([[Chapter 3 - Dimension]]), and let $T \in \mathcal{L}(V)$ be a complex-linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]). Taking $V = \mathbb{C}^2$ ($n = 2$) over $\mathbb{C}$ ([[Proof of Algebraic Properties of Fn]]) with $T(z_1, z_2) := (z_1 + z_2, z_2)$—where $D := I_V$ is diagonalizable, $N(z_1, z_2) := (z_2, 0_{\mathbb{C}})$ is nilpotent ($N^2 = 0_{\mathcal{L}(V)}$), $T = D + N$, $DN = ND$, and the polynomials $q_D(z) := 2z - z^2$ and $q_N(z) := z^2 - z$ satisfy $q_D(0_{\mathbb{C}}) = q_N(0_{\mathbb{C}}) = 0_{\mathbb{C}}$, $q_D(T) = D$, and $q_N(T) = N$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

In the boundary case $n = 0$, $V = \{0_V\}$ and $\mathcal{L}(V) = \{0_{\mathcal{L}(V)}\}$ ([[Chapter 3 - Dimension]]). Setting $D := 0_{\mathcal{L}(V)}$ and $N := 0_{\mathcal{L}(V)}$ satisfies all three parts: $D$ is vacuously diagonalizable with the empty $0$-by-$0$ matrix, $N$ is nilpotent ($N^1 = 0_{\mathcal{L}(V)}$), $T = D + N$, $DN = ND = 0_{\mathcal{L}(V)}$, and the summand characterization holds vacuously with $m = 0$ (Part 1); any pair $(D', N')$ in $\mathcal{L}(V)$ satisfies $D' = N' = 0_{\mathcal{L}(V)} = D = N$ (Part 2); and $q_D = q_N = 0_{\mathcal{P}(\mathbb{C})}$ satisfy $q_D(0_{\mathbb{C}}) = q_N(0_{\mathbb{C}}) = 0_{\mathbb{C}}$ and $q_D(T) = q_N(T) = 0_{\mathcal{L}(V)}$, the sole subspace $\{0_V\}$ is $D$- and $N$-invariant, the sole operator $S = 0_{\mathcal{L}(V)}$ commutes with $D$ and $N$, $\sigma(D) = \emptyset = \sigma(T)$, and $E(\lambda, D) = \{0_V\} = G(\lambda, T)$ for every $\lambda \in \mathbb{C}$ (Part 3).

Assume henceforth that $n \ge 1$, so $V \neq \{0_V\}$. By [[Proof of Existence of Eigenvalues on Finite-Dimensional Complex Vector Spaces]] and [[Proof of Finite-Dimensional Upper Bound on Distinct Eigenvalues]], $T$ possesses finitely many distinct eigenvalues $\lambda_1, \dots, \lambda_m \in \mathbb{C}$ ($m \ge 1$). For each $j \in \{1, \dots, m\}$, $G(\lambda_j, T)$ is a nonzero $T$-invariant subspace of $V$ (Parts 2 and 3 of [[Proof of Invariance, Stabilization, and Maximal-Exponent Characterization of Generalized Eigenspaces]]), hence finite-dimensional ([[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional]]) with $d_j := \dim G(\lambda_j, T) \ge 1$ ([[Chapter 3 - Dimension]]). By [[Proof of Generalized Eigenspace Decomposition on Complex Vector Spaces]],
$$
\begin{gather}
V = G(\lambda_1, T) \oplus \cdots \oplus G(\lambda_m, T). \tag{1}
\end{gather}
$$

---
# Part 1
By step 1 and the definition of a direct sum ([[Chapter 3 - Subspaces, Sums, and Direct Sums]]), every vector $v \in V$ admits a unique representation $v = \sum_{j=1}^m v_j$ with $v_j \in G(\lambda_j, T)$ for each $j \in \{1, \dots, m\}$. Define $D : V \to V$ by
$$
\begin{gather}
D\!\left(\sum_{j=1}^m v_j\right) := \sum_{j=1}^m \lambda_j v_j \qquad \big(v_j \in G(\lambda_j, T)\big), \tag{2}
\end{gather}
$$
and set $N := T - D$, so that $T = D + N$. Because the decomposition in step 1 is unique, $D$ is well defined. For any $v = \sum_{j=1}^m v_j$, $w = \sum_{j=1}^m w_j$ ($v_j, w_j \in G(\lambda_j, T)$), and $\alpha, \beta \in \mathbb{C}$, subspace closure places $\alpha v_j + \beta w_j \in G(\lambda_j, T)$ for each $j$, and vector-space linearity ([[Chapter 2 - Axiomatic Vector Spaces and Elementary Properties]]) gives $\alpha v + \beta w = \sum_{j=1}^m (\alpha v_j + \beta w_j)$, so uniqueness and step 2 yield
$$
\begin{gather}
D(\alpha v + \beta w) = \sum_{j=1}^m \lambda_j (\alpha v_j + \beta w_j) = \alpha \sum_{j=1}^m \lambda_j v_j + \beta \sum_{j=1}^m \lambda_j w_j = \alpha Dv + \beta Dw. \tag{3}
\end{gather}
$$
Step 3 establishes $D \in \mathcal{L}(V)$ and consequently $N = T - D \in \mathcal{L}(V)$.

For each $j \in \{1, \dots, m\}$ and any $v_j \in G(\lambda_j, T)$, the unique decomposition of $v_j$ places $0_V$ in every summand $G(\lambda_k, T)$ with $k \neq j$, so step 2 gives $Dv_j = \lambda_j v_j \in G(\lambda_j, T)$. Thus $G(\lambda_j, T)$ is $D$-invariant with $D|_{G(\lambda_j, T)} = \lambda_j I_{G(\lambda_j, T)}$. Because $G(\lambda_j, T)$ is also $T$-invariant, it is $N$-invariant with $N|_{G(\lambda_j, T)} = (T - \lambda_j I_V)|_{G(\lambda_j, T)}$.

1. **Diagonalizability of $D$:** For each $j \in \{1, \dots, m\}$, choose a basis $\mathcal{B}_j$ of the finite-dimensional nonzero subspace $G(\lambda_j, T)$ ([[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces]]). Every vector $u \in \mathcal{B}_j$ is nonzero ([[Proof of Elementary Characterizations of Linear Independence]]) and satisfies $Du = \lambda_j u$, so $u$ is an eigenvector of $D$. By step 1 and Proposition 2 of [[Proof of Concatenation of Bases for Direct Sums]], the concatenation $\mathcal{B} := (\mathcal{B}_1, \dots, \mathcal{B}_m)$ is a basis of $V$ consisting of eigenvectors of $D$. Hence $D$ is diagonalizable ([[Proof of Equivalent Geometric Characterizations of Diagonalizability]] in [[Chapter 4 - Diagonalizable Operators]]).
2. **Nilpotency of $N$:** For any $N$-invariant subspace $U \subseteq V$, induction on $k \ge 0$ verifies the restriction-power identity $(N|_U)^k u = N^k u$ for all $u \in U$: at $k = 0$, $(N|_U)^0 u = I_U u = u = I_V u = N^0 u$; assuming the identity for $k \ge 0$, invariance gives $(N|_U)^k u \in U$, whence $(N|_U)^{k+1} u = N|_U\big((N|_U)^k u\big) = N(N^k u) = N^{k+1} u$. For each $j \in \{1, \dots, m\}$, set $N_j := N|_{G(\lambda_j, T)} = (T - \lambda_j I_V)|_{G(\lambda_j, T)} \in \mathcal{L}\big(G(\lambda_j, T)\big)$. By Part 1 of [[Proof of Restriction of Shifted Operators to Generalized Eigenspaces]] and Part 1 of [[Proof of Dimension Bound on Nilpotency Index]], $N_j^{d_j} = 0_{\mathcal{L}(G(\lambda_j, T))}$. Because $G(\lambda_j, T) \subseteq V$, one has $d_j \le n$ ([[Chapter 3 - Dimension]]), so $n - d_j \ge 0$, and [[Proof of Exponent Laws for Linear Operators]] yields $N_j^n = N_j^{n - d_j} N_j^{d_j} = 0_{\mathcal{L}(G(\lambda_j, T))}$. For any $v = \sum_{j=1}^m v_j \in V$ with $v_j \in G(\lambda_j, T)$, linearity of $N^n$ and the restriction-power identity give
   $$
   \begin{gather}
   N^n v = \sum_{j=1}^m N^n v_j = \sum_{j=1}^m N_j^n v_j = 0_V. \tag{4}
   \end{gather}
   $$
   Since $n \ge 1$, step 4 establishes $N^n = 0_{\mathcal{L}(V)}$, proving that $N$ is nilpotent.
3. **Commutativity $DN = ND$:** For each $j \in \{1, \dots, m\}$ and every $v_j \in G(\lambda_j, T)$, $T$-invariance of $G(\lambda_j, T)$ gives $T v_j \in G(\lambda_j, T)$, so step 2 yields $D(T v_j) = \lambda_j (T v_j) = T(\lambda_j v_j) = T(D v_j)$. By linearity over $v = \sum_{j=1}^m v_j$, $DT = TD$. Consequently,
   $$
   \begin{gather}
   DN = D(T - D) = DT - D^2 = TD - D^2 = (T - D)D = ND. \tag{5}
   \end{gather}
   $$
   Step 5 completes the existence verification.

---
# Part 2
Suppose $T = D' + N'$ for operators $D', N' \in \mathcal{L}(V)$ such that $D'$ is diagonalizable, $N'$ is nilpotent, and $D' N' = N' D'$. Then
$$
\begin{gather}
D' T = D'(D' + N') = (D')^2 + D' N' = (D')^2 + N' D' = (D' + N') D' = T D', \tag{6}
\end{gather}
$$
and similarly $N' T = N'(D' + N') = N' D' + (N')^2 = D' N' + (N')^2 = (D' + N') N' = T N'$.

For any operator $S \in \mathcal{L}(V)$ commuting with $T$ ($TS = ST$) and each $j \in \{1, \dots, m\}$, Part 2 of [[Proof of Subspace Invariance under Commuting Operators]] applied to the polynomial $z \mapsto (z - \lambda_j)^n$ guarantees that $G(\lambda_j, T) = \operatorname{null}(T - \lambda_j I_V)^n$ is invariant under $S$ (using Part 1 of [[Proof of Invariance, Stabilization, and Maximal-Exponent Characterization of Generalized Eigenspaces]]). Thus, for every $v_j \in G(\lambda_j, T)$, one has $S v_j \in G(\lambda_j, T)$, so step 2 gives $D(S v_j) = \lambda_j (S v_j) = S(\lambda_j v_j) = S(D v_j)$. By linearity over $v = \sum_{j=1}^m v_j$, $DS = SD$, and therefore $NS = (T - D)S = TS - DS = ST - SD = S(T - D) = SN$. Applying this observation to $S = D'$ and $S = N'$ via step 6 shows that $D'$ commutes with $D$ and $N'$ commutes with $N$.

Moreover, $T = D + N = D' + N'$ rearranges to
$$
\begin{gather}
D - D' = N' - N. \tag{7}
\end{gather}
$$
Because $D$ and $D'$ are commuting diagonalizable operators, Part 1 of [[Proof of Simultaneous Diagonalizability of Commuting Families]] in [[Chapter 5 - Commuting Operators]] supplies a basis $\mathcal{C}$ of $V$ with respect to which both $\mathcal{M}(D, \mathcal{C})$ and $\mathcal{M}(D', \mathcal{C})$ are diagonal. By [[Proof of Linearity of Matrix Representation]], $\mathcal{M}(D - D', \mathcal{C}) = \mathcal{M}(D, \mathcal{C}) - \mathcal{M}(D', \mathcal{C})$ has $0_{\mathbb{C}}$ in every off-diagonal entry and is therefore diagonal, proving that $D - D'$ is diagonalizable. Because $N$ and $N'$ are commuting nilpotent operators, Part 1 of [[Proof of Commuting Nilpotent Operators Form a Subspace Closed Under Products]] shows that $-N = (-1_{\mathbb{C}}) N$ is nilpotent; since $N'(-N) = -(N'N) = -(NN') = (-N)N'$, item 3 of Part 1 shows that $N' - N = N' + (-N)$ is nilpotent. Thus, by step 7, $A := D - D' = N' - N$ is both diagonalizable and nilpotent.

Because $n \ge 1$, Proposition 1 of [[Proof of Minimal Polynomial and Spectral Characterization of Nilpotent Operators]] gives $p_A(z) = z^k$ for some integer $k \in \{1, \dots, n\}$, while [[Proof of Minimal-Polynomial Characterization of Diagonalizability]] in [[Chapter 4 - Diagonalizable Operators]] guarantees that $p_A$ factors into distinct linear factors. If $k \ge 2$, then $z^k$ repeats the linear factor $z$, a contradiction; hence $k = 1$ and $p_A(z) = z$. Therefore $A = p_A(A) = 0_{\mathcal{L}(V)}$, which yields $D' = D$ and $N' = N$.

---
# Part 3
1. **Polynomial Realization with Zero Constant Term:** Construct $q_D, q_N \in \mathcal{P}(\mathbb{C})$ satisfying $q_D(0_{\mathbb{C}}) = q_N(0_{\mathbb{C}}) = 0_{\mathbb{C}}$, $q_D(T) = D$, and $q_N(T) = N$ by splitting on whether $0_{\mathbb{C}} \in \sigma(T)$.
   - *Case A ($0_{\mathbb{C}} \in \sigma(T)$):* Relabeling the distinct eigenvalues if necessary, let $\lambda_1 = 0_{\mathbb{C}}$. If $m = 1$, then step 2 gives $D = 0_{\mathcal{L}(V)}$ and $N = T$; setting $q_D(z) := 0_{\mathcal{P}(\mathbb{C})}$ and $q_N(z) := z$ yields $q_D(0_{\mathbb{C}}) = q_N(0_{\mathbb{C}}) = 0_{\mathbb{C}}$, $q_D(T) = D$, and $q_N(T) = N$. Assume now that $m \ge 2$. For each $j \in \{2, \dots, m\}$, define
     $$
     \begin{gather}
     f_j(z) := (z - \lambda_j)^{d_j}, \qquad g_j(z) := \prod_{\substack{k=1 \\ k \neq j}}^m (z - \lambda_k)^{d_k}. \tag{8}
     \end{gather}
     $$
     Both $f_j$ and $g_j$ are nonconstant ($\deg f_j = d_j \ge 1$ and $\deg g_j = \sum_{k \neq j} d_k \ge 1$). Because $\lambda_1, \dots, \lambda_m$ are distinct, the sole zero of $f_j$ in $\mathbb{C}$ is $\lambda_j$, whereas $g_j(\lambda_j) = \prod_{k \neq j} (\lambda_j - \lambda_k)^{d_k} \neq 0_{\mathbb{C}}$; hence $f_j$ and $g_j$ share no common zero in $\mathbb{C}$. By [[Proof of Bezout's Identity for Coprime Complex Polynomials]], there exist $a_j, b_j \in \mathcal{P}(\mathbb{C})$ such that $a_j(z) f_j(z) + b_j(z) g_j(z) = 1_{\mathbb{C}}$. Set $e_j(z) := b_j(z) g_j(z) \in \mathcal{P}(\mathbb{C})$ and define
     $$
     \begin{gather}
     q_D(z) := \sum_{j=2}^m \lambda_j e_j(z), \qquad q_N(z) := z - q_D(z). \tag{9}
     \end{gather}
     $$
     Since $\lambda_1 = 0_{\mathbb{C}}$ and $d_1 \ge 1$, the factor $z^{d_1}$ divides $g_j(z)$ for every $j \in \{2, \dots, m\}$, so $e_j(0_{\mathbb{C}}) = b_j(0_{\mathbb{C}}) g_j(0_{\mathbb{C}}) = 0_{\mathbb{C}}$; step 9 therefore yields $q_D(0_{\mathbb{C}}) = 0_{\mathbb{C}}$ and $q_N(0_{\mathbb{C}}) = 0_{\mathbb{C}}$.

     For each $j \in \{2, \dots, m\}$ and $r \in \{1, \dots, m\}$ with $v_r \in G(\lambda_r, T)$, note that $(T - \lambda_r I_V)^{d_r} v_r = N_r^{d_r} v_r = 0_V$ by Part 1 (from the restriction-power identity, Part 1 of [[Proof of Restriction of Shifted Operators to Generalized Eigenspaces]], and Part 1 of [[Proof of Dimension Bound on Nilpotency Index]]). If $r = j$, then $e_j(z) = 1_{\mathbb{C}} - a_j(z) f_j(z)$ and [[Proof of Algebraic Properties of Operator Polynomial Evaluation]] give $e_j(T) v_j = v_j - a_j(T) (T - \lambda_j I_V)^{d_j} v_j = v_j$. If $r \neq j$, then step 8 allows writing $g_j(z) = h_{j, r}(z)(z - \lambda_r)^{d_r}$ where $h_{j, r}(z) := \prod_{k \notin \{j, r\}} (z - \lambda_k)^{d_k}$ (empty product $1_{\mathbb{C}}$ when $m = 2$), so [[Proof of Algebraic Properties of Operator Polynomial Evaluation]] yields $e_j(T) v_r = b_j(T) h_{j, r}(T)(T - \lambda_r I_V)^{d_r} v_r = 0_V$. Therefore, for any $v = \sum_{r=1}^m v_r \in V$ ($v_r \in G(\lambda_r, T)$), linearity of polynomial evaluation ([[Proof of Algebraic Properties of Operator Polynomial Evaluation]]), $\lambda_1 = 0_{\mathbb{C}}$, step 2, and step 9 yield
     $$
     \begin{gather}
     q_D(T) v = \sum_{j=2}^m \lambda_j \sum_{r=1}^m e_j(T) v_r = \sum_{j=2}^m \lambda_j v_j = \sum_{r=1}^m \lambda_r v_r = Dv, \tag{10}
     \end{gather}
     $$
     so $q_D(T) = D$ and $q_N(T) = T - q_D(T) = T - D = N$.

   - *Case B ($0_{\mathbb{C}} \notin \sigma(T)$):* For each $j \in \{1, \dots, m\}$ (covering both $m = 1$ and $m \ge 2$), define
     $$
     \begin{gather}
     f_j(z) := (z - \lambda_j)^{d_j}, \qquad g_j(z) := z \prod_{\substack{k=1 \\ k \neq j}}^m (z - \lambda_k)^{d_k}, \tag{11}
     \end{gather}
     $$
     interpreting the product as $1_{\mathbb{C}}$ when $m = 1$. Both $f_j$ and $g_j$ are nonconstant ($\deg f_j = d_j \ge 1$ and $\deg g_j = 1 + \sum_{k \neq j} d_k \ge 1$). The sole zero of $f_j$ in $\mathbb{C}$ is $\lambda_j$, while $g_j(\lambda_j) = \lambda_j \prod_{k \neq j} (\lambda_j - \lambda_k)^{d_k} \neq 0_{\mathbb{C}}$ because $0_{\mathbb{C}} \notin \sigma(T)$ and $\lambda_1, \dots, \lambda_m$ are distinct; thus $f_j$ and $g_j$ share no common zero in $\mathbb{C}$. By [[Proof of Bezout's Identity for Coprime Complex Polynomials]], there exist $a_j, b_j \in \mathcal{P}(\mathbb{C})$ satisfying $a_j(z) f_j(z) + b_j(z) g_j(z) = 1_{\mathbb{C}}$. Setting $e_j(z) := b_j(z) g_j(z) \in \mathcal{P}(\mathbb{C})$ and defining
     $$
     \begin{gather}
     q_D(z) := \sum_{j=1}^m \lambda_j e_j(z), \qquad q_N(z) := z - q_D(z), \tag{12}
     \end{gather}
     $$
     the factor $z$ divides $g_j(z)$ for every $j \in \{1, \dots, m\}$, so $e_j(0_{\mathbb{C}}) = b_j(0_{\mathbb{C}}) g_j(0_{\mathbb{C}}) = 0_{\mathbb{C}}$, forcing $q_D(0_{\mathbb{C}}) = 0_{\mathbb{C}}$ and $q_N(0_{\mathbb{C}}) = 0_{\mathbb{C}}$. By the same evaluation as in Case A (using step 11, $(z - \lambda_r)^{d_r}$ divides $g_j(z)$ whenever $r \neq j$), $e_j(T) v_j = v_j$ and $e_j(T) v_r = 0_V$ for all $v_r \in G(\lambda_r, T)$ with $r \neq j$. Consequently, step 12 and linearity of polynomial evaluation ([[Proof of Algebraic Properties of Operator Polynomial Evaluation]]) yield $q_D(T) v = \sum_{j=1}^m \lambda_j \sum_{r=1}^m e_j(T) v_r = \sum_{j=1}^m \lambda_j v_j = Dv$ for every $v = \sum_{r=1}^m v_r \in V$, establishing $q_D(T) = D$ and $q_N(T) = T - q_D(T) = N$.

2. **Invariance and Commutation Consequences:** Let $U$ be any $T$-invariant subspace of $V$. Because $D = q_D(T)$ and $N = q_N(T)$ with $q_D, q_N \in \mathcal{P}(\mathbb{C})$, Part 2 of [[Proof of Invariance of Null Spaces, Ranges, and Subspaces under Operator Polynomials]] implies that $U$ is both $D$-invariant and $N$-invariant. Likewise, if $S \in \mathcal{L}(V)$ commutes with $T$ ($TS = ST$), then the commutativity identity proved in [[Proof of Subspace Invariance under Commuting Operators]] implies that $S$ commutes with $q_D(T) = D$ and with $q_N(T) = N$.

3. **Spectral Preservation ($\sigma(D) = \sigma(T)$ and $E(\lambda, D) = G(\lambda, T)$):** Fix an arbitrary scalar $\lambda \in \mathbb{C}$. For any $v \in V$, write $v = \sum_{j=1}^m v_j$ uniquely with $v_j \in G(\lambda_j, T)$ via step 1. By step 2,
   $$
   \begin{gather}
   (D - \lambda I_V) v = \sum_{j=1}^m (\lambda_j - \lambda) v_j, \tag{13}
   \end{gather}
   $$
   where $(\lambda_j - \lambda) v_j \in G(\lambda_j, T)$ for every $j \in \{1, \dots, m\}$. By step 1 and [[Proof of Zero-Representation Criterion for Direct Sums]], step 13 shows that $v \in E(\lambda, D) = \operatorname{null}(D - \lambda I_V)$ if and only if $(\lambda_j - \lambda) v_j = 0_V$ for every $j \in \{1, \dots, m\}$.
   - If $\lambda = \lambda_k$ for some $k \in \{1, \dots, m\}$, then $\lambda_j - \lambda_k \neq 0_{\mathbb{C}}$ for all $j \neq k$ by distinctness of the eigenvalues, so $(\lambda_j - \lambda_k) v_j = 0_V$ holds for all $j$ if and only if $v_j = 0_V$ for all $j \neq k$ (with $v_k \in G(\lambda_k, T)$ unconstrained). Hence $E(\lambda_k, D) = G(\lambda_k, T) \neq \{0_V\}$, which also places $\lambda_k \in \sigma(D)$.
   - If $\lambda \notin \{\lambda_1, \dots, \lambda_m\} = \sigma(T)$, then $\lambda_j - \lambda \neq 0_{\mathbb{C}}$ for every $j \in \{1, \dots, m\}$, forcing $v_j = 0_V$ for every $j$ and hence $v = 0_V$. Thus $E(\lambda, D) = \{0_V\}$ (so $\lambda \notin \sigma(D)$), while Part 3 of [[Proof of Invariance, Stabilization, and Maximal-Exponent Characterization of Generalized Eigenspaces]] gives $G(\lambda, T) = \{0_V\} = E(\lambda, D)$.

   Therefore $E(\lambda, D) = G(\lambda, T)$ for every $\lambda \in \mathbb{C}$, and $\sigma(D) = \{\lambda_1, \dots, \lambda_m\} = \sigma(T)$.
$$\textbf{Q.E.D.}$$
