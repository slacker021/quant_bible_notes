---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be an arbitrary (not necessarily finite-dimensional) vector space over $\mathbb{F}$ with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), let $T \in \mathcal{L}(V)$ be a linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]), let $m \ge 1$ be a positive integer, and let $\lambda_1, \dots, \lambda_m \in \mathbb{F}$ be pairwise distinct eigenvalues of $T$ ($\lambda_j \neq \lambda_k$ whenever $j \neq k$). Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $T(x_1, x_2) := (x_1, 2x_2)$, $\lambda_1 := 1_{\mathbb{F}}$, $\lambda_2 := 2$, $v_1 := (1_{\mathbb{F}}, 0_{\mathbb{F}})$, and $v_2 := (0_{\mathbb{F}}, 1_{\mathbb{F}})$—where $(T - 1_{\mathbb{F}} I_V)^k(x_1, x_2) = (0_{\mathbb{F}}, x_2)$ and $(T - 2 I_V)^k(x_1, x_2) = ((-1_{\mathbb{F}})^k x_1, 0_{\mathbb{F}})$ for all $k \ge 1$, so $G(1_{\mathbb{F}}, T) = \operatorname{span}(v_1)$, $G(2, T) = \operatorname{span}(v_2)$, the list $v_1, v_2$ is linearly independent, and $G(1_{\mathbb{F}}, T) \oplus G(2, T) = \mathbb{F}^2$ with $\dim G(1_{\mathbb{F}}, T) + \dim G(2, T) = 2 = \dim \mathbb{F}^2$—supplies an explicit non-degenerate witness satisfying the hypotheses of both parts simultaneously.

---
# Part 1
Suppose that $v_1, \dots, v_m \in V$ satisfy $v_k \in G(\lambda_k, T) \setminus \{0_V\}$ for every $k \in \{1, \dots, m\}$. By definition of $G(\lambda_k, T)$, for each $k \in \{1, \dots, m\}$ there exists a positive integer $d_k \ge 1$ such that $(T - \lambda_k I_V)^{d_k} v_k = 0_V$.

If $m = 1$, then $v_1 \neq 0_V$ by hypothesis. By Proposition 2 of [[Proof of Elementary Characterizations of Linear Independence]], the singleton list $v_1$ is linearly independent in $V$.

Assume now that $m \ge 2$, and suppose for the sake of contradiction that $v_1, \dots, v_m$ is linearly dependent. By [[Chapter 1 - Span and Linear Independence]], there exist scalars $a_1, \dots, a_m \in \mathbb{F}$, not all equal to $0_{\mathbb{F}}$, such that:
$$
\begin{gather}
a_1 v_1 + a_2 v_2 + \cdots + a_m v_m = 0_V. \tag{1}
\end{gather}
$$
Select an index $k \in \{1, \dots, m\}$ such that $a_k \neq 0_{\mathbb{F}}$. Because $v_k \in G(\lambda_k, T) \setminus \{0_V\}$, the set $\{d \in \mathbb{Z}_{\ge 1} : (T - \lambda_k I_V)^d v_k = 0_V\}$ is nonempty. By the well-ordering property of the positive integers, let $r_k \ge 1$ be the smallest positive integer such that $(T - \lambda_k I_V)^{r_k} v_k = 0_V$, and define:
$$
\begin{gather}
w := (T - \lambda_k I_V)^{r_k - 1} v_k, \tag{2}
\end{gather}
$$
where $(T - \lambda_k I_V)^0 := I_V$. If $r_k = 1$, then $w = v_k \neq 0_V$; if $r_k \ge 2$, then $w \neq 0_V$ by the minimality of $r_k$. In either case, $w \neq 0_V$ and $(T - \lambda_k I_V)w = (T - \lambda_k I_V)^{r_k} v_k = 0_V$, whence $Tw = \lambda_k w$.

Now define the linear operator $P \in \mathcal{L}(V)$ by:
$$
\begin{gather}
P := (T - \lambda_k I_V)^{r_k - 1} \prod_{\substack{j=1 \\ j \neq k}}^{m} (T - \lambda_j I_V)^{d_j}. \tag{3}
\end{gather}
$$
Interpreting $(T - \lambda_k I_V)^0 = I_V$ as the constant polynomial $1_{\mathbb{F}}$ evaluated at $T$ when $r_k = 1$, every factor in step 3 is a polynomial in $T$, so all factors commute pairwise by [[Proof of Algebraic Properties of Operator Polynomial Evaluation]]. Consequently:
1. For every index $j \in \{1, \dots, m\} \setminus \{k\}$, commutativity allows factoring $P = Q_j (T - \lambda_j I_V)^{d_j}$, where $Q_j \in \mathcal{L}(V)$ is the product of all remaining factors in step 3 (so $Q_j = (T - \lambda_k I_V)^{r_k - 1}$ when $m = 2$). Proposition 1 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]] then yields:
   $$
   \begin{gather}
   P v_j = Q_j\big((T - \lambda_j I_V)^{d_j} v_j\big) = Q_j(0_V) = 0_V. \tag{4}
   \end{gather}
   $$
2. For the index $k$, commutativity together with step 2 and step 3 yields:
   $$
   \begin{gather}
   P v_k = \left(\prod_{\substack{j=1 \\ j \neq k}}^{m} (T - \lambda_j I_V)^{d_j}\right) w. \tag{5}
   \end{gather}
   $$
   Fix any $j \in \{1, \dots, m\} \setminus \{k\}$. Because $Tw = \lambda_k w$, it follows that $(T - \lambda_j I_V)w = Tw - \lambda_j w = (\lambda_k - \lambda_j)w$. Induction on $d \ge 1$ establishes $(T - \lambda_j I_V)^d w = (\lambda_k - \lambda_j)^d w$: the base case $d = 1$ holds by the preceding identity, and if $(T - \lambda_j I_V)^d w = (\lambda_k - \lambda_j)^d w$, then homogeneity of $T - \lambda_j I_V$ yields $(T - \lambda_j I_V)^{d+1} w = (\lambda_k - \lambda_j)^d (T - \lambda_j I_V)w = (\lambda_k - \lambda_j)^{d+1} w$. Specializing to $d = d_j$ and applying the finite product in step 5 factor by factor (via induction on the number of factors and homogeneity of each factor) yields:
   $$
   \begin{gather}
   P v_k = \left(\prod_{\substack{j=1 \\ j \neq k}}^{m} (\lambda_k - \lambda_j)^{d_j}\right) w. \tag{6}
   \end{gather}
   $$

Applying $P$ to both sides of step 1 via Propositions 1 and 3 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]], substituting step 4 and step 6, and discarding the terms $a_j 0_V = 0_V$ for $j \neq k$ via Proposition 2 of [[Proof of Elementary Arithmetic Properties of Vector Spaces]] yields:
$$
\begin{gather}
0_V = P(0_V) = \sum_{j=1}^m a_j P v_j = a_k \left(\prod_{\substack{j=1 \\ j \neq k}}^{m} (\lambda_k - \lambda_j)^{d_j}\right) w. \tag{7}
\end{gather}
$$
Because $w \neq 0_V$, Proposition 5 of [[Proof of Elementary Arithmetic Properties of Vector Spaces]] forces the scalar coefficient in step 7 to equal $0_{\mathbb{F}}$. However, $a_k \neq 0_{\mathbb{F}}$, and $\lambda_k - \lambda_j \neq 0_{\mathbb{F}}$ for every $j \neq k$ because $\lambda_1, \dots, \lambda_m$ are pairwise distinct. Because $\mathbb{F}$ has no zero divisors ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), induction on the number of factors shows that any finite product of nonzero scalars in $\mathbb{F}$ is nonzero, whence $a_k \prod_{j \neq k} (\lambda_k - \lambda_j)^{d_j} \neq 0_{\mathbb{F}}$, contradicting step 7. Therefore $v_1, \dots, v_m$ is linearly independent.

---
# Part 2
First verify that for an arbitrary (possibly infinite-dimensional) vector space $V$, each generalized eigenspace $G(\lambda_j, T)$ ($j \in \{1, \dots, m\}$) is a subspace of $V$. Fix $j \in \{1, \dots, m\}$ and set $S_j := T - \lambda_j I_V \in \mathcal{L}(V)$ ([[Chapter 1 - Vector Space of Linear Maps]]). By definition, $G(\lambda_j, T) = \bigcup_{k=1}^{\infty} \operatorname{null} S_j^k$. By [[Proof of Increasing Chain of Null Spaces of Operator Powers]] applied to $S_j$ (which requires no finite-dimensionality assumption on $V$), the null spaces satisfy $\operatorname{null} S_j^k \subseteq \operatorname{null} S_j^{k+1}$ for every $k \ge 1$, so induction gives $\operatorname{null} S_j^{k_1} \subseteq \operatorname{null} S_j^{k_2}$ whenever $1 \le k_1 \le k_2$. Moreover, each $\operatorname{null} S_j^k$ is a subspace of $V$ by [[Proof that the Null Space Is a Subspace]]. The three conditions of [[Proof of the Subspace Criterion]] follow directly:
1. *Additive identity:* Because $\operatorname{null} S_j^1$ is a subspace of $V$, $0_V \in \operatorname{null} S_j^1 \subseteq G(\lambda_j, T)$.
2. *Closure under addition:* Given $u, v \in G(\lambda_j, T)$, there exist positive integers $k_1, k_2 \ge 1$ such that $u \in \operatorname{null} S_j^{k_1}$ and $v \in \operatorname{null} S_j^{k_2}$. Setting $K := \max\{k_1, k_2\} \ge 1$, monotonicity places both $u$ and $v$ in the subspace $\operatorname{null} S_j^K$, so $u + v \in \operatorname{null} S_j^K \subseteq G(\lambda_j, T)$.
3. *Closure under scalar multiplication:* Given $c \in \mathbb{F}$ and $u \in G(\lambda_j, T)$, there exists $k \ge 1$ with $u \in \operatorname{null} S_j^k$; because $\operatorname{null} S_j^k$ is a subspace, $cu \in \operatorname{null} S_j^k \subseteq G(\lambda_j, T)$.

Hence $G(\lambda_1, T), \dots, G(\lambda_m, T)$ are subspaces of $V$, so their sum $W := G(\lambda_1, T) + \cdots + G(\lambda_m, T)$ is a well-defined subspace of $V$ ([[Proof that Sum of Subspaces is the Smallest Containing Subspace]]).

To show that $W$ is a direct sum, apply [[Proof of Zero-Representation Criterion for Direct Sums]]. Suppose $u_1 \in G(\lambda_1, T), \dots, u_m \in G(\lambda_m, T)$ satisfy:
$$
\begin{gather}
u_1 + u_2 + \cdots + u_m = 0_V. \tag{8}
\end{gather}
$$
Define $J := \{j \in \{1, \dots, m\} : u_j \neq 0_V\}$, and suppose for the sake of contradiction that $J$ is nonempty. Listing the elements of $J$ in strictly increasing order as $j_1 < j_2 < \cdots < j_s$ (with $1 \le s \le m$), the scalars $\lambda_{j_1}, \dots, \lambda_{j_s}$ are pairwise distinct eigenvalues of $T$, and each $u_{j_t}$ belongs to $G(\lambda_{j_t}, T) \setminus \{0_V\}$. Discarding the summands equal to $0_V$ for $j \notin J$ from step 8 and using $u_{j_t} = 1_{\mathbb{F}} u_{j_t}$ gives:
$$
\begin{gather}
1_{\mathbb{F}} u_{j_1} + 1_{\mathbb{F}} u_{j_2} + \cdots + 1_{\mathbb{F}} u_{j_s} = 0_V. \tag{9}
\end{gather}
$$
Because $1_{\mathbb{F}} \neq 0_{\mathbb{F}}$, step 9 contradicts the linear independence of $u_{j_1}, \dots, u_{j_s}$ established by Part 1 (applied to the $s$ distinct eigenvalues $\lambda_{j_1}, \dots, \lambda_{j_s}$). Consequently $J$ is empty, meaning $u_1 = \cdots = u_m = 0_V$. By [[Proof of Zero-Representation Criterion for Direct Sums]], $G(\lambda_1, T) + \cdots + G(\lambda_m, T)$ is a direct sum in $V$.

Finally, assume that $V$ is finite-dimensional. By [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional]], each subspace $G(\lambda_j, T)$ ($j \in \{1, \dots, m\}$) is finite-dimensional. Because $W = G(\lambda_1, T) \oplus \cdots \oplus G(\lambda_m, T)$ is a direct sum of these finite-dimensional subspaces, Proposition 2 of [[Proof of Subadditivity of Dimension and Direct-Sum Equality Criterion]] yields:
$$
\begin{gather}
\dim W = \sum_{j=1}^m \dim G(\lambda_j, T). \tag{10}
\end{gather}
$$
Because $W$ is a subspace of the finite-dimensional space $V$, [[Proof of Monotonicity of Subspace Dimension]] gives $\dim W \le \dim V$. Combining this inequality with step 10 establishes:
$$
\begin{gather}
\sum_{j=1}^m \dim G(\lambda_j, T) \le \dim V. \tag{11}
\end{gather}
$$
$$\textbf{Q.E.D.}$$
