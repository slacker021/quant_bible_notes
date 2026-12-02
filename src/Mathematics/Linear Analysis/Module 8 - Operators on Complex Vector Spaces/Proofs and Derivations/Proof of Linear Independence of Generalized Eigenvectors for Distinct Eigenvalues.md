---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be an arbitrary (not necessarily finite-dimensional) vector space over $\mathbb{F}$ with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), let $T \in \mathcal{L}(V)$ be a linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]), let $m \ge 1$ be a positive integer, let $\lambda_1, \dots, \lambda_m \in \mathbb{F}$ be pairwise distinct eigenvalues of $T$ ($\lambda_j \neq \lambda_k$ whenever $j \neq k$), and let $v_1, \dots, v_m \in V$ be corresponding nonzero generalized eigenvectors, meaning $v_k \in G(\lambda_k, T) \setminus \{0_V\}$ for every $k \in \{1, \dots, m\}$ (so for each $k$, there exists a positive integer $d_k \ge 1$ such that $(T - \lambda_k I_V)^{d_k} v_k = 0_V$). Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $T(x_1, x_2) := (x_1, 2x_2)$, $\lambda_1 := 1_{\mathbb{F}}$, $\lambda_2 := 2$, $v_1 := (1_{\mathbb{F}}, 0_{\mathbb{F}}) \in G(1_{\mathbb{F}}, T) \setminus \{0_V\}$, and $v_2 := (0_{\mathbb{F}}, 1_{\mathbb{F}}) \in G(2, T) \setminus \{0_V\}$—where $v_1, v_2$ is linearly independent—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Base Case ($m = 1$)
If $m = 1$, then $v_1 \neq 0_V$ by hypothesis. By [[Proof of Elementary Characterizations of Linear Independence]], the singleton list $(v_1)$ is linearly independent in $V$.

---
### General Case ($m \ge 2$)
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
Because $P$ is a product of polynomials in $T$, all factors in step 3 commute pairwise by [[Proof of Algebraic Properties of Operator Polynomial Evaluation]]. Consequently:
1. For every index $j \in \{1, \dots, m\} \setminus \{k\}$, $P$ can be written as $P = Q_j (T - \lambda_j I_V)^{d_j}$ for some $Q_j \in \mathcal{L}(V)$, so [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]] gives:
   $$
   \begin{gather}
   P v_j = Q_j\big((T - \lambda_j I_V)^{d_j} v_j\big) = Q_j(0_V) = 0_V. \tag{4}
   \end{gather}
   $$
2. For the index $k$, step 2 and step 3 yield:
   $$
   \begin{gather}
   P v_k = \left(\prod_{\substack{j=1 \\ j \neq k}}^{m} (T - \lambda_j I_V)^{d_j}\right) w. \tag{5}
   \end{gather}
   $$
   Since $Tw = \lambda_k w$, every factor satisfies $(T - \lambda_j I_V)w = Tw - \lambda_j w = (\lambda_k - \lambda_j)w$, and induction on $d_j \ge 1$ gives $(T - \lambda_j I_V)^{d_j} w = (\lambda_k - \lambda_j)^{d_j} w$. Substituting this into step 5 yields:
   $$
   \begin{gather}
   P v_k = \left(\prod_{\substack{j=1 \\ j \neq k}}^{m} (\lambda_k - \lambda_j)^{d_j}\right) w. \tag{6}
   \end{gather}
   $$

Applying $P$ to both sides of step 1 via [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]] and substituting step 4 and step 6 gives:
$$
\begin{gather}
0_V = P(0_V) = \sum_{j=1}^m a_j P v_j = a_k \left(\prod_{\substack{j=1 \\ j \neq k}}^{m} (\lambda_k - \lambda_j)^{d_j}\right) w. \tag{7}
\end{gather}
$$
Because $w \neq 0_V$, [[Proof of Elementary Arithmetic Properties of Vector Spaces]] forces the scalar coefficient in step 7 to equal $0_{\mathbb{F}}$. However, $a_k \neq 0_{\mathbb{F}}$, and $\lambda_k - \lambda_j \neq 0_{\mathbb{F}}$ for every $j \neq k$ because $\lambda_1, \dots, \lambda_m$ are pairwise distinct. Since $\mathbb{F}$ has no zero divisors ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), $a_k \prod_{j \neq k} (\lambda_k - \lambda_j)^{d_j} \neq 0_{\mathbb{F}}$, which contradicts step 7. Therefore $v_1, \dots, v_m$ is linearly independent.
$$\textbf{Q.E.D.}$$