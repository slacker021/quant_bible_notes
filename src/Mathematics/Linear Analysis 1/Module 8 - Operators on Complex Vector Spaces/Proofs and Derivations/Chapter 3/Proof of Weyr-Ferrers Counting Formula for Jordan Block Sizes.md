---
dg-publish: true
---
Let $V$ be a finite-dimensional complex vector space ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]) with additive identity $0_V \in V$ and dimension $n := \dim V \ge 0$, let $T \in \mathcal{L}(V)$ be a linear operator on $V$, and let $\mathcal{B}$ be an arbitrary Jordan basis of $V$ for $T$ (existence of at least one such basis is guaranteed by the [[Proof of Existence of a Jordan Basis and Jordan Canonical Form over C|existence of a Jordan basis over the complex field]]). For any scalar $\lambda \in \mathbb{C}$ and any integer $k \ge 1$, let $c_k(\lambda, T)$ denote the number of Jordan blocks $J_s(\lambda)$ in $\mathcal{M}(T, \mathcal{B})$ of size $s \ge k$, and let $b_k(\lambda, T)$ denote the number of Jordan blocks $J_k(\lambda)$ in $\mathcal{M}(T, \mathcal{B})$ of exact size $k$, with $(T - \lambda I_V)^0 := I_V$ and $\operatorname{rank} S := \dim\operatorname{range} S$ for any $S \in \mathcal{L}(V)$. Taking $V = \mathbb{C}^3$ ($n = 3$) over $\mathbb{C}$ ([[Proof of Algebraic Properties of Fn]]) with $T(z_1, z_2, z_3) := (z_1 + z_2, z_2, z_3)$—whose standard-basis matrix is $\operatorname{diag}\!\big(J_2(1_{\mathbb{C}}), J_1(1_{\mathbb{C}})\big)$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

If $n = 0$, then $V = \{0_V\}$ ([[Chapter 3 - Dimension]]), $\mathcal{B} = ()$, and $c_k(\lambda, T) = b_k(\lambda, T) = 0$ for every $\lambda \in \mathbb{C}$ and every integer $k \ge 1$, while $\dim\operatorname{null}(T - \lambda I_V)^r = \operatorname{rank}(T - \lambda I_V)^r = 0$ for all integers $r \ge 0$. Both formulas in parts 1 and 2 therefore reduce identically to $0 = 0$, and basis independence in part 3 holds immediately since $0$ does not depend on $\mathcal{B}$. Assume henceforth that $n \ge 1$.

Because $\mathcal{B}$ is a Jordan basis of $V$ for $T$, the matrix $\mathcal{M}(T, \mathcal{B})$ is block diagonal with Jordan blocks $J_{s_1}(\alpha_1), \dots, J_{s_p}(\alpha_p)$ ($p \ge 1$, $\alpha_1, \dots, \alpha_p \in \mathbb{C}$, $s_1, \dots, s_p \ge 1$, and $\sum_{i=1}^p s_i = n$). Partitioning $\mathcal{B}$ into consecutive ordered sublists $\mathcal{C}_1, \dots, \mathcal{C}_p$ of lengths $s_1, \dots, s_p$ corresponding to these diagonal blocks and setting $U_i := \operatorname{span}(\mathcal{C}_i)$, reading off the columns of $\mathcal{M}(T, \mathcal{B})$ shows that if $\mathcal{C}_i = (v_{i,1}, \dots, v_{i,s_i})$, then $T v_{i,1} = \alpha_i v_{i,1} \in U_i$ and $T v_{i,r} = v_{i,r-1} + \alpha_i v_{i,r} \in U_i$ for $2 \le r \le s_i$. By linearity, each subspace $U_i$ is $T$-invariant with $\mathcal{M}(T|_{U_i}, \mathcal{C}_i) = J_{s_i}(\alpha_i)$. Moreover, because $\mathcal{B} = (\mathcal{C}_1, \dots, \mathcal{C}_p)$ is a basis of $V$, every vector in $V$ decomposes uniquely as a linear combination of elements of $\mathcal{B}$ and hence uniquely as a sum of vectors in $U_1, \dots, U_p$:
$$
\begin{gather}
V = U_1 \oplus U_2 \oplus \cdots \oplus U_p. \tag{1}
\end{gather}
$$

Fix an arbitrary scalar $\lambda \in \mathbb{C}$ and an integer $k \ge 0$. Because each subspace $U_i$ is $T$-invariant, it is $(T - \lambda I_V)$-invariant (since $Tu - \lambda u \in U_i$ for all $u \in U_i$). Induction on $k \ge 0$ shows that each $U_i$ is $(T - \lambda I_V)^k$-invariant and satisfies $\big((T - \lambda I_V)^k\big)|_{U_i} = \big((T - \lambda I_V)|_{U_i}\big)^k$ (at $k = 0$, $I_V|_{U_i} = I_{U_i} = \big((T - \lambda I_V)|_{U_i}\big)^0$; if the identity holds at $k$, then for $u \in U_i$, $(T - \lambda I_V)^{k+1} u = (T - \lambda I_V)\big((T - \lambda I_V)^k u\big) = (T - \lambda I_V)|_{U_i}\big(((T - \lambda I_V)|_{U_i})^k u\big) = \big((T - \lambda I_V)|_{U_i}\big)^{k+1} u$). For any $v \in V$, step 1 gives a unique decomposition $v = u_1 + \cdots + u_p$ with $u_i \in U_i$, and
$$
\begin{gather}
(T - \lambda I_V)^k v = \sum_{i=1}^p (T - \lambda I_V)^k u_i, \tag{2}
\end{gather}
$$
where $(T - \lambda I_V)^k u_i = \big((T - \lambda I_V)|_{U_i}\big)^k u_i \in U_i$ for each $i \in \{1, \dots, p\}$. By directness of the sum in step 1, $(T - \lambda I_V)^k v = 0_V$ if and only if $\big((T - \lambda I_V)|_{U_i}\big)^k u_i = 0_V$ for all $i \in \{1, \dots, p\}$. Because each $\operatorname{null}\big((T - \lambda I_V)|_{U_i}\big)^k$ is a subspace of $U_i$ and the sum in step 1 is direct, any zero sum of vectors chosen from these null spaces vanishes term by term, yielding
$$
\begin{gather}
\operatorname{null}(T - \lambda I_V)^k = \bigoplus_{i=1}^p \operatorname{null}\big((T - \lambda I_V)|_{U_i}\big)^k. \tag{3}
\end{gather}
$$
Since each summand in step 3 is a subspace of the finite-dimensional space $V$ (hence finite-dimensional), the [[Proof of Subadditivity of Dimension and Direct-Sum Equality Criterion|direct-sum dimension equality criterion]] gives
$$
\begin{gather}
\dim\operatorname{null}(T - \lambda I_V)^k = \sum_{i=1}^p \dim\operatorname{null}\big((T - \lambda I_V)|_{U_i}\big)^k. \tag{4}
\end{gather}
$$

Now evaluate $\dim\operatorname{null}\big((T - \lambda I_V)|_{U_i}\big)^k$ for each fixed $i \in \{1, \dots, p\}$ (writing $(v_1, \dots, v_{s_i})$ for $\mathcal{C}_i$ to lighten notation) in two mutually exclusive cases:

1. **Case $\alpha_i \neq \lambda$:** Write $A_i := (T - \lambda I_V)|_{U_i} \in \mathcal{L}(U_i)$. Then $A_i v_1 = (\alpha_i - \lambda) v_1$ and $A_i v_r = v_{r-1} + (\alpha_i - \lambda) v_r$ for $2 \le r \le s_i$. If $u = \sum_{r=1}^{s_i} c_r v_r \in \operatorname{null} A_i$, then
$$
\begin{gather}
0_V = A_i u = \sum_{r=1}^{s_i-1} \big((\alpha_i - \lambda) c_r + c_{r+1}\big) v_r + (\alpha_i - \lambda) c_{s_i} v_{s_i}, \tag{5}
\end{gather}
$$
where the first sum is empty (hence $0_V$) when $s_i = 1$. Because $\mathcal{C}_i$ is linearly independent and $\alpha_i - \lambda \neq 0_{\mathbb{C}}$, step 5 forces $c_{s_i} = 0_{\mathbb{C}}$, and then inductively (downward on $r$) $c_{s_i-1} = \cdots = c_1 = 0_{\mathbb{C}}$, so $\operatorname{null} A_i = \{0_V\}$. Because $U_i$ is finite-dimensional, $A_i$ is invertible by the [[Proof of Equivalence of Invertibility Injectivity and Surjectivity on Equidimensional Spaces|equivalence of invertibility and injectivity on finite-dimensional spaces]]. For $k = 0$, $A_i^0 = I_{U_i}$ is invertible; for $k \ge 1$, induction using [[Proof of Invertibility of Products of Operators|invertibility of products of operators]] shows that $A_i^k$ is invertible, hence injective, yielding
$$
\begin{gather}
\dim\operatorname{null}\big((T - \lambda I_V)|_{U_i}\big)^k = 0. \tag{6}
\end{gather}
$$

2. **Case $\alpha_i = \lambda$:** Write $N_i := (T - \lambda I_V)|_{U_i} \in \mathcal{L}(U_i)$, so $N_i v_1 = 0_V$ and $N_i v_r = v_{r-1}$ for $2 \le r \le s_i$. For each $r \in \{1, \dots, s_i\}$, induction on $j \ge 0$ establishes that $N_i^j v_r = v_{r-j}$ for $0 \le j \le r - 1$ (at $j = 0$, $N_i^0 v_r = v_r$; if $0 \le j < r - 1$, then $r - j \ge 2$, so $N_i^{j+1} v_r = N_i v_{r-j} = v_{r-j-1}$), and consequently $N_i^j v_r = N_i^{j-r}(N_i v_1) = 0_V$ for all $j \ge r$ (since $N_i^r v_r = N_i(N_i^{r-1} v_r) = N_i v_1 = 0_V$).
   - If $k \ge s_i$, then $k \ge r$ for every $r \in \{1, \dots, s_i\}$, so $N_i^k v_r = 0_V$ for all $r \in \{1, \dots, s_i\}$. Because $\mathcal{C}_i$ spans $U_i$, linearity yields $N_i^k = 0_{\mathcal{L}(U_i)}$, so $\operatorname{null} N_i^k = U_i$ and $\dim\operatorname{null} N_i^k = s_i$.
   - If $0 \le k < s_i$, then $N_i^k v_r = 0_V$ for $1 \le r \le k$ (vacuously for $k = 0$), whereas $N_i^k v_r = v_{r-k}$ for $k + 1 \le r \le s_i$. For any $u = \sum_{r=1}^{s_i} c_r v_r \in U_i$,
     $$
     \begin{gather}
     N_i^k u = \sum_{r=k+1}^{s_i} c_r v_{r-k}. \tag{7}
     \end{gather}
     $$
     Because $(v_1, \dots, v_{s_i-k})$ is linearly independent (as a sublist of the basis $\mathcal{C}_i$), step 7 vanishes if and only if $c_{k+1} = \cdots = c_{s_i} = 0_{\mathbb{C}}$. By uniqueness of basis expansion in $\mathcal{C}_i$, this holds if and only if $u \in \operatorname{span}(v_1, \dots, v_k)$ (with $\operatorname{span}() = \{0_V\}$ when $k = 0$). Since $(v_1, \dots, v_k)$ is linearly independent as a sublist of $\mathcal{C}_i$, it is a basis of $\operatorname{null} N_i^k$, so $\dim\operatorname{null} N_i^k = k$.

   Combining both subcases gives, for every $k \ge 0$,
   $$
   \begin{gather}
   \dim\operatorname{null}\big((T - \lambda I_V)|_{U_i}\big)^k = \min(k, s_i). \tag{8}
   \end{gather}
   $$

Substituting steps 6 and 8 into step 4 yields, for every $k \ge 0$,
$$
\begin{gather}
\dim\operatorname{null}(T - \lambda I_V)^k = \sum_{\substack{1 \le i \le p \\ \alpha_i = \lambda}} \min(k, s_i), \tag{9}
\end{gather}
$$
with the standard empty-sum convention $\sum_{\emptyset} = 0$ when no index $i$ satisfies $\alpha_i = \lambda$. For any integer $k \ge 1$ and any integer $s \ge 1$, the first difference $\min(k, s) - \min(k - 1, s)$ equals $1$ if $s \ge k$ (since then $s > k - 1$, giving $k - (k - 1) = 1$) and $0$ if $s < k$ (since then $s \le k - 1 < k$, giving $s - s = 0$). Subtracting step 9 at $k - 1$ from step 9 at $k$ therefore produces the cumulative block count $c_k(\lambda, T)$:
$$
\begin{gather}
c_k(\lambda, T) = \sum_{\substack{1 \le i \le p \\ \alpha_i = \lambda}} \big(\min(k, s_i) - \min(k - 1, s_i)\big) = \dim\operatorname{null}(T - \lambda I_V)^k - \dim\operatorname{null}(T - \lambda I_V)^{k-1}. \tag{10}
\end{gather}
$$
Applying the [[Proof of the Fundamental Theorem of Linear Maps|Fundamental Theorem of Linear Maps]] to $(T - \lambda I_V)^r$ on the $n$-dimensional space $V$ yields $\dim\operatorname{null}(T - \lambda I_V)^r = n - \operatorname{rank}(T - \lambda I_V)^r$ for every integer $r \ge 0$. Substituting this relation at $r = k$ and $r = k - 1$ into step 10 establishes the equivalent rank form of part 1:
$$
\begin{gather}
c_k(\lambda, T) = \operatorname{rank}(T - \lambda I_V)^{k-1} - \operatorname{rank}(T - \lambda I_V)^k. \tag{11}
\end{gather}
$$

For part 2, every Jordan block for $\lambda$ of size at least $k$ has either exact size $k$ or size at least $k + 1$ (mutually exclusively), so $c_k(\lambda, T) = b_k(\lambda, T) + c_{k+1}(\lambda, T)$. Rearranging and applying steps 10 and 11 at indices $k$ and $k + 1$ yields
$$
\begin{gather}
b_k(\lambda, T) = c_k(\lambda, T) - c_{k+1}(\lambda, T) = 2\dim\operatorname{null}(T - \lambda I_V)^k - \dim\operatorname{null}(T - \lambda I_V)^{k-1} - \dim\operatorname{null}(T - \lambda I_V)^{k+1}, \tag{12}
\end{gather}
$$
and equivalently $b_k(\lambda, T) = \operatorname{rank}(T - \lambda I_V)^{k-1} - 2\operatorname{rank}(T - \lambda I_V)^k + \operatorname{rank}(T - \lambda I_V)^{k+1}$.

Finally, for part 3, the right-hand sides of steps 10, 11, and 12 depend solely on the operator $T$, the scalar $\lambda$, and the integer $k$, with no dependence on the arbitrarily chosen Jordan basis $\mathcal{B}$. Hence both $c_k(\lambda, T)$ and $b_k(\lambda, T)$ are independent of the choice of Jordan basis $\mathcal{B}$.
$$\textbf{Q.E.D.}$$