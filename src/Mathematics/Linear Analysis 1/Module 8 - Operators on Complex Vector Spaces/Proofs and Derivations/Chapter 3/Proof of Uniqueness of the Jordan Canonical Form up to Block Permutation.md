---
dg-publish: true
---
Let $V$ be a finite-dimensional vector space over the complex field $\mathbb{C}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]) with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and dimension $n := \dim V \ge 0$ ([[Chapter 3 - Dimension]]), let $T \in \mathcal{L}(V)$ be a linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]), and let $\mathcal{B}$ and $\mathcal{B}'$ be two Jordan bases of $V$ for $T$ (in the sense of [[Chapter 3 - Consequences of Generalized Eigenspace Decomposition]]; existence of at least one Jordan basis is guaranteed by [[Proof of Existence of a Jordan Basis and Jordan Canonical Form over C]]) with corresponding Jordan canonical form matrices
$$
\begin{gather}
\mathcal{M}(T, \mathcal{B}) = \operatorname{diag}\!\big(J_{s_1}(\alpha_1), \dots, J_{s_p}(\alpha_p)\big), \qquad \mathcal{M}(T, \mathcal{B}') = \operatorname{diag}\!\big(J_{s'_1}(\alpha'_1), \dots, J_{s'_q}(\alpha'_q)\big), \tag{1}
\end{gather}
$$
where $p, q \ge 0$ (with the empty $0 \times 0$ matrix when $p = 0$ or $q = 0$), $\alpha_1, \dots, \alpha_p, \alpha'_1, \dots, \alpha'_q \in \mathbb{C}$, and $s_1, \dots, s_p, s'_1, \dots, s'_q \ge 1$. Throughout, adopt the convention $(T - \lambda I_V)^0 := I_V$ for every $\lambda \in \mathbb{C}$. Taking $V = \mathbb{C}^3$ ($n = 3$) over $\mathbb{C}$ ([[Proof of Algebraic Properties of Fn]]) with standard basis $(e_1, e_2, e_3)$, operator $T(z_1, z_2, z_3) := (2z_1 + z_2, 2z_2, 5z_3)$, $\mathcal{B} = (e_1, e_2, e_3)$, and $\mathcal{B}' = (e_3, e_1, e_2)$—yielding $\mathcal{M}(T, \mathcal{B}) = \operatorname{diag}\!\big(J_2(2), J_1(5)\big)$ and $\mathcal{M}(T, \mathcal{B}') = \operatorname{diag}\!\big(J_1(5), J_2(2)\big)$, which differ by a transposition of the two blocks, while at $\lambda = 2$ one has $c_1(2, T) = 1 = m_g(2, T)$, maximum block size $2$ equal to the ascent of $T - 2I_V$ and the multiplicity of $2$ in $p_T(z) = (z - 2)^2(z - 5)$, and $\sum_{k \ge 1} k\, b_k(2, T) = \sum_{k \ge 1} c_k(2, T) = 2 = m_a(2, T)$ equal to the multiplicity of $2$ in $\chi_T(z) = (z - 2)^2(z - 5)$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

If $n = 0$, then $V = \{0_V\}$ ([[Chapter 3 - Dimension]]), so both $\mathcal{B}$ and $\mathcal{B}'$ are the empty basis with $p = q = 0$ blocks, $b_k(\lambda, \mathcal{B}) = b_k(\lambda, \mathcal{B}') = 0$ for all $\lambda \in \mathbb{C}$ and $k \ge 1$, and $\sigma(T) = \emptyset$; hence the block-permutation uniqueness and items 1, 2, and 3 hold vacuously. Assume henceforth that $n \ge 1$.

Because $\mathcal{M}(T, \mathcal{B})$ and $\mathcal{M}(T, \mathcal{B}')$ are $n \times n$ matrices with $n \ge 1$ and positive block sizes $s_i, s'_j \ge 1$, one has $\sum_{i=1}^p s_i = \sum_{j=1}^q s'_j = n$, whence $p \ge 1$, $q \ge 1$, and $1 \le s_i, s'_j \le n$ for all $i \in \{1, \dots, p\}$ and $j \in \{1, \dots, q\}$. Moreover, for each $i \in \{1, \dots, p\}$, letting $v_1 \in \mathcal{B}$ be the first basis vector of the $i$-th Jordan block, linear independence of $\mathcal{B}$ ensures $v_1 \neq 0_V$ and the first column of $J_{s_i}(\alpha_i)$ yields $Tv_1 = \alpha_i v_1$ ([[Chapter 3 - Matrices]]), so $\alpha_i \in \sigma(T)$; identically, $\alpha'_j \in \sigma(T)$ for all $j \in \{1, \dots, q\}$. By [[Proof of Finite-Dimensional Upper Bound on Distinct Eigenvalues]], the spectrum $\sigma(T)$ is finite.

For every scalar $\lambda \in \mathbb{C}$ and every integer $k \ge 1$, let $c_k(\lambda, \mathcal{B})$ and $b_k(\lambda, \mathcal{B})$ denote the numbers of indices $i \in \{1, \dots, p\}$ satisfying $(\alpha_i = \lambda,\, s_i \ge k)$ and $(\alpha_i = \lambda,\, s_i = k)$, respectively (so $c_k(\lambda, \mathcal{B})$ matches the cumulative count written $b_{\ge k}$ in [[Proof of Weyr-Ferrers Counting Formula for Jordan Block Sizes]]), and define $c_k(\lambda, \mathcal{B}')$ and $b_k(\lambda, \mathcal{B}')$ analogously over $j \in \{1, \dots, q\}$. Applying [[Proof of Weyr-Ferrers Counting Formula for Jordan Block Sizes]] first to $\mathcal{B}$ and then to $\mathcal{B}'$ yields, for every $\lambda \in \mathbb{C}$ and every integer $k \ge 1$,
$$
\begin{gather}
c_k(\lambda, \mathcal{B}) = \dim\operatorname{null}(T - \lambda I_V)^k - \dim\operatorname{null}(T - \lambda I_V)^{k-1} = c_k(\lambda, \mathcal{B}'), \\[2mm]
b_k(\lambda, \mathcal{B}) = 2\dim\operatorname{null}(T - \lambda I_V)^k - \dim\operatorname{null}(T - \lambda I_V)^{k-1} - \dim\operatorname{null}(T - \lambda I_V)^{k+1} = b_k(\lambda, \mathcal{B}'). \tag{2}
\end{gather}
$$
Because the middle expressions depend exclusively on $T$, $\lambda$, and $k$, both $c_k(\lambda, T) := c_k(\lambda, \mathcal{B})$ and $b_k(\lambda, T) := b_k(\lambda, \mathcal{B})$ are uniquely determined by $T$ independently of the choice of Jordan basis.

For each pair $(\lambda, k) \in \sigma(T) \times \{1, \dots, n\}$, define the index subsets
$$
\begin{gather}
I_{\lambda, k} := \{i \in \{1, \dots, p\} : (\alpha_i, s_i) = (\lambda, k)\}, \qquad I'_{\lambda, k} := \{j \in \{1, \dots, q\} : (\alpha'_j, s'_j) = (\lambda, k)\}. \tag{3}
\end{gather}
$$
Because every index $i \in \{1, \dots, p\}$ determines a unique ordered pair $(\alpha_i, s_i) \in \sigma(T) \times \{1, \dots, n\}$, the family $\{I_{\lambda, k}\}_{(\lambda, k) \in \sigma(T) \times \{1, \dots, n\}}$ is pairwise disjoint and its union equals $\{1, \dots, p\}$; likewise, $\{I'_{\lambda, k}\}_{(\lambda, k) \in \sigma(T) \times \{1, \dots, n\}}$ is pairwise disjoint and its union equals $\{1, \dots, q\}$. Summing $\lvert I_{\lambda, k} \rvert = b_k(\lambda, \mathcal{B}) = b_k(\lambda, \mathcal{B}') = \lvert I'_{\lambda, k} \rvert$ (from step 2) over the finite set $\sigma(T) \times \{1, \dots, n\}$ therefore gives
$$
\begin{gather}
p = \sum_{\lambda \in \sigma(T)} \sum_{k=1}^n b_k(\lambda, \mathcal{B}) = \sum_{\lambda \in \sigma(T)} \sum_{k=1}^n b_k(\lambda, \mathcal{B}') = q. \tag{4}
\end{gather}
$$
By steps 2, 3, and 4, $\lvert I_{\lambda, k} \rvert = \lvert I'_{\lambda, k} \rvert$ for every $(\lambda, k) \in \sigma(T) \times \{1, \dots, n\}$, so there exists a bijection $\pi_{\lambda, k} : I'_{\lambda, k} \to I_{\lambda, k}$ (the empty bijection $\emptyset \to \emptyset$ whenever both sets are empty). Because the two families in step 3 are each pairwise disjoint with unions equal to $\{1, \dots, p\}$ (using $q = p$), assigning $\pi(j) := \pi_{\lambda, k}(j)$ for the unique pair $(\lambda, k)$ with $j \in I'_{\lambda, k}$ defines a well-defined map $\pi : \{1, \dots, p\} \to \{1, \dots, p\}$. If $\pi(j_1) = \pi(j_2) = i$ with $j_1 \in I'_{\lambda_1, k_1}$ and $j_2 \in I'_{\lambda_2, k_2}$, then $i \in I_{\lambda_1, k_1} \cap I_{\lambda_2, k_2}$ forces $(\lambda_1, k_1) = (\lambda_2, k_2)$ by disjointness, and injectivity of $\pi_{\lambda_1, k_1}$ yields $j_1 = j_2$. For any $i \in \{1, \dots, p\}$, letting $(\lambda, k) := (\alpha_i, s_i)$, surjectivity of $\pi_{\lambda, k}$ supplies $j \in I'_{\lambda, k}$ with $\pi(j) = i$. Hence $\pi$ is a permutation of $\{1, \dots, p\}$ satisfying
$$
\begin{gather}
(\alpha'_j, s'_j) = (\alpha_{\pi(j)}, s_{\pi(j)}) \qquad \text{for all } j \in \{1, \dots, p\}, \tag{5}
\end{gather}
$$
so $J_{s'_j}(\alpha'_j) = J_{s_{\pi(j)}}(\alpha_{\pi(j)})$ for all $j \in \{1, \dots, p\}$. Consequently, $\mathcal{M}(T, \mathcal{B})$ and $\mathcal{M}(T, \mathcal{B}')$ are identical up to a permutation of their diagonal Jordan blocks. Conversely, if $\mathcal{M}(T, \mathcal{B})$ and $\mathcal{M}(T, \mathcal{B}')$ agree up to a permutation $\pi$ of their diagonal blocks satisfying step 5, then $\pi$ restricts to a bijection between $I'_{\lambda, k}$ and $I_{\lambda, k}$ for every $\lambda \in \mathbb{C}$ and $k \ge 1$, giving $b_k(\lambda, \mathcal{B}) = b_k(\lambda, \mathcal{B}')$; combined with the existence of at least one Jordan basis ([[Proof of Existence of a Jordan Basis and Jordan Canonical Form over C]]), this establishes the equivalence with uniqueness of $b_k(\lambda, T)$.

It remains to verify items 1, 2, and 3. Fix any eigenvalue $\lambda \in \sigma(T)$, and set $S := T - \lambda I_V \in \mathcal{L}(V)$. Since every block size satisfies $1 \le s_i \le n$, one has $b_k(\lambda, T) = c_k(\lambda, T) = 0$ for every integer $k > n$.

1. **Total Block Count:** Every Jordan block with eigenvalue $\lambda$ has size $s_i \ge 1$, so the total number of such blocks is $c_1(\lambda, T)$. Evaluating the cumulative formula in step 2 at $k = 1$, and noting that $\operatorname{null} S^0 = \operatorname{null} I_V = \{0_V\}$, gives
$$
\begin{gather}
c_1(\lambda, T) = \dim\operatorname{null} S - \dim\operatorname{null} I_V = \dim E(\lambda, T) = m_g(\lambda, T). \tag{6}
\end{gather}
$$
   Because $\lambda \in \sigma(T)$, [[Proof of Equivalent Conditions for Eigenvalues on Finite-Dimensional Spaces]] gives $E(\lambda, T) \neq \{0_V\}$, so step 6 also implies $c_1(\lambda, T) = m_g(\lambda, T) \ge 1$.

2. **Maximum Block Size:** Because $c_1(\lambda, T) \ge 1$, the finite set $\{s_i : 1 \le i \le p,\, \alpha_i = \lambda\}$ is nonempty, so its maximum $r := \max\{s_i : 1 \le i \le p,\, \alpha_i = \lambda\}$ exists and satisfies $1 \le r \le n$. For every integer $k \ge 1$, [[Proof of Increasing Chain of Null Spaces of Operator Powers]] gives $\operatorname{null} S^{k-1} \subseteq \operatorname{null} S^k$; by [[Proof that a Subspace of Full Dimension Equals the Ambient Space]], equality $\operatorname{null} S^{k-1} = \operatorname{null} S^k$ holds if and only if $\dim\operatorname{null} S^k - \dim\operatorname{null} S^{k-1} = 0$, which by step 2 is equivalent to $c_k(\lambda, T) = 0$. For each $k \in \{1, \dots, r\}$, there is at least one block with eigenvalue $\lambda$ and size $r \ge k$, so $c_k(\lambda, T) \ge 1$ and hence $\operatorname{null} S^{k-1} \subsetneq \operatorname{null} S^k$. For $k = r + 1$, no block with eigenvalue $\lambda$ has size at least $r + 1$, so $c_{r+1}(\lambda, T) = 0$ and hence $\operatorname{null} S^r = \operatorname{null} S^{r+1}$. Therefore $r$ is the smallest nonnegative integer $m$ satisfying $\operatorname{null} S^m = \operatorname{null} S^{m+1}$—that is, the ascent of $T - \lambda I_V$. By Part 2 of [[Proof of Minimal Polynomial Divides Characteristic Polynomial and Shares Identical Zeros]] (invoking Part 5 of [[Proof of Invariance, Stabilization, and Maximal-Exponent Characterization of Generalized Eigenspaces]]), the ascent of $T - \lambda I_V$ coincides with the multiplicity of $\lambda$ as a zero of the minimal polynomial $p_T$.

3. **Sum of Block Sizes:** Grouping the Jordan blocks with eigenvalue $\lambda$ by exact size $k \in \{1, \dots, n\}$ and noting that $b_k(\lambda, T) = c_k(\lambda, T) = 0$ for all $k > n$ yields $\sum_{i : \alpha_i = \lambda} s_i = \sum_{k=1}^n k\, b_k(\lambda, T) = \sum_{k \ge 1} k\, b_k(\lambda, T)$. Because $c_k(\lambda, T) = \sum_{j=k}^n b_j(\lambda, T)$ for each $k \in \{1, \dots, n\}$, interchanging the order of finite summation gives
$$
\begin{gather}
\sum_{k \ge 1} c_k(\lambda, T) = \sum_{k=1}^n \sum_{j=k}^n b_j(\lambda, T) = \sum_{j=1}^n \sum_{k=1}^j b_j(\lambda, T) = \sum_{j=1}^n j\, b_j(\lambda, T) = \sum_{k \ge 1} k\, b_k(\lambda, T). \tag{7}
\end{gather}
$$
   Telescoping the cumulative identity $c_k(\lambda, T) = \dim\operatorname{null} S^k - \dim\operatorname{null} S^{k-1}$ from step 2 over $k = 1, \dots, n$ and recalling $\operatorname{null} S^0 = \operatorname{null} I_V = \{0_V\}$ then produces
$$
\begin{gather}
\sum_{k=1}^n c_k(\lambda, T) = \dim\operatorname{null} S^n - \dim\operatorname{null} S^0 = \dim\operatorname{null} S^n = \dim G(\lambda, T) = m_a(\lambda, T), \tag{8}
\end{gather}
$$
   where the penultimate equality uses Part 1 of [[Proof of Invariance, Stabilization, and Maximal-Exponent Characterization of Generalized Eigenspaces]]. By Proposition 2 of [[Proof of Degree, Monicity, and Spectral Zero-Set of the Characteristic Polynomial]], $m_a(\lambda, T)$ coincides with the multiplicity of $\lambda$ as a zero of $\chi_T$. Combining steps 7 and 8 completes the proof.
$$\textbf{Q.E.D.}$$
