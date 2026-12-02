---
dg-publish: true
---
Let $V$ be a finite-dimensional vector space over the complex field $\mathbb{C}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]) with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and dimension $n := \dim V \ge 0$ ([[Chapter 3 - Dimension]]), let $T \in \mathcal{L}(V)$ be a linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]), and let $\mathcal{B}$ and $\mathcal{B}'$ be two Jordan bases of $V$ for $T$ ([[Proof of Existence of a Jordan Basis and Jordan Canonical Form over C]]) with corresponding Jordan canonical form matrices
$$
\begin{gather}
\mathcal{M}(T, \mathcal{B}) = \operatorname{diag}\!\big(J_{s_1}(\alpha_1), \dots, J_{s_p}(\alpha_p)\big), \qquad \mathcal{M}(T, \mathcal{B}') = \operatorname{diag}\!\big(J_{s'_1}(\alpha'_1), \dots, J_{s'_q}(\alpha'_q)\big), \tag{1}
\end{gather}
$$
where $\alpha_1, \dots, \alpha_p, \alpha'_1, \dots, \alpha'_q \in \mathbb{C}$ and $s_1, \dots, s_p, s'_1, \dots, s'_q \ge 1$. Taking $V = \mathbb{C}^3$ ($n = 3$) over $\mathbb{C}$ ([[Proof of Algebraic Properties of Fn]]) with $T(z_1, z_2, z_3) := (2z_1 + z_2, 2z_2, 5z_3)$, $\mathcal{B} = (e_1, e_2, e_3)$, and $\mathcal{B}' = (e_3, e_1, e_2)$—yielding $\mathcal{M}(T, \mathcal{B}) = \operatorname{diag}\!\big(J_2(2), J_1(5)\big)$ and $\mathcal{M}(T, \mathcal{B}') = \operatorname{diag}\!\big(J_1(5), J_2(2)\big)$, which differ by a transposition of the two blocks—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

If $n = 0$, then $V = \{0_V\}$ ([[Chapter 3 - Dimension]]), so both $\mathcal{B}$ and $\mathcal{B}'$ are the empty basis with $p = q = 0$ blocks, and the claim holds vacuously. Assume henceforth that $n \ge 1$.

For every scalar $\lambda \in \mathbb{C}$ and every integer $k \ge 1$, let $b_k(\lambda, \mathcal{B})$ denote the number of indices $i \in \{1, \dots, p\}$ such that $(\alpha_i, s_i) = (\lambda, k)$, and let $b_k(\lambda, \mathcal{B}')$ denote the number of indices $j \in \{1, \dots, q\}$ such that $(\alpha'_j, s'_j) = (\lambda, k)$. Applying [[Proof of Weyr-Ferrers Counting Formula for Jordan Block Sizes]] first to $\mathcal{B}$ and then to $\mathcal{B}'$ yields, for every $\lambda \in \mathbb{C}$ and every integer $k \ge 1$,
$$
\begin{gather}
b_k(\lambda, \mathcal{B}) = 2\dim\operatorname{null}(T - \lambda I_V)^k - \dim\operatorname{null}(T - \lambda I_V)^{k-1} - \dim\operatorname{null}(T - \lambda I_V)^{k+1} = b_k(\lambda, \mathcal{B}'), \tag{2}
\end{gather}
$$
because the middle expression depends exclusively on $T$, $\lambda$, and $k$, and is independent of the choice of Jordan basis.

Next observe that every block size satisfies $1 \le s_i \le n$ and $1 \le s'_j \le n$ (since $\sum_{i=1}^p s_i = \sum_{j=1}^q s'_j = n$), and every scalar $\alpha_i$ or $\alpha'_j$ appearing in step 1 is an eigenvalue of $T$ (as the first vector of each Jordan chain is a nonzero eigenvector for that scalar). By [[Proof of Finite-Dimensional Upper Bound on Distinct Eigenvalues]], the spectrum $\sigma(T)$ is finite. Summing step 2 over all $(\lambda, k) \in \sigma(T) \times \{1, \dots, n\}$ therefore gives
$$
\begin{gather}
p = \sum_{\lambda \in \sigma(T)} \sum_{k=1}^n b_k(\lambda, \mathcal{B}) = \sum_{\lambda \in \sigma(T)} \sum_{k=1}^n b_k(\lambda, \mathcal{B}') = q. \tag{3}
\end{gather}
$$

For each pair $(\lambda, k) \in \sigma(T) \times \{1, \dots, n\}$, define the index subsets
$$
\begin{gather}
I_{\lambda, k} := \{i \in \{1, \dots, p\} : (\alpha_i, s_i) = (\lambda, k)\}, \qquad I'_{\lambda, k} := \{j \in \{1, \dots, p\} : (\alpha'_j, s'_j) = (\lambda, k)\}. \tag{4}
\end{gather}
$$
By step 2, $\lvert I_{\lambda, k} \rvert = b_k(\lambda, \mathcal{B}) = b_k(\lambda, \mathcal{B}') = \lvert I'_{\lambda, k} \rvert$, so there exists a bijection $\pi_{\lambda, k} : I'_{\lambda, k} \to I_{\lambda, k}$. Because the families $\{I_{\lambda, k}\}_{(\lambda, k) \in \sigma(T) \times \{1, \dots, n\}}$ and $\{I'_{\lambda, k}\}_{(\lambda, k) \in \sigma(T) \times \{1, \dots, n\}}$ each partition $\{1, \dots, p\}$, the disjoint union of the maps $\pi_{\lambda, k}$ defines a permutation $\pi$ of $\{1, \dots, p\}$ such that
$$
\begin{gather}
(\alpha'_j, s'_j) = (\alpha_{\pi(j)}, s_{\pi(j)}) \qquad \text{for all } j \in \{1, \dots, p\}. \tag{5}
\end{gather}
Consequently, $\mathcal{M}(T, \mathcal{B})$ and $\mathcal{M}(T, \mathcal{B}')$ contain the exact same Jordan blocks up to permutation of the diagonal blocks.
$$\textbf{Q.E.D.}$$