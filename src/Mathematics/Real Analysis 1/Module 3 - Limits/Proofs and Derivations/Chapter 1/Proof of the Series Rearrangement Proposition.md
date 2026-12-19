---
dg-publish: true
---
# Proposition 1
Let $\sum_{n=1}^\infty x_n$ be an absolutely convergent series of real numbers with sum $S \in \mathbb{R}$, so that $\sum_{n=1}^\infty |x_n| < \infty$, and let $\sigma: \mathbb{N} \to \mathbb{N}$ be an arbitrary bijection representing a rearrangement of the series indices.

First, consider the case where all terms are non-negative ($x_n \ge 0$ for all $n \in \mathbb{N}$). For each $m \in \mathbb{N}$, define the $m$-th partial sum of the rearranged series:
$$
\begin{gather}
T_m := \sum_{k=1}^m x_{\sigma(k)} \tag{1}
\end{gather}
$$
Define the index $N_m := \max\{\sigma(1), \sigma(2), \dots, \sigma(m)\} \in \mathbb{N}$. Because every term $x_n$ is non-negative, the partial sum $T_m$ is bounded above by the $N_m$-th partial sum of the original series:
$$
\begin{gather}
T_m = \sum_{k=1}^m x_{\sigma(k)} \le \sum_{n=1}^{N_m} x_n \le \sum_{n=1}^\infty x_n = S \tag{2}
\end{gather}
$$
Step 2 establishes that the sequence of partial sums $\{T_m\}$ is monotonically nondecreasing and bounded above by $S$. By the [[Proof of Weierstrass Theorem on Monotonic Sequences|Weierstrass Theorem on Monotonic Sequences]], the rearranged series converges to a sum $S' \le S$. Reversing the roles of the two series by viewing the original series as a rearrangement of the rearranged series via the inverse bijection $\sigma^{-1}: \mathbb{N} \to \mathbb{N}$ yields $S \le S'$. Consequently, $S' = S$.

Now consider an arbitrary absolutely convergent series $\sum_{n=1}^\infty x_n$. Because $|x_n| \ge 0$ for all $n \in \mathbb{N}$ and $\sum_{n=1}^\infty |x_n| < \infty$, applying the non-negative rearrangement result directly to $\sum_{n=1}^\infty |x_n|$ yields:
$$
\begin{gather}
\sum_{k=1}^\infty |x_{\sigma(k)}| = \sum_{n=1}^\infty |x_n| < \infty \tag{3}
\end{gather}
$$
Step 3 establishes that the rearranged series $\sum_{k=1}^\infty x_{\sigma(k)}$ converges absolutely.

Next, define the positive and negative components of each term:
$$
\begin{gather}
x_n^+ := \max(x_n, 0) = \frac{|x_n| + x_n}{2} \quad \text{and} \quad x_n^- := \max(-x_n, 0) = \frac{|x_n| - x_n}{2} \tag{4}
\end{gather}
$$
Because $0 \le x_n^+ \le |x_n|$ and $0 \le x_n^- \le |x_n|$, both series $\sum_{n=1}^\infty x_n^+$ and $\sum_{n=1}^\infty x_n^-$ converge by the [[Proof of the Standard Comparison Test|Standard Comparison Test]]. Applying the non-negative rearrangement result to each series independently yields:
$$
\begin{gather}
\sum_{k=1}^\infty x_{\sigma(k)}^+ = \sum_{n=1}^\infty x_n^+ \quad \text{and} \quad \sum_{k=1}^\infty x_{\sigma(k)}^- = \sum_{n=1}^\infty x_n^- \tag{5}
\end{gather}
$$
By the [[Proof of Arithmetic Properties of Series|difference rule for convergent series]], step 5 establishes that:
$$
\begin{gather}
\sum_{k=1}^\infty x_{\sigma(k)} = \sum_{k=1}^\infty (x_{\sigma(k)}^+ - x_{\sigma(k)}^-) = \sum_{k=1}^\infty x_{\sigma(k)}^+ - \sum_{k=1}^\infty x_{\sigma(k)}^- = \sum_{n=1}^\infty x_n^+ - \sum_{n=1}^\infty x_n^- = S \tag{6}
\end{gather}
$$
Thus, every rearrangement of an absolutely convergent series converges absolutely to the identical sum $S$.

---
# Proposition 2
Let $\sum_{n=1}^\infty x_n$ be a conditionally convergent series of real numbers, meaning that $\sum_{n=1}^\infty x_n$ converges to a finite sum while $\sum_{n=1}^\infty |x_n| = +\infty$.

Define $x_n^+ := \frac{|x_n| + x_n}{2}$ and $x_n^- := \frac{|x_n| - x_n}{2}$ as in step 4, so that for every $n \in \mathbb{N}$:
$$
\begin{gather}
|x_n| = 2x_n^+ - x_n = 2x_n^- + x_n \tag{7}
\end{gather}
$$
If $\sum_{n=1}^\infty x_n^+$ converged, then by the [[Proof of Arithmetic Properties of Series|Arithmetic Properties of Series]], step 7 would imply that $\sum_{n=1}^\infty |x_n| = \sum_{n=1}^\infty (2x_n^+ - x_n)$ converges, contradicting conditional convergence. Symmetrically, if $\sum_{n=1}^\infty x_n^-$ converged, then $\sum_{n=1}^\infty |x_n| = \sum_{n=1}^\infty (2x_n^- + x_n)$ would converge, a contradiction. Because $x_n^+ \ge 0$ and $x_n^- \ge 0$ for all $n \in \mathbb{N}$, the partial sums of both series are monotonically nondecreasing and unbounded above; consequently:
$$
\begin{gather}
\sum_{n=1}^\infty x_n^+ = +\infty \quad \text{and} \quad \sum_{n=1}^\infty x_n^- = +\infty \tag{8}
\end{gather}
$$
If only finitely many terms satisfied $x_n > 0$ (respectively $x_n < 0$), then $\sum_{n=1}^\infty x_n^+$ (respectively $\sum_{n=1}^\infty x_n^-$) would reduce to a finite sum and converge, contradicting step 8. Hence $\{x_n\}$ contains infinitely many strictly positive terms and infinitely many strictly negative terms.

Let $\{a_i\}_{i=1}^\infty$ be the strictly increasing sequence of all indices $n \in \mathbb{N}$ with $x_n \ge 0$ (including all zero terms), and let $\{b_j\}_{j=1}^\infty$ be the strictly increasing sequence of all indices $n \in \mathbb{N}$ with $x_n < 0$. Both sequences are infinite, disjoint, and partition $\mathbb{N}$. Define $p_i := x_{a_i} \ge 0$ and $q_j := -x_{b_j} > 0$ for all $i, j \in \mathbb{N}$. Because omitting or inserting zero terms does not alter the divergence of a series of non-negative terms, step 8 yields:
$$
\begin{gather}
\sum_{i=1}^\infty p_i = +\infty \quad \text{and} \quad \sum_{j=1}^\infty q_j = +\infty \tag{9}
\end{gather}
$$
Concurrently, the convergence of $\sum_{n=1}^\infty x_n$ requires by the [[Proof of the Cauchy Convergence Criterion for a Series|Necessary Condition for Series Convergence]] that $\lim_{n \to \infty} x_n = 0$. Since $\{p_i\}$ and $\{-q_j\}$ are subsequences of $\{x_n\}$:
$$
\begin{gather}
\lim_{i \to \infty} p_i = 0 \quad \text{and} \quad \lim_{j \to \infty} q_j = 0 \tag{10}
\end{gather}
$$

## Convergence to an Arbitrary Finite Limit $M \in \mathbb{R}$
Let $M \in \mathbb{R}$ be arbitrary. Construct strictly increasing sequences of positive integers $\{k_r\}_{r=1}^\infty$ and $\{m_r\}_{r=1}^\infty$ by induction as follows:
- **Base step ($r = 1$):** Because $\sum_{i=1}^\infty p_i = +\infty$ by step 9, the set $\{k \in \mathbb{N} : \sum_{i=1}^k p_i > M\}$ is non-empty; let $k_1 \ge 1$ be its minimum, and set $P_1 := \sum_{i=1}^{k_1} p_i > M$ (note that if $M < 0$, then $p_1 \ge 0 > M$ gives $k_1 = 1$). Because $\sum_{j=1}^\infty q_j = +\infty$, the set $\{m \in \mathbb{N} : P_1 - \sum_{j=1}^m q_j < M\}$ is non-empty; let $m_1 \ge 1$ be its minimum, and set $Q_1 := P_1 - \sum_{j=1}^{m_1} q_j < M$. Since $P_1 > M$, the minimality of $m_1$ implies $Q_1 + q_{m_1} \ge M > Q_1$, so $M - q_{m_1} \le Q_1 < M$.
- **Inductive step ($r \ge 1$):** Given $k_r, m_r \in \mathbb{N}$ with $Q_r := \sum_{i=1}^{k_r} p_i - \sum_{j=1}^{m_r} q_j$ satisfying $M - q_{m_r} \le Q_r < M$, removing finitely many terms from the divergent series in step 9 leaves $\sum_{i=k_r+1}^\infty p_i = +\infty$ and $\sum_{j=m_r+1}^\infty q_j = +\infty$. Define $k_{r+1}$ as the minimum integer $k > k_r$ such that $P_{r+1} := Q_r + \sum_{i=k_r+1}^k p_i > M$, and then define $m_{r+1}$ as the minimum integer $m > m_r$ such that $Q_{r+1} := P_{r+1} - \sum_{j=m_r+1}^m q_j < M$.

Because $Q_r < M < P_{r+1}$ and $Q_{r+1} < M$, minimality of $k_{r+1}$ and $m_{r+1}$ yields $P_{r+1} - p_{k_{r+1}} \le M < P_{r+1}$ and $Q_{r+1} + q_{m_{r+1}} \ge M > Q_{r+1}$, hence for every $r \ge 1$:
$$
\begin{gather}
M < P_{r+1} \le M + p_{k_{r+1}} \quad \text{and} \quad M - q_{m_{r+1}} \le Q_{r+1} < M \tag{11}
\end{gather}
$$
Form the rearranged series by alternating positive blocks $(p_{k_{r-1}+1}, \dots, p_{k_r})$ (with $k_0 := 0$) and negative blocks $(-q_{m_{r-1}+1}, \dots, -q_{m_r})$ (with $m_0 := 0$). Every block is finite and contains at least one term ($k_r \ge r$ and $m_r \ge r$), so $k_r \to \infty$ and $m_r \to \infty$. Consequently, every index in $\{a_i\}_{i=1}^\infty$ and $\{b_j\}_{j=1}^\infty$ appears exactly once, defining a bijection $\sigma: \mathbb{N} \to \mathbb{N}$.

Let $S_n := \sum_{l=1}^n x_{\sigma(l)}$ denote the $n$-th partial sum of the rearranged series. Because $p_i \ge 0$, the partial sums inside positive block $r+1$ ($r \ge 1$) increase monotonically from $Q_r$ to $P_{r+1}$; combining this with step 11 (and $M - q_{m_1} \le Q_1 < M$ for $r = 1$) gives $M - q_{m_r} \le Q_r \le S_n \le P_{r+1} \le M + p_{k_{r+1}}$, and hence:
$$
\begin{gather}
0 \le |S_n - M| \le \max(q_{m_r}, p_{k_{r+1}}) \tag{12}
\end{gather}
$$
Similarly, because $-q_j < 0$, the partial sums inside negative block $r$ ($r \ge 2$, and also $r = 1$ when $M \ge 0$) decrease monotonically from $P_r$ to $Q_r$; step 11 gives $M - q_{m_r} \le Q_r \le S_n \le P_r \le M + p_{k_r}$, and hence:
$$
\begin{gather}
0 \le |S_n - M| \le \max(p_{k_r}, q_{m_r}) \tag{13}
\end{gather}
$$
Because every block is finite, the block index $r = r(n) \to \infty$ as $n \to \infty$, so $k_r \to \infty$, $k_{r+1} \to \infty$, and $m_r \to \infty$. By step 10, the upper bounds in steps 12 and 13 converge to $0$ as $n \to \infty$. Applying the [[Proof of Inequalities Involving Limits|Squeeze Theorem]] yields $\lim_{n \to \infty} |S_n - M| = 0$, proving that $\sum_{l=1}^\infty x_{\sigma(l)} = M$.

## Divergence to $+\infty$, $-\infty$, and Oscillation Without Limit
- **Divergence to $+\infty$:** Set $k_0 := 0$. Inductively for each $r \ge 1$, because $\sum_{i=k_{r-1}+1}^\infty p_i = +\infty$ by step 9, choose the smallest integer $k_r > k_{r-1}$ such that:
$$
\begin{gather}
\sum_{i=1}^{k_r} p_i - \sum_{j=1}^{r-1} q_j > r + q_r \tag{14}
\end{gather}
$$
Form the rearranged series by alternating the finite positive block $(p_{k_{r-1}+1}, \dots, p_{k_r})$ with the single negative term $-q_r$ for each $r \ge 1$. Because $k_r \ge r \to \infty$ and every $q_r$ appears in order, this defines a bijection $\sigma: \mathbb{N} \to \mathbb{N}$. After appending $-q_r$, step 14 ensures the partial sum is $Q_r := \sum_{i=1}^{k_r} p_i - \sum_{j=1}^r q_j > r$. During positive block $r+1$, adding non-negative terms $p_i \ge 0$ maintains $S_n \ge Q_r > r$, and appending $-q_{r+1}$ yields $Q_{r+1} > r+1 > r$. By induction, $S_n > r$ for all $n \ge k_r + r$, so $\lim_{n \to \infty} S_n = +\infty$.

- **Divergence to $-\infty$:** Because $\sum_{n=1}^\infty (-x_n)$ is also conditionally convergent by the [[Proof of Arithmetic Properties of Series|Arithmetic Properties of Series]], applying the preceding $+\infty$ construction to $\sum_{n=1}^\infty (-x_n)$ produces a bijection $\sigma: \mathbb{N} \to \mathbb{N}$ whose partial sums satisfy $\lim_{n \to \infty} \sum_{l=1}^n (-x_{\sigma(l)}) = +\infty$. Consequently, $\lim_{n \to \infty} \sum_{l=1}^n x_{\sigma(l)} = -\infty$.

- **Oscillation without limit:** Fix two distinct real numbers $\alpha < \beta$ (e.g., $\alpha = 0$ and $\beta = 1$). Repeat the alternating block construction for finite limits, choosing each $k_r > k_{r-1}$ minimal so that $P_r > \beta$ and each $m_r > m_{r-1}$ minimal so that $Q_r < \alpha$. By step 9, every block is finite and contains at least one term, so $k_r, m_r \to \infty$ and the ordering defines a bijection $\sigma: \mathbb{N} \to \mathbb{N}$. Because the sequence of partial sums $\{S_n\}$ satisfies $P_r > \beta$ and $Q_r < \alpha$ for infinitely many $r \in \mathbb{N}$ with $\alpha < \beta$, it neither converges to a finite limit nor diverges to $\pm\infty$; thus the rearranged series oscillates without limit.
$$
\begin{gather}
\textbf{Q.E.D.}
\end{gather}
$$
