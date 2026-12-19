---
dg-publish: true
---
Let $\{x_n\}_{n=1}^\infty$ be an arbitrary sequence of real numbers. For each $n \in \mathbb{N}$, define the tail supremum $s_n := \sup_{k \ge n} x_k$ and the tail infimum $i_n := \inf_{k \ge n} x_k$ in the extended real line $\mathbb{R} \cup \{-\infty, +\infty\}$. Denote the superior limit by $L := \limsup_{n \to \infty} x_n = \lim_{n \to \infty} s_n$ and the inferior limit by $l := \liminf_{n \to \infty} x_n = \lim_{n \to \infty} i_n$.

---
# Proposition 1
First, consider the superior limit $L \in \mathbb{R} \cup \{-\infty, +\infty\}$ across all three possible cases:

### Case 1 ($L \in \mathbb{R}$)
Because $L \in \mathbb{R}$, the sequence $\{x_n\}$ must be bounded above: if $\{x_n\}$ were unbounded above, then every tail $\{x_k \mid k \ge n\}$ would remain unbounded above, forcing $s_n = +\infty$ for all $n \in \mathbb{N}$ and hence $L = +\infty$, a contradiction. Furthermore, because $\{s_n\}$ is non-increasing and $\lim_{n \to \infty} s_n = L > -\infty$, it follows that $L \le s_n < +\infty$ for all $n \in \mathbb{N}$, so every tail supremum $s_n$ is a finite real number. (In particular, if $\{x_n\}$ is bounded in $\mathbb{R}$ with $m \le x_n \le M$ for all $n \in \mathbb{N}$, then $m \le i_n \le s_n \le M$ for all $n \in \mathbb{N}$, so both $l$ and $L$ are finite real numbers.)

Because $\lim_{n \to \infty} s_n = L \in \mathbb{R}$, for each $m \in \mathbb{N}$ there exists an index $N_m \in \mathbb{N}$ such that:
$$
\begin{gather}
|s_n - L| < \frac{1}{2m} \iff L - \frac{1}{2m} < s_n < L + \frac{1}{2m} \quad \forall n \ge N_m \tag{1}
\end{gather}
$$
Construct a subsequence $\{x_{n_m}\}$ inductively. For $m = 1$, set $N^{(1)} := N_1$. Because $s_{N^{(1)}} = \sup_{k \ge N^{(1)}} x_k \in \mathbb{R}$, the quantity $s_{N^{(1)}} - \frac{1}{2}$ is not an upper bound for $\{x_k \mid k \ge N^{(1)}\}$, so there exists an index $n_1 \ge N^{(1)}$ such that $s_{N^{(1)}} - \frac{1}{2} < x_{n_1} \le s_{N^{(1)}}$.

Having chosen indices $n_1 < n_2 < \dots < n_{m-1}$, set $N^{(m)} := \max(N_m, n_{m-1} + 1)$. Because $s_{N^{(m)}} = \sup_{k \ge N^{(m)}} x_k \in \mathbb{R}$, there exists an index $n_m \ge N^{(m)} > n_{m-1}$ such that:
$$
\begin{gather}
s_{N^{(m)}} - \frac{1}{2m} < x_{n_m} \le s_{N^{(m)}} \tag{2}
\end{gather}
$$
Combining step 1 (for $n = N^{(m)} \ge N_m$) and step 2 yields:
$$
\begin{gather}
L - \frac{1}{m} < s_{N^{(m)}} - \frac{1}{2m} < x_{n_m} \le s_{N^{(m)}} < L + \frac{1}{2m} < L + \frac{1}{m} \tag{3}
\end{gather}
$$
Step 3 demonstrates that $|x_{n_m} - L| < \frac{1}{m}$ for all $m \in \mathbb{N}$. By the [[Proof of Inequalities Involving Limits|Squeeze Theorem]], $\lim_{m \to \infty} x_{n_m} = L$, proving that $L$ is a partial limit of $\{x_n\}$.

### Case 2 ($L = +\infty$)
Because $\{s_n\}$ is non-increasing and $\lim_{n \to \infty} s_n = +\infty$, it follows that $s_n = +\infty$ for all $n \in \mathbb{N}$; that is, every tail $\{x_j \mid j \ge n\}$ is unbounded above. Construct a subsequence $\{x_{n_k}\}_{k=1}^\infty$ inductively: choose $n_1 \in \mathbb{N}$ such that $x_{n_1} > 1$, and given $n_{k-1}$, because $\{x_j \mid j \ge n_{k-1} + 1\}$ is unbounded above, choose $n_k > n_{k-1}$ such that $x_{n_k} > k$. Then $x_{n_k} > k$ for all $k \in \mathbb{N}$, so $\lim_{k \to \infty} x_{n_k} = +\infty$. Thus, $L = +\infty$ is a partial limit of $\{x_n\}$.

### Case 3 ($L = -\infty$)
Here $\lim_{n \to \infty} s_n = -\infty$. Because $x_n \le s_n$ holds for all $n \in \mathbb{N}$, for every $E \in \mathbb{R}$ there exists $N \in \mathbb{N}$ such that $x_n \le s_n < E$ for all $n > N$. Hence $\lim_{n \to \infty} x_n = -\infty$, meaning every subsequence tends to $-\infty$. Thus, $L = -\infty$ is a partial limit.

By an identical dual construction applied to the tail infima $i_n = \inf_{k \ge n} x_k$ (or by reflecting the sequence to $\{-x_n\}$), the inferior limit $l = \liminf_{n \to \infty} x_n$ is also a partial limit of $\{x_n\}$.

---
# Proposition 2
Let $M \in \mathbb{R} \cup \{-\infty, +\infty\}$ be an arbitrary partial limit of the sequence $\{x_n\}$. By definition of a partial limit, there exists a subsequence $\{x_{n_k}\}_{k=1}^\infty$ such that $\lim_{k \to \infty} x_{n_k} = M$.

By definition of the tail infimum $i_{n_k} = \inf_{j \ge n_k} x_j$ and tail supremum $s_{n_k} = \sup_{j \ge n_k} x_j$, setting $j = n_k$ yields the termwise bounding inequality for every $k \in \mathbb{N}$:
$$
\begin{gather}
i_{n_k} \le x_{n_k} \le s_{n_k} \quad \forall k \in \mathbb{N} \tag{4}
\end{gather}
$$
Because $\{n_k\}_{k=1}^\infty$ is strictly increasing, $n_k \ge k$ holds for all $k \in \mathbb{N}$. Consequently, any tail condition satisfied by $s_n$ for all $n > N$ (whether $|s_n - L| < \varepsilon$ when $L \in \mathbb{R}$, $s_n > E$ when $L = +\infty$, or $s_n < E$ when $L = -\infty$) is automatically satisfied by $s_{n_k}$ for all $k > N$. Therefore, $\lim_{k \to \infty} s_{n_k} = L$ in $\mathbb{R} \cup \{-\infty, +\infty\}$, and by the same reasoning $\lim_{k \to \infty} i_{n_k} = l$.

To establish $M \le L$ in $\mathbb{R} \cup \{-\infty, +\infty\}$, consider the extended-real cases separately:
- If $L = +\infty$ or $M = -\infty$, then $M \le L$ holds trivially in $\mathbb{R} \cup \{-\infty, +\infty\}$.
- If $M = +\infty$, then for every $E \in \mathbb{R}$ there exists $K \in \mathbb{N}$ such that $s_{n_k} \ge x_{n_k} > E$ for all $k > K$, which forces $L = \lim_{k \to \infty} s_{n_k} = +\infty$, so $M = L$.
- If $L = -\infty$, then for every $E \in \mathbb{R}$ there exists $K \in \mathbb{N}$ such that $x_{n_k} \le s_{n_k} < E$ for all $k > K$, which forces $M = \lim_{k \to \infty} x_{n_k} = -\infty$, so $M = L$.
- If both $M \in \mathbb{R}$ and $L \in \mathbb{R}$ are finite real numbers, then $L \in \mathbb{R}$ guarantees $s_{n_k} \in \mathbb{R}$ for all $k \in \mathbb{N}$ (as shown in Proposition 1, Case 1). Applying the [[Proof of the Corollary for Limit Inequalities|Corollary for Limit Inequalities]] to the real sequences $\{x_{n_k}\}$ and $\{s_{n_k}\}$ in step 4 yields $M = \lim_{k \to \infty} x_{n_k} \le \lim_{k \to \infty} s_{n_k} = L$.

By a symmetric argument applied to $i_{n_k} \le x_{n_k}$: if $l = -\infty$ or $M = +\infty$, then $l \le M$ holds trivially; if $M = -\infty$, then $i_{n_k} \le x_{n_k} \to -\infty$ forces $l = -\infty$; if $l = +\infty$, then $x_{n_k} \ge i_{n_k} \to +\infty$ forces $M = +\infty$; and if both $l, M \in \mathbb{R}$, then $l \in \mathbb{R}$ guarantees $i_{n_k} \in \mathbb{R}$ for all $k \in \mathbb{N}$, so the [[Proof of the Corollary for Limit Inequalities|Corollary for Limit Inequalities]] yields $l \le M$. Combining both inequalities gives:
$$
\begin{gather}
l \le M \le L \tag{5}
\end{gather}
$$
Because $M$ was an arbitrary partial limit of $\{x_n\}$, and both $l$ and $L$ are themselves partial limits of $\{x_n\}$ by Proposition 1, step 5 establishes that the inferior limit $l$ is the smallest of its partial limits, and the superior limit $L$ is the largest of its partial limits.
$$
\begin{gather}
\textbf{Q.E.D.}
\end{gather}
$$
