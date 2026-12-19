---
dg-publish: true
---
# Corollary 1
Let $\{x_n\}$ be a sequence of real numbers with inferior limit $l := \liminf_{n \to \infty} x_n$ and superior limit $L := \limsup_{n \to \infty} x_n$ in the extended real line $\mathbb{R} \cup \{-\infty, +\infty\}$. For each $n \in \mathbb{N}$, denote the tail infimum by $i_n := \inf_{k \ge n} x_k$ and the tail supremum by $s_n := \sup_{k \ge n} x_k$.

### Necessity
Assume that $\lim_{n \to \infty} x_n = A$, where $A \in \mathbb{R} \cup \{-\infty, +\infty\}$. First, establish that every subsequence $\{x_{n_k}\}_{k=1}^\infty$ of $\{x_n\}$ converges (or tends) to $A$. Because $n_1 < n_2 < \dots < n_k < \dots$ is a strictly increasing sequence of natural numbers, induction establishes that $n_k \ge k$ for all $k \in \mathbb{N}$: the base case $n_1 \ge 1$ holds because $n_1 \in \mathbb{N}$, and if $n_k \ge k$, then $n_{k+1} > n_k \ge k$ implies $n_{k+1} \ge k + 1$. Evaluating the three cases for $A$:
- If $A \in \mathbb{R}$, then for every $\varepsilon > 0$ there exists $N \in \mathbb{N}$ such that $|x_n - A| < \varepsilon$ for all $n > N$. For all $k > N$, $n_k \ge k > N$ yields $|x_{n_k} - A| < \varepsilon$, so $\lim_{k \to \infty} x_{n_k} = A$.
- If $A = +\infty$, then for every $c \in \mathbb{R}$ there exists $N \in \mathbb{N}$ such that $x_n > c$ for all $n > N$. For all $k > N$, $n_k \ge k > N$ yields $x_{n_k} > c$, so $x_{n_k} \to +\infty$.
- If $A = -\infty$, then for every $c \in \mathbb{R}$ there exists $N \in \mathbb{N}$ such that $x_n < c$ for all $n > N$. For all $k > N$, $n_k \ge k > N$ yields $x_{n_k} < c$, so $x_{n_k} \to -\infty$.

Furthermore, limits in $\mathbb{R} \cup \{-\infty, +\infty\}$ are unique. Finite limits are unique by the [[Proof of the Basic Properties of Limits|Basic Properties of Limits]]. A sequence tending to $+\infty$ cannot converge to any finite $B \in \mathbb{R}$ (since its terms eventually exceed $B + 1$) nor tend to $-\infty$ (since its terms cannot simultaneously satisfy $y_k > 0$ and $y_k < 0$ for sufficiently large $k$); symmetrically, a sequence tending to $-\infty$ cannot converge to a finite real number or tend to $+\infty$.

By the [[Proof that the Inferior (Superior) Limit is the Smallest (Largest) of its Partial Limits|Partial Limits Proposition]], both $l$ and $L$ are partial limits of $\{x_n\}$, meaning there exist subsequences converging (or tending) to $l$ and $L$, respectively. Because every subsequence of $\{x_n\}$ converges (or tends) to $A$, uniqueness of limits in $\mathbb{R} \cup \{-\infty, +\infty\}$ yields:
$$
\begin{gather}
l = L = A \tag{1}
\end{gather}
$$

### Sufficiency
Conversely, assume that $l = L = A$ for some $A \in \mathbb{R} \cup \{-\infty, +\infty\}$. By definition of the infimum and supremum over the tail $\{x_k \mid k \ge n\}$, every term $x_n$ satisfies:
$$
\begin{gather}
i_n \le x_n \le s_n \quad \forall n \in \mathbb{N} \tag{2}
\end{gather}
$$
Evaluating the three cases for $A$:

**Case 1 ($A \in \mathbb{R}$ is finite):** Because $\lim_{n \to \infty} i_n = l = A \in \mathbb{R}$ and $\lim_{n \to \infty} s_n = L = A \in \mathbb{R}$, applying the [[Proof of Inequalities Involving Limits|Squeeze Theorem]] directly to step 2 yields $\lim_{n \to \infty} x_n = A$.

**Case 2 ($A = +\infty$):** Because $l = \lim_{n \to \infty} i_n = +\infty$, for every real constant $c \in \mathbb{R}$ there exists an index $N \in \mathbb{N}$ such that $i_n > c$ for all $n > N$. By step 2, $x_n \ge i_n > c$ for all $n > N$, proving that $x_n \to +\infty$.

**Case 3 ($A = -\infty$):** Because $L = \lim_{n \to \infty} s_n = -\infty$, for every real constant $c \in \mathbb{R}$ there exists an index $N \in \mathbb{N}$ such that $s_n < c$ for all $n > N$. By step 2, $x_n \le s_n < c$ for all $n > N$, proving that $x_n \to -\infty$.

---
# Corollary 2
Let $\{x_n\}$ be a sequence of real numbers, and let $A \in \mathbb{R}$.

### Necessity
Assume that $\{x_n\}$ converges to a finite real number $A \in \mathbb{R}$, and let $\{x_{n_k}\}_{k=1}^\infty$ be an arbitrary subsequence of $\{x_n\}$. Let $\varepsilon > 0$ be given.

By definition of convergence, there exists an index $N \in \mathbb{N}$ such that $|x_n - A| < \varepsilon$ for all $n > N$. Because $n_1 < n_2 < \dots < n_k < \dots$ is a strictly increasing sequence of natural numbers, induction establishes that $n_k \ge k$ for all $k \in \mathbb{N}$. Consequently, for all $k > N$, it holds that $n_k \ge k > N$, which implies:
$$
\begin{gather}
|x_{n_k} - A| < \varepsilon \quad \forall k > N \tag{3}
\end{gather}
$$
Thus, every subsequence $\{x_{n_k}\}$ converges to the identical limit $A$.

### Sufficiency
Conversely, assume that every subsequence of $\{x_n\}$ converges to a finite real limit $A \in \mathbb{R}$. Because the identity index sequence $n_k = k$ is strictly increasing in $\mathbb{N}$, the sequence $\{x_n\}$ is itself a subsequence of $\{x_n\}$. Applying the hypothesis directly to $\{x_{n_k}\} = \{x_k\}$ yields $\lim_{n \to \infty} x_n = A$.

---
# Corollary 3
Let $\{x_n\}$ be a bounded sequence of real numbers. Because $\{x_n\}$ is bounded, there exist finite real constants $m, M \in \mathbb{R}$ such that $m \le x_n \le M$ for all $n \in \mathbb{N}$. The tail bounds satisfy $m \le i_n \le s_n \le M$ for all $n \in \mathbb{N}$, ensuring that both $l = \liminf_{n \to \infty} x_n$ and $L = \limsup_{n \to \infty} x_n$ exist as finite real numbers:
$$
\begin{gather}
m \le l \le L \le M \tag{4}
\end{gather}
$$
By the Partial Limits Proposition, $l$ and $L$ are finite partial limits of $\{x_n\}$. By definition of a partial limit, there exists at least one subsequence converging to the finite real number $L$ (and at least one converging to $l$), proving that every bounded sequence contains a convergent subsequence. Because the proof of the Partial Limits Proposition does not rely on the [[Proof of the Bolzano-Weierstrass Lemma|Bolzano-Weierstrass Lemma]], this yields a non-circular alternative derivation of the Bolzano-Weierstrass Lemma.
$$
\begin{gather}
\textbf{Q.E.D.}
\end{gather}
$$
