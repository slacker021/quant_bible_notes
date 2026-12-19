---
dg-publish: true
---
Let $\{x_n\}_{n=1}^\infty$ be a sequence of real numbers.

---
# Necessity 
Assume that the sequence $\{x_n\}$ converges to a finite limit $A \in \mathbb{R}$, and let $\varepsilon > 0$ be arbitrary.

By the definition of convergence applied to the positive tolerance $\frac{\varepsilon}{2} > 0$, there exists an index $N \in \mathbb{N}$ such that $|x_n - A| < \frac{\varepsilon}{2}$ for all $n > N$. For any two indices $n > N$ and $m > N$, adding and subtracting $A$ within the absolute difference and applying the [[Proof of the Triangle Inequality|Triangle Inequality]] yields:
$$
\begin{gather}
|x_n - x_m| = |(x_n - A) + (A - x_m)| \le |x_n - A| + |x_m - A| \tag{1}
\end{gather}
$$
Substituting the convergence bounds into step 1 gives: 
$$
\begin{gather}
|x_n - x_m| < \frac{\varepsilon}{2} + \frac{\varepsilon}{2} = \varepsilon \quad \forall n, m > N \tag{2}
\end{gather}
$$
Therefore, $\{x_n\}$ is a Cauchy sequence.

---
# Sufficiency
Conversely, assume that $\{x_n\}$ is a Cauchy sequence. First, it is established that $\{x_n\}$ is bounded in $\mathbb{R}$.

Instantiating the Cauchy definition with $\varepsilon = 1 > 0$ guarantees the existence of an index $N_0 \in \mathbb{N}$ such that $|x_n - x_m| < 1$ for all $n, m > N_0$. Fixing $m = N_0 + 1 > N_0$, the Triangle Inequality reveals that for all $n > N_0$:
$$
\begin{gather}
|x_n| = |(x_n - x_{N_0+1}) + x_{N_0+1}| \le |x_n - x_{N_0+1}| + |x_{N_0+1}| < 1 + |x_{N_0+1}| \tag{3}
\end{gather}
$$
Defining the positive real constant: 
$$
\begin{gather}
M := \max(|x_1|, |x_2|, \dots, |x_{N_0}|, |x_{N_0+1}| + 1) > 0 \tag{4}
\end{gather}
$$
it follows from step 3 and step 4 that $|x_n| \le M$ for all $n \in \mathbb{N}$. Thus, $\{x_n\}$ is bounded.

For each $n \in \mathbb{N}$, define the tail set:
$$
\begin{gather}
S_n := \{x_k : k \ge n\} \tag{5}
\end{gather}
$$
Each set $S_n$ is non-empty, as $x_n \in S_n$, and bounded above by $M$, since $x_k \le |x_k| \le M$ for all $k \ge n$. By the [[Proof of Least Upper Bound Principle|Least Upper Bound Principle]], the supremum:
$$
\begin{gather}
s_n := \sup S_n \in \mathbb{R} \tag{6}
\end{gather}
$$
exists for every $n \in \mathbb{N}$. Moreover, because $-M \le x_m \le s_m$ for every $m \in \mathbb{N}$, the set $\{s_m : m \in \mathbb{N}\}$ is non-empty and bounded below by $-M$. By the [[Proof of Greatest Lower Bound Principle|Greatest Lower Bound Principle]], its infimum exists as a finite real number:
$$
\begin{gather}
L := \inf \{s_m : m \in \mathbb{N}\} \in \mathbb{R} \tag{7}
\end{gather}
$$

To prove that $\{x_n\}$ converges to $L$, let $\varepsilon > 0$ be arbitrary. Because $\{x_n\}$ is Cauchy, there exists an index $N \in \mathbb{N}$ such that $|x_n - x_k| < \frac{\varepsilon}{2}$ for all $n, k > N$, or equivalently:
$$
\begin{gather}
x_n - \frac{\varepsilon}{2} < x_k < x_n + \frac{\varepsilon}{2} \quad \forall n, k > N \tag{8}
\end{gather}
$$
Fix an arbitrary index $n > N$. Every $k \ge N + 1$ satisfies $k > N$, so step 8 implies that $x_k < x_n + \frac{\varepsilon}{2}$ for all $x_k \in S_{N+1}$. Thus $x_n + \frac{\varepsilon}{2}$ is an upper bound of $S_{N+1}$, giving $s_{N+1} \le x_n + \frac{\varepsilon}{2}$. Because $L$ is a lower bound of $\{s_m : m \in \mathbb{N}\}$ and $s_{N+1}$ belongs to this set:
$$
\begin{gather}
L \le s_{N+1} \le x_n + \frac{\varepsilon}{2} \tag{9}
\end{gather}
$$
Conversely, for any $m \in \mathbb{N}$, set $r := \max(m, N + 1)$. Because $r \ge m$, the element $x_r$ belongs to $S_m$, so $s_m \ge x_r$. Because $r \ge N + 1 > N$, step 8 yields $x_r > x_n - \frac{\varepsilon}{2}$. Hence $s_m > x_n - \frac{\varepsilon}{2}$ for every $m \in \mathbb{N}$, showing that $x_n - \frac{\varepsilon}{2}$ is a lower bound of $\{s_m : m \in \mathbb{N}\}$. Since $L$ is the greatest lower bound of this set:
$$
\begin{gather}
x_n - \frac{\varepsilon}{2} \le L \tag{10}
\end{gather}
$$
Combining step 9 and step 10 yields $x_n - \frac{\varepsilon}{2} \le L \le x_n + \frac{\varepsilon}{2}$, which implies:
$$
\begin{gather}
|x_n - L| \le \frac{\varepsilon}{2} < \varepsilon \quad \forall n > N \tag{11}
\end{gather}
$$
Therefore, the sequence $\{x_n\}$ converges to $L$.
$$
\begin{gather}
\textbf{Q.E.D.}
\end{gather}
$$
