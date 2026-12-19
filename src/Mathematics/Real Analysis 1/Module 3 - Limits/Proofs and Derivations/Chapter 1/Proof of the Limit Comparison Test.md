---
dg-publish: true
---
Let $\sum_{n=1}^\infty x_n$ and $\sum_{n=1}^\infty y_n$ be two series of real numbers with non-negative terms such that $x_n \ge 0$ and $y_n > 0$ for all $n \in \mathbb{N}$. Assume that the limiting ratio of their terms exists as a finite and strictly positive real number:
$$
\begin{gather}
c := \lim_{n \to \infty} \frac{x_n}{y_n}, \quad \text{where } 0 < c < \infty \tag{1}
\end{gather}
$$
Define the positive error tolerance $\varepsilon := \frac{c}{2} > 0$. By definition of sequence convergence applied to step 1, there exists an index $N \in \mathbb{N}$ such that for all $n > N$:
$$
\begin{gather}
\left| \frac{x_n}{y_n} - c \right| < \frac{c}{2} \iff c - \frac{c}{2} < \frac{x_n}{y_n} < c + \frac{c}{2} \iff \frac{c}{2} < \frac{x_n}{y_n} < \frac{3c}{2} \tag{2}
\end{gather}
$$
Because $y_n > 0$ for all $n \in \mathbb{N}$, multiplying step 2 across by $y_n$ preserves the strict order inequalities:
$$
\begin{gather}
\frac{c}{2} y_n < x_n < \frac{3c}{2} y_n \quad \forall n > N \tag{3}
\end{gather}
$$

---
# Simultaneous Convergence
First, assume that the series $\sum_{n=1}^\infty y_n$ converges to a finite sum $Y \in \mathbb{R}$, so its sequence of partial sums $T_m := \sum_{n=1}^m y_n$ satisfies $\lim_{m \to \infty} T_m = Y$. The $m$-th partial sum of $\sum_{n=1}^\infty \frac{3c}{2} y_n$ is $\sum_{n=1}^m \frac{3c}{2} y_n = \frac{3c}{2} T_m$, so the [[Proof of Arithmetic Operations Involving Limits|Arithmetic Properties of Limits]] imply that the scaled series converges:
$$
\begin{gather}
\sum_{n=1}^\infty \frac{3c}{2} y_n = \lim_{m \to \infty} \left(\frac{3c}{2} T_m\right) = \frac{3c}{2} \lim_{m \to \infty} T_m = \frac{3c}{2} Y \tag{4}
\end{gather}
$$
From the upper bound in step 3, $x_n < \frac{3c}{2} y_n$ holds for all $n > N$. By the [[Proof of the Standard Comparison Test|Standard Comparison Test]], the convergence of $\sum_{n=1}^\infty \frac{3c}{2} y_n$ in step 4 implies that $\sum_{n=1}^\infty x_n$ converges.

Conversely, assume that the series $\sum_{n=1}^\infty x_n$ converges to a finite sum $X \in \mathbb{R}$. Multiplying the lower bound $\frac{c}{2} y_n < x_n$ in step 3 by the positive scalar $\frac{2}{c} > 0$ yields
$$
\begin{gather}
y_n < \frac{2}{c} x_n \quad \forall n > N \tag{5}
\end{gather}
$$
Let $S_m := \sum_{n=1}^m x_n$ denote the $m$-th partial sum of $\sum_{n=1}^\infty x_n$, so that $\lim_{m \to \infty} S_m = X$. The $m$-th partial sum of $\sum_{n=1}^\infty \frac{2}{c} x_n$ is $\frac{2}{c} S_m$, which converges to $\frac{2}{c} X$ by the Arithmetic Properties of Limits; hence $\sum_{n=1}^\infty \frac{2}{c} x_n$ converges, and the Standard Comparison Test applied to step 5 implies that $\sum_{n=1}^\infty y_n$ converges.

Thus, $\sum_{n=1}^\infty x_n$ converges if and only if $\sum_{n=1}^\infty y_n$ converges.

---
# Simultaneous Divergence
Because a series diverges if and only if it does not converge, taking the contrapositive of the biconditional above yields that $\sum_{n=1}^\infty x_n$ diverges if and only if $\sum_{n=1}^\infty y_n$ diverges.

Therefore, the series $\sum_{n=1}^\infty x_n$ and $\sum_{n=1}^\infty y_n$ either both converge simultaneously or both diverge simultaneously.
$$
\begin{gather}
\textbf{Q.E.D.}
\end{gather}
$$
