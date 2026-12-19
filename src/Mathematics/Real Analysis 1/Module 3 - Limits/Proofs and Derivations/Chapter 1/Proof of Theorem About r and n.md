---
dg-publish: true
---
Let $r \in \mathbb{R}$ be a real number, and consider the geometric sequence $\{r^n\}_{n=0}^\infty$.

---
# Case 1 
Because $0 < r < 1$, the reciprocal satisfies $\frac{1}{r} > 1$. Define the positive constant $h := \frac{1}{r} - 1 > 0$, so that $\frac{1}{r} = 1 + h$. By [[Proof of Bernoulli's Inequality|Bernoulli's Inequality]], for all $n \in \mathbb{N}$:
$$
\begin{gather}
\frac{1}{r^n} = (1 + h)^n \ge 1 + n h > n h \tag{1}
\end{gather}
$$
Taking reciprocals in step 1 preserves positivity and yields:
$$
\begin{gather}
0 < r^n < \frac{1}{n h} \tag{2}
\end{gather}
$$
Let $\varepsilon > 0$ be arbitrary. By the [[Proof of Archimedean Corollaries|Principle of Archimedes]], there exists an index $N \in \mathbb{N}$ such that $N > \frac{1}{\varepsilon h}$. For all $n > N$, step 2 gives:
$$
\begin{gather}
|r^n - 0| = r^n < \frac{1}{n h} < \frac{1}{N h} < \varepsilon \tag{3}
\end{gather}
$$
Thus, $\lim_{n \to \infty} r^n = 0$ for all $0 < r < 1$.

---
# Case 2 
For $r = 0$, adopting the convention $0^0 := 1$ yields $r^0 = 1$, while $r^n = 0$ for all $n \ge 1$. The sequence is ultimately constant, so by the [[Proof of the Basic Properties of Limits|basic properties of limits]], $\lim_{n \to \infty} r^n = 0$.

---
# Case 3
Here $0 < |r| < 1$. Applying Case 1 to the absolute value sequence yields $\lim_{n \to \infty} |r^n| = \lim_{n \to \infty} |r|^n = 0$. By the [[Proof of the Corollary for the Squeeze Theorem of Limits|Vanishing of Absolute Values Corollary]], $\lim_{n \to \infty} |r^n| = 0 \iff \lim_{n \to \infty} r^n = 0$. Thus, $\lim_{n \to \infty} r^n = 0$ for all $-1 < r < 0$.

---
# Case 4
For $r = 1$, $r^n = 1^n = 1$ for all $n \in \mathbb{N} \cup \{0\}$. Because this is a constant sequence, $\lim_{n \to \infty} 1^n = 1$.

---
# Case 5 
Define the positive constant $h := r - 1 > 0$, so that $r = 1 + h$. By [[Proof of Bernoulli's Inequality|Bernoulli's Inequality]], for all $n \in \mathbb{N}$:
$$
\begin{gather}
r^n = (1 + h)^n \ge 1 + n h \tag{4}
\end{gather}
$$
Let $c \in \mathbb{R}$ be an arbitrary real number. By the [[Proof of Archimedean Corollaries|Principle of Archimedes]], there exists an index $N \in \mathbb{N}$ such that $N > \frac{c - 1}{h}$. For all $n > N$, step 4 yields:
$$
\begin{gather}
r^n \ge 1 + n h > 1 + N h > 1 + \left(\frac{c - 1}{h}\right) h = c \tag{5}
\end{gather}
$$
Step 5 proves that $r^n \to +\infty$ as $n \to \infty$. Thus, the sequence diverges.

---
# Case 6
If $r = -1$, assume for the sake of contradiction that $\{(-1)^n\}$ converges to a finite real limit $A \in \mathbb{R}$. Choosing $\varepsilon = \frac{1}{2}$, the definition of convergence provides an index $N \in \mathbb{N}$ such that $|(-1)^n - A| < \frac{1}{2}$ for all $n > N$. For any $n > N$, both $n$ and $n + 1$ satisfy this bound, and applying the triangle inequality yields:
$$
\begin{gather}
2 = |(-1)^{n+1} - (-1)^n| \le |(-1)^{n+1} - A| + |(-1)^n - A| < \frac{1}{2} + \frac{1}{2} = 1 \tag{6}
\end{gather}
$$
This contradiction ($2 < 1$) proves that $\{(-1)^n\}$ diverges.

If $r < -1$, then $|r| > 1$. By Case 5, $|r^n| = |r|^n \to +\infty$. Because $\{r^n\}$ is unbounded, it cannot converge to any finite real limit by the [[Proof of the Basic Properties of Limits|boundedness property of convergent sequences]].

Combining all cases establishes that $\{r^n\}$ converges if and only if $-1 < r \le 1$.
$$
\begin{gather}
\textbf{Q.E.D.}
\end{gather}
$$
