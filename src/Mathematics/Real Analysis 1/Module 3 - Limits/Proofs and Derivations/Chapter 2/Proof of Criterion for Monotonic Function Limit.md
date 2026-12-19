---
dg-publish: true
---
Let $E \subseteq \mathbb{R}$, and let $f: E \to \mathbb{R}$ be a nondecreasing function.

---
# Theorem 1
Assume that $s_0 := \sup E \in E' \setminus E$, and consider the limit as $E \ni x \to s_0$.

### Case 1
Assume that $f$ is bounded above on $E$. By the Least Upper Bound Principle of $\mathbb{R}$, the supremum of the functional image exists as a finite real number:
$$
\begin{gather}
M := \sup_{x \in E} f(x) \in \mathbb{R} \tag{1}
\end{gather}
$$
Let $\varepsilon > 0$ be given. Because $M = \sup_{x \in E} f(x)$, the quantity $M - \varepsilon$ is not an upper bound for $f(E)$. Therefore, there exists a point $x_0 \in E$ such that:
$$
\begin{gather}
M - \varepsilon < f(x_0) \le M \tag{2}
\end{gather}
$$
Because $s_0 = \sup E \notin E$, every element $x_0 \in E$ strictly satisfies $x_0 < s_0$. Hence, the distance $\delta := s_0 - x_0 > 0$ is strictly positive. For all $x \in E$ satisfying $s_0 - \delta < x < s_0$:
$$
\begin{gather}
x_0 < x < s_0 \tag{3}
\end{gather}
$$
Because $f$ is nondecreasing on $E$, step 3 implies that $f(x_0) \le f(x)$. Combining this with step 1 and step 2 gives:
$$
\begin{gather}
M - \varepsilon < f(x_0) \le f(x) \le M < M + \varepsilon \tag{4}
\end{gather}
$$
Step 4 proves that $|f(x) - M| < \varepsilon$ for all $x \in E \cap (s_0 - \delta, s_0)$. Thus:
$$
\begin{gather}
\lim_{E \ni x \to \sup E} f(x) = \sup_{x \in E} f(x) \tag{5}
\end{gather}
$$
This establishes the sufficiency ($\impliedby$) direction.

### Case 2
Assume that $f$ is not bounded above on $E$. Let $C \in \mathbb{R}$ be arbitrary. There exists a point $x_0 \in E$ such that $f(x_0) > C$. Because $s_0 = \sup E \notin E$, the point $x_0 \in E$ strictly satisfies $x_0 < s_0$, so $\delta := s_0 - x_0 > 0$ is strictly positive.

For all $x \in E$ satisfying $s_0 - \delta < x < s_0$, monotonicity dictates that $f(x) \ge f(x_0) > C$. Consequently:
$$
\begin{gather}
\lim_{E \ni x \to \sup E} f(x) = +\infty \tag{6}
\end{gather}
$$

To establish the necessity ($\implies$) direction, suppose that $\lim_{E \ni x \to s_0} f(x) = A \in \mathbb{R}$ exists as a finite real number, and assume for the sake of contradiction that $f$ is unbounded above on $E$. By `Theorem: General Properties of Limits over a Base` (Part 2, Ultimate Boundedness), $f$ is ultimately bounded over the base $E \ni x \to s_0$; that is, there exist $\delta_1 > 0$ and $K \in \mathbb{R}$ such that $|f(x)| \le K$ (in particular, $f(x) \le K$) for all $x \in E \cap (s_0 - \delta_1, s_0)$. However, Case 2 establishes that $\lim_{E \ni x \to s_0} f(x) = +\infty$, so taking $C = K$ yields $\delta_2 > 0$ such that $f(x) > K$ for all $x \in E \cap (s_0 - \delta_2, s_0)$. Because $s_0 \in E' \setminus E$, the intersection $E \cap (s_0 - \min(\delta_1, \delta_2), s_0)$ is nonempty, and any point $x$ in this set satisfies both $f(x) \le K$ and $f(x) > K$, a contradiction. Therefore, $f$ must be bounded above on $E$.

---
# Theorem 2
Assume that $i_0 := \inf E \in E' \setminus E$, and consider the limit as $E \ni x \to i_0$.

### Case 1
Assume that $f$ is bounded below on $E$. By the Greatest Lower Bound Principle of $\mathbb{R}$:
$$
\begin{gather}
m := \inf_{x \in E} f(x) \in \mathbb{R} \tag{7}
\end{gather}
$$
Let $\varepsilon > 0$ be given. There exists a point $x_1 \in E$ such that $m \le f(x_1) < m + \varepsilon$.

Because $i_0 = \inf E \notin E$, every element $x_1 \in E$ strictly satisfies $x_1 > i_0$, so $\delta := x_1 - i_0 > 0$ is strictly positive. For all $x \in E$ satisfying $i_0 < x < i_0 + \delta$, monotonicity ensures that $m \le f(x) \le f(x_1) < m + \varepsilon$, which establishes:
$$
\begin{gather}
\lim_{E \ni x \to \inf E} f(x) = \inf_{x \in E} f(x) \tag{8}
\end{gather}
$$
This establishes the sufficiency ($\impliedby$) direction.

### Case 2
Assume that $f$ is unbounded below on $E$. For any $C \in \mathbb{R}$, there exists $x_1 \in E$ such that $f(x_1) < C$. Because $i_0 = \inf E \notin E$, the point $x_1 \in E$ strictly satisfies $x_1 > i_0$, so $\delta := x_1 - i_0 > 0$ is strictly positive. For all $x \in E$ with $i_0 < x < i_0 + \delta$, monotonicity ensures $f(x) \le f(x_1) < C$. Consequently:
$$
\begin{gather}
\lim_{E \ni x \to \inf E} f(x) = -\infty \tag{9}
\end{gather}
$$

To establish the necessity ($\implies$) direction, suppose that $\lim_{E \ni x \to i_0} f(x) = A \in \mathbb{R}$ exists as a finite real number, and assume for the sake of contradiction that $f$ is unbounded below on $E$. By `Theorem: General Properties of Limits over a Base` (Part 2, Ultimate Boundedness), $f$ is ultimately bounded over the base $E \ni x \to i_0$; that is, there exist $\delta_1 > 0$ and $K \in \mathbb{R}$ such that $|f(x)| \le K$ (in particular, $f(x) \ge -K$) for all $x \in E \cap (i_0, i_0 + \delta_1)$. However, Case 2 establishes that $\lim_{E \ni x \to i_0} f(x) = -\infty$, so taking $C = -K$ yields $\delta_2 > 0$ such that $f(x) < -K$ for all $x \in E \cap (i_0, i_0 + \delta_2)$. Because $i_0 \in E' \setminus E$, the intersection $E \cap (i_0, i_0 + \min(\delta_1, \delta_2))$ is nonempty, and any point $x$ in this set satisfies both $f(x) \ge -K$ and $f(x) < -K$, a contradiction. Therefore, $f$ must be bounded below on $E$.
$$
\begin{gather}
\textbf{Q.E.D.}
\end{gather}
$$