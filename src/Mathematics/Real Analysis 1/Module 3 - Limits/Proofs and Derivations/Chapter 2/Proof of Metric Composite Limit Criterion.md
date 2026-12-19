---
dg-publish: true
---
Let $f: E \to Y \subseteq \mathbb{R}$ and $g: Y \to \mathbb{R}$, with $a \in E'$ and $b \in Y'$. Assume that:
$$
\begin{gather}
\lim_{E \ni x \to a} f(x) = b \quad \text{and} \quad \lim_{Y \ni y \to b} g(y) = c \tag{1}
\end{gather}
$$

---
# Proposition 1
Assume Condition 1 holds: $b \in Y$ and $g$ is continuous at $b$, meaning $g(b) = c = \lim_{Y \ni y \to b} g(y)$.

Let $\varepsilon > 0$ be given. Because $\lim_{Y \ni y \to b} g(y) = c$, there exists a radius $\eta > 0$ such that for all $y \in Y$:
$$
\begin{gather}
0 < |y - b| < \eta \implies |g(y) - c| < \varepsilon \tag{2}
\end{gather}
$$
Furthermore, because $b \in Y$ and $g(b) = c$, the case $y = b$ satisfies $|g(b) - c| = |c - c| = 0 < \varepsilon$. Combining this with step 2 yields the unpunctured bound for all $y \in Y$:
$$
\begin{gather}
|y - b| < \eta \implies |g(y) - c| < \varepsilon \tag{3}
\end{gather}
$$

Because $\lim_{E \ni x \to a} f(x) = b$, for the positive tolerance $\eta > 0$, there exists a radius $\delta > 0$ such that for all $x \in E$:
$$
\begin{gather}
0 < |x - a| < \delta \implies |f(x) - b| < \eta \tag{4}
\end{gather}
$$
Setting $y = f(x) \in Y$ in step 4 satisfies the antecedent of step 3 for all $x \in \mathring{U}_\delta(a) \cap E$. Consequently:
$$
\begin{gather}
|g(f(x)) - c| < \varepsilon \quad \forall x \in E, \ 0 < |x - a| < \delta \tag{5}
\end{gather}
$$
Thus, $\lim_{E \ni x \to a} g(f(x)) = c$.

---
# Proposition 2
Assume Condition 2 holds: there exists a radius $\delta_0 > 0$ such that $f(x) \neq b$ for all $x \in \mathring{U}_{\delta_0}(a) \cap E$.

Let $\varepsilon > 0$ be given. Because $\lim_{Y \ni y \to b} g(y) = c$, there exists a radius $\eta > 0$ such that for all $y \in Y$:
$$
\begin{gather}
0 < |y - b| < \eta \implies |g(y) - c| < \varepsilon \tag{6}
\end{gather}
$$
Because $\lim_{E \ni x \to a} f(x) = b$, corresponding to $\eta > 0$, there exists a radius $\delta_1 > 0$ such that for all $x \in E$:
$$
\begin{gather}
0 < |x - a| < \delta_1 \implies |f(x) - b| < \eta \tag{7}
\end{gather}
$$
Define $\delta := \min(\delta_0, \delta_1) > 0$. Let $x \in E$ satisfy $0 < |x - a| < \delta$. Because $\delta \le \delta_0$, $f(x) \neq b$, which implies:
$$
\begin{gather}
|f(x) - b| > 0 \tag{8}
\end{gather}
$$
Concurrently, because $\delta \le \delta_1$, $|f(x) - b| < \eta$. Combining step 7 and step 8 gives:
$$
\begin{gather}
0 < |f(x) - b| < \eta \tag{9}
\end{gather}
$$
Setting $y = f(x) \in Y$ satisfies the punctured hypothesis of step 6, which immediately demonstrates that:
$$
\begin{gather}
|g(f(x)) - c| < \varepsilon \quad \forall x \in E, \ 0 < |x - a| < \delta \tag{10}
\end{gather}
$$
Thus, $\lim_{E \ni x \to a} g(f(x)) = c$.
$$
\begin{gather}
\textbf{Q.E.D.}
\end{gather}
$$