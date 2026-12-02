---
dg-publish: true
---
Let $E \subseteq \mathbb{R}^m$ and $a \in E$. For $r > 0$, denote $B_E(a; r) := \{x \in E \mid d(x, a) < r\}$, and for any mapping $f : E \to \mathbb{R}^n$ let $\omega(f; A) := \sup_{x', x'' \in A} d(f(x'), f(x''))$ for $\emptyset \neq A \subseteq E$ and $\omega(f; a) := \inf_{r > 0} \omega(f; B_E(a; r))$.

# Part 1: Oscillation Characterization of Continuity
First, suppose $f : E \to \mathbb{R}^n$ is continuous at $a$, and let $\varepsilon > 0$ be given. Then there exists $\delta > 0$ such that for all $x \in E$,
$$
\begin{gather}
d(x, a) < \delta \implies d(f(x), f(a)) < \frac{\varepsilon}{3}. \tag{1}
\end{gather}
$$
For any $x', x'' \in B_E(a; \delta)$, the triangle inequality and step 1 give:
$$
\begin{gather}
d(f(x'), f(x'')) \le d(f(x'), f(a)) + d(f(a), f(x'')) < \frac{\varepsilon}{3} + \frac{\varepsilon}{3} = \frac{2\varepsilon}{3}. \tag{2}
\end{gather}
$$
Taking the supremum over $x', x'' \in B_E(a; \delta)$ in step 2 yields $\omega(f; B_E(a; \delta)) \le 2\varepsilon / 3 < \varepsilon$. Hence:
$$
\begin{gather}
0 \le \omega(f; a) = \inf_{r > 0} \omega(f; B_E(a; r)) \le \omega(f; B_E(a; \delta)) < \varepsilon. \tag{3}
\end{gather}
$$
Since $\varepsilon > 0$ is arbitrary, step 3 forces $\omega(f; a) = 0$.

Conversely, suppose $\omega(f; a) = 0$, and let $\varepsilon > 0$ be given. By the definition of the infimum, there exists $\delta > 0$ such that $\omega(f; B_E(a; \delta)) < \varepsilon$. (Note that $r \mapsto \omega(f; B_E(a; r))$ is non-decreasing, so $\omega(f; B_E(a; r)) < \varepsilon$ for all $0 < r \le \delta$ as well.) Since $a \in B_E(a; \delta)$, for every $x \in B_E(a; \delta)$:
$$
\begin{gather}
d(f(x), f(a)) \le \sup_{x', x'' \in B_E(a; \delta)} d(f(x'), f(x'')) = \omega(f; B_E(a; \delta)) < \varepsilon. \tag{4}
\end{gather}
$$
Step 4 shows that $d(x, a) < \delta$ with $x \in E$ implies $d(f(x), f(a)) < \varepsilon$, so $f$ is continuous at $a$.

---
# Part 2: Local Boundedness
Suppose $f : E \to \mathbb{R}^n$ is continuous at $a$. Applying the $\varepsilon$–$\delta$ definition of continuity at $a$ with $\varepsilon = 1$ yields $\delta > 0$ such that for every $x \in B_E(a; \delta)$,
$$
\begin{gather}
d(f(x), f(a)) < 1. \tag{5}
\end{gather}
$$
By the triangle inequality and step 5, for every $x \in B_E(a; \delta)$:
$$
\begin{gather}
d(f(x), 0) \le d(f(x), f(a)) + d(f(a), 0) < 1 + d(f(a), 0). \tag{6}
\end{gather}
$$
Setting $M := 1 + d(f(a), 0)$ gives $d(f(x), 0) < M$ for all $x \in B_E(a; \delta)$, so $f$ is bounded on $B_E(a; \delta)$.

---
# Part 3: Continuity of Composition
Let $X \subseteq \mathbb{R}^m$, $Y \subseteq \mathbb{R}^n$, $f : X \to \mathbb{R}^n$ with $f(X) \subseteq Y$, and $g : Y \to \mathbb{R}^k$. Suppose $f$ is continuous at $x_0 \in X$ and $g$ is continuous at $y_0 := f(x_0) \in Y$. Let $\varepsilon > 0$ be given. By continuity of $g$ at $y_0$, there exists $\eta > 0$ such that for all $y \in Y$,
$$
\begin{gather}
d(y, y_0) < \eta \implies d(g(y), g(y_0)) < \varepsilon. \tag{7}
\end{gather}
$$
By continuity of $f$ at $x_0$, there exists $\delta > 0$ such that for all $x \in X$,
$$
\begin{gather}
d(x, x_0) < \delta \implies d(f(x), f(x_0)) < \eta. \tag{8}
\end{gather}
$$
For any $x \in X$ satisfying $d(x, x_0) < \delta$, step 8 gives $d(f(x), y_0) < \eta$ with $f(x) \in Y$. Applying step 7 with $y = f(x)$ yields:
$$
\begin{gather}
d((g \circ f)(x), (g \circ f)(x_0)) = d(g(f(x)), g(y_0)) < \varepsilon. \tag{9}
\end{gather}
$$
Thus $g \circ f$ is continuous at $x_0$.

---
# Part 4: Local Sign Preservation
Let $f : E \to \mathbb{R}$ be continuous at $a \in E$ with $f(a) \neq 0$.

If $f(a) > 0$, set $\varepsilon := f(a)/2 > 0$. By continuity of $f$ at $a$, there exists $\delta > 0$ such that for all $x \in B_E(a; \delta)$, $|f(x) - f(a)| < f(a)/2$, whence:
$$
\begin{gather}
f(x) > f(a) - \frac{f(a)}{2} = \frac{f(a)}{2} > 0. \tag{10}
\end{gather}
$$
If $f(a) < 0$, set $\varepsilon := |f(a)|/2 = -f(a)/2 > 0$. Continuity of $f$ at $a$ yields $\delta > 0$ such that for all $x \in B_E(a; \delta)$, $|f(x) - f(a)| < -f(a)/2$, whence:
$$
\begin{gather}
f(x) < f(a) - \frac{f(a)}{2} = \frac{f(a)}{2} < 0. \tag{11}
\end{gather}
$$
In both cases, $f$ preserves the sign of $f(a)$ on $B_E(a; \delta)$ and satisfies $|f(x)| > |f(a)|/2 > 0$ for all $x \in B_E(a; \delta)$.

---
# Part 5: Algebra of Scalar Continuous Functions
Let $f, g : E \to \mathbb{R}$ be continuous at $a \in E$, and let $\alpha, \beta \in \mathbb{R}$.

For any $x \in E$, the triangle inequality gives:
$$
\begin{gather}
|(\alpha f + \beta g)(x) - (\alpha f + \beta g)(a)| \le |\alpha| |f(x) - f(a)| + |\beta| |g(x) - g(a)|. \tag{12}
\end{gather}
$$
Given $\varepsilon > 0$, continuity of $f$ and $g$ at $a$ provides $\delta_1, \delta_2 > 0$ such that $d(x, a) < \delta_1$ implies $|f(x) - f(a)| < \varepsilon / (2(|\alpha| + 1))$ and $d(x, a) < \delta_2$ implies $|g(x) - g(a)| < \varepsilon / (2(|\beta| + 1))$. For $d(x, a) < \min(\delta_1, \delta_2)$ with $x \in E$, step 12 gives $|(\alpha f + \beta g)(x) - (\alpha f + \beta g)(a)| < \varepsilon / 2 + \varepsilon / 2 = \varepsilon$, so $\alpha f + \beta g$ is continuous at $a$.

For the product $f \cdot g$, by Part 2 there exist $\delta_0 > 0$ and $M > 0$ such that $|g(x)| \le M$ for all $x \in B_E(a; \delta_0)$. For any $x \in B_E(a; \delta_0)$:
$$
\begin{gather}
|f(x)g(x) - f(a)g(a)| \le |g(x)| |f(x) - f(a)| + |f(a)| |g(x) - g(a)| \le M |f(x) - f(a)| + |f(a)| |g(x) - g(a)|. \tag{13}
\end{gather}
$$
Given $\varepsilon > 0$, choose $\delta_3, \delta_4 > 0$ such that $d(x, a) < \delta_3$ implies $|f(x) - f(a)| < \varepsilon / (2M)$ and $d(x, a) < \delta_4$ implies $|g(x) - g(a)| < \varepsilon / (2(|f(a)| + 1))$. Then for $x \in B_E(a; \min(\delta_0, \delta_3, \delta_4))$, step 13 yields $|f(x)g(x) - f(a)g(a)| < \varepsilon / 2 + \varepsilon / 2 = \varepsilon$, so $f \cdot g$ is continuous at $a$.

Finally, suppose $g(x) \neq 0$ for all $x \in E$. By Part 4 applied to $g$ at $a$, there exists $\delta_5 > 0$ such that $|g(x)| > |g(a)| / 2 > 0$ for all $x \in B_E(a; \delta_5)$. For every $x \in B_E(a; \delta_5)$:
$$
\begin{gather}
\left|\frac{1}{g(x)} - \frac{1}{g(a)}\right| = \frac{|g(x) - g(a)|}{|g(x)| |g(a)|} < \frac{2}{|g(a)|^2} |g(x) - g(a)|. \tag{14}
\end{gather}
$$
Given $\varepsilon > 0$, continuity of $g$ at $a$ gives $\delta_6 > 0$ such that $d(x, a) < \delta_6$ implies $|g(x) - g(a)| < \varepsilon |g(a)|^2 / 2$. Then for $x \in B_E(a; \min(\delta_5, \delta_6))$, step 14 gives $|1/g(x) - 1/g(a)| < \varepsilon$, proving that $1/g$ is continuous at $a$. Applying the product rule just established to $f \cdot (1/g)$ shows that $f/g$ is continuous at $a$.
$$\textbf{Q.E.D.}$$
