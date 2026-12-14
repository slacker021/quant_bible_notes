---
dg-publish: true
---
Let $E_1 \subseteq \mathbb{R}$, $E_2 \subseteq \mathbb{R}$, and $E := E_1 \times E_2 \subseteq \mathbb{R}^2$, and let $(a^1, a^2)$ be a limit point of $E$ such that $a^1$ is a limit point of $E_1$ and $a^2$ is a limit point of $E_2$. Let $f : E \to \mathbb{R}^n$ (or more generally into a metric space) be a mapping such that the double limit
$$
\begin{gather}
\lim_{(x^1, x^2) \to (a^1, a^2)} f(x^1, x^2) = A \tag{1}
\end{gather}
$$
exists, and such that for every $x^1 \in E_1$ in some punctured neighborhood of $a^1$ in $E_1$, the inner limit
$$
\begin{gather}
\varphi(x^1) := \lim_{x^2 \to a^2} f(x^1, x^2) \tag{2}
\end{gather}
$$
exists.

Let $\varepsilon > 0$ be given. By step 1 and the definition of the double limit, there exists $\delta_1 > 0$ such that for all $(x^1, x^2) \in E$,
$$
\begin{gather}
0 < d((x^1, x^2), (a^1, a^2)) < \delta_1 \implies d(f(x^1, x^2), A) < \frac{\varepsilon}{2}. \tag{3}
\end{gather}
$$
By the hypothesis on step 2, there exists $\delta_2 > 0$ such that $\varphi(x^1) = \lim_{x^2 \to a^2} f(x^1, x^2)$ exists for all $x^1 \in E_1$ satisfying $0 < |x^1 - a^1| < \delta_2$. Set $\delta := \min(\delta_1, \delta_2) > 0$.

Fix any $x^1 \in E_1$ such that
$$
\begin{gather}
0 < |x^1 - a^1| < \frac{\delta}{\sqrt{2}}. \tag{4}
\end{gather}
$$
Since $\delta / \sqrt{2} < \delta \le \delta_2$, the limit $\varphi(x^1)$ in step 2 exists. Consequently, there exists $\eta > 0$ such that for all $x^2 \in E_2$,
$$
\begin{gather}
0 < |x^2 - a^2| < \eta \implies d(f(x^1, x^2), \varphi(x^1)) < \frac{\varepsilon}{2}. \tag{5}
\end{gather}
$$
Because $a^2$ is a limit point of $E_2$, there exists $x^2 \in E_2$ satisfying
$$
\begin{gather}
0 < |x^2 - a^2| < \min\left(\eta, \frac{\delta}{\sqrt{2}}\right). \tag{6}
\end{gather}
$$
For this pair $(x^1, x^2) \in E = E_1 \times E_2$, step 4 and step 6 give:
$$
\begin{gather}
0 < d((x^1, x^2), (a^1, a^2)) = \sqrt{(x^1 - a^1)^2 + (x^2 - a^2)^2} < \sqrt{\frac{\delta^2}{2} + \frac{\delta^2}{2}} = \delta \le \delta_1. \tag{7}
\end{gather}
$$
Applying step 3 to $(x^1, x^2)$ via step 7 yields $d(f(x^1, x^2), A) < \varepsilon / 2$, while applying step 5 via step 6 yields $d(f(x^1, x^2), \varphi(x^1)) < \varepsilon / 2$. By the triangle inequality:
$$
\begin{gather}
d(\varphi(x^1), A) \le d(\varphi(x^1), f(x^1, x^2)) + d(f(x^1, x^2), A) < \frac{\varepsilon}{2} + \frac{\varepsilon}{2} = \varepsilon. \tag{8}
\end{gather}
$$
Since $x^1 \in E_1$ satisfying $0 < |x^1 - a^1| < \delta / \sqrt{2}$ was arbitrary, step 8 establishes that $\lim_{x^1 \to a^1} \varphi(x^1) = A$, that is:
$$
\begin{gather}
\lim_{x^1 \to a^1} \left(\lim_{x^2 \to a^2} f(x^1, x^2)\right) = \lim_{(x^1, x^2) \to (a^1, a^2)} f(x^1, x^2) = A. \tag{9}
\end{gather}
$$
The symmetric argument interchanging the roles of $x^1$ and $x^2$ shows that whenever $\psi(x^2) := \lim_{x^1 \to a^1} f(x^1, x^2)$ exists for all $x^2 \in E_2$ in a punctured neighborhood of $a^2$, the iterated limit $\lim_{x^2 \to a^2} \psi(x^2)$ also exists and equals $A$.
$$\textbf{Q.E.D.}$$
