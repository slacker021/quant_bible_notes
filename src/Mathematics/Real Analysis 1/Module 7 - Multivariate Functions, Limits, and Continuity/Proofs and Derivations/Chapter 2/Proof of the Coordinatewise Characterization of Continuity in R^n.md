---
dg-publish: true
---
Let $E \subseteq \mathbb{R}^m$, let $a \in E$, and let $f : E \to \mathbb{R}^n$ be a mapping with coordinate functions $f^1, \dots, f^n : E \to \mathbb{R}$ defined by $f(x) = (f^1(x), \dots, f^n(x))$ for every $x \in E$. By the coordinate equivalence of the Euclidean distance in $\mathbb{R}^n$ ([[Proof of the Metric Axioms and Coordinate Equivalence of the Euclidean Distance]]), for all $x \in E$:
$$
\begin{gather}
|f^i(x) - f^i(a)| \le d(f(x), f(a)) \le \sqrt{n} \max_{1 \le j \le n} |f^j(x) - f^j(a)| \quad \text{for every } i \in \{1, \dots, n\}. \tag{1}
\end{gather}
$$

# Part 1: Continuity of $f$ Implies Continuity of Each Coordinate Function $f^i$
Suppose $f$ is continuous at $a$. Let $i \in \{1, \dots, n\}$ and let $\varepsilon > 0$ be given. By the $\varepsilon$–$\delta$ characterization of continuity of $f$ at $a$, there exists $\delta > 0$ such that for all $x \in E$,
$$
\begin{gather}
d(x, a) < \delta \implies d(f(x), f(a)) < \varepsilon. \tag{2}
\end{gather}
$$
By the left inequality of step 1 and step 2, for every $x \in E$ with $d(x, a) < \delta$:
$$
\begin{gather}
|f^i(x) - f^i(a)| \le d(f(x), f(a)) < \varepsilon. \tag{3}
\end{gather}
$$
Thus each coordinate function $f^i$ is continuous at $a$. (In particular, if $a$ is an isolated point of $E$, any $\delta > 0$ small enough that $B_E(a; \delta) = \{a\}$ satisfies step 2 and step 3 vacuously since $f^i(a) - f^i(a) = 0 < \varepsilon$.)

---
# Part 2: Continuity of Every Coordinate Function $f^i$ Implies Continuity of $f$
Suppose each coordinate function $f^1, \dots, f^n$ is continuous at $a$. Let $\varepsilon > 0$ be given. For each $j \in \{1, \dots, n\}$, continuity of $f^j$ at $a$ yields $\delta_j > 0$ such that for all $x \in E$,
$$
\begin{gather}
d(x, a) < \delta_j \implies |f^j(x) - f^j(a)| < \frac{\varepsilon}{\sqrt{n}}. \tag{4}
\end{gather}
$$
Set $\delta := \min(\delta_1, \dots, \delta_n) > 0$. For any $x \in E$ satisfying $d(x, a) < \delta$, step 4 holds for every $j \in \{1, \dots, n\}$, so $\max_{1 \le j \le n} |f^j(x) - f^j(a)| < \varepsilon / \sqrt{n}$. Combining this bound with the right inequality of step 1 gives:
$$
\begin{gather}
d(f(x), f(a)) \le \sqrt{n} \max_{1 \le j \le n} |f^j(x) - f^j(a)| < \sqrt{n} \cdot \frac{\varepsilon}{\sqrt{n}} = \varepsilon. \tag{5}
\end{gather}
$$
Hence $f$ is continuous at $a$. (Equivalently, if $a$ is an isolated point of $E$, both $f$ and every $f^i$ are vacuously continuous at $a$; if $a$ is a limit point of $E$, continuity at $a$ is $\lim_{x \to a} f(x) = f(a)$, which reduces to the coordinatewise limit characterization in [[Proof of the Coordinatewise Characterization of Convergence in R^n]].)
$$\textbf{Q.E.D.}$$
