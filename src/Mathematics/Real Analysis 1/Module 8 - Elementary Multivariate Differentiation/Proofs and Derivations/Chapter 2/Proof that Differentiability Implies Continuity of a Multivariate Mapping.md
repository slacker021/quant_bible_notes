---
dg-publish: true
---
Let $m, n \in \mathbb{N}$, let $E \subseteq \mathbb{R}^m$ be a non-empty subset, let $f : E \to \mathbb{R}^n$ be a mapping, and let $x \in E \cap E'$ be a limit point of $E$. Equip $\mathbb{R}^m$ and $\mathbb{R}^n$ with their [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|standard Euclidean]] [[Chapter 1 - The Linear Structure on R^m|norms]] $\|\cdot\|_2$, so that $d(y, x) = \|y - x\|_2$ on $\mathbb{R}^m$ and $d(f(y), f(x)) = \|f(y) - f(x)\|_2$ on $\mathbb{R}^n$. Because $x \in E'$, every $(E - x) \cap \mathring{B}(0; \delta)$ ($\delta > 0$) is non-empty, making $\mathcal{B}_{E - x}(0) := \{(E - x) \cap \mathring{B}(0; \delta) \mid \delta > 0\}$ a [[Chapter 2 - Limits and Continuity of Functions of Several Variables|filter base]] in $E - x := \{h \in \mathbb{R}^m \mid x + h \in E\}$.

Assume that $f$ is differentiable at $x$. Then there exist a linear transformation $L(x) \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}^n)$ and a remainder mapping $\alpha(x; \cdot) : E - x \to \mathbb{R}^n$ satisfying:
$$
\begin{gather}
f(x + h) - f(x) = L(x)h + \alpha(x; h) \qquad \text{for all } h \in E - x, \tag{1}
\end{gather}
$$
where $\alpha(x; h) = o(\|h\|_2)$ over $\mathcal{B}_{E - x}(0)$.

By Part 1 of [[Proof of Boundedness and Uniform Continuity of Linear Maps on R^m|the boundedness and uniform continuity of linear maps on $\mathbb{R}^m$]], the operator norm $\|L(x)\|_{\mathrm{op}} \ge 0$ of $L(x)$ exists and obeys:
$$
\begin{gather}
\|L(x)h\|_2 \le \|L(x)\|_{\mathrm{op}}\,\|h\|_2 \qquad \text{for every } h \in \mathbb{R}^m. \tag{2}
\end{gather}
$$
Applying the $\varepsilon$-formulation in Part 1 of [[Chapter 1 - The Linear Structure on R^m|Landau Asymptotic Comparison (o and O) for Vector-Valued Mappings over a Filter Base]] to $\alpha(x; h) = o(h)$ over $\mathcal{B}_{E - x}(0)$ with tolerance $1 > 0$ yields a base element $(E - x) \cap \mathring{B}(0; \delta_1) \in \mathcal{B}_{E - x}(0)$ ($\delta_1 > 0$) such that:
$$
\begin{gather}
\|\alpha(x; h)\|_2 \le \|h\|_2 \qquad \text{for all } h \in (E - x) \cap \mathring{B}(0; \delta_1). \tag{3}
\end{gather}
$$

Let $\varepsilon > 0$ be an arbitrary error tolerance, and define:
$$
\begin{gather}
\delta := \min\!\left(\delta_1,\, \frac{\varepsilon}{\|L(x)\|_{\mathrm{op}} + 2}\right) > 0, \tag{4}
\end{gather}
$$
which is strictly positive without division-by-zero ambiguity even when $L(x) = 0$ because $\|L(x)\|_{\mathrm{op}} + 2 \ge 2 > 0$.

Now consider an arbitrary point $y \in E$ satisfying $d(y, x) = \|y - x\|_2 < \delta$.
- If $y = x$, then $d\bigl(f(y), f(x)\bigr) = 0 < \varepsilon$ by [[Proof of the Metric Axioms and Coordinate Equivalence of the Euclidean Distance|the metric axioms for Euclidean distance]].
- If $y \neq x$, set $h := y - x$. Then $x + h = y \in E$ and $0 < \|h\|_2 < \delta \le \delta_1$, so $h \in (E - x) \cap \mathring{B}(0; \delta_1)$. Applying the [[Proof of the Triangle Inequality and Reverse Triangle Inequality|triangle inequality]] in [[Proof of the Metric Axioms and Coordinate Equivalence of the Euclidean Distance|$(\mathbb{R}^n, \|\cdot\|_2)$]] to step 1 together with step 2, step 3, and step 4 gives:
$$
\begin{align}
d\bigl(f(y), f(x)\bigr) &= \|f(x + h) - f(x)\|_2 = \|L(x)h + \alpha(x; h)\|_2 \nonumber \\[2mm]
&\le \|L(x)h\|_2 + \|\alpha(x; h)\|_2 \nonumber \\[2mm]
&\le \bigl(\|L(x)\|_{\mathrm{op}} + 1\bigr)\|h\|_2 \nonumber \\[2mm]
&< \bigl(\|L(x)\|_{\mathrm{op}} + 1\bigr) \frac{\varepsilon}{\|L(x)\|_{\mathrm{op}} + 2} < \varepsilon, \tag{5}
\end{align}
$$
since $\|L(x)\|_{\mathrm{op}} \ge 0$ implies $\frac{\|L(x)\|_{\mathrm{op}} + 1}{\|L(x)\|_{\mathrm{op}} + 2} < 1$.

Because $\varepsilon > 0$ was arbitrary, step 5 shows that for every $\varepsilon > 0$ there exists $\delta > 0$ such that every $y \in E$ with $d(y, x) < \delta$ (and in particular every $y \in E$ with $0 < d(y, x) < \delta$) satisfies $d\bigl(f(y), f(x)\bigr) < \varepsilon$. By [[Chapter 2 - Limits and Continuity of Functions of Several Variables|Pointwise Continuity of a Multivariate Mapping]] and [[Chapter 2 - Limits and Continuity of Functions of Several Variables|Canonical Filter Bases and Infinite Limits in R^m]], $f$ is continuous at $x$ (equivalently, $\lim_{E \ni y \to x} f(y) = f(x)$).
$$\textbf{Q.E.D.}$$
