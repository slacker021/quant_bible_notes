---
dg-publish: true
---
Let $m \in \mathbb{N}$, let $I^m := \{x = (x^1, \dots, x^m) \in \mathbb{R}^m \mid a^i \le x^i \le b^i,\; i = 1, \dots, m\}$ (with $a^i \le b^i$ for all $i \in \{1, \dots, m\}$) be a closed $m$-dimensional block in $\mathbb{R}^m$, let $I := [a, b] \subset \mathbb{R}$ (with $a \le b$) be a compact interval, and let $f : I^m \times I \to \mathbb{R}$ be continuous on the product block $I^m \times I \subset \mathbb{R}^{m+1}$. Equip $\mathbb{R}^m$, $\mathbb{R}$, and $\mathbb{R}^{m+1}$ with their standard Euclidean metrics $d_{\mathbb{R}^m}(x_1, x_2) = \|x_1 - x_2\|_2$, $d_{\mathbb{R}}(y_1, y_2) = |y_1 - y_2|$, and $d_{\mathbb{R}^{m+1}}$, which satisfies for all $(x_1, y_1), (x_2, y_2) \in \mathbb{R}^m \times \mathbb{R} = \mathbb{R}^{m+1}$:
$$
\begin{gather}
d_{\mathbb{R}^{m+1}}\bigl((x_1, y_1), (x_2, y_2)\bigr) = \sqrt{\sum_{i=1}^m (x_1^i - x_2^i)^2 + (y_1 - y_2)^2} = \sqrt{\|x_1 - x_2\|_2^2 + |y_1 - y_2|^2}. \tag{1}
\end{gather}
$$

---
# Proposition 1
Express the product domain $I^m \times I \subset \mathbb{R}^{m+1}$ explicitly as:
$$
\begin{gather}
I^m \times I = \bigl\{(x^1, \dots, x^m, y) \in \mathbb{R}^{m+1} \;\big|\; a^i \le x^i \le b^i \text{ for } i \in \{1, \dots, m\},\; a \le y \le b\bigr\}. \tag{2}
\end{gather}
$$
Because $a^i \le b^i$ ($i \in \{1, \dots, m\}$) and $a \le b$, step 2 defines a closed $(m+1)$-dimensional interval in $\mathbb{R}^{m+1}$, which is non-empty (containing $(a^1, \dots, a^m, a)$) and compact by [[Proof of the Compactness of a Closed m-Dimensional Interval|the compactness of a closed m-dimensional interval]]. Because $f : I^m \times I \to \mathbb{R}$ is continuous on the non-empty compact set $I^m \times I$, [[Proof of the Global Properties of Continuous Mappings on Compact Sets|the Heine–Cantor theorem]] ensures that $f$ is uniformly continuous on $I^m \times I$: for every $\varepsilon > 0$, there exists $\delta > 0$ such that for all $(x_1, y_1), (x_2, y_2) \in I^m \times I$,
$$
\begin{gather}
d_{\mathbb{R}^{m+1}}\bigl((x_1, y_1), (x_2, y_2)\bigr) < \delta \implies |f(x_1, y_1) - f(x_2, y_2)| < \varepsilon. \tag{3}
\end{gather}
$$

Specializing step 3 via step 1 yields both parameter-uniform statements:
- Setting $x_1 = x_2 = x \in I^m$ gives $d_{\mathbb{R}^{m+1}}\bigl((x, y_1), (x, y_2)\bigr) = |y_1 - y_2|$; thus $|y_1 - y_2| < \delta$ implies $|f(x, y_1) - f(x, y_2)| < \varepsilon$ uniformly for all $x \in I^m$.
- Setting $y_1 = y_2 = y \in I$ gives $d_{\mathbb{R}^{m+1}}\bigl((x_1, y), (x_2, y)\bigr) = \|x_1 - x_2\|_2$; thus $\|x_1 - x_2\|_2 < \delta$ implies $|f(x_1, y) - f(x_2, y)| < \varepsilon$ uniformly for all $y \in I$.

---
# Proposition 2
Fix an arbitrary parameter point $x \in I^m$, and define the vertical slice embedding $\iota_x : [a, b] \to I^m \times I \subset \mathbb{R}^{m+1}$ by $\iota_x(y) := (x^1, \dots, x^m, y)$. Each coordinate function of $\iota_x$ is either a constant $x^i$ or the identity $y \mapsto y$, hence continuous on $[a, b]$ by [[Proof of the Local Properties of Continuous Mappings in R^m|the continuity of constant and coordinate projection mappings]]. By [[Proof of the Coordinatewise Characterization of Continuity in R^n|the coordinatewise characterization of continuity]], $\iota_x$ is continuous on $[a, b]$. Because $f$ is continuous on $I^m \times I$, [[Proof of the Local Properties of Continuous Mappings in R^m|the continuity of compositions]] proves that the slice function $f_x := f \circ \iota_x : [a, b] \to \mathbb{R}$, given by $f_x(y) = f(x, y)$, is continuous on $[a, b]$.

Consider the two cases for the interval $[a, b]$ ($a \le b$):
- **Case 1 ($a = b$):** Here $[a, b] = \{a\}$ is a degenerate interval, on which $f_x$ is Riemann integrable with degenerate integral $F(x) = \int_a^a f(x, y)\,dy = 0$ for every $x \in I^m$ by [[Proof of Monotonicity and the Absolute Value Integral Inequality|the degenerate-interval integral property]]. Consequently $F \equiv 0$ on $I^m$ is uniformly continuous on $I^m$ (for any $\varepsilon > 0$ and $\delta := 1 > 0$, $|F(x_1) - F(x_2)| = 0 < \varepsilon$ whenever $\|x_1 - x_2\|_2 < \delta$).
- **Case 2 ($a < b$):** Because $f_x \in C[a, b]$ on the non-degenerate compact interval $[a, b]$, [[Proof of the Integrability of Continuous Functions on Compact Intervals|the integrability of continuous functions on compact intervals]] guarantees that $f_x \in \mathcal{R}[a, b]$, so $F(x) := \int_a^b f(x, y)\,dy$ is well-defined for every $x \in I^m$.

  To establish uniform continuity of $F$ on $I^m$, let $\varepsilon > 0$ be arbitrary and define the auxiliary tolerance:
  $$
  \begin{gather}
  \varepsilon_0 := \frac{\varepsilon}{(b - a) + 1} > 0. \tag{4}
  \end{gather}
  $$
  Applying Part 1 with tolerance $\varepsilon_0$ produces $\delta > 0$ such that for all $x_1, x_2 \in I^m$ satisfying $\|x_1 - x_2\|_2 < \delta$ and all $y \in [a, b]$:
  $$
  \begin{gather}
  |f(x_1, y) - f(x_2, y)| < \varepsilon_0. \tag{5}
  \end{gather}
  $$
  Let $x_1, x_2 \in I^m$ satisfy $d_{\mathbb{R}^m}(x_1, x_2) = \|x_1 - x_2\|_2 < \delta$. Because $f_{x_1}, f_{x_2} \in \mathcal{R}[a, b]$, [[Proof of the Linearity of the Riemann Integral|the linearity of the Riemann integral]] ensures $f_{x_1} - f_{x_2} \in \mathcal{R}[a, b]$ and $F(x_1) - F(x_2) = \int_a^b \bigl(f(x_1, y) - f(x_2, y)\bigr)\,dy$. Applying [[Proof of Monotonicity and the Absolute Value Integral Inequality|the absolute value integral inequality and upper-bound monotonicity]] (with upper bound $\varepsilon_0$ from step 5) together with step 4 yields:
  $$
  \begin{align}
  |F(x_1) - F(x_2)| &= \left|\int_a^b \bigl(f(x_1, y) - f(x_2, y)\bigr)\,dy\right| \nonumber \\[2mm]
  &\le \int_a^b |f(x_1, y) - f(x_2, y)|\,dy \nonumber \\[2mm]
  &\le \varepsilon_0 (b - a) = \frac{b - a}{(b - a) + 1}\,\varepsilon < \varepsilon, \tag{6}
  \end{align}
  $$
  because $0 < b - a < (b - a) + 1$. Since $\delta > 0$ depends only on $\varepsilon$ (via $\varepsilon_0$), step 6 establishes that $F$ is uniformly continuous (and hence continuous) on $I^m$.
$$\textbf{Q.E.D.}$$
