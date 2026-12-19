---
dg-publish: true
---
Let $a \in \mathbb{R}$ be an arbitrary real number.

---
# Theorem 1
Let $P(x) = \sum_{k=0}^n c_k x^k$ be a polynomial of degree $n \in \mathbb{N} \cup \{0\}$ with real coefficients $c_k \in \mathbb{R}$.

If $n = 0$, then $P(x) = c_0$ is constant, so for any $\varepsilon > 0$ and any $\delta > 0$, $\vert{}P(x) - P(a)\vert{} = \vert{}c_0 - c_0\vert{} = 0 < \varepsilon$ for all $x \in \mathbb{R}$, yielding $\lim_{x \to a} P(x) = P(a)$.

Assume now that $n \ge 1$. For any $x \in \mathbb{R}$, applying the algebraic identity $x^k - a^k = (x - a)\sum_{j=0}^{k-1} x^j a^{k-1-j}$ to each non-constant term yields:
$$
\begin{gather}
P(x) - P(a) = \sum_{k=1}^n c_k (x^k - a^k) = (x - a) \sum_{k=1}^n c_k \sum_{j=0}^{k-1} x^j a^{k-1-j} \tag{1}
\end{gather}
$$
For any $x \in \mathbb{R}$ satisfying $\vert{}x - a\vert{} < 1$, the triangle inequality gives:
$$
\begin{gather}
\vert{}x\vert{} = \vert{}(x - a) + a\vert{} \le \vert{}x - a\vert{} + \vert{}a\vert{} < \vert{}a\vert{} + 1 \tag{2}
\end{gather}
$$
Since $\vert{}a\vert{} < \vert{}a\vert{} + 1$ as well, every product in the inner sum satisfies $\vert{}x\vert{}^j \vert{}a\vert{}^{k-1-j} \le (\vert{}a\vert{} + 1)^{k-1}$ for all $k \in \{1, \dots, n\}$ and $j \in \{0, \dots, k-1\}$. Defining the positive constant $M := 1 + \sum_{k=1}^n k \vert{}c_k\vert{} (\vert{}a\vert{} + 1)^{k-1} \ge 1 > 0$, the triangle inequality applied to step 1 implies that for all $x$ with $\vert{}x - a\vert{} < 1$:
$$
\begin{gather}
\vert{}P(x) - P(a)\vert{} \le \vert{}x - a\vert{} \sum_{k=1}^n \vert{}c_k\vert{} \sum_{j=0}^{k-1} \vert{}x\vert{}^j \vert{}a\vert{}^{k-1-j} \le \vert{}x - a\vert{} \sum_{k=1}^n k \vert{}c_k\vert{} (\vert{}a\vert{} + 1)^{k-1} \le M \vert{}x - a\vert{} \tag{3}
\end{gather}
$$
Let $\varepsilon > 0$ be given, and set:
$$
\begin{gather}
\delta := \min\left(1, \ \frac{\varepsilon}{M}\right) > 0 \tag{4}
\end{gather}
$$
For every $x \in \mathbb{R}$ satisfying $0 < \vert{}x - a\vert{} < \delta$, both $\vert{}x - a\vert{} < 1$ and $\vert{}x - a\vert{} < \frac{\varepsilon}{M}$ hold, so step 3 yields:
$$
\begin{gather}
\vert{}P(x) - P(a)\vert{} \le M \vert{}x - a\vert{} < M \cdot \frac{\varepsilon}{M} = \varepsilon \tag{5}
\end{gather}
$$
Thus, $\lim_{x \to a} P(x) = P(a)$.

---
# Theorem 2
Let $R(x) = \frac{P(x)}{Q(x)}$ be a rational function, where $P(x)$ and $Q(x)$ are polynomials, defined on its natural domain $E = \{x \in \mathbb{R} \mid Q(x) \neq 0\}$, and assume that $Q(a) \neq 0$.

By Theorem 1, $\lim_{x \to a} Q(x) = Q(a)$. Since $\frac{\vert{}Q(a)\vert{}}{2} > 0$, there exists $\delta_1 > 0$ such that $\vert{}Q(x) - Q(a)\vert{} < \frac{\vert{}Q(a)\vert{}}{2}$ for all $x \in \mathring{U}_{\delta_1}(a) = \{x \in \mathbb{R} \mid 0 < \vert{}x - a\vert{} < \delta_1\}$. By the reverse triangle inequality, every $x \in \mathring{U}_{\delta_1}(a)$ satisfies:
$$
\begin{gather}
\vert{}Q(x)\vert{} \ge \vert{}Q(a)\vert{} - \vert{}Q(x) - Q(a)\vert{} > \vert{}Q(a)\vert{} - \frac{\vert{}Q(a)\vert{}}{2} = \frac{\vert{}Q(a)\vert{}}{2} > 0 \tag{6}
\end{gather}
$$
In particular, $Q(x) \neq 0$ for all $x \in \mathring{U}_{\delta_1}(a)$, so $\mathring{U}_{\delta_1}(a) \subseteq E$. Every punctured neighborhood of $a$ therefore intersects $E$, establishing that $a$ is an accumulation point of $E$.

For any $x \in \mathring{U}_{\delta_1}(a)$, combining over a common denominator, applying the triangle inequality, and substituting the lower bound from step 6 yields:
$$
\begin{gather}
\left\vert{}\frac{P(x)}{Q(x)} - \frac{P(a)}{Q(a)}\right\vert{} = \frac{\vert{}(P(x) - P(a))Q(a) + P(a)(Q(a) - Q(x))\vert{}}{\vert{}Q(x)\vert{} \vert{}Q(a)\vert{}} \le \frac{2}{\vert{}Q(a)\vert{}} \vert{}P(x) - P(a)\vert{} + \frac{2 \vert{}P(a)\vert{}}{\vert{}Q(a)\vert{}^2} \vert{}Q(x) - Q(a)\vert{} \tag{7}
\end{gather}
$$
Let $\varepsilon > 0$ be given. By Theorem 1 applied to $P$ and $Q$, there exist $\delta_2 > 0$ and $\delta_3 > 0$ such that:
$$
\begin{gather}
0 < \vert{}x - a\vert{} < \delta_2 \implies \vert{}P(x) - P(a)\vert{} < \frac{\varepsilon \vert{}Q(a)\vert{}}{4} \quad \text{and} \quad 0 < \vert{}x - a\vert{} < \delta_3 \implies \vert{}Q(x) - Q(a)\vert{} < \frac{\varepsilon \vert{}Q(a)\vert{}^2}{4(\vert{}P(a)\vert{} + 1)} \tag{8}
\end{gather}
$$
Define $\delta := \min(\delta_1, \delta_2, \delta_3) > 0$. For all $x \in E$ satisfying $0 < \vert{}x - a\vert{} < \delta$, steps 7 and 8 yield:
$$
\begin{gather}
\left\vert{}\frac{P(x)}{Q(x)} - \frac{P(a)}{Q(a)}\right\vert{} < \frac{2}{\vert{}Q(a)\vert{}} \cdot \frac{\varepsilon \vert{}Q(a)\vert{}}{4} + \frac{2 \vert{}P(a)\vert{}}{\vert{}Q(a)\vert{}^2} \cdot \frac{\varepsilon \vert{}Q(a)\vert{}^2}{4(\vert{}P(a)\vert{} + 1)} = \frac{\varepsilon}{2} + \frac{\varepsilon}{2} \cdot \frac{\vert{}P(a)\vert{}}{\vert{}P(a)\vert{} + 1} < \varepsilon \tag{9}
\end{gather}
$$
Thus, $\lim_{x \to a} R(x) = \frac{P(a)}{Q(a)} = R(a)$.

---
# Theorem 3
Let $n \in \mathbb{N}$, and let $f(x) = \sqrt[n]{x} = x^{1/n}$ on the domain $E = (0, +\infty)$ if $n$ is even, or $E = \mathbb{R}$ if $n$ is odd. Let $a \in E$.

**Case 1: $a > 0$ (arbitrary $n \in \mathbb{N}$).**
For any $x > 0$ and $a > 0$, the algebraic identity for the difference of $n$-th powers yields:
$$
\begin{gather}
x - a = (\sqrt[n]{x} - \sqrt[n]{a}) \sum_{k=0}^{n-1} (\sqrt[n]{x})^{n-1-k} (\sqrt[n]{a})^k \tag{10}
\end{gather}
$$
Because $x > 0$ and $a > 0$, every term in the summation of step 10 is strictly positive. Retaining only the final term corresponding to $k = n - 1$ (with equality when $n = 1$) establishes the inequality:
$$
\begin{gather}
\sum_{k=0}^{n-1} (\sqrt[n]{x})^{n-1-k} (\sqrt[n]{a})^k \ge (\sqrt[n]{a})^{n-1} = a^{\frac{n-1}{n}} > 0 \tag{11}
\end{gather}
$$
Dividing step 10 by the positive sum and taking the absolute value yields:
$$
\begin{gather}
\vert{}\sqrt[n]{x} - \sqrt[n]{a}\vert{} = \frac{\vert{}x - a\vert{}}{\sum_{k=0}^{n-1} (\sqrt[n]{x})^{n-1-k} (\sqrt[n]{a})^k} \le \frac{\vert{}x - a\vert{}}{a^{\frac{n-1}{n}}} \tag{12}
\end{gather}
$$
Let $\varepsilon > 0$ be given. Define the positive distance:
$$
\begin{gather}
\delta := \min\left(\frac{a}{2}, \ \varepsilon \cdot a^{\frac{n-1}{n}}\right) > 0 \tag{13}
\end{gather}
$$
For all $x$ satisfying $0 < \vert{}x - a\vert{} < \delta$, the bound $\vert{}x - a\vert{} < \frac{a}{2}$ implies $x > a - \frac{a}{2} = \frac{a}{2} > 0$, ensuring that $x \in (0, +\infty)$ and that step 12 applies. Combining step 12 and step 13 yields:
$$
\begin{gather}
\vert{}\sqrt[n]{x} - \sqrt[n]{a}\vert{} \le \frac{\vert{}x - a\vert{}}{a^{\frac{n-1}{n}}} < \frac{\varepsilon \cdot a^{\frac{n-1}{n}}}{a^{\frac{n-1}{n}}} = \varepsilon \tag{14}
\end{gather}
$$
Thus, $\lim_{x \to a} \sqrt[n]{x} = \sqrt[n]{a}$ for all $a > 0$.

**Case 2: $a = 0$ ($n$ odd).**
Let $\varepsilon > 0$ be given, and set $\delta := \varepsilon^n > 0$. Because $n$ is odd, $\vert{}\sqrt[n]{x}\vert{} = \sqrt[n]{\vert{}x\vert{}}$ for all $x \in \mathbb{R}$, and the map $t \mapsto \sqrt[n]{t}$ is strictly increasing on $[0, +\infty)$. Consequently, for all $x \in \mathbb{R}$ satisfying $0 < \vert{}x - 0\vert{} < \delta$:
$$
\begin{gather}
\vert{}\sqrt[n]{x} - \sqrt[n]{0}\vert{} = \vert{}\sqrt[n]{x}\vert{} = \sqrt[n]{\vert{}x\vert{}} < \sqrt[n]{\varepsilon^n} = \varepsilon \tag{15}
\end{gather}
$$
Thus, $\lim_{x \to 0} \sqrt[n]{x} = 0 = \sqrt[n]{0}$.

**Case 3: $a < 0$ ($n$ odd).**
Set $b := -a > 0$, and let $\varepsilon > 0$ be given. By Case 1 applied at $b > 0$, there exists $\delta > 0$ such that $\vert{}\sqrt[n]{y} - \sqrt[n]{b}\vert{} < \varepsilon$ whenever $0 < \vert{}y - b\vert{} < \delta$. For any $x \in \mathbb{R}$ satisfying $0 < \vert{}x - a\vert{} < \delta$, setting $y := -x$ gives $0 < \vert{}y - b\vert{} = \vert{}(-x) - (-a)\vert{} = \vert{}x - a\vert{} < \delta$. By odd symmetry of the $n$-th root ($\sqrt[n]{x} = -\sqrt[n]{-x}$ for odd $n$):
$$
\begin{gather}
\vert{}\sqrt[n]{x} - \sqrt[n]{a}\vert{} = \vert{}(-\sqrt[n]{-x}) - (-\sqrt[n]{-a})\vert{} = \vert{}\sqrt[n]{y} - \sqrt[n]{b}\vert{} < \varepsilon \tag{16}
\end{gather}
$$
Thus, $\lim_{x \to a} \sqrt[n]{x} = \sqrt[n]{a}$ for all $a < 0$.

Combining all three cases establishes that $\lim_{x \to a} \sqrt[n]{x} = \sqrt[n]{a}$ for every $a \in E$.
$$
\begin{gather}
\textbf{Q.E.D.}
\end{gather}
$$
