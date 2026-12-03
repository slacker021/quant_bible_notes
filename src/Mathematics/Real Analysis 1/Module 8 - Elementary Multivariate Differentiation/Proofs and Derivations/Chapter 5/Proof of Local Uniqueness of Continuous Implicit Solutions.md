---
dg-publish: true
---
Let $m, n, p \in \mathbb{N}$ ($p \ge 1$), let $U \subseteq \mathbb{R}^m \times \mathbb{R}^n$ be an open neighborhood of $(x_0, y_0) \in \mathbb{R}^m \times \mathbb{R}^n$, let $F \in C^p(U, \mathbb{R}^n)$ satisfy $F(x_0, y_0) = 0$ and $\det F'_y(x_0, y_0) \neq 0$, and let $f : I_x^m \to I_y^n$ be the $C^p$-mapping resolving $F(x, y) = 0$ on the open product neighborhood $I = I_x^m \times I_y^n \subseteq U$ obtained in [[Proof of the Implicit Function Theorem]], where $I_y^n = \{y = (y^1, \dots, y^n) \in \mathbb{R}^n \mid |y^j - y_0^j| < \beta_j,\; j = 1, \dots, n\}$ ($\beta_1, \dots, \beta_n > 0$). Let $\tilde{f} : W \to \mathbb{R}^n$ be a mapping defined on an open neighborhood $W \subseteq I_x^m$ of $x_0$ such that $(x, \tilde{f}(x)) \in U$ and $F\bigl(x, \tilde{f}(x)\bigr) = 0$ for all $x \in W$, $\tilde{f}(x_0) = y_0$, and $\tilde{f}$ is continuous at $x_0$. Equip $\mathbb{R}^m$ and $\mathbb{R}^n$ with their standard Euclidean metrics $d$ ([[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets]]).

Define the positive radius $\varepsilon := \min_{1 \le j \le n} \beta_j > 0$. For every point $y = (y^1, \dots, y^n) \in B_{\mathbb{R}^n}(y_0; \varepsilon)$, the Coordinate Equivalence inequality ([[Proof of the Metric Axioms and Coordinate Equivalence of the Euclidean Distance]]) implies:
$$
\begin{gather}
|y^j - y_0^j| \le d(y, y_0) < \varepsilon \le \beta_j \qquad \text{for every } j \in \{1, \dots, n\}, \tag{1}
\end{gather}
$$
so that $B_{\mathbb{R}^n}(y_0; \varepsilon) \subseteq I_y^n$.

Because $\tilde{f} : W \to \mathbb{R}^n$ is continuous at $x_0 \in W$ with $\tilde{f}(x_0) = y_0$ ([[Chapter 2 - Limits and Continuity of Functions of Several Variables]]), there exists $\delta_1 > 0$ such that for all $x \in W$:
$$
\begin{gather}
d(x, x_0) < \delta_1 \implies d\bigl(\tilde{f}(x), y_0\bigr) = d\bigl(\tilde{f}(x), \tilde{f}(x_0)\bigr) < \varepsilon. \tag{2}
\end{gather}
$$
Furthermore, because $W$ is an open neighborhood of $x_0$ in $\mathbb{R}^m$ ([[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets]]), there exists $\delta_2 > 0$ such that $B_{\mathbb{R}^m}(x_0; \delta_2) \subseteq W$. Define $\delta := \min(\delta_1, \delta_2) > 0$ and set:
$$
\begin{gather}
\Delta := B_{\mathbb{R}^m}(x_0; \delta) \subseteq W \subseteq I_x^m. \tag{3}
\end{gather}
$$
By Part 1 of [[Proof of the Topological Classification of Euclidean Balls, Exteriors, and Spheres]], $\Delta$ is an open set in $\mathbb{R}^m$ containing $x_0$ (hence an open neighborhood of $x_0$ contained in $W \subseteq I_x^m$).

Fix an arbitrary $x \in \Delta$. By step 3, $x \in W$ and $d(x, x_0) < \delta \le \delta_1$, so step 2 gives $d\bigl(\tilde{f}(x), y_0\bigr) < \varepsilon$, which by step 1 places $\tilde{f}(x) \in B_{\mathbb{R}^n}(y_0; \varepsilon) \subseteq I_y^n$. Hence $\tilde{f}(\Delta) \subseteq I_y^n$ and $\bigl(x, \tilde{f}(x)\bigr) \in I_x^m \times I_y^n$ for all $x \in \Delta$. Because $F\bigl(x, \tilde{f}(x)\bigr) = 0$ by hypothesis, applying the graph-equivalence characterization $F(x, y) = 0 \iff y = f(x)$ on $I_x^m \times I_y^n$ from [[Proof of the Implicit Function Theorem]] with $y := \tilde{f}(x) \in I_y^n$ yields:
$$
\begin{gather}
\tilde{f}(x) = f(x) \qquad \text{for all } x \in \Delta. \tag{4}
\end{gather}
$$
Step 3 and step 4 establish local uniqueness of $\tilde{f}$.

$$\textbf{Q.E.D.}$$
