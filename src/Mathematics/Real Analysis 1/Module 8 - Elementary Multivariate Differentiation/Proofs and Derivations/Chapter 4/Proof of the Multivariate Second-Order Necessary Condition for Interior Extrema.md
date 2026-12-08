---
dg-publish: true
---
Let $m \in \mathbb{N}$, let $E \subseteq \mathbb{R}^m$, let $x_0 = (x_0^1, \dots, x_0^m) \in \operatorname{int}(E)$, and let $f \in C^2\bigl(U(x_0), \mathbb{R}\bigr)$ on an open neighborhood $U(x_0) \subseteq E$ of $x_0$ as defined in [[Chapter 4 - The Basic Facts of Multivariate Differentiation|Chapter 4]]. Equip $\mathbb{R}^m$ with its [[Chapter 1 - The Linear Structure on R^m|standard Euclidean norm]] $\|\cdot\|_2$.

Because $f \in C^2\bigl(U(x_0), \mathbb{R}\bigr)$, every first-order partial derivative $\partial_i f$ ($i \in \{1, \dots, m\}$) and every second-order partial derivative $\partial_{ij} f$ ($i, j \in \{1, \dots, m\}$) exists and is continuous on $U(x_0)$. Since [[Proof of Continuous Partial Derivatives Imply Differentiability|continuous partial derivatives imply differentiability]], $f$ is differentiable everywhere on $U(x_0)$, and in particular at $x_0 \in U(x_0) = \operatorname{int}\bigl(U(x_0)\bigr) \subseteq \operatorname{int}(E)$. Furthermore, by [[Proof of Clairaut's Theorem on Mixed Partial Derivatives|Clairaut's Theorem on Mixed Partial Derivatives]], $\partial_{ij} f(x_0) = \partial_{ji} f(x_0)$ for all $i, j \in \{1, \dots, m\}$, so the Hessian matrix $H_f(x_0) = \bigl(\partial_{ij} f(x_0)\bigr)_{i,j=1}^m \in \mathbb{R}^{m, m}$ is symmetric.

---
# Proposition 1
Assume that $f$ has a local minimum at $x_0$ on $E$. Because $x_0 \in \operatorname{int}(E)$ and $f$ is differentiable at $x_0$, [[Proof of the Multivariate First-Order Necessary Condition for Interior Extrema|the multivariate first-order necessary condition for interior extrema]] (Parts 1 and 2) yields:
$$
\begin{gather}
\nabla f(x_0) = 0 \qquad \text{and} \qquad \frac{\partial f}{\partial x^i}(x_0) = 0 \quad \text{for all } i \in \{1, \dots, m\}. \tag{1}
\end{gather}
$$

Fix an arbitrary vector $h = (h^1, \dots, h^m) \in \mathbb{R}^m$.
- **Case $h = 0$:** Directly by matrix multiplication, $0^{\mathrm{t}} H_f(x_0) 0 = 0 \ge 0$.
- **Case $h \neq 0$:** Since $f$ has a local minimum at $x_0$ on $E$, there exists an open neighborhood $V(x_0) \subseteq \mathbb{R}^m$ of $x_0$ such that $f(x) \ge f(x_0)$ for all $x \in E \cap V(x_0)$. By [[Proof of the Closure of Open and Closed Set Families under Unions and Intersections|the closure of open sets under finite intersections]], $U(x_0) \cap V(x_0)$ is an open neighborhood of $x_0$ contained in $E \cap V(x_0)$, so there exists a radius $r > 0$ such that $B(x_0; r) \subseteq U(x_0) \cap V(x_0)$. Define $\delta := \frac{r}{\|h\|_2} > 0$ (well-defined because $h \neq 0$ implies $\|h\|_2 > 0$). For every $t \in (-\delta, \delta)$, $\|t h\|_2 = |t|\,\|h\|_2 < r$, so $x_0 + t h \in B(x_0; r) \subseteq E \cap V(x_0)$ and therefore:
  $$
  \begin{gather}
  f(x_0 + t h) - f(x_0) \ge 0 \qquad \text{for all } t \in (-\delta, \delta). \tag{2}
  \end{gather}
  $$
  Because $f \in C^2\bigl(U(x_0), \mathbb{R}\bigr)$, applying [[Proof of the Multivariate Taylor Formula with Peano Remainder|the multivariate Taylor formula with Peano remainder]] ($n = 2$) at $x_0$ together with step 1 produces, for all $v \in U(x_0) - x_0$:
  $$
  \begin{gather}
  f(x_0 + v) - f(x_0) = \frac{1}{2}\sum_{i,j=1}^m \frac{\partial^2 f}{\partial x^i \partial x^j}(x_0)\,v^i v^j + \alpha(v) = \frac{1}{2}\,v^{\mathrm{t}} H_f(x_0) v + \alpha(v), \tag{3}
  \end{gather}
  $$
  where $\alpha(v) = o\bigl(\|v\|_2^2\bigr)$ as $v \to 0$. By [[Chapter 1 - The Linear Structure on R^m|Landau Asymptotic Comparison (o and O) for Vector-Valued Mappings over a Filter Base]], there exist $\rho > 0$ and a function $\eta : U(x_0) - x_0 \to \mathbb{R}$ with $\lim_{v \to 0} \eta(v) = 0$ such that $|\alpha(v)| = \eta(v)\,\|v\|_2^2$ for all $v \in \mathring{B}(0; \rho) \cap (U(x_0) - x_0)$.

  Set $\delta_1 := \min\bigl(\delta, \frac{\rho}{\|h\|_2}\bigr) > 0$. For every $t \in (-\delta_1, \delta_1) \setminus \{0\}$, the vector $v := t h$ satisfies $0 < \|t h\|_2 = |t|\,\|h\|_2 < \rho$ and $x_0 + t h \in B(x_0; r) \subseteq U(x_0)$. Substituting $v = t h$ into step 3, combining with step 2, and using $(t h)^{\mathrm{t}} H_f(x_0) (t h) = t^2\bigl(h^{\mathrm{t}} H_f(x_0) h\bigr)$ yields:
  $$
  \begin{gather}
  0 \le f(x_0 + t h) - f(x_0) = \frac{t^2}{2}\bigl(h^{\mathrm{t}} H_f(x_0) h\bigr) + \alpha(t h). \tag{4}
  \end{gather}
  $$
  Dividing step 4 by $\frac{1}{2} t^2 > 0$ gives:
  $$
  \begin{gather}
  h^{\mathrm{t}} H_f(x_0) h + \frac{2\alpha(t h)}{t^2} \ge 0 \qquad \text{for all } t \in (-\delta_1, \delta_1) \setminus \{0\}. \tag{5}
  \end{gather}
  $$
  Moreover, on $(-\delta_1, \delta_1) \setminus \{0\}$,
  $$
  \begin{gather}
  \left|\frac{2\alpha(t h)}{t^2}\right| = \frac{2\eta(t h)\,\|t h\|_2^2}{t^2} = 2\|h\|_2^2\,\eta(t h). \tag{6}
  \end{gather}
  $$
  Because $\lim_{t \to 0} (t h) = 0$ (with $t h \neq 0$ for $t \neq 0$) and $\lim_{v \to 0} \eta(v) = 0$, [[Proof of the Limit of a Composite Mapping over Filter Bases|the limit of a composite mapping over filter bases]] implies $\lim_{t \to 0} \eta(t h) = 0$. Applying [[Proof of Arithmetic Operations on Limits|arithmetic operations on limits]] and the [[Proof of Passage to Limit and Inequalities|Squeeze Theorem]] to step 6 establishes $\lim_{t \to 0} \frac{2\alpha(t h)}{t^2} = 0$. Taking the limit as $t \to 0$ in step 5 via [[Proof of Arithmetic Operations on Limits|arithmetic operations on limits]] and [[Proof of Passage to Limit and Inequalities|passage to the limit in inequalities]] preserves the non-strict inequality and yields:
  $$
  \begin{gather}
  h^{\mathrm{t}} H_f(x_0) h = \sum_{i,j=1}^m \frac{\partial^2 f}{\partial x^i \partial x^j}(x_0)\,h^i h^j \ge 0. \tag{7}
  \end{gather}
  $$

Because $h \in \mathbb{R}^m$ was arbitrary, step 7 establishes that $H_f(x_0)$ is positive semidefinite.

---
# Proposition 2
Assume now that $f$ has a local maximum at $x_0$ on $E$, and define $g : E \to \mathbb{R}$ by $g(x) := -f(x)$. On $U(x_0)$, the linearity of partial differentiation and [[Proof of the Local Properties of Continuous Mappings in R^m|continuity under scalar multiplication]] ensure that $g \in C^2\bigl(U(x_0), \mathbb{R}\bigr)$ with $\partial_i g(x_0) = -\partial_i f(x_0)$ and $\partial_{ij} g(x_0) = -\partial_{ij} f(x_0)$ for all $i, j \in \{1, \dots, m\}$, so that $\nabla g(x_0) = -\nabla f(x_0)$ and $H_g(x_0) = -H_f(x_0)$.

Because $f$ has a local maximum at $x_0$ on $E$, there exists an open neighborhood $V(x_0) \subseteq \mathbb{R}^m$ of $x_0$ such that $f(x) \le f(x_0)$, equivalently $g(x) \ge g(x_0)$, for all $x \in E \cap V(x_0)$. Thus $g$ has a local minimum at $x_0$ on $E$. Applying Part 1 to $g$ at $x_0$ yields $\nabla g(x_0) = 0$ and $h^{\mathrm{t}} H_g(x_0) h \ge 0$ for all $h \in \mathbb{R}^m$. Substituting $\nabla g(x_0) = -\nabla f(x_0)$ and $H_g(x_0) = -H_f(x_0)$ establishes $\nabla f(x_0) = 0$ and:
$$
\begin{gather}
h^{\mathrm{t}} H_f(x_0) h = \sum_{i,j=1}^m \frac{\partial^2 f}{\partial x^i \partial x^j}(x_0)\,h^i h^j \le 0 \qquad \text{for all } h \in \mathbb{R}^m, \tag{8}
\end{gather}
$$
proving that $H_f(x_0)$ is negative semidefinite.

$$\textbf{Q.E.D.}$$