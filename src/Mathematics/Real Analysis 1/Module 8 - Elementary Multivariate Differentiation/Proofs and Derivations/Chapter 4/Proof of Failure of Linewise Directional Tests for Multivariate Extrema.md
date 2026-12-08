---
dg-publish: true
---
Consider Peano's surface $f : \mathbb{R}^2 \to \mathbb{R}$ defined by:
$$
\begin{gather}
f(x^1, x^2) := \bigl(x^2 - (x^1)^2\bigr)\bigl(x^2 - 3(x^1)^2\bigr) = (x^2)^2 - 4(x^1)^2 x^2 + 3(x^1)^4 \qquad \bigl((x^1, x^2) \in \mathbb{R}^2\bigr). \tag{1}
\end{gather}
$$
Because $f$ in step 1 is a polynomial on $\mathbb{R}^2$, $f \in C^\infty(\mathbb{R}^2, \mathbb{R})$, with first partial derivatives $\partial_1 f(x^1, x^2) = -8x^1 x^2 + 12(x^1)^3$ and $\partial_2 f(x^1, x^2) = 2x^2 - 4(x^1)^2$. At the origin $(0, 0) \in \mathbb{R}^2$, $f(0, 0) = 0$ and $\nabla f(0, 0) = (0, 0)$, confirming that $(0, 0)$ is a critical point of $f$ (with Hessian $H_f(0, 0) = \operatorname{diag}(0, 2) \succeq 0$).

---
# Proposition 1
Let $v = (v^1, v^2) \in \mathbb{R}^2 \setminus \{(0, 0)\}$ be an arbitrary non-zero direction vector, and define the affine-line restriction $\varphi_v : \mathbb{R} \to \mathbb{R}$ by $\varphi_v(t) := f(t v^1, t v^2)$. Substituting $(x^1, x^2) = (t v^1, t v^2)$ into step 1 yields:
$$
\begin{gather}
\varphi_v(t) = \bigl(t v^2 - t^2(v^1)^2\bigr)\bigl(t v^2 - 3t^2(v^1)^2\bigr) = (v^2)^2 t^2 - 4(v^1)^2 v^2\,t^3 + 3(v^1)^4 t^4 \qquad (t \in \mathbb{R}). \tag{2}
\end{gather}
$$
In particular, $\varphi_v(0) = 0$ and $\varphi_v \in C^\infty(\mathbb{R}, \mathbb{R})$. Proceed by two exhaustive cases:
- **Case 1 ($v^2 \neq 0$):** Differentiating step 2 twice at $t = 0$ gives $\varphi_v'(0) = 0$ and $\varphi_v''(0) = 2(v^2)^2 > 0$. By the [[Proof of Higher-Order Taylor Jet Criterion for Local Extrema|higher-order Taylor jet criterion for local extrema]] (applied with $n = 2$), $t = 0$ is a strict local minimum of $\varphi_v$.
- **Case 2 ($v^2 = 0$):** Because $v = (v^1, v^2) \neq (0, 0)$, one must have $v^1 \neq 0$, so step 2 reduces to $\varphi_v(t) = 3(v^1)^4 t^4$. For every $t \in \mathbb{R} \setminus \{0\}$, $(v^1)^4 > 0$ and $t^4 > 0$ force $\varphi_v(t) > 0 = \varphi_v(0)$ (equivalently, $\varphi_v'(0) = \varphi_v''(0) = \varphi_v'''(0) = 0$ and $\varphi_v^{(4)}(0) = 72(v^1)^4 > 0$ in the [[Proof of Higher-Order Taylor Jet Criterion for Local Extrema|higher-order Taylor jet criterion for local extrema]]). Thus $t = 0$ is a strict global (and hence strict local) minimum of $\varphi_v$.

Because $v \in \mathbb{R}^2 \setminus \{(0, 0)\}$ was arbitrary, $\varphi_v$ has a strict local minimum at $t = 0$ along every straight line passing through $(0, 0)$.

---
# Proposition 2
Let $\delta > 0$ be an arbitrary radius. Consider two explicit points inside the open ball $B\bigl((0, 0); \delta\bigr)$:
- **Positive sample point:** Set $q_\delta := \bigl(0, \frac{\delta}{2}\bigr) \in \mathbb{R}^2$. Then $\|q_\delta - (0, 0)\|_2 = \frac{\delta}{2} < \delta$, so $q_\delta \in B\bigl((0, 0); \delta\bigr)$, and step 1 gives:
  $$
  \begin{gather}
  f(q_\delta) = \left(\frac{\delta}{2}\right)^2 > 0 = f(0, 0). \tag{3}
  \end{gather}
  $$
- **Negative sample point inside the parabolic wedge:** Define $s := \frac{1}{2}\min\bigl(1,\, \frac{\delta}{\sqrt{5}}\bigr) > 0$, and set $p_\delta := (s, 2s^2) \in \mathbb{R}^2$. Because $0 < s \le \frac{1}{2}$, one has $s^2 < 2s^2 < 3s^2$ (placing $p_\delta$ strictly inside the open parabolic wedge $(x^1)^2 < x^2 < 3(x^1)^2$) and $4s^2 \le 1 < 4$, whence:
  $$
  \begin{gather}
  \|p_\delta - (0, 0)\|_2 = \sqrt{s^2 + 4s^4} = s\sqrt{1 + 4s^2} < s\sqrt{5} \le \frac{\delta}{2} < \delta. \tag{4}
  \end{gather}
  $$
  By step 4, $p_\delta \in B\bigl((0, 0); \delta\bigr)$, and evaluating step 1 at $p_\delta$ yields:
  $$
  \begin{gather}
  f(p_\delta) = (2s^2 - s^2)(2s^2 - 3s^2) = (s^2)(-s^2) = -s^4 < 0 = f(0, 0). \tag{5}
  \end{gather}
  $$

Because every open neighborhood $B\bigl((0, 0); \delta\bigr)$ ($\delta > 0$) contains both a point $q_\delta$ with $f(q_\delta) > f(0, 0)$ (step 3) and a point $p_\delta$ inside the parabolic wedge $(x^1)^2 < x^2 < 3(x^1)^2$ with $f(p_\delta) < f(0, 0)$ (step 5), the origin $(0, 0)$ is neither a local minimum nor a local maximum of $f$.
$$\textbf{Q.E.D.}$$