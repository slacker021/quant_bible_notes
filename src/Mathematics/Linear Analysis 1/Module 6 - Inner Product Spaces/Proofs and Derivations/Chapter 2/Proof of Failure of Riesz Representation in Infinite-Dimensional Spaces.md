---
dg-publish: true
---
Let $V := C([-1, 1], \mathbb{R})$ denote the real vector space of continuous real-valued functions on $[-1, 1]$ under [[Proof of Vector Space Structure of Function Spaces|pointwise addition and scalar multiplication]], which [[Proof of Preservation of Continuity under Algebraic Field Operations|preserves continuity]], equipped with the $L^2$-type inner product
$$
\begin{gather}
\langle f, g \rangle := \int_{-1}^1 f(x)g(x)\,dx \qquad \big(f, g \in C([-1, 1], \mathbb{R})\big), \tag{1}
\end{gather}
$$
and define $\varphi : V \to \mathbb{R}$ by $\varphi(f) := f(0)$ for every $f \in V$. For any $f, g \in V$, the pointwise product $fg$ [[Proof of Preservation of Continuity under Algebraic Field Operations|lies in]] $C([-1, 1], \mathbb{R})$ and is therefore [[Proof of the Integrability of Continuous Functions on Compact Intervals|Riemann integrable]] on $[-1, 1]$; additivity and homogeneity in the first slot as well as symmetry follow from the [[Proof of the Linearity of the Riemann Integral|linearity of the Riemann integral]] and commutativity of real multiplication, while positivity and definiteness follow from [[Proof of Monotonicity and the Absolute Value Integral Inequality|monotonicity and strict positivity of the Riemann integral]] applied to $f^2 \in C([-1, 1], \mathbb{R})$, so $(V, \langle \cdot, \cdot \rangle)$ is a well-defined [[Chapter 1 - Inner Products and Norms|real inner product space]]. Taking $f_0(x) := 1$ and $g_0(x) := x^2$ in $V$ yields $\varphi(f_0) = 1 \neq \frac{2}{3} = \int_{-1}^1 x^2\,dx = \langle f_0, g_0 \rangle$, supplying an explicit **Non-Vacuity Witness** demonstrating that $V$ is nontrivial and that $\varphi$ fails to coincide with the functional induced by $g_0$.

---
### Part 1 (Linearity of $\varphi$ and Infinite-Dimensionality of $V$)
Let $f_1, f_2 \in V$ and $c \in \mathbb{R}$ be arbitrary. By the [[Proof of Vector Space Structure of Function Spaces|pointwise definitions of addition and scalar multiplication]] on $V$,
$$
\begin{align}
\varphi(f_1 + f_2) &= (f_1 + f_2)(0) = f_1(0) + f_2(0) = \varphi(f_1) + \varphi(f_2), \tag{2} \\[2mm]
\varphi(c f_1) &= (c f_1)(0) = c f_1(0) = c \varphi(f_1). \tag{3}
\end{align}
$$
Steps 2 and 3 establish that $\varphi$ is a linear functional on $V$, i.e., $\varphi \in V' = \mathcal{L}(V, \mathbb{R})$ (in the [[Chapter 1 - Vector Space of Linear Maps|space of linear maps]] and [[Chapter 2 - Orthonormal Bases|dual space]] $V'$). Note that $V = C([-1, 1], \mathbb{R})$ is infinite-dimensional: for every $m \in \mathbb{N}$, the monomials $1, x, \dots, x^{m-1}$ lie in $V$ (since constant functions and the identity map are continuous and [[Proof of Preservation of Continuity under Algebraic Field Operations|products preserve continuity]]), and restricting any relation $a_1 + a_2 x + \cdots + a_m x^{m-1} = 0$ on $[-1, 1]$ to $[0, 1]$ forces $a_1 = \cdots = a_m = 0$ by the [[Proof of Infinite-Dimensionality of Sequence and Continuous Function Spaces|linear independence of monomials on]] $[0, 1]$. Thus the finite-dimensional hypothesis of the [[Proof of the Riesz Representation Theorem|Riesz representation theorem]] is not met.

---
### Part 2 (Nonexistence of a Representing Function $g \in V$)
Suppose for the sake of contradiction that there exists $g \in C([-1, 1], \mathbb{R})$ such that
$$
\begin{gather}
\varphi(f) = f(0) = \int_{-1}^1 f(x)g(x)\,dx \qquad \text{for every } f \in C([-1, 1], \mathbb{R}). \tag{4}
\end{gather}
$$
1. **Vanishing of $g$ on $[-1, 1] \setminus \{0\}$:** Fix an arbitrary point $x_0 \in [-1, 1] \setminus \{0\}$, and assume toward a contradiction that $g(x_0) \neq 0$.
   - Because $g$ is continuous at $x_0$ and $g(x_0) \neq 0$, [[Proof of Local Neighborhood Invariance of Sign|local neighborhood invariance of sign]] provides $\delta_0 > 0$ such that for every $x \in [-1, 1] \cap (x_0 - \delta_0, x_0 + \delta_0)$, $g(x)$ has the same strict sign as $g(x_0)$: if $g(x_0) > 0$ then $g(x) > 0$, and if $g(x_0) < 0$ then $g(x) < 0$.
   - Set $\delta := \min\{\delta_0, |x_0|\} > 0$ (strictly positive since $x_0 \neq 0$), and define the tent function $f : [-1, 1] \to \mathbb{R}$ by
$$
\begin{gather}
f(x) := \max\!\left(0,\, 1 - \frac{|x - x_0|}{\delta}\right) \qquad \big(x \in [-1, 1]\big). \tag{5}
\end{gather}
$$
     For any $u, v \in \mathbb{R}$, $|\max(0, u) - \max(0, v)| \le |u - v|$; combining this with the [[Proof of the Triangle Inequality|reverse triangle inequality]] $\big||x - x_0| - |y - x_0|\big| \le |x - y|$ gives $|f(x) - f(y)| \le \frac{1}{\delta}|x - y|$ for all $x, y \in [-1, 1]$, so $f \in C([-1, 1], \mathbb{R})$.
   - By construction in step 5, $f(x) \ge 0$ for all $x \in [-1, 1]$, $f(x_0) = 1$, and $f(x) = 0$ whenever $|x - x_0| \ge \delta$. Because $\delta \le |x_0|$, the point $x = 0$ satisfies $|0 - x_0| = |x_0| \ge \delta$, whence $\varphi(f) = f(0) = 0$.
   - Set $s := 1$ if $g(x_0) > 0$ and $s := -1$ if $g(x_0) < 0$, and consider the function $h(x) := s\, f(x) g(x)$ on $[-1, 1]$. By [[Proof of Preservation of Continuity under Algebraic Field Operations|preservation of continuity under algebraic operations]], $h \in C([-1, 1], \mathbb{R})$. If $x \in [-1, 1]$ satisfies $|x - x_0| \ge \delta$, then $f(x) = 0$ and hence $h(x) = 0$; if instead $|x - x_0| < \delta \le \delta_0$, then $f(x) > 0$ and $s\, g(x) > 0$, whence $h(x) > 0$. Thus $h(x) \ge 0$ for all $x \in [-1, 1]$ and $h(x_0) = s\, g(x_0) = |g(x_0)| > 0$.
   - Applying [[Proof of Monotonicity and the Absolute Value Integral Inequality|strict positivity of the Riemann integral]] to $h \in C([-1, 1], \mathbb{R})$ at $x_0 \in [-1, 1]$ together with [[Proof of the Linearity of the Riemann Integral|linearity of the Riemann integral]] gives
$$
\begin{gather}
s \int_{-1}^1 f(x)g(x)\,dx = \int_{-1}^1 h(x)\,dx > 0, \tag{6}
\end{gather}
$$
     so $\int_{-1}^1 f(x)g(x)\,dx \neq 0$, contradicting $\int_{-1}^1 f(x)g(x)\,dx = \varphi(f) = 0$ from step 4. Therefore $g(x_0) = 0$ for every $x_0 \in [-1, 1] \setminus \{0\}$.
2. **Vanishing of $g$ at $0$ and Final Contradiction:** Let $\varepsilon > 0$ be arbitrary. Because $g$ is continuous at $0$, there exists $\eta > 0$ such that every $x \in [-1, 1]$ with $|x| < \eta$ satisfies $|g(x) - g(0)| < \varepsilon$. Taking $x := \min\{\eta/2, 1/2\} \in (0, 1] \subseteq [-1, 1] \setminus \{0\}$ gives $g(x) = 0$ by item 1 and $|x| < \eta$, hence $|g(0)| = |g(x) - g(0)| < \varepsilon$. Because $\varepsilon > 0$ is arbitrary, $g(0) = 0$, so $g(x) = 0$ for all $x \in [-1, 1]$.
3. Evaluating step 4 at the constant continuous function $f_1(x) := 1$ ($x \in [-1, 1]$) now yields
$$
\begin{gather}
1 = f_1(0) = \varphi(f_1) = \int_{-1}^1 1 \cdot 0\,dx = 0, \tag{7}
\end{gather}
$$
   a contradiction. Consequently, no $g \in C([-1, 1], \mathbb{R})$ satisfies $\varphi(f) = \langle f, g \rangle$ for all $f \in C([-1, 1], \mathbb{R})$.
$$\textbf{Q.E.D.}$$
