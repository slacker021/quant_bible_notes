---
dg-publish: true
---
Let $m \in \mathbb{N}$, let $p \in \mathbb{N} \cup \{\infty\}$ with $p \ge 1$, let $U \subseteq \mathbb{R}^m$ be an open neighborhood of $0 \in \mathbb{R}^m$ that is star-shaped with respect to $0$ (meaning $x \in U \implies t x \in U$ for all $t \in [0, 1]$; in particular, any convex open neighborhood of $0$), and let $f \in C^p(U, \mathbb{R})$ satisfy $f(0) = 0$. Equip $\mathbb{R}^m$ and $\mathbb{R}^{m+1}$ with their standard bases $\{e_1, \dots, e_m\}$ and [[Chapter 1 - The Linear Structure on R^m|Euclidean norms]] $\|\cdot\|_2$ and [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|distances]] $d$.

---
# Part 1
Establish first a self-contained differentiation-under-the-integral-sign lemma inside Real Analysis 1. Let $V \subseteq \mathbb{R}^m$ be an open set, let $j \in \{1, \dots, m\}$, and let $F : V \times [0, 1] \to \mathbb{R}$ be continuous on $V \times [0, 1]$ such that the partial derivative $\frac{\partial F}{\partial x^j}(x, t)$ exists at every $(x, t) \in V \times [0, 1]$ and defines a continuous function $\partial_{x^j} F \in C(V \times [0, 1], \mathbb{R})$. Define:
$$
\begin{gather}
G(x) := \int_0^1 F(x, t)\,dt, \qquad H_j(x) := \int_0^1 \frac{\partial F}{\partial x^j}(x, t)\,dt \qquad (x \in V). \tag{1}
\end{gather}
$$
Fix an arbitrary point $x_0 = (x_0^1, \dots, x_0^m) \in V$. Because $V$ is open in $\mathbb{R}^m$, there exists $\delta_0 > 0$ such that $B(x_0; \delta_0) \subseteq V$. Set $r := \frac{\delta_0}{2\sqrt{m}} > 0$ and define the centered closed $m$-dimensional block:
$$
\begin{gather}
I^m := \prod_{k=1}^m [x_0^k - r,\, x_0^k + r] = \bigl\{x \in \mathbb{R}^m \;\big|\; |x^k - x_0^k| \le r,\; k = 1, \dots, m\bigr\}. \tag{2}
\end{gather}
$$
By [[Proof of the Equivalence Inequalities for Euclidean, Max, and Taxicab Norms on R^m|Part 2 of the equivalence inequalities for Euclidean, max, and taxicab norms on $\mathbb{R}^m$]], every $x \in I^m$ satisfies $\|x - x_0\|_2 \le \sqrt{m}\,\|x - x_0\|_\infty \le \sqrt{m}\,r = \frac{\delta_0}{2} < \delta_0$, placing $I^m \subseteq B(x_0; \delta_0) \subseteq V$; conversely, every $x \in B(x_0; r)$ satisfies $|x^k - x_0^k| \le \|x - x_0\|_\infty \le \|x - x_0\|_2 < r$ for every $k \in \{1, \dots, m\}$, placing $B(x_0; r) \subseteq I^m$.

Restricting $F$ and $\partial_{x^j} F$ to the compact product block $I^m \times [0, 1]$ (with $x_0 \in \operatorname{int}(I^m)$ and $0 < 1$) and applying [[Proof of Continuity of Parameter-Dependent Integrals on Compact Blocks|Part 2 of the continuity of parameter-dependent integrals on compact blocks]] ensures that for every $x \in I^m$, both $t \mapsto F(x, t)$ and $t \mapsto \partial_{x^j} F(x, t)$ belong to $\mathcal{R}[0, 1]$, and that $G$ and $H_j$ in step 1 are well-defined and continuous on $I^m$. Because $B(x_0; r) \subseteq I^m \subseteq V$, both $G$ and $H_j$ are well-defined in a neighborhood of $x_0$ and continuous at $x_0$ as functions on $V$. Since $x_0 \in V$ is arbitrary, $G, H_j \in C(V, \mathbb{R})$.

Now let $\varepsilon > 0$ be an arbitrary tolerance. Applying [[Proof of Continuity of Parameter-Dependent Integrals on Compact Blocks|Part 1 (Parameter-Uniform Continuity) of the continuity of parameter-dependent integrals on compact blocks]] to $(\partial_{x^j} F)|_{I^m \times [0, 1]} \in C(I^m \times [0, 1], \mathbb{R})$ with tolerance $\frac{\varepsilon}{2} > 0$ provides $\delta > 0$ such that for all $x_1, x_2 \in I^m$ and all $t \in [0, 1]$:
$$
\begin{gather}
\|x_1 - x_2\|_2 < \delta \implies \left|\frac{\partial F}{\partial x^j}(x_1, t) - \frac{\partial F}{\partial x^j}(x_2, t)\right| < \frac{\varepsilon}{2}. \tag{3}
\end{gather}
$$
Let $h \in \mathbb{R}$ satisfy $0 < |h| < \min(r, \delta)$. For every $s$ between $0$ and $h$, $|(x_0^j + s) - x_0^j| = |s| \le |h| < r$ and $|x_0^k - x_0^k| = 0 < r$ ($k \neq j$), so $x_0 + s e_j \in I^m \subseteq V$. In particular, $x_0 + h e_j \in I^m$, so $t \mapsto F(x_0 + h e_j, t)$, $t \mapsto F(x_0, t)$, and $t \mapsto \partial_{x^j} F(x_0, t)$ all belong to $\mathcal{R}[0, 1]$. By the [[Proof of the Linearity of the Riemann Integral|linearity of the Riemann integral]]:
$$
\begin{gather}
\frac{G(x_0 + h e_j) - G(x_0)}{h} - H_j(x_0) = \int_0^1 \left(\frac{F(x_0 + h e_j, t) - F(x_0, t)}{h} - \frac{\partial F}{\partial x^j}(x_0, t)\right) dt. \tag{4}
\end{gather}
$$
Fix an arbitrary $t \in [0, 1]$, set $a_h := \min(0, h)$ and $b_h := \max(0, h)$ (so $a_h < b_h$), and define $\psi_{h, t} : [a_h, b_h] \to \mathbb{R}$ by $\psi_{h, t}(s) := F(x_0 + s e_j, t)$. For every $s_0 \in [a_h, b_h]$, one has $x_0 + s_0 e_j \in I^m \subseteq V$; because $V$ is open and $\frac{\partial F}{\partial x^j}(x_0 + s_0 e_j, t)$ exists, $\psi_{h, t}$ is differentiable on $[a_h, b_h]$ with $\psi_{h, t}'(s_0) = \frac{\partial F}{\partial x^j}(x_0 + s_0 e_j, t)$ (by the [[Proof of the Equivalence of Differentiability and Derivative Existence|equivalence of differentiability and derivative existence]]) and continuous on $[a_h, b_h]$ (since [[Proof that Differentiability Implies Continuity|differentiability implies continuity]]). Applying [[Proof of Lagrange's Finite-Increment Theorem|Lagrange's finite-increment theorem]] to $\psi_{h, t}$ on $[a_h, b_h]$ yields $\xi \in (a_h, b_h)$ satisfying $\psi_{h, t}(b_h) - \psi_{h, t}(a_h) = \psi_{h, t}'(\xi)(b_h - a_h)$. Setting $\theta(h, t) := \frac{\xi}{h} \in (0, 1)$ (regardless of whether $h > 0$ or $h < 0$, since $\xi$ lies strictly between $0$ and $h$) yields:
$$
\begin{gather}
\frac{F(x_0 + h e_j, t) - F(x_0, t)}{h} = \frac{\partial F}{\partial x^j}\bigl(x_0 + \theta(h, t) h e_j,\, t\bigr). \tag{5}
\end{gather}
$$
Because $\theta(h, t) \in (0, 1)$ and $|h| < \min(r, \delta)$, the intermediate point $x_1 := x_0 + \theta(h, t) h e_j$ lies in $I^m$ and satisfies $\|x_1 - x_0\|_2 = \theta(h, t)|h| < |h| < \delta$. Substituting step 5 into step 3 gives, for every $t \in [0, 1]$:
$$
\begin{gather}
|q_h(t)| := \left|\frac{F(x_0 + h e_j, t) - F(x_0, t)}{h} - \frac{\partial F}{\partial x^j}(x_0, t)\right| = \left|\frac{\partial F}{\partial x^j}(x_1, t) - \frac{\partial F}{\partial x^j}(x_0, t)\right| < \frac{\varepsilon}{2}. \tag{6}
\end{gather}
$$
Because $q_h$ is a linear combination of continuous functions on $[0, 1]$ (fixing $h \neq 0$), the [[Proof of the Integrability of Continuous Functions on Compact Intervals|integrability of continuous functions on compact intervals]] places $q_h \in \mathcal{R}[0, 1]$. Applying [[Proof of Monotonicity and the Absolute Value Integral Inequality|monotonicity and the absolute value integral inequality (Theorems 5 and 4)]] to step 4 and step 6 produces:
$$
\begin{gather}
\left|\frac{G(x_0 + h e_j) - G(x_0)}{h} - H_j(x_0)\right| = \left|\int_0^1 q_h(t)\,dt\right| \le \int_0^1 |q_h(t)|\,dt \le \frac{\varepsilon}{2}(1 - 0) < \varepsilon. \tag{7}
\end{gather}
$$
Because $\varepsilon > 0$ was arbitrary and step 7 holds for every $h$ with $0 < |h| < \min(r, \delta)$, the partial derivative $\frac{\partial G}{\partial x^j}(x_0)$ exists and equals $H_j(x_0)$. Since $x_0 \in V$ was arbitrary, $\frac{\partial G}{\partial x^j}(x) = \int_0^1 \frac{\partial F}{\partial x^j}(x, t)\,dt$ holds for all $x \in V$, and $\frac{\partial G}{\partial x^j} = H_j \in C(V, \mathbb{R})$.

---
# Part 2
Because $p \ge 1$ and $U$ is open, every first partial derivative $\partial_i f$ ($i \in \{1, \dots, m\}$) belongs to $C(U, \mathbb{R})$. Fix an arbitrary point $x = (x^1, \dots, x^m) \in U$. Since $U$ is star-shaped with respect to $0$, the closed segment $[0, x] = \{t x \mid t \in [0, 1]\}$ lies in $U$. Applying the [[Proof of Higher-Order Derivatives of Affine-Line Restrictions|higher-order derivatives of affine-line restrictions]] (with order $k = 1$, base point $0 \in U$, and increment $h = x$) provides $\delta > 0$ such that $t x \in U$ for all $t \in (-\delta, 1 + \delta)$, $\varphi(t) := f(t x)$ belongs to $C^1\bigl((-\delta, 1 + \delta), \mathbb{R}\bigr)$ (and hence $\varphi \in C[0, 1]$ is differentiable on $(0, 1)$), and for every $t \in [0, 1]$:
$$
\begin{gather}
\varphi'(t) = \sum_{i=1}^m x^i\,\frac{\partial f}{\partial x^i}(t x). \tag{8}
\end{gather}
$$
For each $i \in \{1, \dots, m\}$, the map $t \mapsto t x$ is continuous from $[0, 1]$ into $U$ (by the [[Proof of the Coordinatewise Characterization of Continuity in R^n|coordinatewise characterization of continuity in $\mathbb{R}^n$]]) and $\partial_i f \in C(U, \mathbb{R})$, so [[Proof of the Local Properties of Continuous Mappings in R^m|Part 3 of the local properties of continuous mappings in $\mathbb{R}^m$]] places $t \mapsto \partial_i f(t x)$ in $C[0, 1] \subseteq \mathcal{R}[0, 1]$ (by the [[Proof of the Integrability of Continuous Functions on Compact Intervals|integrability of continuous functions on compact intervals]]). Consequently,
$$
\begin{gather}
g_i(x) := \int_0^1 \frac{\partial f}{\partial x^i}(t x)\,dt \qquad \bigl(x \in U,\; i \in \{1, \dots, m\}\bigr) \tag{9}
\end{gather}
$$
is well-defined on $U$, and $\varphi'$ in step 8 belongs to $C[0, 1] \subseteq \mathcal{R}[0, 1]$ by [[Proof of the Local Properties of Continuous Mappings in R^m|Part 5 of the local properties of continuous mappings in $\mathbb{R}^m$]]. Applying the [[Proof of the Newton-Leibniz Formula|Newton-Leibniz formula]] to $\Phi = \varphi$ and $\varphi'$ on $[0, 1]$, using $\varphi(0) = f(0) = 0$ and $\varphi(1) = f(x)$, and invoking the [[Proof of the Linearity of the Riemann Integral|linearity of the Riemann integral]] alongside step 9 yields:
$$
\begin{gather}
f(x) = \varphi(1) - \varphi(0) = \int_0^1 \left(\sum_{i=1}^m x^i\,\frac{\partial f}{\partial x^i}(t x)\right) dt = \sum_{i=1}^m x^i \int_0^1 \frac{\partial f}{\partial x^i}(t x)\,dt = \sum_{i=1}^m x^i\,g_i(x) = x^i g_i(x). \tag{10}
\end{gather}
$$
Evaluating step 9 at $x = 0 \in U$ (where $t \cdot 0 = 0$ for every $t \in [0, 1]$) gives:
$$
\begin{gather}
g_i(0) = \int_0^1 \frac{\partial f}{\partial x^i}(0)\,dt = \frac{\partial f}{\partial x^i}(0) \cdot (1 - 0) = \frac{\partial f}{\partial x^i}(0) \qquad \text{for every } i \in \{1, \dots, m\}. \tag{11}
\end{gather}
$$

---
# Part 3
Fix an arbitrary index $i \in \{1, \dots, m\}$. Prove by induction on $n \in \mathbb{N}$ (using [[Proof that Induction Works|mathematical induction]], setting $r := n - 1 \in \mathbb{N}_0$) the following statement $Q(n)$: *either $p \in \mathbb{N}$ and $n > p$, or ($p = \infty$ or $n \le p$) and every $r$-th order partial derivative $\partial_{j_1 \dots j_r} g_i$ (understood as $g_i$ itself when $r = 0$) exists everywhere on $U$, belongs to $C(U, \mathbb{R})$, and satisfies for all $x \in U$:*
$$
\begin{gather}
\partial_{j_1 \dots j_r} g_i(x) = \int_0^1 t^r\,\bigl(\partial_{j_1 \dots j_r i} f\bigr)(t x)\,dt \qquad \bigl(t^0 := 1 \text{ when } r = 0\bigr). \tag{12}
\end{gather}
$$

- **Base Case ($n = 1$, $r = 0$):** Because $p \ge 1$, the condition $n \le p$ holds. Define $F_0 : U \times [0, 1] \to \mathbb{R}$ by $F_0(x, t) := \partial_i f(t x)$. Because $U$ is star-shaped with respect to $0$, the scaling map $\sigma(x, t) := t x$ sends $U \times [0, 1]$ into $U$, and $\sigma$ is continuous on $U \times [0, 1]$ by the [[Proof of the Coordinatewise Characterization of Continuity in R^n|coordinatewise characterization of continuity in $\mathbb{R}^n$]] and [[Proof of the Local Properties of Continuous Mappings in R^m|Part 5 of the local properties of continuous mappings in $\mathbb{R}^m$]]. Since $\partial_i f \in C(U, \mathbb{R})$, [[Proof of the Local Properties of Continuous Mappings in R^m|Part 3 of the local properties of continuous mappings in $\mathbb{R}^m$]] gives $F_0 \in C(U \times [0, 1], \mathbb{R})$. Fix any $x_0 \in U$, choose a closed block $I^m \subseteq U$ with $B(x_0; r_0) \subseteq I^m$ as in step 2, and apply [[Proof of Continuity of Parameter-Dependent Integrals on Compact Blocks|Part 2 of the continuity of parameter-dependent integrals on compact blocks]] to $F_0|_{I^m \times [0, 1]}$; hence $g_i$ is continuous at $x_0$. Since $x_0 \in U$ was arbitrary, $g_i \in C(U, \mathbb{R})$ and step 9 matches step 12 for $r = 0$.

- **Inductive Step ($n \to n + 1$, $r = n - 1 \to r + 1 = n$):** Assume $Q(n)$ holds. If $p \in \mathbb{N}$ and $n + 1 > p$, then $Q(n + 1)$ holds automatically. Assume henceforth that $p = \infty$ or $n + 1 \le p$ (i.e., $r + 2 \le p$ when $p \in \mathbb{N}$). Then $n \le p$ also holds, so $Q(n)$ guarantees that for any $r$-tuple $(j_1, \dots, j_r) \in \{1, \dots, m\}^r$, $G(x) := \partial_{j_1 \dots j_r} g_i(x)$ exists on $U$, is continuous on $U$, and is given by step 12.

  Set $h := \partial_{j_1 \dots j_r i} f : U \to \mathbb{R}$, and define $F(x, t) := t^r h(t x)$ on $U \times [0, 1]$. Because $f \in C^p(U, \mathbb{R})$ and $r + 2 \le p$ (or $p = \infty$), $h$ is a partial derivative of order $r + 1$ whose first partial derivatives $\partial_k h = \partial_{k j_1 \dots j_r i} f$ ($k \in \{1, \dots, m\}$) all exist and belong to $C(U, \mathbb{R})$, placing $h \in C^1(U, \mathbb{R})$. By [[Proof of Continuous Partial Derivatives Imply Differentiability|Part 2 of continuous partial derivatives implying differentiability]] and the fact that [[Proof that Differentiability Implies Continuity of a Multivariate Mapping|differentiability implies continuity of a multivariate mapping]], $h$ is differentiable and continuous everywhere on $U$. By continuity of $(x, t) \mapsto t x$ into $U$ and $(x, t) \mapsto t^r$, $F \in C(U \times [0, 1], \mathbb{R})$.

  Fix any index $j_{r+1} \in \{1, \dots, m\}$ and any $(x_0, t_0) \in U \times [0, 1]$. Consider the scaling map $\tau_{t_0} : U \to U$ defined by $\tau_{t_0}(x) := t_0 x$. Because $U$ is open and $\tau_{t_0}$ is the restriction of the linear map $x \mapsto t_0 x$, $\tau_{t_0}$ is differentiable at $x_0$ with $\frac{\partial \tau_{t_0}^k}{\partial x^{j_{r+1}}}(x_0) = t_0 \delta_{k, j_{r+1}}$ ($k \in \{1, \dots, m\}$). Because $h$ is differentiable at $t_0 x_0 \in U = \operatorname{int}(U)$, applying [[Proof of the Jacobi Matrix, Componentwise, and Differential-Invariance Chain Rule|Part 2 of the chain rule]] to $x \mapsto h\bigl(\tau_{t_0}(x)\bigr)$ at $x_0$ and multiplying by the constant $t_0^r$ (by [[Proof of Coordinate Partial-Derivative Rules for Linear Combinations, Products, and Quotients|Part 1 of the coordinate partial-derivative rules for linear combinations, products, and quotients]]) yields:
  $$
  \begin{gather}
  \frac{\partial F}{\partial x^{j_{r+1}}}(x_0, t_0) = t_0^r \sum_{k=1}^m \bigl(\partial_k h\bigr)(t_0 x_0)\,\bigl(t_0 \delta_{k, j_{r+1}}\bigr) = t_0^{r+1}\,\bigl(\partial_{j_{r+1} j_1 \dots j_r i} f\bigr)(t_0 x_0). \tag{13}
  \end{gather}
  $$
  Because $\partial_{j_{r+1} j_1 \dots j_r i} f \in C(U, \mathbb{R})$ and $(x, t) \mapsto t^{r+1}$ is continuous on $U \times [0, 1]$, [[Proof of the Local Properties of Continuous Mappings in R^m|Parts 3 and 5 of the local properties of continuous mappings in $\mathbb{R}^m$]] ensure that $\partial_{x^{j_{r+1}}} F$ in step 13 belongs to $C(U \times [0, 1], \mathbb{R})$.

  Applying the Part 1 differentiation-under-the-integral-sign lemma (steps 1 and 7) with $V = U$, $j = j_{r+1}$, and $G = \partial_{j_1 \dots j_r} g_i$ establishes that $\partial_{j_{r+1} j_1 \dots j_r} g_i = \partial_{j_{r+1}} G$ exists everywhere on $U$, belongs to $C(U, \mathbb{R})$, and satisfies:
  $$
  \begin{gather}
  \partial_{j_{r+1} j_1 \dots j_r} g_i(x) = \int_0^1 t^{r+1}\,\bigl(\partial_{j_{r+1} j_1 \dots j_r i} f\bigr)(t x)\,dt \qquad \text{for all } x \in U. \tag{14}
  \end{gather}
  $$
  Because $(j_{r+1}, j_1, \dots, j_r)$ spans all $(r + 1)$-tuples in $\{1, \dots, m\}^{r+1}$, step 14 proves $Q(n + 1)$.

By [[Proof that Induction Works|mathematical induction]], $Q(n)$ holds for every $n \in \mathbb{N}$:
- If $p = 1$, $Q(1)$ places $g_i \in C(U, \mathbb{R}) = C^0(U, \mathbb{R})$.
- If $p \in \mathbb{N}$ with $p \ge 2$, $Q(1), \dots, Q(p)$ show that $g_i$ and every partial derivative of $g_i$ of order $r \in \{1, \dots, p - 1\}$ exist and are continuous on $U$, placing $g_i \in C^{p-1}(U, \mathbb{R})$.
- If $p = \infty$, $Q(n)$ holds for all $n \in \mathbb{N}$, so $g_i \in C^r(U, \mathbb{R})$ for every $r \in \mathbb{N}$ and hence $g_i \in \bigcap_{r=1}^\infty C^r(U, \mathbb{R}) = C^\infty(U, \mathbb{R})$ (by the [[Chapter 4 - The Basic Facts of Multivariate Differentiation|definition of higher-order partial derivatives and smoothness classes $C^k(G, \mathbb{R})$]]).

Combining steps 9, 10, and 11 with the regularity of $g_1, \dots, g_m$ completes the proof.
$$\textbf{Q.E.D.}$$
