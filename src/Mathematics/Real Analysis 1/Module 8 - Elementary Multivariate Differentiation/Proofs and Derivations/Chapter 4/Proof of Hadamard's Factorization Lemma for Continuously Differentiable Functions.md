---
dg-publish: true
---
Let $m \in \mathbb{N}$, let $c_1, \dots, c_m > 0$, and let $I^m := \{x = (x^1, \dots, x^m) \in \mathbb{R}^m \mid |x^i| \le c_i,\; i = 1, \dots, m\}$ be a centered closed $m$-dimensional block with $I_1 := [-1, 1] \subset \mathbb{R}$. Note that $0 \in \operatorname{int}(I^m) = \{x \in \mathbb{R}^m \mid |x^i| < c_i,\; i = 1, \dots, m\}$, so $I^m$ is non-empty with non-empty open interior. Equip $\mathbb{R}^m$ and $\mathbb{R}^{m+1}$ with their [[Chapter 1 - The Linear Structure on R^m|standard Euclidean norms]].

---
# Part 1
Assume that $f \in C(I^m, \mathbb{R})$. Define the radial scaling map $\sigma : I^m \times I_1 \to \mathbb{R}^m$ by:
$$
\begin{gather}
\sigma(x, t) := t x = (t x^1, \dots, t x^m) \qquad \text{for all } (x, t) \in I^m \times I_1. \tag{1}
\end{gather}
$$
For every $(x, t) \in I^m \times I_1$, one has $|x^i| \le c_i$ for each $i \in \{1, \dots, m\}$ and $|t| \le 1$, so $|\sigma^i(x, t)| = |t x^i| = |t|\,|x^i| \le c_i$. Hence $\sigma(I^m \times I_1) \subseteq I^m$, making the composite pullback $F(x, t) := f(t x) = (f \circ \sigma)(x, t)$ well-defined on $I^m \times I_1$.

On $I^m \times I_1 \subset \mathbb{R}^{m+1}$, each coordinate projection $(x, t) \mapsto x^i$ ($i \in \{1, \dots, m\}$) and $(x, t) \mapsto t$ is continuous (since $|x_1^i - x_2^i| \le d_{\mathbb{R}^{m+1}}\bigl((x_1, t_1), (x_2, t_2)\bigr)$ and $|t_1 - t_2| \le d_{\mathbb{R}^{m+1}}\bigl((x_1, t_1), (x_2, t_2)\bigr)$ by the [[Proof of the Metric Axioms and Coordinate Equivalence of the Euclidean Distance|coordinate equivalence of the Euclidean distance]]). By [[Proof of the Local Properties of Continuous Mappings in R^m|Part 5 (product of continuous scalar functions) of the local properties of continuous mappings]], every coordinate function $\sigma^i(x, t) = t x^i$ ($i \in \{1, \dots, m\}$) is continuous on $I^m \times I_1$. Applying [[Proof of the Coordinatewise Characterization of Continuity in R^n|Part 2 of the coordinatewise characterization of continuity]] proves that $\sigma : I^m \times I_1 \to \mathbb{R}^m$ (and hence $\sigma : I^m \times I_1 \to I^m$) is continuous on $I^m \times I_1$. Because $f \in C(I^m, \mathbb{R})$, [[Proof of the Local Properties of Continuous Mappings in R^m|Part 3 (continuity of composition) of the local properties of continuous mappings]] establishes that $F = f \circ \sigma$ is continuous on $I^m \times I_1$.

---
# Part 2
Assume now that $f \in C^1(I^m, \mathbb{R})$ and $f(0) = 0$; by definition of closed-block smoothness, $f \in C(I^m, \mathbb{R}) \cap C^1(\operatorname{int}(I^m), \mathbb{R})$ and every partial derivative $\partial_i f : \operatorname{int}(I^m) \to \mathbb{R}$ ($i \in \{1, \dots, m\}$) admits a continuous extension to $I^m$, denoted by $\partial_i f \in C(I^m, \mathbb{R})$ (which holds immediately by restriction whenever $f \in C^1(U, \mathbb{R})$ on an open set $U \supseteq I^m$).

Fix an arbitrary index $i \in \{1, \dots, m\}$. Applying Part 1 to the continuous function $\partial_i f \in C(I^m, \mathbb{R})$ shows that $(x, t) \mapsto \partial_i f(t x)$ is continuous on $I^m \times [-1, 1]$, and hence by restriction also continuous on the product block $I^m \times [0, 1] \subset \mathbb{R}^{m+1}$. By [[Proof of Continuity of Parameter-Dependent Integrals on Compact Blocks|Part 2 of the continuity of parameter-dependent integrals on compact blocks]] applied on $I^m \times [0, 1]$, for every $x \in I^m$ the slice $t \mapsto \partial_i f(t x)$ belongs to $\mathcal{R}[0, 1]$, and the function $g_i : I^m \to \mathbb{R}$ defined by
$$
\begin{gather}
g_i(x) := \int_0^1 \frac{\partial f}{\partial x^i}(t x)\,dt \qquad (x \in I^m) \tag{2}
\end{gather}
$$
is well-defined and continuous on $I^m$ (so $g_1, \dots, g_m \in C(I^m, \mathbb{R})$). Furthermore, evaluating step 2 at $x = 0 \in I^m$ (where $t \cdot 0 = 0$ for all $t \in [0, 1]$) gives:
$$
\begin{gather}
g_i(0) = \int_0^1 \frac{\partial f}{\partial x^i}(0)\,dt = \frac{\partial f}{\partial x^i}(0) \cdot (1 - 0) = \frac{\partial f}{\partial x^i}(0) \qquad \text{for every } i \in \{1, \dots, m\}. \tag{3}
\end{gather}
$$

Now fix an arbitrary point $x = (x^1, \dots, x^m) \in I^m$ (possibly on the boundary $\partial I^m$), and define the radial restriction $\varphi : [0, 1] \to \mathbb{R}$ by:
$$
\begin{gather}
\varphi(t) := f(t x) \qquad \text{for all } t \in [0, 1]. \tag{4}
\end{gather}
$$
Because $t \mapsto (x, t)$ is continuous from $[0, 1]$ into $I^m \times I_1$ and $(x, t) \mapsto f(t x)$ is continuous on $I^m \times I_1$ by Part 1, [[Proof of the Local Properties of Continuous Mappings in R^m|Part 3 of the local properties of continuous mappings]] establishes that $\varphi \in C[0, 1]$.

Verify next that $\varphi$ is differentiable on the open interval $(0, 1)$. Fix an arbitrary $t_0 \in (0, 1)$. For every $i \in \{1, \dots, m\}$, because $t_0 < 1$, $|x^i| \le c_i$, and $c_i > 0$, one has $|t_0 x^i| = t_0 |x^i| \le t_0 c_i < c_i$, which places $t_0 x \in \operatorname{int}(I^m)$ strictly even when $x \in \partial I^m$. Because $f \in C^1(\operatorname{int}(I^m), \mathbb{R})$ on the open set $\operatorname{int}(I^m)$, the [[Proof of Continuous Partial Derivatives Imply Differentiability|theorem that continuous partial derivatives imply differentiability]] guarantees that $f$ is differentiable at $t_0 x \in \operatorname{int}(I^m)$ with:
$$
\begin{gather}
df(t_0 x)h = \sum_{i=1}^m \frac{\partial f}{\partial x^i}(t_0 x)\,h^i \qquad \text{for all } h = (h^1, \dots, h^m) \in T_{t_0 x}\mathbb{R}^m. \tag{5}
\end{gather}
$$
Define the shifted open interval $I_{t_0} := (-t_0, 1 - t_0) \subset \mathbb{R}$ containing $0$ and the curve $\gamma_{t_0} : I_{t_0} \to \operatorname{int}(I^m)$ by $\gamma_{t_0}(s) := (t_0 + s)x = t_0 x + s x$ (well-defined because $t_0 + s \in (0, 1)$ ensures $|(t_0 + s)x^i| < c_i$ for every $i$). Since $\gamma_{t_0}(0) = t_0 x \in \operatorname{int}(I^m)$, $\gamma_{t_0}(s) - \gamma_{t_0}(0) = s x + 0$ gives $\gamma_{t_0}'(0) = x \in T_{t_0 x}\mathbb{R}^m$, and $\varphi(t_0 + s) = (f \circ \gamma_{t_0})(s)$ on $I_{t_0}$, applying [[Proof of the Chain Rule for Mappings Between Euclidean Spaces|Part 2 of the chain rule for mappings between Euclidean spaces]] and [[Proof of Differential Representation, Trajectory Invariance, and Directional Linearity of the Vector Derivative|Parts 1–2 of the differential representation, trajectory invariance, and directional linearity of the vector derivative]] together with the [[Proof of the Equivalence of Differentiability and Derivative Existence|equivalence of differentiability and derivative existence]] and step 5 proves that $\varphi$ is differentiable at $t_0$ with:
$$
\begin{gather}
\varphi'(t_0) = (f \circ \gamma_{t_0})'(0) = df(t_0 x)x = \sum_{i=1}^m x^i \frac{\partial f}{\partial x^i}(t_0 x) \qquad \text{for all } t_0 \in (0, 1). \tag{6}
\end{gather}
$$

Define the integrand $\psi_x : [0, 1] \to \mathbb{R}$ by $\psi_x(t) := \sum_{i=1}^m x^i \partial_i f(t x)$ for $t \in [0, 1]$. Because each function $t \mapsto \partial_i f(t x)$ is continuous on $[0, 1]$, [[Proof of the Local Properties of Continuous Mappings in R^m|Part 5 of the local properties of continuous mappings]] gives $\psi_x \in C[0, 1]$, so the [[Proof of the Integrability of Continuous Functions on Compact Intervals|integrability of continuous functions on compact intervals]] (Module 6, Chapter 1) guarantees $\psi_x \in \mathcal{R}[0, 1]$ on the non-degenerate compact interval $[0, 1]$ ($0 < 1$). Since $\varphi \in C[0, 1]$ and $\varphi'(t) = \psi_x(t)$ for all $t \in (0, 1)$ by step 6, applying the [[Proof of the Newton-Leibniz Formula|Newton–Leibniz formula]] (Module 6, Chapter 3) to $\Phi = \varphi$ and $\psi_x$ on $[0, 1]$, using $f(0) = 0$ together with step 4, and invoking the [[Proof of the Linearity of the Riemann Integral|linearity of the Riemann integral]] (Module 6, Chapter 2) alongside step 2 yields:
$$
\begin{align}
f(x) &= f(x) - f(0) = \varphi(1) - \varphi(0) \nonumber \\[2mm]
&= \int_0^1 \left(\sum_{i=1}^m x^i \frac{\partial f}{\partial x^i}(t x)\right) dt \nonumber \\[2mm]
&= \sum_{i=1}^m x^i \int_0^1 \frac{\partial f}{\partial x^i}(t x)\,dt = \sum_{i=1}^m x^i g_i(x^1, \dots, x^m) = x^i g_i(x). \tag{7}
\end{align}
$$
Steps 2, 3, and 7 complete the factorization.
$$\textbf{Q.E.D.}$$
