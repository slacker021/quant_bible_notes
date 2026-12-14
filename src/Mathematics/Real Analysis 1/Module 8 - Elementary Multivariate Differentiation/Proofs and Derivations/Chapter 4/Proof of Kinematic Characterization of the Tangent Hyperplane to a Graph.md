---
dg-publish: true
---
Let $m \in \mathbb{N}$, let $G \subseteq \mathbb{R}^m$ be an open set, let $x_0 = (x_0^1, \dots, x_0^m) \in G$, and let $f : G \to \mathbb{R}$ be differentiable at $x_0$. Set $z_0 := f(x_0)$, let $\Gamma_f := \{(x, f(x)) \mid x \in G\} \subset \mathbb{R}^{m+1}$ be the graph of $f$, and equip $\mathbb{R}^m$, $\mathbb{R}^{m+1}$, and $T_{(x_0, z_0)}\mathbb{R}^{m+1} \cong \mathbb{R}^m \times \mathbb{R}$ with their standard bases and standard Euclidean inner products and norms $\|\cdot\|_2$, following [[Chapter 1 - The Linear Structure on R^m|the linear structure on $\mathbb{R}^m$]] and [[Chapter 2 - The Differential of a Function of Several Variables|the differential of a function of several variables]].

Because $G$ is open in $\mathbb{R}^m$ and $x_0 \in G$, one has $x_0 \in \operatorname{int}(G)$. By [[Proof of Partial Derivative Representation of the Differential of a Real-Valued Function|the partial derivative representation of the differential]], all $m$ partial derivatives $\partial_i f(x_0)$ ($i \in \{1, \dots, m\}$) exist in $\mathbb{R}$ and represent the unique differential $df(x_0) \in (T_{x_0}\mathbb{R}^m)'$ via $df(x_0)\xi = \sum_{i=1}^m \partial_i f(x_0)\,\xi^i$ for all $\xi = (\xi^1, \dots, \xi^m) \in \mathbb{R}^m$. By [[Proof of Equivalence of Differentiability and Tangent Hyperplane Existence|the equivalence of differentiability and tangent hyperplane existence]], the unique tangent hyperplane $\Pi \subset \mathbb{R}^{m+1}$ to $\Gamma_f$ at $(x_0, z_0)$ is given by $y = z_0 + \sum_{i=1}^m \partial_i f(x_0)(x^i - x_0^i)$, which rewrites in terms of $T_{(x_0, z_0)}\Gamma_f := \bigl\{(\xi, \zeta) \in \mathbb{R}^m \times \mathbb{R} \;\big|\; \zeta = \sum_{i=1}^m \partial_i f(x_0)\,\xi^i = df(x_0)\xi\bigr\}$ as $\Pi = (x_0, z_0) + T_{(x_0, z_0)}\Gamma_f$. Let $\mathbf{n}(x_0) := \bigl(\partial_1 f(x_0), \dots, \partial_m f(x_0), -1\bigr) \in \mathbb{R}^{m+1}$, and fix an arbitrary vector $v = (\xi, \zeta) \in T_{(x_0, z_0)}\mathbb{R}^{m+1} \cong \mathbb{R}^m \times \mathbb{R}$.

---
# Part 1
First verify the parenthetical equivalence in Condition 1. By definition of $\Pi = (x_0, z_0) + T_{(x_0, z_0)}\Gamma_f$, a point $(x_0 + t\xi,\, z_0 + t\zeta)$ ($t \in \mathbb{R}$) lies in $\Pi$ if and only if $(t\xi, t\zeta) \in T_{(x_0, z_0)}\Gamma_f$, that is,
$$
\begin{gather}
t\zeta = \sum_{i=1}^m \frac{\partial f}{\partial x^i}(x_0)\,(t\xi^i) = t\,\bigl(df(x_0)\xi\bigr). \tag{1}
\end{gather}
$$
If $(\xi, \zeta) \in T_{(x_0, z_0)}\Gamma_f$, then $\zeta = df(x_0)\xi$, so step 1 holds identically for all $t \in \mathbb{R}$ and the entire affine line $t \mapsto (x_0 + t\xi,\, z_0 + t\zeta)$ lies in $\Pi$. Conversely, if the affine line lies in $\Pi$, evaluating step 1 at $t = 1$ forces $\zeta = df(x_0)\xi$, giving $(\xi, \zeta) \in T_{(x_0, z_0)}\Gamma_f$.

Next establish the equivalence between Condition 1 and Condition 2. Computing the standard Euclidean inner product in $\mathbb{R}^{m+1}$ between $v = (\xi, \zeta)$ and $\mathbf{n}(x_0)$ gives:
$$
\begin{gather}
\bigl\langle (\xi, \zeta),\, \mathbf{n}(x_0) \bigr\rangle = \sum_{i=1}^m \xi^i\,\frac{\partial f}{\partial x^i}(x_0) + \zeta(-1) = df(x_0)\xi - \zeta. \tag{2}
\end{gather}
$$
By step 2, $\bigl\langle (\xi, \zeta),\, \mathbf{n}(x_0) \bigr\rangle = 0$ holds if and only if $\zeta = df(x_0)\xi = \sum_{i=1}^m \frac{\partial f}{\partial x^i}(x_0)\,\xi^i$, which is the exact defining membership condition for $(\xi, \zeta) \in T_{(x_0, z_0)}\Gamma_f$ (confirming $T_{(x_0, z_0)}\Gamma_f = \mathbf{n}(x_0)^\perp$).

---
# Part 2
## Forward Direction
Suppose there exist $\delta > 0$ and a path $\tilde{\gamma} : (-\delta, \delta) \to \Gamma_f \subset \mathbb{R}^{m+1}$, differentiable at $t = 0$, such that $\tilde{\gamma}(0) = (x_0, z_0)$ and $\tilde{\gamma}'(0) = (\xi, \zeta)$. Write $\tilde{\gamma}(t) = \bigl(\gamma(t),\, z(t)\bigr)$ for $t \in (-\delta, \delta)$, where $\gamma = (\gamma^1, \dots, \gamma^m) : (-\delta, \delta) \to \mathbb{R}^m$ and $z : (-\delta, \delta) \to \mathbb{R}$. Because $\tilde{\gamma}\bigl((-\delta, \delta)\bigr) \subseteq \Gamma_f$, the definition of the graph $\Gamma_f$ implies:
$$
\begin{gather}
\gamma(t) \in G \qquad \text{and} \qquad z(t) = f\bigl(\gamma(t)\bigr) \qquad \text{for all } t \in (-\delta, \delta). \tag{3}
\end{gather}
$$
Because $\tilde{\gamma} = (\gamma^1, \dots, \gamma^m, z) : (-\delta, \delta) \to \mathbb{R}^{m+1}$ is differentiable at $0 \in \operatorname{int}\bigl((-\delta, \delta)\bigr)$ with $\tilde{\gamma}'(0) = (\xi, \zeta)$, [[Proof of the Coordinatewise Characterization of Differentiability in R^n|the coordinatewise characterization of differentiability]] (applied with domain dimension $1$ and codomain dimension $m + 1$) together with [[Proof of Uniqueness and Jacobian Matrix Representation of the Multivariate Differential|the uniqueness and Jacobian matrix representation of the differential]] and [[Proof of the Coordinatewise Characterization of Convergence in R^n|the coordinatewise characterization of convergence]] ensures that every coordinate function $\gamma^1, \dots, \gamma^m, z$ is differentiable at $0$ with $(\gamma^i)'(0) = \xi^i$ ($i \in \{1, \dots, m\}$) and $z'(0) = \zeta$. Applying [[Proof of the Coordinatewise Characterization of Differentiability in R^n|the coordinatewise characterization of differentiability]] again (now with codomain dimension $m$) shows that $\gamma : (-\delta, \delta) \to G$ is differentiable at $0$ with $\gamma(0) = x_0$ and $\gamma'(0) = \xi$.

Because $(-\delta, \delta)$ is an open interval containing $0$, $x_0 \in \operatorname{int}(G)$, $f : G \to \mathbb{R}$ is differentiable at $x_0$, and $\gamma : (-\delta, \delta) \to G$ is differentiable at $0$ with $\gamma(0) = x_0$ and $\gamma'(0) = \xi$, Part 1 of [[Proof of Differential Representation, Trajectory Invariance, and Directional Linearity of the Vector Derivative|the differential representation of the vector derivative]] applies to the composition $z = f \circ \gamma$ in step 3, yielding:
$$
\begin{gather}
\zeta = z'(0) = (f \circ \gamma)'(0) = df(x_0)\xi = \sum_{i=1}^m \frac{\partial f}{\partial x^i}(x_0)\,\xi^i. \tag{4}
\end{gather}
$$
Step 4 confirms that $v = (\xi, \zeta) \in T_{(x_0, z_0)}\Gamma_f$, proving Condition 1.

## Backward Direction
Suppose conversely that $v = (\xi, \zeta) \in T_{(x_0, z_0)}\Gamma_f$, so that $\zeta = df(x_0)\xi$. Because $G$ is open in $\mathbb{R}^m$ and $x_0 \in G$, there exists a radius $r > 0$ such that $B(x_0; r) \subseteq G$. Define:
$$
\begin{gather}
\delta := \frac{r}{\|\xi\|_2 + 1} > 0, \qquad \gamma(t) := x_0 + t\xi \quad \bigl(t \in (-\delta, \delta)\bigr), \tag{5}
\end{gather}
$$
noting that $\|\xi\|_2 + 1 \ge 1 > 0$ keeps $\delta > 0$ well-defined even when $\xi = 0$. For every $t \in (-\delta, \delta)$, step 5 gives $d\bigl(\gamma(t), x_0\bigr) = \|t\xi\|_2 = |t|\,\|\xi\|_2 < \delta(\|\xi\|_2 + 1) = r$, so $\gamma\bigl((-\delta, \delta)\bigr) \subseteq B(x_0; r) \subseteq G$. Consequently, the lifted curve $\tilde{\gamma} : (-\delta, \delta) \to \Gamma_f$ defined by
$$
\begin{gather}
\tilde{\gamma}(t) := \bigl(x_0 + t\xi,\, f(x_0 + t\xi)\bigr) = \bigl(\gamma(t),\, (f \circ \gamma)(t)\bigr) \qquad \bigl(t \in (-\delta, \delta)\bigr) \tag{6}
\end{gather}
$$
lies entirely in $\Gamma_f$ and satisfies $\tilde{\gamma}(0) = \bigl(x_0, f(x_0)\bigr) = (x_0, z_0)$.

For each coordinate $i \in \{1, \dots, m\}$, $\gamma^i(t) - \gamma^i(0) = \xi^i t + 0$ shows that $\gamma^i$ is differentiable at $0$ with $(\gamma^i)'(0) = \xi^i$ by [[Proof of the Equivalence of Differentiability and Derivative Existence|the equivalence of differentiability and derivative existence]]; hence by [[Proof of the Coordinatewise Characterization of Differentiability in R^n|the coordinatewise characterization of differentiability]] and [[Proof of the Coordinatewise Characterization of Convergence in R^n|the coordinatewise characterization of convergence]], $\gamma$ is differentiable at $0$ with $\gamma'(0) = \xi$. Because $0 \in \operatorname{int}\bigl((-\delta, \delta)\bigr)$, $\gamma(0) = x_0 \in \operatorname{int}(G)$, and $f$ is differentiable at $x_0$, Part 1 of [[Proof of Differential Representation, Trajectory Invariance, and Directional Linearity of the Vector Derivative|the differential representation of the vector derivative]] guarantees that $f \circ \gamma$ is differentiable at $0$ with $(f \circ \gamma)'(0) = df(x_0)\xi = \zeta$. Applying [[Proof of the Coordinatewise Characterization of Differentiability in R^n|the coordinatewise characterization of differentiability]] and [[Proof of the Coordinatewise Characterization of Convergence in R^n|the coordinatewise characterization of convergence]] to $\tilde{\gamma} = (\gamma^1, \dots, \gamma^m, f \circ \gamma)$ in step 6 establishes that $\tilde{\gamma}$ is differentiable at $t = 0$ with velocity:
$$
\begin{gather}
\tilde{\gamma}'(0) = \bigl(\gamma'(0),\, (f \circ \gamma)'(0)\bigr) = \bigl(\xi,\, df(x_0)\xi\bigr) = (\xi, \zeta). \tag{7}
\end{gather}
$$
Steps 6 and 7 fulfill Condition 3, completing the equivalence of Conditions 1, 2, and 3.

$$\textbf{Q.E.D.}$$