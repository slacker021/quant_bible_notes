---
dg-publish: true
---
Let $m, k \in \mathbb{N}$ with $k \ge 2$, let $\Omega \subseteq \mathbb{R} \times \mathbb{R}^m \times \mathbb{R}^m$ be an open neighborhood of $(t_0, x_0, v_0)$, and let $L \in C^k(\Omega, \mathbb{R})$ be a Lagrangian function of time $t \in \mathbb{R}$, position $x = (x^1, \dots, x^m) \in \mathbb{R}^m$, and velocity $v = (v^1, \dots, v^m) \in \mathbb{R}^m$. Assume the local Legendre nondegeneracy condition at $(t_0, x_0, v_0)$:
$$
\begin{gather}
\det\left(\frac{\partial^2 L}{\partial v^i \partial v^j}(t_0, x_0, v_0)\right)_{i, j = 1}^m \neq 0, \tag{1}
\end{gather}
$$
and define the conjugate momentum anchor $p_0 = (p_{0,1}, \dots, p_{0,m}) \in \mathbb{R}^m$ by $p_{0, i} := \frac{\partial L}{\partial v^i}(t_0, x_0, v_0)$ for $i \in \{1, \dots, m\}$. Equip $\mathbb{R}$, $\mathbb{R}^m$, $\mathbb{R}^{1+2m}$, and $\mathbb{R}^{1+3m}$ with their [[Chapter 1 - The Linear Structure on R^m|standard bases]] and [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|standard Euclidean norms]] $\|\cdot\|_2$.

---
# Proposition 1
Define the set $D := \{(t, x, p, v) \in \mathbb{R} \times \mathbb{R}^m \times \mathbb{R}^m \times \mathbb{R}^m \mid (t, x, v) \in \Omega\} \subseteq \mathbb{R}^{1 + 3m}$. Because $\Omega$ is open in $\mathbb{R}^{1+2m}$, for any $(t, x, p, v) \in D$ there exists $r > 0$ such that $B_{\mathbb{R}^{1+2m}}\bigl((t, x, v); r\bigr) \subseteq \Omega$; any $(\tilde{t}, \tilde{x}, \tilde{p}, \tilde{v}) \in B_{\mathbb{R}^{1+3m}}\bigl((t, x, p, v); r\bigr)$ satisfies $\bigl\|(\tilde{t} - t, \tilde{x} - x, \tilde{v} - v)\bigr\|_2 \le \bigl\|(\tilde{t} - t, \tilde{x} - x, \tilde{p} - p, \tilde{v} - v)\bigr\|_2 < r$, placing $(\tilde{t}, \tilde{x}, \tilde{v}) \in \Omega$ and hence $B_{\mathbb{R}^{1+3m}}\bigl((t, x, p, v); r\bigr) \subseteq D$. Thus $D$ is open in $\mathbb{R}^{1+3m}$ and contains $\bigl((t_0, x_0, p_0), v_0\bigr)$.

Define $F = (F^1, \dots, F^m) : D \to \mathbb{R}^m$ by:
$$
\begin{gather}
F^i\bigl((t, x, p), v\bigr) := \frac{\partial L}{\partial v^i}(t, x, v) - p_i \qquad \bigl(i \in \{1, \dots, m\},\; (t, x, p, v) \in D\bigr). \tag{2}
\end{gather}
$$
Because $L \in C^k(\Omega, \mathbb{R})$ with $k \ge 2$, each velocity partial derivative $\frac{\partial L}{\partial v^i}$ belongs to $C^{k-1}(\Omega, \mathbb{R})$ with $k - 1 \ge 1$, while $(t, x, p, v) \mapsto -p_i$ is smooth on $\mathbb{R}^{1+3m}$; hence $F \in C^{k-1}(D, \mathbb{R}^m)$ by [[Chapter 4 - The Basic Facts of Multivariate Differentiation|the basic facts of multivariate differentiation]]. By definition of $p_0$, $F\bigl((t_0, x_0, p_0), v_0\bigr) = 0$. Moreover, because $L \in C^k(\Omega, \mathbb{R}) \subseteq C^2(\Omega, \mathbb{R})$, [[Proof of Clairaut's Theorem on Mixed Partial Derivatives|Clairaut's theorem on mixed partial derivatives]] yields $\frac{\partial^2 L}{\partial v^j \partial v^i}(t_0, x_0, v_0) = \frac{\partial^2 L}{\partial v^i \partial v^j}(t_0, x_0, v_0)$ for all $i, j \in \{1, \dots, m\}$, so the partial Jacobi matrix $F'_v\bigl((t_0, x_0, p_0), v_0\bigr) = \bigl(\frac{\partial F^i}{\partial v^j}((t_0, x_0, p_0), v_0)\bigr)_{i,j=1}^m$ coincides with the velocity Hessian in step 1 and satisfies $\det F'_v\bigl((t_0, x_0, p_0), v_0\bigr) \neq 0$.

Applying [[Proof of the Implicit Function Theorem|the implicit function theorem]] to $F\bigl((t, x, p), v\bigr) = 0$ at $\bigl((t_0, x_0, p_0), v_0\bigr)$ yields open product boxes $\widetilde{V} := \tilde{I}_t \times \tilde{I}_x^m \times I_p^m \subseteq \mathbb{R}^{1+2m}$ containing $(t_0, x_0, p_0)$ and $I_v^m \subseteq \mathbb{R}^m$ containing $v_0$ with $\widetilde{V} \times I_v^m \subseteq D$ (equivalently $\tilde{I}_t \times \tilde{I}_x^m \times I_v^m \subseteq \Omega$), together with a unique mapping $\tilde{\psi} \in C^{k-1}(\widetilde{V}, I_v^m)$ resolving step 2 on $\widetilde{V} \times I_v^m$:
$$
\begin{gather}
p_i = \frac{\partial L}{\partial v^i}(t, x, v) \;\; (i = 1, \dots, m) \iff v = \tilde{\psi}(t, x, p) \qquad \text{for all } (t, x, p, v) \in \widetilde{V} \times I_v^m. \tag{3}
\end{gather}
$$
Because $\nabla_v L : \Omega \to \mathbb{R}^m$ is [[Proof of the Coordinatewise Characterization of Continuity in R^n|continuous]] at $(t_0, x_0, v_0)$ with $\nabla_v L(t_0, x_0, v_0) = p_0 \in I_p^m$, and $I_p^m$ is open in $\mathbb{R}^m$, there exists $\delta > 0$ such that $B_{\mathbb{R}^{1+2m}}\bigl((t_0, x_0, v_0); \delta\bigr) \subseteq \tilde{I}_t \times \tilde{I}_x^m \times I_v^m$ and $\nabla_v L\bigl(B_{\mathbb{R}^{1+2m}}((t_0, x_0, v_0); \delta)\bigr) \subseteq I_p^m$. Select an open product box $W_0 := I_t \times I_x^m \times I_{v,0}^m \subseteq B_{\mathbb{R}^{1+2m}}\bigl((t_0, x_0, v_0); \delta\bigr)$ centered at $(t_0, x_0, v_0)$ (for instance, with each half-width strictly less than $\delta / \sqrt{1 + 2m}$). Then $I_t \subseteq \tilde{I}_t$, $I_x^m \subseteq \tilde{I}_x^m$, $I_{v,0}^m \subseteq I_v^m$, $I_t \times I_x^m \times I_v^m \subseteq \Omega$, and $\nabla_v L(W_0) \subseteq I_p^m$. Setting $V := I_t \times I_x^m \times I_p^m \subseteq \widetilde{V}$ and $\psi := \tilde{\psi}|_V \in C^{k-1}(V, I_v^m)$, step 3 restricts to $V \times I_v^m$ as $p = \nabla_v L(t, x, v) \iff v = \psi(t, x, p)$ (uniquely characterizing $\psi$ on $V$; compare [[Proof of Local Existence and Duality of the Multivariate Legendre Transform|the local existence and duality of the multivariate Legendre transform]] with $(t, x)$ held fixed).

Define the Hamiltonian $H : V \to \mathbb{R}$ on $V$ by:
$$
\begin{gather}
H(t, x, p) := \sum_{j=1}^m p_j\,\psi^j(t, x, p) - L\bigl(t, x, \psi(t, x, p)\bigr) \qquad \bigl((t, x, p) \in V\bigr). \tag{4}
\end{gather}
$$
Because $k - 1 \ge 1$ and both $V$ and $\Omega$ are open, $\psi$ is differentiable on $V$ and $L$ is differentiable on $\Omega$ by [[Proof of Continuous Partial Derivatives Imply Differentiability|continuous partial derivatives implying differentiability]]. Differentiating step 4 partially at any $(t, x, p) \in V$ via [[Proof of Coordinate Partial-Derivative Rules for Linear Combinations, Products, and Quotients|the coordinate partial-derivative rules]] and [[Proof of the Jacobi Matrix, Componentwise, and Differential-Invariance Chain Rule|the chain rule]]—and noting from step 3 that $p_j - \frac{\partial L}{\partial v^j}\bigl(t, x, \psi(t, x, p)\bigr) = 0$ identically on $V$—yields, for every $i \in \{1, \dots, m\}$:
$$
\begin{align}
\frac{\partial H}{\partial p_i}(t, x, p) &= \psi^i(t, x, p) + \sum_{j=1}^m \left(p_j - \frac{\partial L}{\partial v^j}\bigl(t, x, \psi(t, x, p)\bigr)\right)\frac{\partial \psi^j}{\partial p_i}(t, x, p) = \psi^i(t, x, p), \nonumber \\[2mm]
\frac{\partial H}{\partial x^i}(t, x, p) &= -\frac{\partial L}{\partial x^i}\bigl(t, x, \psi(t, x, p)\bigr) + \sum_{j=1}^m \left(p_j - \frac{\partial L}{\partial v^j}\bigl(t, x, \psi(t, x, p)\bigr)\right)\frac{\partial \psi^j}{\partial x^i}(t, x, p) = -\frac{\partial L}{\partial x^i}\bigl(t, x, \psi(t, x, p)\bigr), \nonumber \\[2mm]
\frac{\partial H}{\partial t}(t, x, p) &= -\frac{\partial L}{\partial t}\bigl(t, x, \psi(t, x, p)\bigr) + \sum_{j=1}^m \left(p_j - \frac{\partial L}{\partial v^j}\bigl(t, x, \psi(t, x, p)\bigr)\right)\frac{\partial \psi^j}{\partial t}(t, x, p) = -\frac{\partial L}{\partial t}\bigl(t, x, \psi(t, x, p)\bigr). \tag{5}
\end{align}
$$
Because $\psi \in C^{k-1}(V, I_v^m)$, the lift $(t, x, p) \mapsto \bigl(t, x, \psi(t, x, p)\bigr)$ belongs to $C^{k-1}(V, \Omega)$, while $-\frac{\partial L}{\partial x^i}, -\frac{\partial L}{\partial t} \in C^{k-1}(\Omega, \mathbb{R})$. Applying [[Proof of Higher-Order Smoothness and Second Derivative of Implicit Mappings|the $C^{k-1}$-composition property]] to step 5 places every first partial derivative $\frac{\partial H}{\partial p_i}$, $\frac{\partial H}{\partial x^i}$, and $\frac{\partial H}{\partial t}$ in $C^{k-1}(V, \mathbb{R})$. Consequently, every partial derivative of $H$ of order $r \in \{1, \dots, k\}$ exists and is continuous on $V$, proving $H \in C^k(V, \mathbb{R})$.

---
# Proposition 2
Let $J \subseteq I_t$ be an open subinterval. First verify the $C^1$ regularity of the velocity–momentum pairing on $J$:
- If $(x, v) \in C^1(J, I_x^m \times I_{v,0}^m)$, then $(t, x(t), v(t)) \in W_0$ for all $t \in J$, so $p(t) := \nabla_v L\bigl(t, x(t), v(t)\bigr)$ takes values in $\nabla_v L(W_0) \subseteq I_p^m$. Because $\nabla_v L \in C^{k-1}(\Omega, \mathbb{R}^m) \subseteq C^1(\Omega, \mathbb{R}^m)$ ($k \ge 2$) and $t \mapsto \bigl(t, x(t), v(t)\bigr)$ belongs to $C^1(J, \Omega)$, [[Proof of Higher-Order Smoothness and Second Derivative of Implicit Mappings|the $C^1$-composition property]] ensures $p \in C^1(J, I_p^m)$, so $(x, p) \in C^1(J, I_x^m \times I_p^m)$. By step 3 on $V \times I_v^m$, $v(t) = \psi\bigl(t, x(t), p(t)\bigr)$ for all $t \in J$.
- Conversely, if $(x, p) \in C^1(J, I_x^m \times I_p^m)$, then $v(t) := \psi\bigl(t, x(t), p(t)\bigr) \in I_v^m$ is a $C^1$ composition of $\psi \in C^{k-1}(V, I_v^m) \subseteq C^1(V, \mathbb{R}^m)$ with $t \mapsto \bigl(t, x(t), p(t)\bigr) \in C^1(J, V)$, so $v \in C^1(J, I_v^m)$ and step 3 yields $p(t) = \nabla_v L\bigl(t, x(t), v(t)\bigr)$ for all $t \in J$.

Because $p = \nabla_v L(t, x, v) \iff v = \psi(t, x, p)$ holds pointwise on $V \times I_v^m$, this correspondence pairs $C^1$ trajectories $(x, v) : J \to I_x^m \times I_{v,0}^m$ bijectively with $C^1$ trajectories $(x, p) : J \to I_x^m \times I_p^m$ (taking values in $\{(x, p) \in I_x^m \times I_p^m \mid \psi(t, x, p) \in I_{v,0}^m\}$).

Now let $(x, v)$ and $(x, p)$ be any paired $C^1$ trajectories on $J$, so that for every $t \in J$ and every $i \in \{1, \dots, m\}$:
$$
\begin{gather}
p_i(t) = \frac{\partial L}{\partial v^i}\bigl(t, x(t), v(t)\bigr), \qquad v^i(t) = \psi^i\bigl(t, x(t), p(t)\bigr). \tag{6}
\end{gather}
$$
Substituting step 6 into the partial-derivative identities of step 5 yields, for all $t \in J$ and $i \in \{1, \dots, m\}$:
$$
\begin{gather}
v^i(t) = \frac{\partial H}{\partial p_i}\bigl(t, x(t), p(t)\bigr), \qquad \frac{\partial L}{\partial x^i}\bigl(t, x(t), v(t)\bigr) = -\frac{\partial H}{\partial x^i}\bigl(t, x(t), p(t)\bigr), \qquad \frac{d}{dt}\!\left[\frac{\partial L}{\partial v^i}\bigl(t, x(t), v(t)\bigr)\right] = \dot{p}_i(t). \tag{7}
\end{gather}
$$
By step 7, the two systems on $J$ are equivalent term by term for every $i \in \{1, \dots, m\}$ and every $t \in J$:
$$
\begin{align}
\dot{x}^i(t) = v^i(t) &\iff \dot{x}^i(t) = \frac{\partial H}{\partial p_i}\bigl(t, x(t), p(t)\bigr), \nonumber \\[2mm]
\frac{\partial L}{\partial x^i}\bigl(t, x(t), v(t)\bigr) - \frac{d}{dt}\!\left[\frac{\partial L}{\partial v^i}\bigl(t, x(t), v(t)\bigr)\right] = 0 &\iff \dot{p}_i(t) = -\frac{\partial H}{\partial x^i}\bigl(t, x(t), p(t)\bigr). \tag{8}
\end{align}
$$
Thus $(x, v)$ satisfies the Euler–Lagrange system on $J$ if and only if $(x, p)$ satisfies Hamilton's canonical equations on $J$.

In both equivalent regimes of step 8, $\dot{x}(t) = v(t)$ for all $t \in J$. Because $v \in C^1(J, I_{v,0}^m) \subseteq C^1(J, \mathbb{R}^m)$, the derivative $\dot{x}$ belongs to $C^1(J, \mathbb{R}^m)$, which implies [[Chapter 4 - The Basic Facts of Multivariate Differentiation|$x \in C^2(J, I_x^m)$]]. Finally, because $H \in C^k(V, \mathbb{R}) \subseteq C^1(V, \mathbb{R})$ is [[Proof of Continuous Partial Derivatives Imply Differentiability|differentiable]] on $V$ and $t \mapsto \bigl(t, x(t), p(t)\bigr)$ is differentiable on $J$, applying [[Proof of the Jacobi Matrix, Componentwise, and Differential-Invariance Chain Rule|the chain rule]] along any solution and substituting step 8 and step 5 yields:
$$
\begin{align}
\frac{d}{dt} H\bigl(t, x(t), p(t)\bigr) &= \frac{\partial H}{\partial t}\bigl(t, x(t), p(t)\bigr) + \sum_{i=1}^m \left(\frac{\partial H}{\partial x^i}\bigl(t, x(t), p(t)\bigr)\,\dot{x}^i(t) + \frac{\partial H}{\partial p_i}\bigl(t, x(t), p(t)\bigr)\,\dot{p}_i(t)\right) \nonumber \\[2mm]
&= \frac{\partial H}{\partial t}\bigl(t, x(t), p(t)\bigr) + \sum_{i=1}^m \bigl(-\dot{p}_i(t)\,\dot{x}^i(t) + \dot{x}^i(t)\,\dot{p}_i(t)\bigr) \nonumber \\[2mm]
&= \frac{\partial H}{\partial t}\bigl(t, x(t), p(t)\bigr) = -\frac{\partial L}{\partial t}\bigl(t, x(t), v(t)\bigr), \tag{9}
\end{align}
$$
establishing the energy-evolution identity of step 9.
$$\textbf{Q.E.D.}$$
