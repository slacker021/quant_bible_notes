---
dg-publish: true
---
Let $m \in \mathbb{N}$, let $k \in \mathbb{N} \cup \{\infty\}$ with $k \ge 1$, let $D \subseteq \mathbb{R}^m$ be an open set, and let $\phi, \psi \in C^k(D, \mathbb{R})$ satisfy:
1. $\phi(x) = 0 \implies \psi(x) = 0$ for every $x \in D$;
2. $\nabla \phi(x) \neq 0$ at every point $x \in D$ where $\phi(x) = 0$.

Equip $\mathbb{R}^m$ with its standard basis $\{e_1, \dots, e_m\}$, [[Chapter 1 - The Linear Structure on R^m|Euclidean inner product $\langle \cdot, \cdot \rangle$, Euclidean norm $\|\cdot\|_2$]], and [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|Euclidean metric $d$]]. Because $D$ is open and $k \ge 1$, both $\phi$ and $\psi$ belong to $C^1(D, \mathbb{R})$ and are [[Proof of Continuous Partial Derivatives Imply Differentiability|differentiable]] and [[Proof that Differentiability Implies Continuity of a Multivariate Mapping|continuous]] everywhere on $D$.

---
# Part 1
Partition $D$ into the zero locus $Z_\phi := \{x \in D \mid \phi(x) = 0\}$ and its complement $D_+ := D \setminus Z_\phi = \{x \in D \mid \phi(x) \neq 0\}$. Verify that $D_+$ is open in $\mathbb{R}^m$: for any $x \in D_+$, $\phi(x) \neq 0$ and continuity of $\phi$ on $D$ allow [[Proof of the Local Properties of Continuous Mappings in R^m|local sign preservation of continuous mappings]] to supply $\delta_1 > 0$ such that $\phi(y) \neq 0$ for all $y \in D \cap B(x; \delta_1)$; because $D$ is open, choosing $\delta_2 > 0$ with $B(x; \delta_2) \subseteq D$ and setting $\delta := \min(\delta_1, \delta_2) > 0$ yields $B(x; \delta) \subseteq D_+$.

Define the exterior quotient $\theta_+ : D_+ \to \mathbb{R}$ by:
$$
\begin{gather}
\theta_+(x) := \frac{\psi(x)}{\phi(x)} \qquad \text{for all } x \in D_+. \tag{1}
\end{gather}
$$
Because $\phi(x) \neq 0$ everywhere on the open set $D_+$, [[Proof of the Local Properties of Continuous Mappings in R^m|quotient closure of continuous mappings]] (for order $0$) and [[Proof of Smoothness of Matrix Inversion on the General Linear Group|smoothness of quotients of $C^k$ functions]] (for every finite order $r \in \mathbb{N}$ with $r \le k$, and hence all $r \in \mathbb{N}$ when $k = \infty$) place $\theta_+ \in C^k(D_+, \mathbb{R}) \subseteq C^{k-1}(D_+, \mathbb{R})$ (using the [[Chapter 4 - The Basic Facts of Multivariate Differentiation|conventions]] $C^0 := C$ and $C^{\infty - 1} := C^\infty$). Directly from step 1, $\psi(x) = \theta_+(x)\,\phi(x)$ for all $x \in D_+$.

Establish next that every point $x \in Z_\phi$ is a limit of a sequence in $D_+$. Fix an arbitrary $x \in Z_\phi$ (if $Z_\phi = \emptyset$, this claim holds vacuously). By the [[Proof of Cartesian Representation and Extremal Ascent Property of the Gradient|Cartesian representation of the gradient]], $\nabla\phi(x) = (\partial_1 \phi(x), \dots, \partial_m \phi(x)) \in T_x\mathbb{R}^m \cong \mathbb{R}^m$, and Hypothesis 2 gives $v := \nabla\phi(x) \neq 0$, whence $\|v\|_2^2 > 0$. Using the [[Proof of Differential Representation, Trajectory Invariance, and Directional Linearity of the Vector Derivative|differential representation of the directional derivative]] and the [[Proof of Cartesian Representation and Extremal Ascent Property of the Gradient|gradient inner-product formula]] for $\phi$ at $x \in \operatorname{int}(D)$ along $v = \nabla\phi(x)$ (with $\phi(x) = 0$) yields:
$$
\begin{gather}
\lim_{t \to 0} \frac{\phi(x + t v)}{t} = \lim_{t \to 0} \frac{\phi(x + t v) - \phi(x)}{t} = D_v \phi(x) = d\phi(x)v = \langle \nabla\phi(x), \nabla\phi(x) \rangle = \|\nabla\phi(x)\|_2^2 > 0. \tag{2}
\end{gather}
$$
Because $D$ is open, choose $\delta_0 > 0$ with $B(x; \delta_0) \subseteq D$. By step 2 (with tolerance $\frac{1}{2}\|\nabla\phi(x)\|_2^2 > 0$), there exists $\delta_1 > 0$ such that $\frac{\phi(x + t v)}{t} > \frac{1}{2}\|\nabla\phi(x)\|_2^2 > 0$ whenever $0 < |t| < \delta_1$ and $x + t v \in D$. By the [[Proof of the Principle of Archimedes|Archimedean property]], choose $N \in \mathbb{N}$ satisfying $N > \max\bigl(\frac{\|v\|_2}{\delta_0},\, \frac{1}{\delta_1}\bigr)$, and define the sequence $\{y_n\}_{n=1}^\infty$ by:
$$
\begin{gather}
y_n := x + \frac{1}{N + n - 1}\,\nabla\phi(x) \qquad (n \in \mathbb{N}). \tag{3}
\end{gather}
$$
For every $n \in \mathbb{N}$, setting $t_n := \frac{1}{N + n - 1} \in (0, \delta_1)$ gives $\|y_n - x\|_2 = t_n \|v\|_2 < \delta_0$ (so $y_n \in D$) and $\phi(y_n) > \frac{t_n}{2}\|\nabla\phi(x)\|_2^2 > 0$, placing $y_n \in D_+$. Moreover, $d(y_n, x) = \frac{\|\nabla\phi(x)\|_2}{N + n - 1} \to 0$ as $n \to \infty$, proving $\lim_{n \to \infty} y_n = x$.

---
# Part 2
Fix an arbitrary $x_0 \in Z_\phi$ (if $Z_\phi = \emptyset$, then $D = D_+$ and $\theta := \theta_+$ from Part 1 already satisfies all conclusions). Because $\nabla\phi(x_0) \neq 0$, at least one partial derivative $\partial_\ell \phi(x_0)$ ($\ell \in \{1, \dots, m\}$) is nonzero, so $J_\phi(x_0) \in \mathbb{R}^{1, m}$ has rank $1$.
- If $m = 1$, then $\det J_\phi(x_0) = \phi'(x_0) \neq 0$; the [[Proof of the Inverse Function Theorem in R^m|inverse function theorem]] produces an open neighborhood $W \subseteq D$ of $x_0$ on which $\Phi := \phi|_W : W \to \Phi(W) \subseteq \mathbb{R}$ is a $C^k$-diffeomorphism onto an open neighborhood $\Phi(W)$ of $u_0 := \Phi(x_0) = 0$.
- If $m \ge 2$, [[Proof of Local Coordinate Completion of Full-Rank Smooth Systems|local coordinate completion of full-rank smooth systems]] (with $1 < m$) produces $m - 1$ coordinate indices $1 \le j_1 < \dots < j_{m-1} \le m$ and an open neighborhood $W \subseteq D$ of $x_0$ such that $\Phi(x) := \bigl(\phi(x),\, x^{j_1}, \dots, x^{j_{m-1}}\bigr)$ defines a $C^k$-diffeomorphism $\Phi : W \to \Phi(W) \subseteq \mathbb{R}^m$ onto an open neighborhood $\Phi(W)$ of $u_0 := \Phi(x_0)$ in $\mathbb{R}^m$.

In both cases ($m = 1$ and $m \ge 2$), the first coordinate of $u_0 = \Phi(x_0)$ satisfies $u_0^1 = \phi(x_0) = 0$. Because $\Phi(W)$ is open in $\mathbb{R}^m$ and contains $u_0$, choose $\delta > 0$ such that $B(u_0; \delta) \subseteq \Phi(W)$, set $V_{x_0} := \{x \in W \mid \Phi(x) \in B(u_0; \delta)\}$, and define $\widetilde{\Phi} : V_{x_0} \to B(0; \delta)$ and $\tilde{\psi} : B(0; \delta) \to \mathbb{R}$ by:
$$
\begin{gather}
\widetilde{\Phi}(x) := \Phi(x) - u_0 \qquad (x \in V_{x_0}), \qquad \tilde{\psi}(v) := \psi\bigl(\widetilde{\Phi}^{-1}(v)\bigr) \qquad \bigl(v \in B(0; \delta)\bigr). \tag{4}
\end{gather}
$$
Because $W$ is open, $B(u_0; \delta)$ is open, and $\Phi$ is continuous on $W$, $V_{x_0}$ is an open neighborhood of $x_0$ contained in $W \subseteq D$ (verified at each $x \in V_{x_0}$ by openness of $W$ and continuity of $\Phi$). Moreover, $\widetilde{\Phi}$ in step 4 is a $C^k$-diffeomorphism onto $B(0; \delta)$ satisfying $\widetilde{\Phi}(x_0) = 0$ and $\widetilde{\Phi}^1(x) = \phi(x) - u_0^1 = \phi(x)$ for all $x \in V_{x_0}$, and by $C^k$-composition closure (via [[Proof of the Implicit Function Theorem|finite-order composition]] for $k \in \mathbb{N}$ and [[Proof of Higher-Order Smoothness and Second Derivative of Implicit Mappings|infinite-order composition]] for $k = \infty$), $\tilde{\psi} \in C^k\bigl(B(0; \delta), \mathbb{R}\bigr)$.

Write $v = (v^1, v') \in \mathbb{R} \times \mathbb{R}^{m-1}$ when $m \ge 2$ (suppressing $v'$ so $v = v^1$ when $m = 1$). Whenever $v = (0, v') \in B(0; \delta)$ (or $v = 0$ when $m = 1$), the point $x := \widetilde{\Phi}^{-1}(v) \in V_{x_0} \subseteq D$ satisfies $\phi(x) = \widetilde{\Phi}^1(x) = 0$, so Hypothesis 1 forces $\tilde{\psi}(0, v') = \psi(x) = 0$. Furthermore, for any $v = (v^1, v') \in B(0; \delta)$ and any $t \in [0, 1]$, $\|(t v^1, v')\|_2^2 = t^2(v^1)^2 + \|v'\|_2^2 \le (v^1)^2 + \|v'\|_2^2 = \|v\|_2^2 < \delta^2$, placing the entire closed segment $[(0, v'), (v^1, v')]$ inside the open ball $B(0; \delta)$.

Fix an arbitrary $v = (v^1, v') \in B(0; \delta)$, and consider $\varphi(t) := \tilde{\psi}(t v^1, v')$ for $t \in [0, 1]$. Differentiating this [[Proof of Higher-Order Derivatives of Affine-Line Restrictions|affine-line restriction]] (with order $1$, base point $(0, v') \in B(0; \delta)$, and increment $v^1 e_1$) shows that $\varphi \in C[0, 1]$ is differentiable on $(0, 1)$ with $\varphi'(t) = v^1\,\frac{\partial \tilde{\psi}}{\partial v^1}(t v^1, v')$, which is [[Proof of the Local Properties of Continuous Mappings in R^m|continuous]] and hence [[Proof of the Integrability of Continuous Functions on Compact Intervals|Riemann integrable]] on $[0, 1]$. Likewise $t \mapsto \partial_1 \tilde{\psi}(t v^1, v') \in C[0, 1] \subseteq \mathcal{R}[0, 1]$. By the [[Proof of the Newton-Leibniz Formula|Newton–Leibniz formula]] and [[Proof of the Linearity of the Riemann Integral|linearity of the Riemann integral]] with $\varphi(0) = \tilde{\psi}(0, v') = 0$,
$$
\begin{gather}
\tilde{\psi}(v^1, v') = \varphi(1) - \varphi(0) = \int_0^1 v^1\,\frac{\partial \tilde{\psi}}{\partial v^1}(t v^1, v')\,dt = v^1\,\tilde{\theta}_{x_0}(v^1, v'), \qquad \tilde{\theta}_{x_0}(v^1, v') := \int_0^1 \frac{\partial \tilde{\psi}}{\partial v^1}(t v^1, v')\,dt. \tag{5}
\end{gather}
$$

Establish next that $\tilde{\theta}_{x_0} \in C^{k-1}\bigl(B(0; \delta), \mathbb{R}\bigr)$ by [[Proof that Induction Works|mathematical induction]] on $n \in \mathbb{N}$ (setting $r := n - 1 \in \mathbb{N}_0$). For each $r$-tuple $(j_1, \dots, j_r) \in \{1, \dots, m\}^r$ (with $r = 0$ denoting the empty tuple), let $\mu(j_1, \dots, j_r) := \bigl|\{s \in \{1, \dots, r\} \mid j_s = 1\}\bigr| \in \{0, \dots, r\}$ count the occurrences of index $1$. Prove the inductive statement $R(n)$: *either $k \in \mathbb{N}$ and $n > k$, or ($k = \infty$ or $n \le k$) and every $r$-th order partial derivative $\partial_{j_1 \dots j_r} \tilde{\theta}_{x_0}$ exists everywhere on $B(0; \delta)$, belongs to $C\bigl(B(0; \delta), \mathbb{R}\bigr)$, and satisfies for all $v = (v^1, v') \in B(0; \delta)$:*
$$
\begin{gather}
\partial_{j_1 \dots j_r} \tilde{\theta}_{x_0}(v^1, v') = \int_0^1 t^{\mu(j_1, \dots, j_r)}\,\bigl(\partial_{j_1 \dots j_r 1} \tilde{\psi}\bigr)(t v^1, v')\,dt. \tag{6}
\end{gather}
$$
- **Base Case ($n = 1$, $r = 0$):** Because $k \ge 1$, $n \le k$ holds. Since $\partial_1 \tilde{\psi} \in C\bigl(B(0; \delta), \mathbb{R}\bigr)$ and $(v, t) \mapsto (t v^1, v')$ maps $B(0; \delta) \times [0, 1]$ continuously into $B(0; \delta)$, $(v, t) \mapsto \partial_1 \tilde{\psi}(t v^1, v')$ is continuous on $B(0; \delta) \times [0, 1]$. By [[Proof of Continuity of Parameter-Dependent Integrals on Compact Blocks|continuity of parameter-dependent integrals on compact blocks]] applied to a closed block $I^m \subseteq B(0; \delta)$ containing $B(v_0; \eta)$ around any $v_0 \in B(0; \delta)$, $\tilde{\theta}_{x_0} \in C\bigl(B(0; \delta), \mathbb{R}\bigr)$, matching step 5 and step 6 with $\mu() = 0$.
- **Inductive Step ($n \to n + 1$, $r = n - 1 \to r + 1 = n$):** Assume $R(n)$ holds, and assume $k = \infty$ or $n + 1 \le k$ (so $r + 2 \le k$ when $k \in \mathbb{N}$). Then $R(n)$ supplies step 6 for $G(v) := \partial_{j_1 \dots j_r} \tilde{\theta}_{x_0}(v) = \int_0^1 F(v, t)\,dt$, where $F(v, t) := t^{\mu(j_1, \dots, j_r)}\,h(t v^1, v')$ and $h := \partial_{j_1 \dots j_r 1} \tilde{\psi}$. Because $\tilde{\psi} \in C^k\bigl(B(0; \delta), \mathbb{R}\bigr)$ and $r + 2 \le k$ (or $k = \infty$), $h \in C^1\bigl(B(0; \delta), \mathbb{R}\bigr)$ is [[Proof of Continuous Partial Derivatives Imply Differentiability|differentiable]] and [[Proof that Differentiability Implies Continuity of a Multivariate Mapping|continuous]] everywhere on $B(0; \delta)$. For fixed $t \in [0, 1]$, the coordinate scaling map $\tau_t(v^1, v') := (t v^1, v')$ sends $B(0; \delta)$ into $B(0; \delta)$ with $\partial_{v^a} \tau_t^1 = t\,\delta_{1, a}$ and (when $m \ge 2$) $\partial_{v^a} \tau_t^b = \delta_{b, a}$ ($b \ge 2$). By the [[Proof of the Jacobi Matrix, Componentwise, and Differential-Invariance Chain Rule|componentwise chain rule]], for any $j_{r+1} \in \{1, \dots, m\}$:
  $$
  \begin{gather}
  \frac{\partial F}{\partial v^{j_{r+1}}}(v, t) = t^{\mu(j_1, \dots, j_r) + \delta_{1, j_{r+1}}}\,\bigl(\partial_{j_{r+1} j_1 \dots j_r 1} \tilde{\psi}\bigr)(t v^1, v') = t^{\mu(j_{r+1}, j_1, \dots, j_r)}\,\bigl(\partial_{j_{r+1} j_1 \dots j_r 1} \tilde{\psi}\bigr)(t v^1, v'), \tag{7}
  \end{gather}
  $$
  which is [[Proof of the Local Properties of Continuous Mappings in R^m|continuous]] on $B(0; \delta) \times [0, 1]$. [[Proof of Smooth Hadamard's Factorization Lemma|Differentiating under the integral sign]] on the open set $V = B(0; \delta)$ establishes that $\partial_{j_{r+1} j_1 \dots j_r} \tilde{\theta}_{x_0}$ exists on $B(0; \delta)$, belongs to $C\bigl(B(0; \delta), \mathbb{R}\bigr)$, and equals the integral of step 7, proving $R(n + 1)$.

By [[Proof that Induction Works|induction]], $R(n)$ holds for all $n \in \mathbb{N}$, whence $\tilde{\theta}_{x_0} \in C^{k-1}\bigl(B(0; \delta), \mathbb{R}\bigr)$. Define the local quotient $\theta_{x_0} : V_{x_0} \to \mathbb{R}$ by:
$$
\begin{gather}
\theta_{x_0}(x) := \bigl(\tilde{\theta}_{x_0} \circ \widetilde{\Phi}\bigr)(x) \qquad \text{for all } x \in V_{x_0}. \tag{8}
\end{gather}
$$
When $k = 1$, $\tilde{\theta}_{x_0} \in C\bigl(B(0; \delta), \mathbb{R}\bigr)$ and $\widetilde{\Phi} \in C(V_{x_0}, \mathbb{R}^m)$ give $\theta_{x_0} \in C(V_{x_0}, \mathbb{R}) = C^0(V_{x_0}, \mathbb{R})$ by [[Proof of the Local Properties of Continuous Mappings in R^m|continuity of compositions]]; when $k \ge 2$ (or $k = \infty$), $\widetilde{\Phi} \in C^{k-1}(V_{x_0}, \mathbb{R}^m)$ and $C^{k-1}$-composition closure (via [[Proof of the Implicit Function Theorem|finite-order composition]] and [[Proof of Higher-Order Smoothness and Second Derivative of Implicit Mappings|infinite-order composition]]) place $\theta_{x_0} \in C^{k-1}(V_{x_0}, \mathbb{R})$. Moreover, substituting $v = \widetilde{\Phi}(x)$ (with $v^1 = \phi(x)$) into step 4, step 5, and step 8 yields $\psi(x) = \tilde{\psi}\bigl(\widetilde{\Phi}(x)\bigr) = \phi(x)\,\theta_{x_0}(x) = \theta_{x_0}(x)\,\phi(x)$ for every $x \in V_{x_0}$.

---
# Part 3
Verify pairwise agreement across the open cover $\{D_+\} \cup \{V_{x_0} \mid x_0 \in Z_\phi\}$ of $D$:
1. For any $x_0 \in Z_\phi$ and any $x \in D_+ \cap V_{x_0}$, $\phi(x) \neq 0$ and $\theta_{x_0}(x)\,\phi(x) = \psi(x) = \theta_+(x)\,\phi(x)$ from step 1 and step 8 force $\theta_{x_0}(x) = \theta_+(x)$.
2. For any $x_0, x_1 \in Z_\phi$ and any $x \in V_{x_0} \cap V_{x_1}$, if $x \in D_+$ then $\theta_{x_0}(x) = \theta_+(x) = \theta_{x_1}(x)$ by item 1. If $x \in Z_\phi$, Part 1 (step 3) supplies a sequence $\{y_n\}_{n=1}^\infty \subset D_+$ converging to $x$. Because $V_{x_0} \cap V_{x_1}$ is an [[Proof of the Closure of Open and Closed Set Families under Unions and Intersections|open neighborhood]] of $x$, there exists $N_0 \in \mathbb{N}$ such that $y_n \in V_{x_0} \cap V_{x_1} \cap D_+$ for all $n \ge N_0$, whence $\theta_{x_0}(y_n) = \theta_+(y_n) = \theta_{x_1}(y_n)$ for all $n \ge N_0$. By continuity of $\theta_{x_0}$ and $\theta_{x_1}$ at $x$, the [[Proof of the Sequential Characterization of Limits in R^m|sequential characterization of limits]] and [[Proof of the Uniqueness and Ultimate Boundedness of Limits in R^n|uniqueness of limits]] yield $\theta_{x_0}(x) = \lim_{n \to \infty} \theta_{x_0}(y_n) = \lim_{n \to \infty} \theta_{x_1}(y_n) = \theta_{x_1}(x)$.

Consequently, defining $\theta : D \to \mathbb{R}$ by:
$$
\begin{gather}
\theta(x) := \begin{cases} \theta_+(x), & x \in D_+, \\ \theta_{x_0}(x), & x \in V_{x_0} \;\; (x_0 \in Z_\phi), \end{cases} \tag{9}
\end{gather}
$$
yields a single well-defined function on $D$ satisfying $\psi(x) = \theta(x)\,\phi(x)$ for all $x \in D$. Because every point $x \in D$ lies in an open subset $W_x \subseteq D$ (either $D_+$ or $V_x$) on which $\theta|_{W_x} \in C^{k-1}(W_x, \mathbb{R})$, and continuity together with existence and continuity of partial derivatives up to any order $r \le k - 1$ are local properties depending only on an open neighborhood of each point, $\theta$ defined in step 9 belongs to $C^{k-1}(D, \mathbb{R})$.

To establish uniqueness, let $\hat{\theta} \in C^{k-1}(D, \mathbb{R})$ (or even any $\hat{\theta} \in C(D, \mathbb{R})$) satisfy $\psi(x) = \hat{\theta}(x)\,\phi(x)$ for all $x \in D$. On $D_+$, $\phi(x) \neq 0$ forces $\hat{\theta}(x) = \frac{\psi(x)}{\phi(x)} = \theta(x)$. For any $x \in Z_\phi$, let $\{y_n\}_{n=1}^\infty \subset D_+$ converge to $x$ as in step 3; by continuity of $\hat{\theta}$ and $\theta$ at $x$, the [[Proof of the Sequential Characterization of Limits in R^m|sequential characterization of limits]] gives $\hat{\theta}(x) = \lim_{n \to \infty} \hat{\theta}(y_n) = \lim_{n \to \infty} \theta(y_n) = \theta(x)$. Thus $\hat{\theta} = \theta$ identically on $D$.

Finally, fix an arbitrary $x_0 \in Z_\phi$ and compute $\nabla\psi(x_0)$ (for any $k \ge 1$, including $k = 1$). In the straightened chart $\widetilde{\Phi} : V_{x_0} \to B(0; \delta)$ of step 4, step 5 gives $\frac{\partial \tilde{\psi}}{\partial v^1}(0) = \int_0^1 \frac{\partial \tilde{\psi}}{\partial v^1}(0)\,dt = \tilde{\theta}_{x_0}(0) = \theta_{x_0}(x_0) = \theta(x_0)$, while when $m \ge 2$, $\tilde{\psi}(0, v') = 0$ identically for all $(0, v') \in B(0; \delta)$ forces $\frac{\partial \tilde{\psi}}{\partial v^i}(0) = 0$ for every $i \in \{2, \dots, m\}$. Because $\psi|_{V_{x_0}} = \tilde{\psi} \circ \widetilde{\Phi}$ where both $\widetilde{\Phi} \in C^k(V_{x_0}, \mathbb{R}^m) \subseteq C^1(V_{x_0}, \mathbb{R}^m)$ and $\tilde{\psi} \in C^k\bigl(B(0; \delta), \mathbb{R}\bigr) \subseteq C^1\bigl(B(0; \delta), \mathbb{R}\bigr)$ are [[Proof of Continuous Partial Derivatives Imply Differentiability|differentiable]], the [[Proof of the Jacobi Matrix, Componentwise, and Differential-Invariance Chain Rule|componentwise chain rule]] yields, for every $j \in \{1, \dots, m\}$:
$$
\begin{gather}
\frac{\partial \psi}{\partial x^j}(x_0) = \sum_{i=1}^m \frac{\partial \tilde{\psi}}{\partial v^i}(0)\,\frac{\partial \widetilde{\Phi}^i}{\partial x^j}(x_0) = \frac{\partial \tilde{\psi}}{\partial v^1}(0)\,\frac{\partial \widetilde{\Phi}^1}{\partial x^j}(x_0) = \theta(x_0)\,\frac{\partial \phi}{\partial x^j}(x_0). \tag{10}
\end{gather}
$$
By the [[Proof of Cartesian Representation and Extremal Ascent Property of the Gradient|Cartesian representation of the gradient]], step 10 establishes $\nabla\psi(x_0) = \theta(x_0)\,\nabla\phi(x_0)$ at every $x_0 \in Z_\phi$.
$$\textbf{Q.E.D.}$$
