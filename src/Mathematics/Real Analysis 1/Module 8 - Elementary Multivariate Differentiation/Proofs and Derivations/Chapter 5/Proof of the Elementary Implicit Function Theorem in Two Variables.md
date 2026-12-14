---
dg-publish: true
---
Let $U \subseteq \mathbb{R}^2$ be an open neighborhood of a point $(x_0, y_0) \in \mathbb{R}^2$, let $p \in \mathbb{N}$ ($p \ge 1$), and let $F : U \to \mathbb{R}$ belong to $C^p(U, \mathbb{R})$ and satisfy $F(x_0, y_0) = 0$ and $\frac{\partial F}{\partial y}(x_0, y_0) \neq 0$. Equip $\mathbb{R}^2$ with its [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|standard Euclidean metric]] $d$ and [[Chapter 1 - The Linear Structure on R^m|Euclidean norm]] $\|\cdot\|_2$.

---
# Part 1
Because $\frac{\partial F}{\partial y}(x_0, y_0) \neq 0$, the sign constant $s := \operatorname{sgn}\!\left(\frac{\partial F}{\partial y}(x_0, y_0)\right) \in \{-1, +1\}$ is well-defined. Define $\widetilde{F} : U \to \mathbb{R}$ by $\widetilde{F}(x, y) := s F(x, y)$ for all $(x, y) \in U$. By [[Proof of Coordinate Partial-Derivative Rules for Linear Combinations, Products, and Quotients|the partial-derivative rule for scalar multiples]] (applied inductively up to order $p$), $\widetilde{F} \in C^p(U, \mathbb{R})$ satisfies $\widetilde{F}(x_0, y_0) = 0$, $\frac{\partial \widetilde{F}}{\partial y}(x_0, y_0) = \left|\frac{\partial F}{\partial y}(x_0, y_0)\right| > 0$, $\widetilde{F}(x, y) = 0 \iff F(x, y) = 0$, and $\frac{\partial \widetilde{F}}{\partial y}(x, y) \neq 0 \iff \frac{\partial F}{\partial y}(x, y) \neq 0$ for all $(x, y) \in U$, with identical quotient $-\frac{\partial_x \widetilde{F}(x, y)}{\partial_y \widetilde{F}(x, y)} = -\frac{\partial_x F(x, y)}{\partial_y F(x, y)}$ wherever $\partial_y F(x, y) \neq 0$.

Because $U$ is open in $\mathbb{R}^2$ and $(x_0, y_0) \in U$, there exists $r_0 > 0$ such that $B\bigl((x_0, y_0); r_0\bigr) \subseteq U$ by [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|the definition of open sets in $\mathbb{R}^2$]]. Since $p \ge 1$ and $\widetilde{F} \in C^p(U, \mathbb{R})$, the [[Chapter 4 - The Basic Facts of Multivariate Differentiation|definition of higher-order partial derivatives and smoothness classes $C^k(G, \mathbb{R})$]] implies that $\frac{\partial \widetilde{F}}{\partial y} \in C^{p-1}(U, \mathbb{R}) \subseteq C(U, \mathbb{R})$ is continuous at $(x_0, y_0)$. Because $\frac{\partial \widetilde{F}}{\partial y}(x_0, y_0) > 0$, [[Proof of the Local Properties of Continuous Mappings in R^m|local sign preservation for continuous mappings]] provides $r_1 > 0$ such that $\frac{\partial \widetilde{F}}{\partial y}(x, y) > 0$ for every $(x, y) \in U \cap B\bigl((x_0, y_0); r_1\bigr)$. Set $\beta := \frac{1}{2}\min(r_0, r_1) > 0$, so that the open disk $D := B\bigl((x_0, y_0); 2\beta\bigr)$ satisfies:
$$
\begin{gather}
D := B\bigl((x_0, y_0); 2\beta\bigr) \subseteq U \qquad \text{and} \qquad \frac{\partial \widetilde{F}}{\partial y}(x, y) > 0 \quad \text{for all } (x, y) \in D. \tag{1}
\end{gather}
$$

Consider the vertical section $\psi : (y_0 - 2\beta, y_0 + 2\beta) \to \mathbb{R}$ defined by $\psi(y) := \widetilde{F}(x_0, y)$. For every $y \in (y_0 - 2\beta, y_0 + 2\beta)$, $d\bigl((x_0, y), (x_0, y_0)\bigr) = |y - y_0| < 2\beta$ places $(x_0, y) \in D$, so $\psi$ possesses the finite positive derivative $\psi'(y) = \frac{\partial \widetilde{F}}{\partial y}(x_0, y) > 0$ everywhere on $(y_0 - 2\beta, y_0 + 2\beta)$ by step 1, and is [[Proof of the Equivalence of Differentiability and Derivative Existence|differentiable there]]. By [[Proof of Differential Criteria for Interval Monotonicity|the differential criterion for interval monotonicity]], $\psi$ is strictly increasing on $(y_0 - 2\beta, y_0 + 2\beta)$. Since $y_0 - \beta < y_0 < y_0 + \beta$ lie in $(y_0 - 2\beta, y_0 + 2\beta)$ and $\psi(y_0) = \widetilde{F}(x_0, y_0) = 0$, strict monotonicity yields:
$$
\begin{gather}
\widetilde{F}(x_0, y_0 - \beta) < 0 < \widetilde{F}(x_0, y_0 + \beta). \tag{2}
\end{gather}
$$

Next examine the two horizontal sections $g_\pm : (x_0 - \sqrt{3}\,\beta, x_0 + \sqrt{3}\,\beta) \to \mathbb{R}$ defined by $g_\pm(x) := \widetilde{F}(x, y_0 \pm \beta)$. For any $x \in (x_0 - \sqrt{3}\,\beta, x_0 + \sqrt{3}\,\beta)$, $d\bigl((x, y_0 \pm \beta), (x_0, y_0)\bigr) = \sqrt{(x - x_0)^2 + \beta^2} < \sqrt{3\beta^2 + \beta^2} = 2\beta$, placing $(x, y_0 \pm \beta) \in D$. Because $\widetilde{F} \in C^1(U, \mathbb{R})$, [[Proof of Continuous Partial Derivatives Imply Differentiability|continuous partial derivatives imply differentiability]], which in turn [[Proof that Differentiability Implies Continuity of a Multivariate Mapping|implies continuity]], so $\widetilde{F} \in C(U, \mathbb{R})$. By [[Proof of the Coordinatewise Characterization of Continuity in R^n|the coordinatewise characterization of continuity]] and [[Proof of the Local Properties of Continuous Mappings in R^m|the continuity of compositions]], both $g_+$ and $g_-$ are continuous at $x_0$. By [[Proof of Local Neighborhood Invariance of Sign|local neighborhood invariance of sign]] applied to $g_-$ and $g_+$ at $x_0$ with step 2, there exist $\delta_-, \delta_+ \in (0, \sqrt{3}\,\beta)$ such that $\widetilde{F}(x, y_0 - \beta) < 0$ for all $|x - x_0| < \delta_-$ and $\widetilde{F}(x, y_0 + \beta) > 0$ for all $|x - x_0| < \delta_+$. Define:
$$
\begin{gather}
\alpha := \frac{1}{2}\min(\beta, \delta_-, \delta_+) \in (0, \beta), \qquad I_x := (x_0 - \alpha, x_0 + \alpha), \qquad I_y := (y_0 - \beta, y_0 + \beta), \tag{3}
\end{gather}
$$
and set $I := I_x \times I_y$. Let $\overline{I_x} := [x_0 - \alpha, x_0 + \alpha]$ and $\overline{I_y} := [y_0 - \beta, y_0 + \beta]$. For every $(x, y) \in \overline{I_x} \times \overline{I_y}$, step 3 yields:
$$
\begin{gather}
d\bigl((x, y), (x_0, y_0)\bigr) = \sqrt{(x - x_0)^2 + (y - y_0)^2} \le \sqrt{\alpha^2 + \beta^2} < \sqrt{\beta^2 + \beta^2} = \sqrt{2}\,\beta < 2\beta, \tag{4}
\end{gather}
$$
proving that the entire closed rectangle $\overline{I_x} \times \overline{I_y}$ lies inside $D \subseteq U$. Furthermore, because $|x - x_0| \le \alpha < \min(\delta_-, \delta_+)$ for all $x \in \overline{I_x}$:
$$
\begin{gather}
\widetilde{F}(x, y_0 - \beta) < 0 < \widetilde{F}(x, y_0 + \beta) \qquad \text{for all } x \in \overline{I_x}. \tag{5}
\end{gather}
$$

---
# Part 2
Fix an arbitrary $x \in I_x$, and define $\varphi_x : (y_0 - \sqrt{3}\,\beta, y_0 + \sqrt{3}\,\beta) \to \mathbb{R}$ by $\varphi_x(y) := \widetilde{F}(x, y)$. For every $y \in (y_0 - \sqrt{3}\,\beta, y_0 + \sqrt{3}\,\beta)$, $|x - x_0| < \alpha < \beta$ ensures $d\bigl((x, y), (x_0, y_0)\bigr) < \sqrt{\beta^2 + 3\beta^2} = 2\beta$, so $(x, y) \in D$. By step 1, $\varphi_x$ [[Proof of the Equivalence of Differentiability and Derivative Existence|is differentiable]] on $(y_0 - \sqrt{3}\,\beta, y_0 + \sqrt{3}\,\beta)$ with $\varphi_x'(y) = \frac{\partial \widetilde{F}}{\partial y}(x, y) > 0$, hence [[Proof of Differential Criteria for Interval Monotonicity|strictly increasing]] on $(y_0 - \sqrt{3}\,\beta, y_0 + \sqrt{3}\,\beta)$, and [[Proof that Differentiability Implies Continuity|continuous]] on $\overline{I_y} = [y_0 - \beta, y_0 + \beta] \subset (y_0 - \sqrt{3}\,\beta, y_0 + \sqrt{3}\,\beta)$.

Because $\varphi_x(y_0 - \beta) < 0 < \varphi_x(y_0 + \beta)$ by step 5, [[Proof of the Bolzano-Cauchy Zero Theorem|the Bolzano-Cauchy Zero Theorem]] applied to $\varphi_x$ on $[y_0 - \beta, y_0 + \beta]$ produces a point $y \in (y_0 - \beta, y_0 + \beta) = I_y$ satisfying $\widetilde{F}(x, y) = \varphi_x(y) = 0$. If $y_1, y_2 \in I_y$ satisfy $\varphi_x(y_1) = \varphi_x(y_2) = 0$ with $y_1 \neq y_2$, say $y_1 < y_2$, strict monotonicity of $\varphi_x$ forces $\varphi_x(y_1) < \varphi_x(y_2)$, a contradiction. Hence for each $x \in I_x$ there exists a unique $y =: f(x) \in I_y$ such that $\widetilde{F}\bigl(x, f(x)\bigr) = 0$. Equivalently, for every $(x, y) \in I_x \times I_y$, $F(x, y) = 0 \iff y = f(x)$; evaluating at $(x_0, y_0) \in I_x \times I_y$ gives $f(x_0) = y_0$. If any function $g : I_x \to I_y$ satisfies $F\bigl(x, g(x)\bigr) = 0$ for all $x \in I_x$, uniqueness on each fiber forces $g(x) = f(x)$ for every $x \in I_x$. Moreover, since $I \subset D$ by step 4, step 1 guarantees $\frac{\partial F}{\partial y}(x, y) = s\,\frac{\partial \widetilde{F}}{\partial y}(x, y) \neq 0$ for all $(x, y) \in I$.

To establish continuity of $f$ on $I_x$, fix an arbitrary point $\bar{x} \in I_x$ and set $\bar{y} := f(\bar{x}) \in I_y$. Let $\varepsilon > 0$ be given. Define $\rho := \min\bigl(\alpha - |\bar{x} - x_0|,\, \beta - |\bar{y} - y_0|\bigr) > 0$; for any $(x, y) \in B\bigl((\bar{x}, \bar{y}); \rho\bigr)$, [[Proof of the Metric Axioms and Coordinate Equivalence of the Euclidean Distance|the Coordinate Equivalence inequality]] and triangle inequality yield $|x - x_0| \le |x - \bar{x}| + |\bar{x} - x_0| < \rho + |\bar{x} - x_0| \le \alpha$ and $|y - y_0| < \rho + |\bar{y} - y_0| \le \beta$, so $B\bigl((\bar{x}, \bar{y}); \rho\bigr) \subseteq I \subset D$. Set $\tilde{\beta} := \min(\varepsilon, \rho / 2) > 0$. Because $(\bar{x}, \bar{y}) \in I \subset D$ satisfies $\widetilde{F}(\bar{x}, \bar{y}) = 0$ and $\frac{\partial \widetilde{F}}{\partial y} > 0$ throughout $B\bigl((\bar{x}, \bar{y}); 2\tilde{\beta}\bigr) \subseteq B\bigl((\bar{x}, \bar{y}); \rho\bigr) \subseteq I$, repeating the vertical-slice monotonicity and horizontal-section sign-preservation argument from Part 1 around $(\bar{x}, \bar{y})$ yields $\tilde{\alpha} \in (0, \tilde{\beta})$ such that for all $x \in J_x := (\bar{x} - \tilde{\alpha}, \bar{x} + \tilde{\alpha})$, one has $[\bar{y} - \tilde{\beta}, \bar{y} + \tilde{\beta}] \subset I_y$, $x \in I_x$, and $\widetilde{F}(x, \bar{y} - \tilde{\beta}) < 0 < \widetilde{F}(x, \bar{y} + \tilde{\beta})$. For each $x \in J_x$, [[Proof of the Bolzano-Cauchy Zero Theorem|the Bolzano-Cauchy Zero Theorem]] applied to $y \mapsto \widetilde{F}(x, y)$ on $[\bar{y} - \tilde{\beta}, \bar{y} + \tilde{\beta}]$ yields a root $y \in (\bar{y} - \tilde{\beta}, \bar{y} + \tilde{\beta}) \subset I_y$; by fiberwise uniqueness on $I_x \times I_y$, $y = f(x)$, whence $|f(x) - f(\bar{x})| = |y - \bar{y}| < \tilde{\beta} \le \varepsilon$ whenever $|x - \bar{x}| < \tilde{\alpha}$. Thus $f \in C(I_x, \mathbb{R})$.

---
# Part 3
Fix an arbitrary $x \in I_x$, set $y := f(x) \in I_y$, and let $\Delta x \in (I_x - x) \setminus \{0\}$ be a non-zero increment so that $x + \Delta x \in I_x$. Set $\Delta y := f(x + \Delta x) - f(x)$, so that $y + \Delta y = f(x + \Delta x) \in I_y$. For every $t \in [0, 1]$, the triangle inequality gives:
$$
\begin{gather}
|(x + t\Delta x) - x_0| = \bigl|(1 - t)(x - x_0) + t(x + \Delta x - x_0)\bigr| \le (1 - t)|x - x_0| + t|x + \Delta x - x_0| < (1 - t)\alpha + t\alpha = \alpha, \tag{6}
\end{gather}
$$
and identically $|(y + t\Delta y) - y_0| < \beta$. Step 6 confirms that the closed line segment $\bigl[(x, y),\, (x + \Delta x, y + \Delta y)\bigr]$ lies entirely within the open rectangle $I = \operatorname{int}(I) \subseteq U$, proving convexity of $I$. Because $(\Delta x, \Delta y) \neq (0, 0)$ and $F \in C^1(U, \mathbb{R})$ is [[Proof of Continuous Partial Derivatives Imply Differentiability|differentiable]] and [[Proof that Differentiability Implies Continuity of a Multivariate Mapping|continuous]] everywhere on $U$, [[Proof of the Multivariate Mean-Value Theorem|the Multivariate Mean-Value Theorem]] yields a scalar $\theta = \theta(\Delta x) \in (0, 1)$ such that the intermediate point $p(\Delta x) := (x + \theta\Delta x,\, y + \theta\Delta y) \in I$ satisfies:
$$
\begin{gather}
0 = F(x + \Delta x, y + \Delta y) - F(x, y) = \frac{\partial F}{\partial x}\bigl(p(\Delta x)\bigr)\,\Delta x + \frac{\partial F}{\partial y}\bigl(p(\Delta x)\bigr)\,\Delta y. \tag{7}
\end{gather}
$$
Because $p(\Delta x) \in I$, Part 2 ensures $\frac{\partial F}{\partial y}\bigl(p(\Delta x)\bigr) \neq 0$. Dividing step 7 by $\Delta x \neq 0$ and $\frac{\partial F}{\partial y}\bigl(p(\Delta x)\bigr) \neq 0$ gives:
$$
\begin{gather}
\frac{f(x + \Delta x) - f(x)}{\Delta x} = \frac{\Delta y}{\Delta x} = -\frac{\partial_x F\bigl(p(\Delta x)\bigr)}{\partial_y F\bigl(p(\Delta x)\bigr)} = G\bigl(p(\Delta x)\bigr), \tag{8}
\end{gather}
$$
where $G : I \to \mathbb{R}$ is defined by $G(u, v) := -\frac{\partial_x F(u, v)}{\partial_y F(u, v)}$ for all $(u, v) \in I$.

Since $\partial_x F, \partial_y F \in C^{p-1}(U, \mathbb{R}) \subseteq C(U, \mathbb{R})$ and $\partial_y F \neq 0$ everywhere on $I$, [[Proof of the Local Properties of Continuous Mappings in R^m|the continuity of quotients of continuous mappings]] establishes that $G$ is continuous on $I$. Meanwhile, for every $\Delta x \in (I_x - x) \setminus \{0\}$, $\theta(\Delta x) \in (0, 1)$ implies:
$$
\begin{gather}
d\bigl(p(\Delta x), (x, y)\bigr) = \theta(\Delta x)\sqrt{(\Delta x)^2 + \bigl(f(x + \Delta x) - f(x)\bigr)^2} \le \sqrt{(\Delta x)^2 + \bigl(f(x + \Delta x) - f(x)\bigr)^2}. \tag{9}
\end{gather}
$$
Given any $\eta > 0$, continuity of $f$ at $x$ (Part 2) furnishes $\delta \in (0, \eta / \sqrt{2})$ such that $x + \Delta x \in I_x$ and $|\Delta x| < \delta$ imply $|f(x + \Delta x) - f(x)| < \eta / \sqrt{2}$, whence step 9 gives $d\bigl(p(\Delta x), (x, y)\bigr) < \eta$ with $p(\Delta x) \in I$. Thus the mapping $\Delta x \mapsto p(\Delta x)$ satisfies [[Chapter 2 - Limits and Continuity of Functions of Several Variables|the filter-base compatibility condition]] from the punctured displacement base $\mathcal{B}_{I_x - x}(0) := \{(I_x - x) \cap \mathring{B}(0; \delta) \mid \delta > 0\}$ to the neighborhood filter base $\{B_I((x, y); \eta) \mid \eta > 0\}$ at $(x, y) \in I$. By [[Proof of the Limit of a Composite Mapping over Filter Bases|the limit of a composite mapping over filter bases]] applied to step 8, we obtain:
$$
\begin{gather}
f'(x) = \lim_{\Delta x \to 0} \frac{f(x + \Delta x) - f(x)}{\Delta x} = \lim_{\Delta x \to 0} G\bigl(p(\Delta x)\bigr) = G(x, y) = -\left[\frac{\partial F}{\partial y}\bigl(x, f(x)\bigr)\right]^{-1} \frac{\partial F}{\partial x}\bigl(x, f(x)\bigr) = -\frac{\partial_x F\bigl(x, f(x)\bigr)}{\partial_y F\bigl(x, f(x)\bigr)}. \tag{10}
\end{gather}
$$
Because $\gamma_f : I_x \to I$ defined by $\gamma_f(u) := \bigl(u, f(u)\bigr)$ is [[Proof of the Coordinatewise Characterization of Continuity in R^n|continuous]], [[Proof of the Local Properties of Continuous Mappings in R^m|continuity of compositions]] shows that $f' = G \circ \gamma_f \in C(I_x, \mathbb{R})$, whence $f \in C^1(I_x, \mathbb{R})$.

---
# Part 4
If $p = 1$, Part 3 already establishes $f \in C^1(I_x, \mathbb{R}) = C^p(I_x, \mathbb{R})$. Assume henceforth that $p \ge 2$. First verify by [[Proof that Induction Works|finite induction]] on $r \in \{0, 1, \dots, p - 1\}$ that if $P, Q \in C^r(I, \mathbb{R})$ satisfy $Q(u, v) \neq 0$ everywhere on $I$, then $P / Q \in C^r(I, \mathbb{R})$. For $r = 0$, this holds by [[Proof of the Local Properties of Continuous Mappings in R^m|the continuity of quotients of continuous mappings]]. If the claim holds for $r - 1$ ($1 \le r \le p - 1$) and $P, Q \in C^r(I, \mathbb{R})$ with $Q \neq 0$ on $I$, then $P, Q \in C^1(I, \mathbb{R})$ are [[Proof of Continuous Partial Derivatives Imply Differentiability|differentiable on the open set]] $I$, so [[Proof of Coordinate Partial-Derivative Rules for Linear Combinations, Products, and Quotients|the coordinate partial-derivative quotient rule]] yields, for each coordinate $\tau \in \{x, y\}$, $\partial_\tau(P / Q) = (Q\,\partial_\tau P - P\,\partial_\tau Q) / Q^2$. Because $C^{r-1}(I, \mathbb{R})$ is closed under linear combinations and products (by finite induction on derivative order via [[Proof of Coordinate Partial-Derivative Rules for Linear Combinations, Products, and Quotients|the partial-derivative rules for linear combinations and products]] and [[Proof of the Local Properties of Continuous Mappings in R^m|the continuity of linear combinations and products]]), the numerator and non-vanishing denominator $Q^2$ lie in $C^{r-1}(I, \mathbb{R})$; the induction hypothesis places $\partial_\tau(P / Q) \in C^{r-1}(I, \mathbb{R})$ for $\tau \in \{x, y\}$, hence $P / Q \in C^r(I, \mathbb{R})$. Applying this claim at $r = p - 1$ with $P = -\partial_x F \in C^{p-1}(I, \mathbb{R})$ and $Q = \partial_y F \in C^{p-1}(I, \mathbb{R})$ places $G \in C^{p-1}(I, \mathbb{R})$.

Next prove by induction on $r \in \{0, 1, \dots, p - 1\}$ that if $H \in C^r(I, \mathbb{R})$ and $\phi \in C^r(I_x, I_y)$, then the composite function $h(x) := H\bigl(x, \phi(x)\bigr)$ belongs to $C^r(I_x, \mathbb{R})$.
- **Base Case ($r = 0$):** By [[Proof of the Coordinatewise Characterization of Continuity in R^n|the coordinatewise characterization of continuity]], $\gamma_\phi : I_x \to I$ defined by $\gamma_\phi(x) := \bigl(x, \phi(x)\bigr)$ is continuous on $I_x$, so $h = H \circ \gamma_\phi \in C(I_x, \mathbb{R})$ by [[Proof of the Local Properties of Continuous Mappings in R^m|the continuity of compositions]].
- **Inductive Step ($r - 1 \to r$, $1 \le r \le p - 1$):** Assume the composition claim holds at order $r - 1$, and let $H \in C^r(I, \mathbb{R})$ and $\phi \in C^r(I_x, I_y)$. Because $H \in C^1(I, \mathbb{R})$ and $\phi \in C^1(I_x, \mathbb{R})$, [[Proof of Continuous Partial Derivatives Imply Differentiability|continuous partial derivatives imply differentiability]] and [[Proof of the Coordinatewise Characterization of Differentiability in R^n|the coordinatewise characterization of differentiability]] ensure that $H$ is differentiable on the open set $I$ and $\gamma_\phi : I_x \to I$ is differentiable on the open interval $I_x$ with Jacobi matrix $J_{\gamma_\phi}(x) = \bigl(1,\; \phi'(x)\bigr)^{\mathrm{t}}$. Applying [[Proof of the Jacobi Matrix, Componentwise, and Differential-Invariance Chain Rule|the Jacobi matrix chain rule]] and [[Proof of the Equivalence of Differentiability and Derivative Existence|the equivalence of differentiability and derivative existence]] to $h = H \circ \gamma_\phi$ produces, for every $x \in I_x$:
  $$
  \begin{gather}
  h'(x) = \frac{\partial H}{\partial x}\bigl(x, \phi(x)\bigr) + \frac{\partial H}{\partial y}\bigl(x, \phi(x)\bigr)\,\phi'(x). \tag{11}
  \end{gather}
  $$
  Because $\partial_x H, \partial_y H \in C^{r-1}(I, \mathbb{R})$ and $\phi \in C^r(I_x, I_y) \subseteq C^{r-1}(I_x, I_y)$, the induction hypothesis places $x \mapsto \partial_x H\bigl(x, \phi(x)\bigr)$ and $x \mapsto \partial_y H\bigl(x, \phi(x)\bigr)$ in $C^{r-1}(I_x, \mathbb{R})$. Since $\phi' \in C^{r-1}(I_x, \mathbb{R})$ and $C^{r-1}(I_x, \mathbb{R})$ is closed under products and sums (inductively via [[Proof of Coordinate Partial-Derivative Rules for Linear Combinations, Products, and Quotients|the partial-derivative rules for linear combinations and products]] and [[Proof of the Local Properties of Continuous Mappings in R^m|the continuity of linear combinations and products]]), step 11 gives $h' \in C^{r-1}(I_x, \mathbb{R})$, hence $h \in C^r(I_x, \mathbb{R})$.

Finally, prove by finite induction on $k \in \{1, \dots, p\}$ that $f \in C^k(I_x, \mathbb{R})$. For $k = 1$, $f \in C^1(I_x, \mathbb{R})$ holds by Part 3. If $f \in C^k(I_x, \mathbb{R})$ for some $k \in \{1, \dots, p - 1\}$, then $G \in C^{p-1}(I, \mathbb{R}) \subseteq C^k(I, \mathbb{R})$ and $f \in C^k(I_x, I_y)$ allow applying the composition result above with $r = k$, $H = G$, and $\phi = f$ to step 10, yielding $f' = G \circ \gamma_f \in C^k(I_x, \mathbb{R})$. By definition of $C^{k+1}(I_x, \mathbb{R})$, this implies $f \in C^{k+1}(I_x, \mathbb{R})$. After $p - 1$ steps, $f \in C^p(I_x, \mathbb{R})$.
$$\textbf{Q.E.D.}$$
