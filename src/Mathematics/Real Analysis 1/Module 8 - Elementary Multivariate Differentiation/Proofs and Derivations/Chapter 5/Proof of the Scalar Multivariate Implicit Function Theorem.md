---
dg-publish: true
---
Let $m, p \in \mathbb{N}$ ($p \ge 1$), let $U \subseteq \mathbb{R}^{m+1}$ be an open neighborhood of $(x_0, y_0) = (x_0^1, \dots, x_0^m, y_0) \in \mathbb{R}^m \times \mathbb{R}$, and let $F : U \to \mathbb{R}$ belong to $C^p(U, \mathbb{R})$ and satisfy $F(x_0, y_0) = 0$ and $\frac{\partial F}{\partial y}(x_0, y_0) \neq 0$. Equip $\mathbb{R}^m$ and $\mathbb{R}^{m+1}$ with their [[Chapter 1 - The Linear Structure on R^m|standard Euclidean norms]] $\|\cdot\|_2$ and [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|metrics]] $d_{\mathbb{R}^m}$ and $d_{\mathbb{R}^{m+1}}$.

---
# Part 1
Set $s := \operatorname{sgn}\!\left(\frac{\partial F}{\partial y}(x_0, y_0)\right) \in \{-1, +1\}$ and define $\widetilde{F} : U \to \mathbb{R}$ by $\widetilde{F}(x, y) := s F(x, y)$. By [[Proof of Coordinate Partial-Derivative Rules for Linear Combinations, Products, and Quotients|the linearity rule for partial derivatives]] (applied inductively up to order $p$), $\widetilde{F} \in C^p(U, \mathbb{R})$ satisfies $\widetilde{F}(x_0, y_0) = 0$, $\frac{\partial \widetilde{F}}{\partial y}(x_0, y_0) = \left|\frac{\partial F}{\partial y}(x_0, y_0)\right| > 0$, $\widetilde{F}(x, y) = 0 \iff F(x, y) = 0$, $\frac{\partial \widetilde{F}}{\partial y}(x, y) \neq 0 \iff \frac{\partial F}{\partial y}(x, y) \neq 0$, and $-\frac{\partial_{x^i}\widetilde{F}(x, y)}{\partial_y \widetilde{F}(x, y)} = -\frac{\partial_{x^i} F(x, y)}{\partial_y F(x, y)}$ wherever $\partial_y F(x, y) \neq 0$.

Because $U$ is [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|open in $\mathbb{R}^{m+1}$]] and $(x_0, y_0) \in U$, there exists $r_0 > 0$ such that $B_{\mathbb{R}^{m+1}}\bigl((x_0, y_0); r_0\bigr) \subseteq U$. Because $\frac{\partial \widetilde{F}}{\partial y} \in C^{p-1}(U, \mathbb{R}) \subseteq C(U, \mathbb{R})$ is continuous at $(x_0, y_0)$ with $\frac{\partial \widetilde{F}}{\partial y}(x_0, y_0) > 0$, [[Proof of the Local Properties of Continuous Mappings in R^m|local sign preservation for continuous mappings]] furnishes $r_1 > 0$ such that $\frac{\partial \widetilde{F}}{\partial y}(x, y) > 0$ for all $(x, y) \in U \cap B_{\mathbb{R}^{m+1}}\bigl((x_0, y_0); r_1\bigr)$. Setting $\beta := \frac{1}{2}\min(r_0, r_1) > 0$, the open ball $D := B_{\mathbb{R}^{m+1}}\bigl((x_0, y_0); 2\beta\bigr)$ satisfies:
$$
\begin{gather}
D := B_{\mathbb{R}^{m+1}}\bigl((x_0, y_0); 2\beta\bigr) \subseteq U \qquad \text{and} \qquad \frac{\partial \widetilde{F}}{\partial y}(x, y) > 0 \quad \text{for all } (x, y) \in D. \tag{1}
\end{gather}
$$

On the open interval $(y_0 - 2\beta, y_0 + 2\beta)$, the vertical fiber $\psi(y) := \widetilde{F}(x_0, y)$ satisfies $(x_0, y) \in D$ and possesses the positive derivative $\psi'(y) = \frac{\partial \widetilde{F}}{\partial y}(x_0, y) > 0$ by step 1. By [[Proof of the Equivalence of Differentiability and Derivative Existence|the equivalence of differentiability and derivative existence]] and [[Proof of Differential Criteria for Interval Monotonicity|the differential criterion for interval monotonicity]], $\psi$ is strictly increasing on $(y_0 - 2\beta, y_0 + 2\beta)$. Because $\psi(y_0) = \widetilde{F}(x_0, y_0) = 0$ and $y_0 - \beta < y_0 < y_0 + \beta$, one obtains:
$$
\begin{gather}
\widetilde{F}(x_0, y_0 - \beta) < 0 < \widetilde{F}(x_0, y_0 + \beta). \tag{2}
\end{gather}
$$

Consider the sections $g_\pm : B_{\mathbb{R}^m}(x_0; \sqrt{3}\,\beta) \to \mathbb{R}$ defined by $g_\pm(x) := \widetilde{F}(x, y_0 \pm \beta)$. For any $x \in B_{\mathbb{R}^m}(x_0; \sqrt{3}\,\beta)$, $d_{\mathbb{R}^{m+1}}\bigl((x, y_0 \pm \beta), (x_0, y_0)\bigr) = \sqrt{\|x - x_0\|_2^2 + \beta^2} < \sqrt{3\beta^2 + \beta^2} = 2\beta$ places $(x, y_0 \pm \beta) \in D$. Because $\widetilde{F} \in C^1(U, \mathbb{R})$ is [[Proof of Continuous Partial Derivatives Imply Differentiability|differentiable]] and hence [[Proof that Differentiability Implies Continuity of a Multivariate Mapping|continuous]] on $U$, [[Proof of the Coordinatewise Characterization of Continuity in R^n|the coordinatewise characterization of continuity]] and [[Proof of the Local Properties of Continuous Mappings in R^m|continuity of compositions]] imply that $g_+$ and $g_-$ are continuous at $x_0$. By step 2 and [[Proof of the Local Properties of Continuous Mappings in R^m|local sign preservation]], there exist $\delta_-, \delta_+ \in (0, \sqrt{3}\,\beta)$ such that $g_-(x) < 0$ for all $x \in B_{\mathbb{R}^m}(x_0; \delta_-)$ and $g_+(x) > 0$ for all $x \in B_{\mathbb{R}^m}(x_0; \delta_+)$. Choose positive half-widths $\alpha_1, \dots, \alpha_m$ by:
$$
\begin{gather}
\alpha_i := \frac{\min(\beta, \delta_-, \delta_+)}{2\sqrt{m}} > 0 \quad \bigl(i \in \{1, \dots, m\}\bigr), \qquad I_x^m := \prod_{i=1}^m (x_0^i - \alpha_i, x_0^i + \alpha_i), \qquad I_y^1 := (y_0 - \beta, y_0 + \beta), \tag{3}
\end{gather}
$$
and set $I := I_x^m \times I_y^1$. Let $\overline{I_x^m} := \prod_{i=1}^m [x_0^i - \alpha_i, x_0^i + \alpha_i]$ and $\overline{I_y^1} := [y_0 - \beta, y_0 + \beta]$. For every $x \in \overline{I_x^m}$ and $y \in \overline{I_y^1}$, step 3 gives:
$$
\begin{gather}
\|x - x_0\|_2 = \sqrt{\sum_{i=1}^m (x^i - x_0^i)^2} \le \sqrt{m \cdot \frac{\min(\beta, \delta_-, \delta_+)^2}{4m}} = \frac{1}{2}\min(\beta, \delta_-, \delta_+) < \min(\beta, \delta_-, \delta_+), \tag{4}
\end{gather}
$$
and consequently:
$$
\begin{gather}
d_{\mathbb{R}^{m+1}}\bigl((x, y), (x_0, y_0)\bigr) = \sqrt{\|x - x_0\|_2^2 + (y - y_0)^2} < \sqrt{\beta^2 + \beta^2} = \sqrt{2}\,\beta < 2\beta. \tag{5}
\end{gather}
$$
Step 5 establishes that $\overline{I_x^m} \times \overline{I_y^1} \subset D \subseteq U$, while step 4 places every $x \in \overline{I_x^m}$ inside $B_{\mathbb{R}^m}(x_0; \delta_-) \cap B_{\mathbb{R}^m}(x_0; \delta_+)$, yielding:
$$
\begin{gather}
\widetilde{F}(x, y_0 - \beta) < 0 < \widetilde{F}(x, y_0 + \beta) \qquad \text{for all } x \in \overline{I_x^m}. \tag{6}
\end{gather}
$$

---
# Part 2
Fix an arbitrary $x \in I_x^m$, and define $\varphi_x : (y_0 - \sqrt{3}\,\beta, y_0 + \sqrt{3}\,\beta) \to \mathbb{R}$ by $\varphi_x(y) := \widetilde{F}(x, y)$. For every $y \in (y_0 - \sqrt{3}\,\beta, y_0 + \sqrt{3}\,\beta)$, step 4 ensures $\|x - x_0\|_2 < \beta$, so $d_{\mathbb{R}^{m+1}}\bigl((x, y), (x_0, y_0)\bigr) < \sqrt{\beta^2 + 3\beta^2} = 2\beta$ and $(x, y) \in D$. By step 1, [[Proof of the Equivalence of Differentiability and Derivative Existence|the equivalence of differentiability and derivative existence]], [[Proof that Differentiability Implies Continuity|continuity of differentiable functions]], and [[Proof of Differential Criteria for Interval Monotonicity|the differential criterion for interval monotonicity]], $\varphi_x$ is continuous on $\overline{I_y^1} = [y_0 - \beta, y_0 + \beta]$ and strictly increasing on $(y_0 - \sqrt{3}\,\beta, y_0 + \sqrt{3}\,\beta)$.

Combining step 6 with [[Proof of the Bolzano-Cauchy Zero Theorem|the Bolzano-Cauchy zero theorem]] on $[y_0 - \beta, y_0 + \beta]$ produces a root $y \in (y_0 - \beta, y_0 + \beta) = I_y^1$ satisfying $\widetilde{F}(x, y) = 0$, and strict monotonicity of $\varphi_x$ rules out any second root in $I_y^1$. Defining $f(x) \in I_y^1$ as this unique root yields $f : I_x^m \to I_y^1$ satisfying $F(x, y) = 0 \iff y = f(x)$ for every $(x, y) \in I_x^m \times I_y^1$ (in particular, $f(x_0) = y_0$). Any mapping $g : I_x^m \to I_y^1$ solving $F\bigl(x, g(x)\bigr) = 0$ on $I_x^m$ must agree pointwise with $f$ by fiberwise uniqueness. Moreover, $I \subset D$ and step 1 give $\frac{\partial F}{\partial y}(x, y) = s\,\frac{\partial \widetilde{F}}{\partial y}(x, y) \neq 0$ for all $(x, y) \in I_x^m \times I_y^1$.

To establish continuity of $f$ on $I_x^m$, fix $\bar{x} \in I_x^m$, set $\bar{y} := f(\bar{x}) \in I_y^1$, and let $\varepsilon > 0$ be given. Define $\rho := \min\bigl(\min_{1 \le i \le m}(\alpha_i - |\bar{x}^i - x_0^i|),\, \beta - |\bar{y} - y_0|\bigr) > 0$. By [[Proof of the Metric Axioms and Coordinate Equivalence of the Euclidean Distance|coordinate equivalence of the Euclidean distance]] and the triangle inequality, any $(x, y) \in B_{\mathbb{R}^{m+1}}\bigl((\bar{x}, \bar{y}); \rho\bigr)$ satisfies $|x^i - x_0^i| < \rho + |\bar{x}^i - x_0^i| \le \alpha_i$ ($i = 1, \dots, m$) and $|y - y_0| < \rho + |\bar{y} - y_0| \le \beta$, so $B_{\mathbb{R}^{m+1}}\bigl((\bar{x}, \bar{y}); \rho\bigr) \subseteq I \subset D$. Set $\tilde{\beta} := \min(\varepsilon, \rho / 2) > 0$. Because $(\bar{x}, \bar{y}) \in I \subset D$ satisfies $\widetilde{F}(\bar{x}, \bar{y}) = 0$ and $\frac{\partial \widetilde{F}}{\partial y} > 0$ on $B_{\mathbb{R}^{m+1}}\bigl((\bar{x}, \bar{y}); 2\tilde{\beta}\bigr) \subseteq I$, repeating the vertical-slice monotonicity and horizontal-section sign-preservation argument from Part 1 around $(\bar{x}, \bar{y})$ provides $\delta \in (0, \tilde{\beta})$ such that for every $x \in B_{\mathbb{R}^m}(\bar{x}; \delta)$, one has $x \in I_x^m$, $[\bar{y} - \tilde{\beta}, \bar{y} + \tilde{\beta}] \subset I_y^1$, and $\widetilde{F}(x, \bar{y} - \tilde{\beta}) < 0 < \widetilde{F}(x, \bar{y} + \tilde{\beta})$. For each $x \in B_{\mathbb{R}^m}(\bar{x}; \delta)$, [[Proof of the Bolzano-Cauchy Zero Theorem|the Bolzano-Cauchy zero theorem]] yields a root of $y \mapsto \widetilde{F}(x, y)$ in $(\bar{y} - \tilde{\beta}, \bar{y} + \tilde{\beta}) \subset I_y^1$, which by uniqueness in $I_y^1$ must equal $f(x)$; hence $|f(x) - f(\bar{x})| < \tilde{\beta} \le \varepsilon$. Therefore $f \in C(I_x^m, \mathbb{R})$.

---
# Part 3
Fix an arbitrary point $x = (x^1, \dots, x^m) \in I_x^m$ and a coordinate index $i \in \{1, \dots, m\}$. Define the two-dimensional open rectangle $J_i := (x_0^i - \alpha_i, x_0^i + \alpha_i) \times I_y^1 \subset \mathbb{R}^2$ and the coordinate-slice injection $\iota_{x, i} : J_i \to I \subseteq U$ by:
$$
\begin{gather}
\iota_{x, i}(t, y) := (x^1, \dots, x^{i-1}, t, x^{i+1}, \dots, x^m, y) \qquad \bigl((t, y) \in J_i\bigr). \tag{7}
\end{gather}
$$
Define $\Phi_{x, i} : J_i \to \mathbb{R}$ by $\Phi_{x, i}(t, y) := F\bigl(\iota_{x, i}(t, y)\bigr)$. Directly from [[Chapter 2 - The Differential of a Function of Several Variables|the coordinate-axis difference quotient defining partial derivatives]] and [[Proof of the Coordinatewise Characterization of Continuity in R^n|continuity of $\iota_{x, i}$]], an induction on partial-derivative order up to $p$ shows that $\frac{\partial \Phi_{x, i}}{\partial t} = \frac{\partial F}{\partial x^i} \circ \iota_{x, i}$, $\frac{\partial \Phi_{x, i}}{\partial y} = \frac{\partial F}{\partial y} \circ \iota_{x, i}$, and every partial derivative of $\Phi_{x, i}$ of order at most $p$ is the composition of a corresponding partial derivative of $F$ with $\iota_{x, i}$, hence continuous on $J_i$ by [[Proof of the Local Properties of Continuous Mappings in R^m|continuity of compositions]]. Thus $\Phi_{x, i} \in C^p(J_i, \mathbb{R})$.

At the point $\bigl(x^i, f(x)\bigr) \in J_i$, one has $\Phi_{x, i}\bigl(x^i, f(x)\bigr) = F\bigl(x, f(x)\bigr) = 0$ and $\frac{\partial \Phi_{x, i}}{\partial y}\bigl(x^i, f(x)\bigr) = \frac{\partial F}{\partial y}\bigl(x, f(x)\bigr) \neq 0$ by Part 2. Applying [[Proof of the Elementary Implicit Function Theorem in Two Variables|the elementary implicit function theorem in two variables]] to $\Phi_{x, i}$ at $\bigl(x^i, f(x)\bigr)$ produces an open rectangle $\widetilde{I}_t \times \widetilde{I}_y \subseteq J_i$ containing $\bigl(x^i, f(x)\bigr)$ and a $C^p$-function $g : \widetilde{I}_t \to \widetilde{I}_y$ satisfying $\Phi_{x, i}(t, y) = 0 \iff y = g(t)$ on $\widetilde{I}_t \times \widetilde{I}_y$, with derivative:
$$
\begin{gather}
g'(x^i) = -\left[\frac{\partial \Phi_{x, i}}{\partial y}\bigl(x^i, f(x)\bigr)\right]^{-1} \frac{\partial \Phi_{x, i}}{\partial t}\bigl(x^i, f(x)\bigr) = -\left[\frac{\partial F}{\partial y}\bigl(x, f(x)\bigr)\right]^{-1} \frac{\partial F}{\partial x^i}\bigl(x, f(x)\bigr). \tag{8}
\end{gather}
$$
For every $t \in \widetilde{I}_t$, one has $\bigl(x^1, \dots, x^{i-1}, t, x^{i+1}, \dots, x^m,\, g(t)\bigr) \in I_x^m \times I_y^1$ and $F\bigl(x^1, \dots, x^{i-1}, t, x^{i+1}, \dots, x^m,\, g(t)\bigr) = \Phi_{x, i}\bigl(t, g(t)\bigr) = 0$. By uniqueness of the implicit solution on $I_x^m \times I_y^1$ (Part 2), $g(t) = f(x^1, \dots, x^{i-1}, t, x^{i+1}, \dots, x^m)$ for all $t \in \widetilde{I}_t$. Because $\widetilde{I}_t$ is an open interval containing $x^i$, it follows that the $i$-th partial derivative $\frac{\partial f}{\partial x^i}(x)$ exists and equals $g'(x^i)$ in step 8:
$$
\begin{gather}
\frac{\partial f}{\partial x^i}(x) = -\left[\frac{\partial F}{\partial y}\bigl(x, f(x)\bigr)\right]^{-1} \frac{\partial F}{\partial x^i}\bigl(x, f(x)\bigr) = -\frac{\partial_{x^i} F\bigl(x, f(x)\bigr)}{\partial_y F\bigl(x, f(x)\bigr)} \qquad \bigl(x \in I_x^m,\; i \in \{1, \dots, m\}\bigr). \tag{9}
\end{gather}
$$

Because $\partial_{x^i} F, \partial_y F \in C^{p-1}(U, \mathbb{R}) \subseteq C(U, \mathbb{R})$ with $\partial_y F \neq 0$ on $I$, and because $\gamma_f : I_x^m \to I$ defined by $\gamma_f(x) := \bigl(x, f(x)\bigr)$ is [[Proof of the Coordinatewise Characterization of Continuity in R^n|continuous]], [[Proof of the Local Properties of Continuous Mappings in R^m|the composition and quotient rules for continuous mappings]] show that $\frac{\partial f}{\partial x^i} \in C(I_x^m, \mathbb{R})$ for every $i \in \{1, \dots, m\}$. Because its partial derivatives are continuous, $f$ is [[Proof of Continuous Partial Derivatives Imply Differentiability|differentiable]] everywhere on the open box $I_x^m$, so $f \in C^1(I_x^m, \mathbb{R})$. Applying [[Proof of Partial Derivative Representation of the Differential of a Real-Valued Function|the partial-derivative representation of the differential]] to step 9 gives, for every $h = (h^1, \dots, h^m) \in T_x\mathbb{R}^m$:
$$
\begin{gather}
df(x)h = \sum_{i=1}^m \frac{\partial f}{\partial x^i}(x)\,h^i = -\left[\frac{\partial F}{\partial y}\bigl(x, f(x)\bigr)\right]^{-1} \sum_{i=1}^m \frac{\partial F}{\partial x^i}\bigl(x, f(x)\bigr)\,h^i = -\left[\frac{\partial F}{\partial y}\bigl(x, f(x)\bigr)\right]^{-1} F'_x\bigl(x, f(x)\bigr)h, \tag{10}
\end{gather}
$$
and [[Proof of Cartesian Representation and Extremal Ascent Property of the Gradient|the Cartesian representation of the gradient]] (with the standard basis of $\mathbb{R}^m$) yields:
$$
\begin{gather}
\nabla f(x) = \left(\frac{\partial f}{\partial x^1}(x), \dots, \frac{\partial f}{\partial x^m}(x)\right) = -\frac{1}{\partial_y F\bigl(x, f(x)\bigr)}\left(\frac{\partial F}{\partial x^1}\bigl(x, f(x)\bigr), \dots, \frac{\partial F}{\partial x^m}\bigl(x, f(x)\bigr)\right) = -\frac{1}{\partial_y F\bigl(x, f(x)\bigr)}\,\nabla_x F\bigl(x, f(x)\bigr). \tag{11}
\end{gather}
$$

---
# Part 4
If $p = 1$, Part 3 already provides $f \in C^1(I_x^m, \mathbb{R}) = C^p(I_x^m, \mathbb{R})$ and $\frac{\partial f}{\partial x^i} \in C^0(I_x^m, \mathbb{R}) = C^{p-1}(I_x^m, \mathbb{R})$. Assume henceforth that $p \ge 2$. For each $i \in \{1, \dots, m\}$, define $G_i : I \to \mathbb{R}$ by $G_i(x, y) := -\frac{\partial_{x^i} F(x, y)}{\partial_y F(x, y)}$. By [[Proof that Induction Works|finite induction]] on $r \in \{0, 1, \dots, p - 1\}$ using [[Proof of the Local Properties of Continuous Mappings in R^m|algebraic closure of continuous mappings]] (for $r = 0$) and [[Proof of Coordinate Partial-Derivative Rules for Linear Combinations, Products, and Quotients|the partial-derivative rules for linear combinations, products, and quotients]] together with [[Proof of Continuous Partial Derivatives Imply Differentiability|continuity of partial derivatives implying differentiability]] (for $r - 1 \to r$), the class $C^r(I, \mathbb{R})$ is closed under linear combinations, products, and quotients with non-vanishing denominators on $I$ (and similarly $C^r(I_x^m, \mathbb{R})$ is closed under linear combinations and products). Because $\partial_{x^i} F, \partial_y F \in C^{p-1}(I, \mathbb{R})$ and $\partial_y F \neq 0$ on $I$, each $G_i$ belongs to $C^{p-1}(I, \mathbb{R})$.

Prove next by induction on $r \in \{0, 1, \dots, p - 1\}$ that if $H \in C^r(I, \mathbb{R})$ and $\phi \in C^r(I_x^m, I_y^1)$, then $h(x) := H\bigl(x, \phi(x)\bigr)$ belongs to $C^r(I_x^m, \mathbb{R})$.
- **Base Case ($r = 0$):** By [[Proof of the Coordinatewise Characterization of Continuity in R^n|the coordinatewise characterization of continuity]] and [[Proof of the Local Properties of Continuous Mappings in R^m|continuity of compositions]], $\gamma_\phi : I_x^m \to I$, $\gamma_\phi(x) := \bigl(x, \phi(x)\bigr)$, and hence $h = H \circ \gamma_\phi$, are continuous on $I_x^m$.
- **Inductive Step ($r - 1 \to r$, $1 \le r \le p - 1$):** Assume the claim holds at order $r - 1$, and let $H \in C^r(I, \mathbb{R})$ and $\phi \in C^r(I_x^m, I_y^1)$. Because $H \in C^1(I, \mathbb{R})$ and $\phi \in C^1(I_x^m, \mathbb{R})$, [[Proof of Continuous Partial Derivatives Imply Differentiability|continuity of partial derivatives]] and [[Proof of the Coordinatewise Characterization of Differentiability in R^n|the coordinatewise characterization of differentiability]] establish that $H$ is differentiable on the open box $I$ and $\gamma_\phi$ is differentiable on the open box $I_x^m$ with $\frac{\partial \gamma_\phi^s}{\partial x^j} = \delta^s_j$ ($1 \le s \le m$) and $\frac{\partial \gamma_\phi^{m+1}}{\partial x^j} = \frac{\partial \phi}{\partial x^j}$ for every $j \in \{1, \dots, m\}$. Applying [[Proof of the Jacobi Matrix, Componentwise, and Differential-Invariance Chain Rule|the componentwise chain rule]] to $h = H \circ \gamma_\phi$ gives, for every $j \in \{1, \dots, m\}$ and every $x \in I_x^m$:
  $$
  \begin{gather}
  \frac{\partial h}{\partial x^j}(x) = \frac{\partial H}{\partial x^j}\bigl(x, \phi(x)\bigr) + \frac{\partial H}{\partial y}\bigl(x, \phi(x)\bigr)\,\frac{\partial \phi}{\partial x^j}(x). \tag{12}
  \end{gather}
  $$
  Because $\partial_{x^j} H, \partial_y H \in C^{r-1}(I, \mathbb{R})$ and $\phi \in C^{r-1}(I_x^m, I_y^1)$, the induction hypothesis places $x \mapsto \partial_{x^j} H\bigl(x, \phi(x)\bigr)$ and $x \mapsto \partial_y H\bigl(x, \phi(x)\bigr)$ in $C^{r-1}(I_x^m, \mathbb{R})$. Since $\partial_{x^j} \phi \in C^{r-1}(I_x^m, \mathbb{R})$ and $C^{r-1}(I_x^m, \mathbb{R})$ is closed under sums and products, step 12 gives $\frac{\partial h}{\partial x^j} \in C^{r-1}(I_x^m, \mathbb{R})$ for every $j \in \{1, \dots, m\}$, whence $h \in C^r(I_x^m, \mathbb{R})$.

Now prove by finite induction on $k \in \{1, \dots, p\}$ that $f \in C^k(I_x^m, \mathbb{R})$. The base case $k = 1$ holds by Part 3. If $f \in C^k(I_x^m, \mathbb{R})$ for some $k \in \{1, \dots, p - 1\}$, then $G_i \in C^{p-1}(I, \mathbb{R}) \subseteq C^k(I, \mathbb{R})$ and $f \in C^k(I_x^m, I_y^1)$ allow applying the composition result above with $r = k$, $H = G_i$, and $\phi = f$ to step 9, placing $\frac{\partial f}{\partial x^i} = G_i \circ \gamma_f \in C^k(I_x^m, \mathbb{R})$ for every $i \in \{1, \dots, m\}$, whence $f \in C^{k+1}(I_x^m, \mathbb{R})$. After $p - 1$ steps, $f \in C^p(I_x^m, \mathbb{R})$ and $\frac{\partial f}{\partial x^i} \in C^{p-1}(I_x^m, \mathbb{R})$ for every $i \in \{1, \dots, m\}$, completing the proof together with steps 10 and 11.
$$\textbf{Q.E.D.}$$
