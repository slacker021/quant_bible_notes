---
dg-publish: true
---
Let $m \in \mathbb{N}$, let $G \subseteq \mathbb{R}^m$ be an open subset, let $p \in \mathbb{R}$, and let $f : G \to \mathbb{R}$ be differentiable everywhere on $G$. Because $G$ is open in $\mathbb{R}^m$, every point $x \in G$ is an [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|interior point]] $x \in \operatorname{int}(G)$, so the [[Proof of Partial Derivative Representation of the Differential of a Real-Valued Function|partial derivative representation of the differential]] guarantees that all partial derivatives $\partial_i f(x) = \frac{\partial f}{\partial x^i}(x)$ ($i \in \{1, \dots, m\}$) exist at every $x \in G$ and represent $df(x)$ via $df(x)h = \sum_{i=1}^m \partial_i f(x) h^i = \partial_i f(x) h^i$.

Note also that if $f$ is globally positively homogeneous of degree $p$ on $G$ (taking $U(x_0) := G$ around each $x_0 \in G$), locally homogeneous of integer degree $p \in \mathbb{Z}$ on $G$, or locally absolutely homogeneous of degree $p$ on $G$, then restricting the scaling parameter to $\lambda > 0$ (where $|\lambda|^p = \lambda^p$) ensures that $f$ is locally positively homogeneous of degree $p$ on $G$.

---
# Part 1
### Forward Direction
Assume that statement 1 holds: $f$ is locally positively homogeneous of degree $p$ on $G$. Fix an arbitrary point $x = (x^1, \dots, x^m) \in G$. By local positive homogeneity at $x$, there exists an open neighborhood $U(x) \subseteq G$ of $x$ on which $f|_{U(x)}$ is positively homogeneous of degree $p$. Because $U(x)$ is [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|open in $\mathbb{R}^m$]], there exists a radius $r > 0$ such that $B(x; r) \subseteq U(x)$.

Define the threshold $\delta := \min\!\left(\frac{1}{2},\; \frac{r}{\|x\|_2 + 1}\right) \in \bigl(0, \frac{1}{2}\bigr]$ and the affine ray parametrization $\tilde{\gamma} : (-\delta, \delta) \to \mathbb{R}^m$ by:
$$
\begin{gather}
\tilde{\gamma}(s) := (1 + s)x = x + s x \qquad \text{for all } s \in (-\delta, \delta). \tag{1}
\end{gather}
$$
For every $s \in (-\delta, \delta)$, one has $1 + s > \frac{1}{2} > 0$ and $d\bigl(\tilde{\gamma}(s), x\bigr) = |s|\,\|x\|_2 < \frac{r\,\|x\|_2}{\|x\|_2 + 1} < r$, so $\tilde{\gamma}(s) = (1 + s)x \in B(x; r) \subseteq U(x) \subseteq G$. Because $1 + s > 0$ and both $x$ and $(1 + s)x$ lie in $U(x)$, local positive homogeneity on $U(x)$ yields:
$$
\begin{gather}
(f \circ \tilde{\gamma})(s) = f\bigl((1 + s)x\bigr) = (1 + s)^p f(x) \qquad \text{for all } s \in (-\delta, \delta). \tag{2}
\end{gather}
$$

Differentiate both sides of step 2 at $s = 0$:
- **Left-hand side:** Because $0 \in \operatorname{int}\bigl((-\delta, \delta)\bigr)$, $\tilde{\gamma}(0) = x \in \operatorname{int}(G)$, and $\tilde{\gamma}(s) - \tilde{\gamma}(0) = s x + 0$ gives $\tilde{\gamma}'(0) = x \in T_x\mathbb{R}^m$, Parts 2 and 1 of the [[Proof of Differential Representation, Trajectory Invariance, and Directional Linearity of the Vector Derivative|differential representation and trajectory invariance of the vector derivative]] show that $f \circ \tilde{\gamma}$ is differentiable at $s = 0$ with:
  $$
  \begin{gather}
  (f \circ \tilde{\gamma})'(0) = df(x)x = \sum_{i=1}^m x^i \frac{\partial f}{\partial x^i}(x) = x^i \partial_i f(x). \tag{3}
  \end{gather}
  $$
- **Right-hand side:** On $(-\delta, \delta)$, $u(s) := 1 + s \in (0, \infty)$ is differentiable at $0$ with $u(0) = 1$ and $u'(0) = 1$. By Theorem 2 of the [[Proof of the Master Catalog of Elementary Derivatives|master catalog of elementary derivatives]] (for $u \mapsto u^p$ on $(0, \infty)$), the [[Proof of The Chain Rule|chain rule]], and the [[Proof of The Leibniz Product Rule|Leibniz product rule]] (for multiplication by the constant $f(x)$), the right-hand side of step 2 is differentiable at $s = 0$ with derivative:
  $$
  \begin{gather}
  \left.\frac{d}{ds}\Bigl((1 + s)^p f(x)\Bigr)\right|_{s=0} = p(1 + 0)^{p - 1} f(x) = p\,f(x). \tag{4}
  \end{gather}
  $$
(Note that if $0 \in G$ and $x = 0$, then $(1 + s)\cdot 0 = 0$, local homogeneity gives $f(0) = f(2\cdot 0) = 2^p f(0)$, forcing $f(0) = 0$ whenever $p \neq 0$, and step 3 and step 4 both evaluate to $0 = p\,f(0)$.) Equating step 3 and step 4 establishes Euler's homogeneous function identity at $x$:
$$
\begin{gather}
\sum_{i=1}^m x^i \frac{\partial f}{\partial x^i}(x) = x^i \partial_i f(x) = p\,f(x). \tag{5}
\end{gather}
$$
Since $x \in G$ was arbitrary, step 5 holds across all of $G$, proving statement 2.

### Backward Direction
Conversely, assume that statement 2 holds: Euler's identity (step 5) is satisfied at every $x \in G$. Fix an arbitrary point $x_0 \in G$. Because $G$ is open in $\mathbb{R}^m$, there exists $r > 0$ such that the open ball $U(x_0) := B(x_0; r)$ satisfies $B(x_0; r) \subseteq G$. Moreover, $B(x_0; r)$ is convex: for any $u, v \in B(x_0; r)$ and $s \in [0, 1]$, the triangle inequality yields
$$
\begin{gather}
\|(1 - s)u + s v - x_0\|_2 = \bigl\|(1 - s)(u - x_0) + s(v - x_0)\bigr\|_2 \le (1 - s)\|u - x_0\|_2 + s\|v - x_0\|_2 < (1 - s)r + s r = r, \tag{6}
\end{gather}
$$
so $(1 - s)u + s v \in B(x_0; r)$.

Let $x \in B(x_0; r)$ and $\lambda > 0$ satisfy $\lambda x \in B(x_0; r)$. Consider three exhaustive cases:
- **Case 1 ($\lambda = 1$):** Immediately $f(1 \cdot x) = f(x) = 1^p f(x)$.
- **Case 2 ($x = 0$):** Because $0 = x \in B(x_0; r) \subseteq G$, evaluating step 5 at $x = 0$ gives $0 = p\,f(0)$. If $p \neq 0$, this forces $f(0) = 0$, whence $f(\lambda \cdot 0) = f(0) = 0 = \lambda^p f(0)$; if $p = 0$, then $\lambda^0 = 1$, whence $f(\lambda \cdot 0) = f(0) = \lambda^0 f(0)$.
- **Case 3 ($x \neq 0$ and $\lambda \neq 1$):** Define $S := \{t \in (0, \infty) \mid t x \in B(x_0; r)\}$, which contains both $1$ and $\lambda$. Set $a_0 := \min(1, \lambda) > 0$ and $b_0 := \max(1, \lambda) > a_0$. For any $t \in [a_0, b_0]$, writing $t = (1 - s) \cdot 1 + s \cdot \lambda$ with $s := \frac{t - 1}{\lambda - 1} \in [0, 1]$ and applying convexity of $B(x_0; r)$ (step 6) places $t x \in B(x_0; r)$, so $[a_0, b_0] \subseteq S$. Because $B(x_0; r)$ is [[Proof of the Topological Classification of Euclidean Balls, Exteriors, and Spheres|open]] and $t \mapsto t x$ is continuous on $(0, \infty)$, there exists $\eta \in (0, a_0)$ such that $(a_0 - \eta, a_0 + \eta) \subseteq S$ and $(b_0 - \eta, b_0 + \eta) \subseteq S$. Setting $a := a_0 - \eta > 0$ and $b := b_0 + \eta > a$, every $t \in (a, b)$ lies in $(a_0 - \eta, a_0 + \eta) \cup [a_0, b_0] \cup (b_0 - \eta, b_0 + \eta) \subseteq S$, so $(a, b) \subseteq (0, \infty)$ is an open interval containing both $1$ and $\lambda$ with $t x \in B(x_0; r) \subseteq G$ for all $t \in (a, b)$.

  Define $\varphi : (a, b) \to \mathbb{R}$ by $\varphi(t) := t^{-p} f(t x)$. Fix an arbitrary $t_0 \in (a, b)$. On $(a - t_0, b - t_0)$ (an open interval containing $0$), set $\gamma_{t_0}(s) := (t_0 + s)x = t_0 x + s x$. Then $\gamma_{t_0}(0) = t_0 x \in \operatorname{int}(G)$ and $\gamma_{t_0}'(0) = x$, so Parts 2 and 1 of the [[Proof of Differential Representation, Trajectory Invariance, and Directional Linearity of the Vector Derivative|differential representation and trajectory invariance of the vector derivative]] show that $t \mapsto f(t x)$ is differentiable at $t_0$ with derivative $\sum_{i=1}^m x^i \partial_i f(t_0 x)$. By Theorem 2 of the [[Proof of the Master Catalog of Elementary Derivatives|master catalog of elementary derivatives]], $t \mapsto t^{-p}$ is differentiable at $t_0 \in (0, \infty)$ with derivative $-p t_0^{-p - 1}$. Applying the [[Proof of The Leibniz Product Rule|Leibniz product rule]] to $\varphi(t) = t^{-p} f(t x)$ at $t_0$ and substituting Euler's identity (step 5) at $t_0 x \in G$ gives:
  $$
  \begin{align}
  \varphi'(t_0) &= -p t_0^{-p - 1} f(t_0 x) + t_0^{-p} \sum_{i=1}^m x^i \frac{\partial f}{\partial x^i}(t_0 x) \nonumber \\[2mm]
  &= t_0^{-p - 1}\left(\sum_{i=1}^m (t_0 x^i)\frac{\partial f}{\partial x^i}(t_0 x) - p\,f(t_0 x)\right) = t_0^{-p - 1} \cdot 0 = 0. \tag{7}
  \end{align}
  $$
  Because $t_0 \in (a, b)$ was arbitrary, step 7 shows $\varphi' \equiv 0$ on the connected open interval $(a, b)$. By the [[Proof of the Characterization of Constant Functions|characterization of constant functions]], $\varphi$ is identically constant on $(a, b)$. Since both $1$ and $\lambda$ belong to $(a, b)$, $\varphi(\lambda) = \varphi(1)$ yields:
  $$
  \begin{gather}
  \lambda^{-p} f(\lambda x) = 1^{-p} f(x) = f(x) \implies f(\lambda x) = \lambda^p f(x). \tag{8}
  \end{gather}
  $$

Combining Cases 1–3 proves that $f|_{B(x_0; r)}$ is positively homogeneous of degree $p$. Because $x_0 \in G$ was arbitrary, $f$ is locally positively homogeneous of degree $p$ on $G$, establishing statement 1. (Note that this converse yields *local positive homogeneity* with $\lambda > 0$ and does not force invariance under negative scalars $\lambda < 0$ when $0 \in G$.)

---
# Part 2
Finally, suppose $G$ is convex and Euler's identity (step 5) holds on $G$. If $G = \emptyset$, global positive homogeneity on $G$ holds vacuously. If $G \neq \emptyset$, the Backward Direction of Part 1 guarantees that $f$ is locally positively homogeneous of degree $p$ on the non-empty convex open set $G$. Applying Part 1 of the [[Proof of Global Homogeneity from Local Homogeneity on Convex Domains|global homogeneity from local homogeneity on convex domains]] theorem directly establishes that $f$ is globally positively homogeneous of degree $p$ on $G$.
$$\textbf{Q.E.D.}$$