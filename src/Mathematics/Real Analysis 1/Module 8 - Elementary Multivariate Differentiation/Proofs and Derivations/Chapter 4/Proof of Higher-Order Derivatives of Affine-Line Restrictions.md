---
dg-publish: true
---
Let $m, k \in \mathbb{N}$, let $G \subseteq \mathbb{R}^m$ be an open set, let $f \in C^k(G, \mathbb{R})$, and let $x \in G$ and $h = (h^1, \dots, h^m) \in \mathbb{R}^m$ satisfy $[x, x + h] := \{x + t h \mid t \in [0, 1]\} \subseteq G$. Equip $\mathbb{R}^m$ with the [[Chapter 1 - The Linear Structure on R^m|Euclidean norm]] $\|\cdot\|_2$ and [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|distance]] $d$.

---
# Part 1
Set $K := [x, x + h] \subseteq G$. Since $x = x + 0 \cdot h \in K$, $K$ is non-empty. Every point $y = x + t h \in K$ ($t \in [0, 1]$) satisfies $d(0, y) = \|x + t h\|_2 \le \|x\|_2 + t\|h\|_2 \le \|x\|_2 + \|h\|_2$, so $K$ is [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|bounded in $\mathbb{R}^m$]]. To verify that $K$ is closed in $\mathbb{R}^m$, let $y_* \in K'$ be any limit point of $K$. By the [[Proof of the Sequential Characterization of Limits in R^m|sequential characterization of limits in $\mathbb{R}^m$]] (applied to the identity map on $K$ at $y_*$), there exists a sequence $\{y_j\}_{j=1}^\infty \subset K$ with $\lim_{j \to \infty} y_j = y_*$. Write $y_j = x + t_j h$ with $t_j \in [0, 1]$ for each $j \in \mathbb{N}$. By the [[Proof of the Bolzano-Weierstrass Principle|Bolzano–Weierstrass principle]], the bounded sequence $\{t_j\}_{j=1}^\infty \subset [0, 1]$ possesses a convergent subsequence $\{t_{j_\ell}\}_{\ell=1}^\infty$ converging to some $t_* \in \mathbb{R}$, and [[Proof of Passage to Limit and Inequalities|passage to the limit in inequalities]] preserves $0 \le t_{j_\ell} \le 1$ in the limit, forcing $t_* \in [0, 1]$. Since $t \mapsto x + t h$ is continuous on $\mathbb{R}$ by the [[Proof of the Coordinatewise Characterization of Continuity in R^n|coordinatewise characterization of continuity]], the [[Proof of the Sequential Characterization of Limits in R^m|sequential characterization of limits in $\mathbb{R}^m$]] gives $\lim_{\ell \to \infty} (x + t_{j_\ell} h) = x + t_* h$, and [[Proof of the Uniqueness and Ultimate Boundedness of Limits in R^n|uniqueness of limits in $\mathbb{R}^m$]] forces $y_* = x + t_* h \in K$. By the [[Proof of the Characterization of Closed Sets via Limit Points and Closure|characterization of closed sets via limit points]], $K$ is closed in $\mathbb{R}^m$, and therefore compact by the [[Proof of the Heine-Borel Characterization of Compactness in R^m|Heine–Borel characterization of compactness in $\mathbb{R}^m$]].

Define the open margin $\delta > 0$ as follows:
- If $G = \mathbb{R}^m$, set $\delta := 1 > 0$; then $x + t h \in \mathbb{R}^m = G$ for every $t \in (-1, 2) = (-\delta, 1 + \delta)$.
- If $G \neq \mathbb{R}^m$, the complement $F := \mathbb{R}^m \setminus G$ is non-empty, [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|closed in $\mathbb{R}^m$]], and satisfies $K \cap F = \emptyset$ because $K \subseteq G$. By the [[Proof of the Positive Separation Between Disjoint Compact and Closed Sets|positive separation between disjoint compact and closed sets]], the set distance $\rho := d(K, F) = \inf_{y \in K,\, z \in F} d(y, z)$ is strictly positive ($\rho > 0$). Define:
  $$
  \begin{gather}
  \delta := \frac{\rho}{2(\|h\|_2 + 1)} > 0. \tag{1}
  \end{gather}
  $$
  Let $t \in (-\delta, 1 + \delta)$. If $t \in [0, 1]$, then $x + t h \in K \subseteq G$. If $t \in (-\delta, 0)$, then $d(x + t h, x) = |t|\,\|h\|_2 < \delta \|h\|_2 < \frac{\rho}{2} < \rho$ by step 1, while $x \in K$; if $t \in (1, 1 + \delta)$, then $d(x + t h, x + h) = (t - 1)\|h\|_2 < \delta \|h\|_2 < \frac{\rho}{2} < \rho$, while $x + h \in K$. In both cases, $d(x + t h, K) < \rho = d(K, F)$ precludes $x + t h \in F$, forcing $x + t h \in G$.

Thus $I_\delta := (-\delta, 1 + \delta)$ satisfies $x + t h \in G$ for all $t \in I_\delta$, so $\varphi : I_\delta \to \mathbb{R}$ defined by $\varphi(t) := f(x + t h)$ is well-defined on the open interval $I_\delta$.

---
# Part 2
First establish the first-order differentiation rule for an arbitrary function $g \in C^1(G, \mathbb{R})$ along the affine curve $\gamma : I_\delta \to G$, $\gamma(t) := x + t h$. Fix any $t_0 \in I_\delta$, and set $y_0 := \gamma(t_0) = x + t_0 h \in G$. Because $G$ is open, $y_0 \in \operatorname{int}(G)$, and because $g \in C^1(G, \mathbb{R})$, all partial derivatives $\partial_1 g, \dots, \partial_m g$ exist on $G$ and are continuous at $y_0$. Because [[Proof of Continuous Partial Derivatives Imply Differentiability|continuous partial derivatives imply differentiability]], $g$ is differentiable at $y_0$. Define the shifted parameter interval $J_{t_0} := (-\delta - t_0, 1 + \delta - t_0)$, which is an open interval containing $0$, and define $\sigma : J_{t_0} \to G$ by $\sigma(s) := y_0 + s h = x + (t_0 + s)h$. Because $\sigma(0) = y_0$ and $\sigma(s) - \sigma(0) = s h$, Part 1 of the [[Proof of Differential Representation, Trajectory Invariance, and Directional Linearity of the Vector Derivative|differential representation of the vector derivative]] ensures that $\sigma$ is differentiable at $0$ with $\sigma'(0) = h$ and that $(g \circ \sigma)'(0)$ exists and satisfies:
$$
\begin{gather}
\left.\frac{d}{dt} g(x + t h)\right|_{t = t_0} = (g \circ \sigma)'(0) = dg(y_0)h = \sum_{i=1}^m \partial_i g(x + t_0 h)\,h^i. \tag{2}
\end{gather}
$$
Moreover, $\gamma : I_\delta \to G$ is continuous on $I_\delta$ by the [[Proof of the Coordinatewise Characterization of Continuity in R^n|coordinatewise characterization of continuity]], and each $\partial_i g$ is continuous on $G$, so each composite function $t \mapsto \partial_i g(x + t h)$ is continuous on $I_\delta$ by Part 3 of the [[Proof of the Local Properties of Continuous Mappings in R^m|local properties of continuous mappings in $\mathbb{R}^m$]]. By Part 5 of the [[Proof of the Local Properties of Continuous Mappings in R^m|local properties of continuous mappings in $\mathbb{R}^m$]], the linear combination $\sum_{i=1}^m h^i\,\partial_i g(x + t h)$ is continuous on $I_\delta$.

For $f \in C^k(G, \mathbb{R})$ ($k \ge 1$), $f \in C^1(G, \mathbb{R})$ is differentiable on $G$ because [[Proof of Continuous Partial Derivatives Imply Differentiability|continuous partial derivatives imply differentiability]] and hence continuous on $G$ because [[Proof that Differentiability Implies Continuity of a Multivariate Mapping|differentiability implies continuity]], so $\varphi = f \circ \gamma$ is continuous on $I_\delta$ by Part 3 of the [[Proof of the Local Properties of Continuous Mappings in R^m|local properties of continuous mappings in $\mathbb{R}^m$]].

Define $E \subseteq \mathbb{N}$ to be the set of all natural numbers $r \in \mathbb{N}$ such that either $r > k$, or $1 \le r \le k$ and $\varphi^{(r)}$ exists everywhere on $I_\delta$, is continuous on $I_\delta$, and satisfies for all $t \in I_\delta$:
$$
\begin{gather}
\varphi^{(r)}(t) = \sum_{i_1=1}^m \cdots \sum_{i_r=1}^m \partial_{i_1 \dots i_r} f(x + t h)\,h^{i_1} \cdots h^{i_r} = h^{i_1} \cdots h^{i_r}\,\partial_{i_1 \dots i_r} f(x + t h) = (h^1 \partial_1 + \cdots + h^m \partial_m)^r f(x + t h). \tag{3}
\end{gather}
$$
The claim is proved for all $r \in \mathbb{N}$ by induction:

- **Base Case ($r = 1$):**
  Because $f \in C^k(G, \mathbb{R}) \subseteq C^1(G, \mathbb{R})$, applying step 2 with $g = f$ shows that $\varphi'(t)$ exists at every $t \in I_\delta$, is continuous on $I_\delta$, and equals:
  $$
  \begin{gather}
  \varphi'(t) = \sum_{i_1=1}^m \partial_{i_1} f(x + t h)\,h^{i_1} = h^{i_1}\,\partial_{i_1} f(x + t h) = (h^1 \partial_1 + \cdots + h^m \partial_m)^1 f(x + t h), \tag{4}
  \end{gather}
  $$
  matching step 3 for $r = 1$. Hence $1 \in E$.

- **Inductive Step ($r \in E \implies r + 1 \in E$):**
  Assume $r \in E$. If $r \ge k$, then $r + 1 > k$, so $r + 1 \in E$ immediately. Assume now that $1 \le r < k$, so that $2 \le r + 1 \le k$ and step 3 holds for order $r$. Because $f \in C^k(G, \mathbb{R})$ and $r + 1 \le k$, every $r$-th order partial derivative $g_{i_1 \dots i_r} := \partial_{i_1 \dots i_r} f$ has continuous first partial derivatives $\partial_{i_{r+1}} g_{i_1 \dots i_r} = \partial_{i_{r+1} i_1 \dots i_r} f$ everywhere on $G$, so $g_{i_1 \dots i_r} \in C^1(G, \mathbb{R})$ by the [[Chapter 4 - The Basic Facts of Multivariate Differentiation|definition of smoothness classes $C^k(G, \mathbb{R})$]]. Applying step 2 to each function $t \mapsto \partial_{i_1 \dots i_r} f(x + t h)$ and differentiating the finite linear combination in step 3 via the [[Proof of The Linearity of Differentiation|linearity of differentiation]] shows that $\varphi^{(r)}$ is differentiable at every $t \in I_\delta$ with:
  $$
  \begin{gather}
  \varphi^{(r+1)}(t) = \sum_{i_1=1}^m \cdots \sum_{i_r=1}^m h^{i_1} \cdots h^{i_r} \left(\sum_{i_{r+1}=1}^m \partial_{i_{r+1} i_1 \dots i_r} f(x + t h)\,h^{i_{r+1}}\right). \tag{5}
  \end{gather}
  $$
  Because $r + 1 \ge 2$ and $f \in C^k(G, \mathbb{R}) \subseteq C^{r+1}(G, \mathbb{R})$, [[Proof of Permutation Invariance of Higher-Order Partial Derivatives|permutation invariance of higher-order partial derivatives]] applied to the cyclic permutation sending $(1, 2, \dots, r + 1) \mapsto (r + 1, 1, \dots, r)$ ensures that $\partial_{i_{r+1} i_1 \dots i_r} f(x + t h) = \partial_{i_1 \dots i_r i_{r+1}} f(x + t h)$ for every $t \in I_\delta$. Substituting this invariance into step 5 and expanding the symbolic operator power $(h^1 \partial_1 + \cdots + h^m \partial_m)^{r+1} f = \bigl(\sum_{i_{r+1}=1}^m h^{i_{r+1}} \partial_{i_{r+1}}\bigr)\bigl[(h^1 \partial_1 + \cdots + h^m \partial_m)^r f\bigr]$ via linearity of $\partial_{i_{r+1}}$ yields, for every $t \in I_\delta$:
  $$
  \begin{gather}
  \varphi^{(r+1)}(t) = \sum_{i_1=1}^m \cdots \sum_{i_{r+1}=1}^m \partial_{i_1 \dots i_{r+1}} f(x + t h)\,h^{i_1} \cdots h^{i_{r+1}} = h^{i_1} \cdots h^{i_{r+1}}\,\partial_{i_1 \dots i_{r+1}} f(x + t h) = (h^1 \partial_1 + \cdots + h^m \partial_m)^{r+1} f(x + t h). \tag{6}
  \end{gather}
  $$
  Because each $(r+1)$-th order partial derivative $\partial_{i_1 \dots i_{r+1}} f$ is continuous on $G$, Parts 3 and 5 of the [[Proof of the Local Properties of Continuous Mappings in R^m|local properties of continuous mappings in $\mathbb{R}^m$]] guarantee that $\varphi^{(r+1)}$ is continuous on $I_\delta$. Step 6 places $r + 1 \in E$.

By [[Proof that Induction Works|mathematical induction]], $E = \mathbb{N}$. Therefore $\varphi$ and all derivatives $\varphi^{(1)}, \dots, \varphi^{(k)}$ exist and are continuous on $I_\delta = (-\delta, 1 + \delta)$, establishing $\varphi \in C^k\bigl((-\delta, 1 + \delta), \mathbb{R}\bigr)$ (and hence $\varphi \in C^k[0, 1]$ by restriction to $[0, 1] \subset (-\delta, 1 + \delta)$), with step 3 holding for every $r \in \{1, \dots, k\}$ and every $t \in [0, 1]$.
$$\textbf{Q.E.D.}$$
