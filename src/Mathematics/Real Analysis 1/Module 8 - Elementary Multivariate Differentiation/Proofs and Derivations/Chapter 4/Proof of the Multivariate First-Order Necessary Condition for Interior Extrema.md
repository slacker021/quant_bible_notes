---
dg-publish: true
---
Let $m \in \mathbb{N}$, let $E \subseteq \mathbb{R}^m$, let $x_0 = (x_0^1, \dots, x_0^m) \in \operatorname{int}(E)$ be an interior point of $E$, and let $f : E \to \mathbb{R}$ have a local extremum at $x_0$. Equip $\mathbb{R}^m$ with its standard basis $\{e_1, \dots, e_m\}$ and Euclidean norm $\|\cdot\|_2$ and distance $d$ ([[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets]], [[Chapter 1 - The Linear Structure on R^m]]).

By `Definition: Local Extrema and Interior Extrema on Subsets of \mathbb{R}^m` in [[Chapter 4 - The Basic Facts of Differential Calculus of Real-Valued Functions of Several Variables]], there exists an open neighborhood $U(x_0) \subseteq \mathbb{R}^m$ of $x_0$ on which the local extremum inequality holds for all $x \in E \cap U(x_0)$ (namely $f(x) \le f(x_0)$ when $x_0$ is a local maximum, or $f(x) \ge f(x_0)$ when $x_0$ is a local minimum). Because $x_0 \in \operatorname{int}(E)$, there also exists an open neighborhood $V(x_0) \subseteq E$ of $x_0$ (`Definition: Neighborhood, Interior, Exterior, and Boundary Points` in [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets]]). By Part 2 of [[Proof of the Closure of Open and Closed Set Families under Unions and Intersections]], $U(x_0) \cap V(x_0)$ is an open set containing $x_0$ inside $E \cap U(x_0)$, so there exists a radius $r > 0$ such that:
$$
\begin{gather}
B(x_0; r) \subseteq E \cap U(x_0) \subseteq E, \tag{1}
\end{gather}
$$
and the local extremum inequality holds at every point $x \in B(x_0; r)$.

---
# Part 1: Vanishing of Existing Partial Derivatives
Fix an arbitrary coordinate index $i \in \{1, \dots, m\}$ for which the partial derivative $\partial_i f(x_0) = \frac{\partial f}{\partial x^i}(x_0)$ exists as a finite real number. Define the coordinate-slice function $\varphi_i : (-r, r) \to \mathbb{R}$ by:
$$
\begin{gather}
\varphi_i(t) := f(x_0 + t e_i) \qquad \bigl(t \in (-r, r)\bigr). \tag{2}
\end{gather}
$$
For every $t \in (-r, r)$, $d(x_0 + t e_i, x_0) = \|t e_i\|_2 = |t|\,\|e_i\|_2 = |t| < r$, so $x_0 + t e_i \in B(x_0; r) \subseteq E$ by step 1, confirming that $\varphi_i$ is well-defined on $(-r, r)$. Because $(-r, r)$ is an open interval containing $0$ (so $0 \in \operatorname{int}((-r, r)) = (-r, r)$), restricting the local extremum inequality on $B(x_0; r)$ to points $x_0 + t e_i$ ($t \in (-r, r)$) gives $\varphi_i(t) \le \varphi_i(0)$ for all $t \in (-r, r)$ (in the local maximum case) or $\varphi_i(t) \ge \varphi_i(0)$ for all $t \in (-r, r)$ (in the local minimum case). Thus $0 \in (-r, r)$ is an interior local extremum of $\varphi_i$.

Furthermore, because $(-r, r) \subseteq \{t \in \mathbb{R} \mid x_0 + t e_i \in E\}$, `Definition: Partial Derivative of a Real-Valued Function` in [[Chapter 2 - The Differential of a Function of Several Variables]] guarantees that the one-dimensional derivative $\varphi_i'(0)$ exists and coincides with $\partial_i f(x_0)$:
$$
\begin{gather}
\varphi_i'(0) = \lim_{t \to 0} \frac{\varphi_i(t) - \varphi_i(0)}{t} = \lim_{t \to 0} \frac{f(x_0 + t e_i) - f(x_0)}{t} = \partial_i f(x_0) \in \mathbb{R}. \tag{3}
\end{gather}
$$
Because $0 \in (-r, r) \cap (-r, r)'$ and the finite derivative $\varphi_i'(0)$ exists in step 3, [[Proof of the Equivalence of Differentiability and Derivative Existence]] (Module 5, Chapter 1) implies that $\varphi_i$ is differentiable at $0$. Applying [[Proof of Fermat's Interior Extremum Lemma]] (Module 5, Chapter 3) to $\varphi_i : (-r, r) \to \mathbb{R}$ at the interior extremum $0 \in (-r, r)$ yields:
$$
\begin{gather}
\frac{\partial f}{\partial x^i}(x_0) = \partial_i f(x_0) = \varphi_i'(0) = 0. \tag{4}
\end{gather}
$$
In particular, if all $m$ partial derivatives $\partial_1 f(x_0), \dots, \partial_m f(x_0)$ exist at $x_0$, applying step 4 to each $i \in \{1, \dots, m\}$ yields $\frac{\partial f}{\partial x^1}(x_0) = \cdots = \frac{\partial f}{\partial x^m}(x_0) = 0$.

---
# Part 2: Vanishing of the Differential and Gradient
Assume now that $f$ is differentiable at $x_0$. Because $x_0 \in \operatorname{int}(E)$, [[Proof of Partial Derivative Representation of the Differential of a Real-Valued Function]] ensures that all $m$ partial derivatives $\partial_1 f(x_0), \dots, \partial_m f(x_0)$ exist as finite real numbers, that the differential $df(x_0) \in (T_{x_0}\mathbb{R}^m)'$ is uniquely determined, and that for every tangent vector $h = (h^1, \dots, h^m) \in T_{x_0}\mathbb{R}^m$:
$$
\begin{gather}
df(x_0)h = \sum_{i=1}^m \frac{\partial f}{\partial x^i}(x_0)\,h^i. \tag{5}
\end{gather}
$$
By step 4 from Part 1, $\frac{\partial f}{\partial x^i}(x_0) = 0$ for every $i \in \{1, \dots, m\}$. Substituting these values into step 5 gives $df(x_0)h = \sum_{i=1}^m 0 \cdot h^i = 0$ for every $h \in T_{x_0}\mathbb{R}^m$, proving:
$$
\begin{gather}
df(x_0) = 0 \in (T_{x_0}\mathbb{R}^m)'. \tag{6}
\end{gather}
$$

Finally, because $x_0 \in \operatorname{int}(E)$ and $f$ is differentiable at $x_0$, Part 1 of [[Proof of Cartesian Representation and Extremal Ascent Property of the Gradient]] gives the standard-basis expansion of the gradient $\nabla f(x_0) = \operatorname{grad} f(x_0) \in T_{x_0}\mathbb{R}^m$; substituting step 4 yields:
$$
\begin{gather}
\nabla f(x_0) = \operatorname{grad} f(x_0) = \sum_{i=1}^m \frac{\partial f}{\partial x^i}(x_0)\,e_i = \left(\frac{\partial f}{\partial x^1}(x_0), \dots, \frac{\partial f}{\partial x^m}(x_0)\right) = (0, \dots, 0) = 0 \in T_{x_0}\mathbb{R}^m. \tag{7}
\end{gather}
$$

$$\textbf{Q.E.D.}$$
