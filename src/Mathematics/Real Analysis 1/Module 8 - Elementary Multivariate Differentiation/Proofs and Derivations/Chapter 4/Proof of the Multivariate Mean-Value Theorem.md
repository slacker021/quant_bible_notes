---
dg-publish: true
---
Let $m \in \mathbb{N}$, let $E \subseteq \mathbb{R}^m$ be a non-empty subset, let $x = (x^1, \dots, x^m) \in E$, and let $h = (h^1, \dots, h^m) \in \mathbb{R}^m$ be a displacement vector such that the closed line segment $[x, x + h] := \{x + t h \mid t \in [0, 1]\}$ satisfies $[x, x + h] \subseteq E$. Equip $\mathbb{R}^m$ with its [[Chapter 1 - The Linear Structure on R^m|standard Euclidean norm $\|\cdot\|_2$ and standard basis $\{e_1, \dots, e_m\}$]].

Consider first the degenerate case $h = 0$ under the assumption that $f : E \to \mathbb{R}$ is differentiable at $x \in \operatorname{int}(E)$. Then $x + h = x \in E$, so $f(x + h) - f(x) = 0$. Meanwhile, because $x \in \operatorname{int}(E)$, the differential $df(x) \in (T_x\mathbb{R}^m)'$ is [[Proof of Partial Derivative Representation of the Differential of a Real-Valued Function|uniquely determined]], and [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|linearity of $df(x)$]] gives $df(x + \theta h)h = df(x)0 = 0 = \sum_{i=1}^m \partial_i f(x)\cdot 0$ for every $\theta \in (0, 1)$, so the finite-increment identity holds as $0 = 0$.

Assume henceforth that $h \in \mathbb{R}^m \setminus \{0\}$ is non-zero, that the open interior segment $(x, x + h) := \{x + t h \mid t \in (0, 1)\}$ satisfies $(x, x + h) \subseteq \operatorname{int}(E)$, and that $f : E \to \mathbb{R}$ is continuous at every point of $[x, x + h]$ and differentiable at every point of $(x, x + h)$.

Define the affine parameterization $\gamma : [0, 1] \to \mathbb{R}^m$ by:
$$
\begin{gather}
\gamma(t) := x + t h = (x^1 + t h^1, \dots, x^m + t h^m) \qquad \text{for all } t \in [0, 1]. \tag{1}
\end{gather}
$$
By definition of $[x, x + h]$ and $(x, x + h)$, step 1 satisfies $\gamma(0) = x$, $\gamma(1) = x + h$, $\gamma([0, 1]) = [x, x + h] \subseteq E$, and $\gamma((0, 1)) = (x, x + h) \subseteq \operatorname{int}(E)$. Thus $\gamma$ restricts to a mapping $\gamma : [0, 1] \to E$. For each $i \in \{1, \dots, m\}$, the coordinate function $\gamma^i(t) = x^i + t h^i$ is an affine combination of the constant $x^i$ and the identity function $t$, hence continuous on $[0, 1]$ by [[Proof of the Local Properties of Continuous Mappings in R^m|the local properties of continuous mappings]]. By [[Proof of the Coordinatewise Characterization of Continuity in R^n|the coordinatewise characterization of continuity]], $\gamma : [0, 1] \to \mathbb{R}^m$ (and hence $\gamma : [0, 1] \to E$) is continuous on $[0, 1]$.

Define the composite scalar function $F : [0, 1] \to \mathbb{R}$ by:
$$
\begin{gather}
F(t) := (f \circ \gamma)(t) = f(x + t h) \qquad \text{for all } t \in [0, 1]. \tag{2}
\end{gather}
$$
For every $t \in [0, 1]$, $\gamma$ is continuous at $t$ and $f$ is continuous at $\gamma(t) \in [x, x + h] \subseteq E$; therefore [[Proof of the Local Properties of Continuous Mappings in R^m|continuity of composition]] establishes that $F$ is continuous on $[0, 1]$, i.e., $F \in C[0, 1]$.

Next verify that $F$ is differentiable at every point of the open interval $(0, 1)$. Fix an arbitrary $t_0 \in (0, 1) = \operatorname{int}([0, 1])$, and set $I_{t_0} := (-t_0, 1 - t_0) \subset \mathbb{R}$, which is an open interval containing $0$. Define the shifted curve $\gamma_{t_0} : I_{t_0} \to E$ by:
$$
\begin{gather}
\gamma_{t_0}(s) := \gamma(t_0 + s) = x + t_0 h + s h \qquad \text{for all } s \in I_{t_0}. \tag{3}
\end{gather}
$$
For every $s \in I_{t_0}$, one has $t_0 + s \in (0, 1)$, so $\gamma_{t_0}(s) \in (x, x + h) \subseteq \operatorname{int}(E) \subseteq E$ and $(f \circ \gamma_{t_0})(s) = F(t_0 + s)$. At $s = 0$, $\gamma_{t_0}(0) = x + t_0 h \in \operatorname{int}(E)$, and for every $s \in I_{t_0}$:
$$
\begin{gather}
\gamma_{t_0}(s) - \gamma_{t_0}(0) = s h = L_\gamma s + 0, \tag{4}
\end{gather}
$$
where $L_\gamma \in \mathcal{L}(\mathbb{R}, \mathbb{R}^m)$ is defined by $L_\gamma(s) := s h$ (which is [[Proof of the Coordinatewise Characterization of Linearity in Arbitrary Bases|linear]]) and the zero remainder satisfies $0 = o(|s|)$ as $s \to 0$. Thus $\gamma_{t_0}$ is differentiable at $0 \in \operatorname{int}(I_{t_0})$ with $\gamma_{t_0}'(0) = h \in T_{\gamma(t_0)}\mathbb{R}^m$ and $d\gamma_{t_0}(0)s = s h$. Because $\gamma_{t_0}(0) = x + t_0 h \in (x, x + h) \subseteq \operatorname{int}(E)$, $f$ is differentiable at $\gamma(t_0)$ with [[Proof of Partial Derivative Representation of the Differential of a Real-Valued Function|uniquely determined differential]] $df(x + t_0 h) \in (T_{x + t_0 h}\mathbb{R}^m)'$.

Applying [[Proof of the Chain Rule for Mappings Between Euclidean Spaces|the chain rule]] to $f \circ \gamma_{t_0}$ at $0 \in \operatorname{int}(I_{t_0})$ together with [[Proof of Differential Representation, Trajectory Invariance, and Directional Linearity of the Vector Derivative|differential representation and directional linearity of the vector derivative]] shows that $f \circ \gamma_{t_0}$ is differentiable at $0$ with differential $d(f \circ \gamma_{t_0})(0)s = df(x + t_0 h)(s h) = \bigl(df(x + t_0 h)h\bigr)s$ for all $s \in \mathbb{R}$. By [[Proof of the Equivalence of Differentiability and Derivative Existence|the equivalence of differentiability and derivative existence]] and the shift $F(t_0 + s) = (f \circ \gamma_{t_0})(s)$, $F$ is differentiable at $t_0$ with:
$$
\begin{gather}
F'(t_0) = (f \circ \gamma_{t_0})'(0) = df(x + t_0 h)h \qquad \text{for all } t_0 \in (0, 1). \tag{5}
\end{gather}
$$

Because $F : [0, 1] \to \mathbb{R}$ is continuous on the non-degenerate compact interval $[0, 1]$ ($0 < 1$) and differentiable on $(0, 1)$ by step 5, all hypotheses of [[Proof of Lagrange's Finite-Increment Theorem|Lagrange's Finite-Increment Theorem]] hold for $F$ on $[0, 1]$. Consequently, there exists an intermediate scalar $\theta \in (0, 1)$ such that:
$$
\begin{gather}
F(1) - F(0) = F'(\theta)(1 - 0) = F'(\theta). \tag{6}
\end{gather}
$$
Set $\xi := x + \theta h \in (x, x + h) \subseteq \operatorname{int}(E)$. Substituting step 2 and step 5 (at $t_0 = \theta$) into step 6 yields:
$$
\begin{gather}
f(x + h) - f(x) = df(\xi)h = f'(\xi)h. \tag{7}
\end{gather}
$$
Finally, because $\xi \in \operatorname{int}(E)$ and $f$ is differentiable at $\xi$, [[Proof of Partial Derivative Representation of the Differential of a Real-Valued Function|the partial derivative representation of the differential]] guarantees that all partial derivatives $\partial_i f(\xi)$ ($i \in \{1, \dots, m\}$) exist and gives (under the [[Chapter 1 - The Linear Structure on R^m|Einstein summation convention]]):
$$
\begin{gather}
f(x + h) - f(x) = df(\xi)h = f'(\xi)h = \sum_{i=1}^m \frac{\partial f}{\partial x^i}(x + \theta h)\,h^i = \partial_i f(x + \theta h)\,h^i. \tag{8}
\end{gather}
$$
Steps 7 and 8 establish the multivariate finite-increment identity.
$$\textbf{Q.E.D.}$$
