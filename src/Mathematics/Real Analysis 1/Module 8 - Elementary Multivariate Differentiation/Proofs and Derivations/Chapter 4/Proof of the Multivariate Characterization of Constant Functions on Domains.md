---
dg-publish: true
---
Let $m \in \mathbb{N}$, let $G \subseteq \mathbb{R}^m$ be a domain in $\mathbb{R}^m$ (meaning a non-empty, open, and path-connected subset of $\mathbb{R}^m$ by `Definition: Path-Connected Set and Domain in R^m` in [[Chapter 2 - Limits and Continuity of Functions of Several Variables]]), and let $f : G \to \mathbb{R}$ be differentiable everywhere on $G$. Because $G$ is open in $\mathbb{R}^m$, every point $x \in G$ satisfies $x \in \operatorname{int}(G)$ ([[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets]]). Equip $\mathbb{R}^m$ with its standard Euclidean norm $\|\cdot\|_2$ and standard basis $\{e_1, \dots, e_m\}$ ([[Chapter 1 - The Linear Structure on R^m]]).

---
# Part 1: Equivalence of Vanishing Differential and Partial Derivatives, and Necessity of Constancy
First establish the equivalence of statements 2 and 3. Fix an arbitrary point $x \in G = \operatorname{int}(G)$. Because $f$ is differentiable at the interior point $x$, [[Proof of Partial Derivative Representation of the Differential of a Real-Valued Function]] guarantees that all $m$ partial derivatives $\partial_1 f(x), \dots, \partial_m f(x)$ exist in $\mathbb{R}$ and that the unique differential $df(x) \in (T_x\mathbb{R}^m)'$ acts on every displacement $h = (h^1, \dots, h^m) \in T_x\mathbb{R}^m$ by:
$$
\begin{gather}
df(x)h = \sum_{i=1}^m \frac{\partial f}{\partial x^i}(x)\,h^i = \partial_i f(x)\,h^i, \tag{1}
\end{gather}
$$
with corresponding $1$-by-$m$ Jacobi matrix $J_f(x) = \bigl(\partial_1 f(x) \;\; \cdots \;\; \partial_m f(x)\bigr) \in \mathbb{R}^{1, m}$ ([[Proof of Uniqueness and Jacobian Matrix Representation of the Multivariate Differential]]). If $df(x) = 0 \in (T_x\mathbb{R}^m)'$, evaluating step 1 at each standard basis vector $h = e_i$ ($i \in \{1, \dots, m\}$) yields $\partial_i f(x) = df(x)e_i = 0$ for all $i \in \{1, \dots, m\}$. Conversely, if $\partial_1 f(x) = \cdots = \partial_m f(x) = 0$, step 1 gives $df(x)h = \sum_{i=1}^m 0 \cdot h^i = 0$ for every $h \in T_x\mathbb{R}^m$, so $df(x) = 0 \in (T_x\mathbb{R}^m)'$. Since $x \in G$ was arbitrary, statements 2 and 3 are equivalent.

Next prove that statement 1 implies statement 2. Suppose there exists a constant $c \in \mathbb{R}$ such that $f(y) = c$ for all $y \in G$. Fix an arbitrary $x \in G$. For every $h \in G - x := \{w \in \mathbb{R}^m \mid x + w \in G\}$, one has $x + h \in G$ and therefore:
$$
\begin{gather}
f(x + h) - f(x) = c - c = 0 = 0 \cdot h + 0. \tag{2}
\end{gather}
$$
In step 2, the zero functional $0 \in (T_x\mathbb{R}^m)'$ is linear and the zero remainder satisfies $0 = o(\|h\|_2)$ over $\mathcal{B}_{G - x}(0)$ ([[Chapter 1 - The Linear Structure on R^m]]). By the uniqueness of the differential at the interior point $x \in \operatorname{int}(G)$ ([[Proof of Partial Derivative Representation of the Differential of a Real-Valued Function]]), step 2 forces $df(x) = 0 \in (T_x\mathbb{R}^m)'$. Since $x \in G$ was arbitrary, statement 1 implies statement 2 (and hence statement 3).

---
# Part 2: Sufficiency of Vanishing Differential on a Domain
Assume now that statement 2 holds: $df(x) = 0 \in (T_x\mathbb{R}^m)'$ for every $x \in G$. Because $f$ is differentiable at every point of $G$, [[Proof that Differentiability Implies Continuity of a Multivariate Mapping]] ensures that $f$ is continuous on $G$.

First prove local constancy on open balls inside $G$. Fix an arbitrary point $a \in G$. Because $G$ is open in $\mathbb{R}^m$, there exists $r > 0$ such that $B(a; r) \subseteq G$. For any point $y \in B(a; r)$ and any $t \in [0, 1]$, the triangle inequality gives:
$$
\begin{gather}
\|(a + t(y - a)) - a\|_2 = t\,\|y - a\|_2 \le \|y - a\|_2 < r, \tag{3}
\end{gather}
$$
so the closed line segment $[a, y] = \{a + t(y - a) \mid t \in [0, 1]\}$ lies inside $B(a; r) \subseteq G = \operatorname{int}(G)$. Let $y \in B(a; r)$ be arbitrary. If $y = a$, then $f(y) = f(a)$ identically. If $y \neq a$, set $h := y - a \in \mathbb{R}^m \setminus \{0\}$; by step 3, $[a, a + h] = [a, y] \subseteq G$ and $(a, a + h) \subseteq G = \operatorname{int}(G)$, while $f$ is continuous on $[a, y]$ and differentiable on $(a, y)$. Applying [[Proof of the Multivariate Mean-Value Theorem]] yields $\theta \in (0, 1)$ and $\xi := a + \theta h \in (a, y) \subset G$ such that:
$$
\begin{gather}
f(y) - f(a) = df(\xi)h = 0 \cdot h = 0, \tag{4}
\end{gather}
$$
because $df(\xi) = 0$ by assumption. Step 4 establishes that $f(y) = f(a)$ for every $y \in B(a; r)$.

To extend constancy globally across $G$, fix a basepoint $x_0 \in G$ (possible because $G \neq \emptyset$) and let $x_1 \in G$ be arbitrary. Because $G$ is path-connected, there exists a continuous path $\gamma : [0, 1] \to G$ satisfying $\gamma(0) = x_0$ and $\gamma(1) = x_1$. Define the parameter subset:
$$
\begin{gather}
A := \bigl\{\delta \in [0, 1] \;\big|\; f\bigl(\gamma(t)\bigr) = f(x_0) \text{ for all } t \in [0, \delta]\bigr\}. \tag{5}
\end{gather}
$$
Note that $0 \in A$ because $[0, 0] = \{0\}$ and $f(\gamma(0)) = f(x_0)$. Moreover, choosing $r_0 > 0$ with $B(x_0; r_0) \subseteq G$ and using continuity of $\gamma$ at $0$ gives $\delta_0 \in (0, 1]$ such that $\gamma([0, \delta_0]) \subseteq B(x_0; r_0)$; by local constancy on $B(x_0; r_0)$, $[0, \delta_0] \subseteq A$. Because $A$ is non-empty and bounded above by $1$, [[Proof of Least Upper Bound Principle]] (Module 2, Chapter 1) guarantees the existence of the finite supremum:
$$
\begin{gather}
l := \sup A \in [\delta_0, 1] \subseteq (0, 1]. \tag{6}
\end{gather}
$$

Next verify that $l \in A$. For any $t \in [0, l)$, since $t < \sup A$, there exists $\delta \in A$ such that $t < \delta \le l$; by step 5, $t \in [0, \delta]$ implies $f(\gamma(t)) = f(x_0)$. Define the sequence $t_k := l\bigl(1 - \frac{1}{k + 1}\bigr)$ for $k \in \mathbb{N}$. For every $k \in \mathbb{N}$, one has $t_k \in (0, l) \subset [0, l)$, so $t_k \in [0, 1] \setminus \{l\}$ and $f(\gamma(t_k)) = f(x_0)$, while $\lim_{k \to \infty} t_k = l$. Because $\gamma : [0, 1] \to G$ and $f : G \to \mathbb{R}$ are continuous, the composition $f \circ \gamma : [0, 1] \to \mathbb{R}$ is continuous at $l \in [0, 1]$ by Part 3 of [[Proof of the Local Properties of Continuous Mappings in R^m]]. Applying Part 1 of [[Proof of the Sequential Characterization of Limits in R^m]] (Module 7, Chapter 2) to $f \circ \gamma$ along $\{t_k\}_{k=1}^\infty \subset [0, 1] \setminus \{l\}$ yields:
$$
\begin{gather}
f\bigl(\gamma(l)\bigr) = \lim_{[0, 1] \ni t \to l} (f \circ \gamma)(t) = \lim_{k \to \infty} f\bigl(\gamma(t_k)\bigr) = \lim_{k \to \infty} f(x_0) = f(x_0). \tag{7}
\end{gather}
$$
Combining $f(\gamma(t)) = f(x_0)$ on $[0, l)$ with step 7 proves $f(\gamma(t)) = f(x_0)$ for all $t \in [0, l]$, so $l \in A$.

Finally, suppose for contradiction that $l < 1$. Because $\gamma(l) \in G$ and $G$ is open in $\mathbb{R}^m$, there exists $r_l > 0$ such that $B(\gamma(l); r_l) \subseteq G$. By local constancy on $B(\gamma(l); r_l)$ and step 7, $f(y) = f(\gamma(l)) = f(x_0)$ for every $y \in B(\gamma(l); r_l)$. By continuity of $\gamma$ at $l \in [0, 1]$, there exists $\eta > 0$ such that every $t \in [0, 1]$ with $|t - l| < \eta$ satisfies $d\bigl(\gamma(t), \gamma(l)\bigr) < r_l$. Setting $\Delta := \min\bigl(\frac{\eta}{2},\; 1 - l\bigr) > 0$ (strictly positive since $\eta > 0$ and $l < 1$), every $t \in [l, l + \Delta]$ lies in $[0, 1]$ and satisfies $|t - l| \le \Delta < \eta$, whence $\gamma(t) \in B(\gamma(l); r_l)$ and therefore:
$$
\begin{gather}
f\bigl(\gamma(t)\bigr) = f(x_0) \qquad \text{for all } t \in [l, l + \Delta]. \tag{8}
\end{gather}
$$
Combining $l \in A$ with step 8 shows that $f(\gamma(t)) = f(x_0)$ for all $t \in [0, l + \Delta]$, placing $l + \Delta \in A$ with $l + \Delta > l = \sup A$, which contradicts step 6.

Consequently, $l = 1 \in A$, so $f(x_1) = f(\gamma(1)) = f(x_0)$. Because $x_1 \in G$ was arbitrary, $f(x) = f(x_0)$ for all $x \in G$, establishing statement 1 with $c := f(x_0)$.

$$\textbf{Q.E.D.}$$
