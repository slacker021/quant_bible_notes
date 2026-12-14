---
dg-publish: true
---
Let $m \in \mathbb{N}$, let $G \subseteq \mathbb{R}^m$ be an open set, let $x_0 = (x_0^1, \dots, x_0^m) \in G$, and let $f : G \to \mathbb{R}$. Equip $\mathbb{R}^m$ and $\mathbb{R}^{m+1}$ with their [[Chapter 1 - The Linear Structure on R^m|standard bases and standard Euclidean inner products and norms]] $\|\cdot\|_2$. Because $G$ is open in $\mathbb{R}^m$ and $x_0 \in G$, one has $x_0 \in \operatorname{int}(G)$ and $x_0$ is a limit point of $G$; setting $h := x - x_0 \in G - x_0 := \{v \in \mathbb{R}^m \mid x_0 + v \in G\}$ identifies the filter base $\mathcal{B}_G(x_0) = \{G \cap \mathring{B}(x_0; \delta) \mid \delta > 0\}$ bijectively with $\mathcal{B}_{G - x_0}(0) = \{(G - x_0) \cap \mathring{B}(0; \delta) \mid \delta > 0\}$ under $\|x - x_0\|_2 = \|h\|_2$ in the [[Chapter 2 - The Differential of a Function of Several Variables|differential framework]].

---
# Proposition 1
## Forward Direction
Suppose that $f$ is differentiable at $x_0$. Because $x_0 \in \operatorname{int}(G)$, the [[Proof of Partial Derivative Representation of the Differential of a Real-Valued Function|partial derivative representation of the differential]] guarantees that every partial derivative $\partial_i f(x_0) = \frac{\partial f}{\partial x^i}(x_0)$ ($i \in \{1, \dots, m\}$) exists as a finite real number and that the unique differential $df(x_0) \in (T_{x_0}\mathbb{R}^m)'$ acts on $h = (h^1, \dots, h^m) \in G - x_0$ by $df(x_0)h = \sum_{i=1}^m \partial_i f(x_0)\,h^i$, yielding:
$$
\begin{gather}
f(x_0 + h) - f(x_0) = \sum_{i=1}^m \frac{\partial f}{\partial x^i}(x_0)\,h^i + \alpha(x_0; h) \qquad \text{for all } h \in G - x_0, \tag{1}
\end{gather}
$$
where $\alpha(x_0; h) = o(\|h\|_2)$ over $\mathcal{B}_{G - x_0}(0)$. Setting $A_i := \partial_i f(x_0) \in \mathbb{R}$ ($i \in \{1, \dots, m\}$) defines the $m$-dimensional affine hyperplane $\Pi \subset \mathbb{R}^{m+1}$ by $y = f(x_0) + \sum_{i=1}^m A_i(x^i - x_0^i)$ (the translate $(x_0, f(x_0)) + W$ of the $m$-dimensional linear subspace $W := \{(\xi, \zeta) \in \mathbb{R}^m \times \mathbb{R} \mid \zeta = \sum_{i=1}^m A_i \xi^i\} \subset \mathbb{R}^{m+1}$). Substituting $h = x - x_0$ into step 1 gives:
$$
\begin{gather}
f(x) - \left(f(x_0) + \sum_{i=1}^m A_i(x^i - x_0^i)\right) = \alpha(x_0; x - x_0) = o\bigl(\|x - x_0\|_2\bigr) \qquad \text{as } x \to x_0, \tag{2}
\end{gather}
$$
proving that $\Pi$ is a first-order approximating hyperplane to $\Gamma_f$ at $\bigl(x_0, f(x_0)\bigr)$.

## Backward Direction
Conversely, suppose there exists a first-order approximating hyperplane $\Pi \subset \mathbb{R}^{m+1}$ at $\bigl(x_0, f(x_0)\bigr)$ given by $y = f(x_0) + \sum_{i=1}^m A_i(x^i - x_0^i)$ ($A_1, \dots, A_m \in \mathbb{R}$), so that step 2 holds. Define $L : \mathbb{R}^m \to \mathbb{R}$ by:
$$
\begin{gather}
L(h) := \sum_{i=1}^m A_i h^i \qquad \bigl(h = (h^1, \dots, h^m) \in \mathbb{R}^m\bigr). \tag{3}
\end{gather}
$$
By the [[Proof of the Coordinatewise Characterization of Linearity in Arbitrary Bases|coordinatewise characterization of linearity in arbitrary bases]] (Part 3, with $n = 1$ and the standard bases of $\mathbb{R}^m$ and $\mathbb{R}$), $L \in \mathcal{L}(\mathbb{R}^m, \mathbb{R})$. Setting $h := x - x_0 \in G - x_0$ and $\alpha(x_0; h) := f(x_0 + h) - f(x_0) - L(h)$, step 2 and step 3 yield:
$$
\begin{gather}
f(x_0 + h) - f(x_0) = L(h) + \alpha(x_0; h), \qquad \alpha(x_0; h) = o(\|h\|_2) \text{ over } \mathcal{B}_{G - x_0}(0). \tag{4}
\end{gather}
$$
By the definition of [[Chapter 2 - The Differential of a Function of Several Variables|Pointwise Differentiability, Increments, and the Differential of a Multivariate Mapping]], step 4 establishes that $f$ is differentiable at $x_0$ with differential $L$.

---
# Proposition 2
Suppose that $\Pi \subset \mathbb{R}^{m+1}$ is any first-order approximating hyperplane to $\Gamma_f$ at $\bigl(x_0, f(x_0)\bigr)$, given by $y = f(x_0) + \sum_{i=1}^m A_i(x^i - x_0^i)$ for some $A_1, \dots, A_m \in \mathbb{R}$. By Part 1, $f$ is differentiable at $x_0$ and the linear functional $L \in \mathcal{L}(\mathbb{R}^m, \mathbb{R})$ in step 3 satisfies the differentiability condition (step 4) at $x_0$.

Because $x_0 \in \operatorname{int}(G)$, the [[Proof of Partial Derivative Representation of the Differential of a Real-Valued Function|partial derivative representation of the differential]] (Part 2) and the [[Proof of Uniqueness and Jacobian Matrix Representation of the Multivariate Differential|uniqueness and Jacobian matrix representation of the multivariate differential]] (Part 1) guarantee that the differential $df(x_0)$ is uniquely determined and satisfies $L = df(x_0)$, acting on every $h = (h^1, \dots, h^m) \in T_{x_0}\mathbb{R}^m$ by:
$$
\begin{gather}
\sum_{i=1}^m A_i h^i = L(h) = df(x_0)h = \sum_{i=1}^m \frac{\partial f}{\partial x^i}(x_0)\,h^i. \tag{5}
\end{gather}
$$
Evaluating step 5 on each standard basis vector $h = e_k$ ($k \in \{1, \dots, m\}$), whose coordinates satisfy $(e_k)^i = \delta^i_k$, forces $A_k = \frac{\partial f}{\partial x^k}(x_0) = \partial_k f(x_0)$ for every $k \in \{1, \dots, m\}$. Therefore the coefficients $A_1, \dots, A_m$ are uniquely determined, and $\Pi$ is uniquely given by:
$$
\begin{gather}
y = f(x_0) + \sum_{i=1}^m \frac{\partial f}{\partial x^i}(x_0)\,(x^i - x_0^i) = f(x_0) + df(x_0)(x - x_0), \tag{6}
\end{gather}
$$
which coincides with the [[Chapter 4 - The Basic Facts of Multivariate Differentiation|tangent hyperplane]] to $\Gamma_f$ at $\bigl(x_0, f(x_0)\bigr)$.

Finally, let $(x, y) \in \Pi$ be an arbitrary point on the tangent hyperplane of step 6, so that the displacement vector $v := \bigl(x - x_0,\, y - f(x_0)\bigr) \in \Pi - \bigl(x_0, f(x_0)\bigr)$ satisfies $y - f(x_0) = \sum_{i=1}^m \partial_i f(x_0)(x^i - x_0^i)$. Computing the standard Euclidean inner product of $v$ with the normal vector $\mathbf{n}(x_0) := \bigl(\partial_1 f(x_0), \dots, \partial_m f(x_0),\, -1\bigr) \in \mathbb{R}^{m+1}$ yields:
$$
\begin{gather}
\bigl\langle (x - x_0,\, y - f(x_0)),\, \mathbf{n}(x_0) \bigr\rangle = \sum_{i=1}^m (x^i - x_0^i)\,\frac{\partial f}{\partial x^i}(x_0) + \bigl(y - f(x_0)\bigr)(-1) = \bigl(y - f(x_0)\bigr) - \bigl(y - f(x_0)\bigr) = 0, \tag{7}
\end{gather}
$$
confirming in step 7 that $\mathbf{n}(x_0)$ is orthogonal to every displacement vector in $\Pi - \bigl(x_0, f(x_0)\bigr)$.
$$\textbf{Q.E.D.}$$