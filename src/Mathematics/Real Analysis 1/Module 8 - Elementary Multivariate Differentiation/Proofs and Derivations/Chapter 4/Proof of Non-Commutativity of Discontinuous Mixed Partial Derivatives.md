---
dg-publish: true
---
Let $f : \mathbb{R}^2 \to \mathbb{R}$ be the Peano function defined for $(x^1, x^2) \in \mathbb{R}^2$ by:
$$
\begin{gather}
f(x^1, x^2) := \begin{cases} x^1 x^2 \dfrac{(x^1)^2 - (x^2)^2}{(x^1)^2 + (x^2)^2}, & (x^1, x^2) \neq (0, 0), \\[3mm] 0, & (x^1, x^2) = (0, 0). \end{cases} \tag{1}
\end{gather}
$$
Equip $\mathbb{R}^2$ with the [[Chapter 1 - The Linear Structure on R^m|standard Euclidean norm]] $\|\cdot\|_2$ and [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|distance]] $d$.

---
# Proposition 1
Set $U := \mathbb{R}^2 \setminus \{(0, 0)\}$. Because $\{(0, 0)\} = \overline{B}(0; 0)$ is [[Proof of the Topological Classification of Euclidean Balls, Exteriors, and Spheres|closed in $\mathbb{R}^2$]], its complement $U$ is open in $\mathbb{R}^2$, and $(x^1)^2 + (x^2)^2 > 0$ at every $(x^1, x^2) \in U$.

Fix $(x^1, x^2) \in U$. To evaluate $\partial_1 f(x^1, x^2)$, examine the coordinate slice $t \mapsto f(t, x^2)$ on an open interval around $x^1$: if $x^2 = 0$, then $x^1 \neq 0$ and $f(t, 0) = 0$ on the open ray containing $x^1$ (either $(0, \infty)$ or $(-\infty, 0)$), so $\partial_1 f(x^1, 0) = 0$; if $x^2 \neq 0$, then $t^2 + (x^2)^2 \ge (x^2)^2 > 0$ for all $t \in \mathbb{R}$, and differentiating $t \mapsto \frac{t^3 x^2 - t (x^2)^3}{t^2 + (x^2)^2}$ at $t = x^1$ via [[Proof of The Linearity of Differentiation|linearity of differentiation]], the [[Proof of the Master Catalog of Elementary Derivatives|elementary derivative formulas]], and the [[Proof of The Quotient Rule of Differentiation|quotient rule]] yields:
$$
\begin{align}
\partial_1 f(x^1, x^2) &= \frac{\bigl(3(x^1)^2 x^2 - (x^2)^3\bigr)\bigl((x^1)^2 + (x^2)^2\bigr) - \bigl((x^1)^3 x^2 - x^1 (x^2)^3\bigr)(2 x^1)}{\bigl((x^1)^2 + (x^2)^2\bigr)^2} \nonumber \\[2mm]
&= x^2\,\frac{(x^1)^4 + 4(x^1)^2 (x^2)^2 - (x^2)^4}{\bigl((x^1)^2 + (x^2)^2\bigr)^2}, \tag{2}
\end{align}
$$
which also agrees with $\partial_1 f(x^1, 0) = 0$ when $x^2 = 0$ and $x^1 \neq 0$. Symmetrically, differentiating $t \mapsto f(x^1, t) = \frac{(x^1)^3 t - x^1 t^3}{(x^1)^2 + t^2}$ at $t = x^2$ (for $x^1 \neq 0$, and observing $f(0, t) = 0$ when $x^1 = 0$ and $x^2 \neq 0$) produces, for every $(x^1, x^2) \in U$:
$$
\begin{align}
\partial_2 f(x^1, x^2) &= \frac{\bigl((x^1)^3 - 3 x^1 (x^2)^2\bigr)\bigl((x^1)^2 + (x^2)^2\bigr) - \bigl((x^1)^3 x^2 - x^1 (x^2)^3\bigr)(2 x^2)}{\bigl((x^1)^2 + (x^2)^2\bigr)^2} \nonumber \\[2mm]
&= x^1\,\frac{(x^1)^4 - 4(x^1)^2 (x^2)^2 - (x^2)^4}{\bigl((x^1)^2 + (x^2)^2\bigr)^2}. \tag{3}
\end{align}
$$

At the origin $(0, 0)$, step 1 gives $f(t, 0) = 0$ and $f(0, t) = 0$ for every $t \in \mathbb{R}$ (both for $t \neq 0$ and for $t = 0$). Consequently:
$$
\begin{gather}
\partial_1 f(0, 0) = \lim_{t \to 0} \frac{f(t, 0) - f(0, 0)}{t} = 0, \qquad \partial_2 f(0, 0) = \lim_{t \to 0} \frac{f(0, t) - f(0, 0)}{t} = 0. \tag{4}
\end{gather}
$$
Thus both first partial derivatives $\partial_1 f$ and $\partial_2 f$ exist everywhere on $\mathbb{R}^2$.

Because the coordinate projections $(x^1, x^2) \mapsto x^1$ and $(x^1, x^2) \mapsto x^2$ are continuous on $\mathbb{R}^2$ (by the [[Proof of the Coordinatewise Characterization of Continuity in R^n|coordinatewise characterization of continuity]] applied to the identity mapping on $\mathbb{R}^2$), the [[Proof of the Local Properties of Continuous Mappings in R^m|local properties of continuous mappings]] guarantee that the rational expressions in step 2 and step 3—whose denominator $\bigl((x^1)^2 + (x^2)^2\bigr)^2$ is strictly positive on $U$—are continuous at every point of $U$. To verify continuity at $(0, 0)$, note that for every $(x^1, x^2) \in U$, the real triangle inequality and $(x^1)^4 + (x^2)^4 \ge 0$ yield:
$$
\begin{gather}
\bigl|(x^1)^4 \pm 4(x^1)^2 (x^2)^2 - (x^2)^4\bigr| \le (x^1)^4 + 4(x^1)^2 (x^2)^2 + (x^2)^4 \le 2(x^1)^4 + 4(x^1)^2 (x^2)^2 + 2(x^2)^4 = 2\bigl((x^1)^2 + (x^2)^2\bigr)^2. \tag{5}
\end{gather}
$$
Combining step 2, step 3, step 4, and step 5 with $|x^i| \le \|(x^1, x^2)\|_2$ ($i \in \{1, 2\}$) from the [[Proof of the Equivalence Inequalities for Euclidean, Max, and Taxicab Norms on R^m|norm equivalence inequalities]] yields, for every $x = (x^1, x^2) \in \mathbb{R}^2$ (including $x = (0, 0)$, where both sides vanish):
$$
\begin{gather}
\bigl|\partial_1 f(x^1, x^2) - \partial_1 f(0, 0)\bigr| \le 2|x^2| \le 2\|x\|_2, \qquad \bigl|\partial_2 f(x^1, x^2) - \partial_2 f(0, 0)\bigr| \le 2|x^1| \le 2\|x\|_2. \tag{6}
\end{gather}
$$
Given any $\varepsilon > 0$, choosing $\delta := \frac{\varepsilon}{2} > 0$ ensures that $d(x, (0, 0)) = \|x\|_2 < \delta$ implies $\bigl|\partial_i f(x) - \partial_i f(0, 0)\bigr| < \varepsilon$ for both $i \in \{1, 2\}$ by step 6. Hence $\partial_1 f$ and $\partial_2 f$ are continuous everywhere on $\mathbb{R}^2$, establishing $f \in C^1(\mathbb{R}^2, \mathbb{R})$ in the sense of [[Chapter 4 - The Basic Facts of Multivariate Differentiation|Higher-Order Partial Derivatives and Smoothness Classes $C^k(G, \mathbb{R})$]]. Since [[Proof of Continuous Partial Derivatives Imply Differentiability|continuous partial derivatives imply differentiability]], $f$ is therefore differentiable everywhere on $\mathbb{R}^2$.

---
# Proposition 2
On the open set $U = \mathbb{R}^2 \setminus \{(0, 0)\}$, fixing either coordinate in step 2 or step 3 leaves a rational function of the remaining coordinate whose denominator $\bigl((x^1)^2 + (x^2)^2\bigr)^2$ is strictly positive on its open slice. Applying [[Proof of The Linearity of Differentiation|linearity of differentiation]], the [[Proof of the Master Catalog of Elementary Derivatives|elementary derivative formulas]], and the [[Proof of The Quotient Rule of Differentiation|quotient rule]] shows that both mixed second partial derivatives $\partial_{21} f = \partial_2(\partial_1 f)$ and $\partial_{12} f = \partial_1(\partial_2 f)$ exist at every point of $U$ and are rational functions of $(x^1, x^2)$ with denominator $\bigl((x^1)^2 + (x^2)^2\bigr)^4 > 0$, which are therefore continuous everywhere on $U$ by the [[Proof of the Local Properties of Continuous Mappings in R^m|local properties of continuous mappings]].

Along the coordinate axes, evaluating step 2 at $x^1 = 0$ ($x^2 \neq 0$) and step 3 at $x^2 = 0$ ($x^1 \neq 0$), together with step 4 at $(0, 0)$, yields:
$$
\begin{gather}
\partial_1 f(0, t) = -t \qquad \text{and} \qquad \partial_2 f(t, 0) = t \qquad \text{for all } t \in \mathbb{R}. \tag{7}
\end{gather}
$$
Differentiating the identities of step 7 at $t = 0$ establishes that both mixed partial derivatives exist at $(0, 0)$ and take distinct values:
$$
\begin{gather}
\partial_{21} f(0, 0) = \lim_{t \to 0} \frac{\partial_1 f(0, t) - \partial_1 f(0, 0)}{t} = \lim_{t \to 0} \frac{-t - 0}{t} = -1, \qquad \partial_{12} f(0, 0) = \lim_{t \to 0} \frac{\partial_2 f(t, 0) - \partial_2 f(0, 0)}{t} = \lim_{t \to 0} \frac{t - 0}{t} = 1. \tag{8}
\end{gather}
$$
Thus both $\partial_{12} f$ and $\partial_{21} f$ exist everywhere on $\mathbb{R}^2$, and step 8 yields $\frac{\partial^2 f}{\partial x^1 \partial x^2}(0, 0) = \partial_{12} f(0, 0) = 1 \neq -1 = \partial_{21} f(0, 0) = \frac{\partial^2 f}{\partial x^2 \partial x^1}(0, 0)$.

---
# Proposition 3
As verified in Part 2, on the open set $U = \mathbb{R}^2 \setminus \{(0, 0)\}$, the first partial derivatives $\partial_1 f, \partial_2 f$ and both mixed second partial derivatives $\partial_{12} f, \partial_{21} f$ exist everywhere and $\partial_{12} f, \partial_{21} f$ are continuous on $U$. By [[Proof of Clairaut's Theorem on Mixed Partial Derivatives|Clairaut's theorem on mixed partial derivatives]], $\partial_{12} f(x^1, x^2) = \partial_{21} f(x^1, x^2)$ for every $(x^1, x^2) \in U$.

For each $k \in \mathbb{N}$, both points $u_k := (1/k, 0)$ and $v_k := (0, 1/k)$ lie in $U$. Differentiating step 7 at $t = 1/k$ and invoking Clairaut's identity on $U$ gives, for every $k \in \mathbb{N}$:
$$
\begin{gather}
\partial_{21} f(u_k) = \partial_{12} f(u_k) = \left.\frac{d}{dt}(t)\right|_{t = 1/k} = 1, \qquad \partial_{12} f(v_k) = \partial_{21} f(v_k) = \left.\frac{d}{dt}(-t)\right|_{t = 1/k} = -1. \tag{9}
\end{gather}
$$
Both sequences $\{u_k\}_{k=1}^\infty \subset \mathbb{R}^2 \setminus \{(0, 0)\}$ and $\{v_k\}_{k=1}^\infty \subset \mathbb{R}^2 \setminus \{(0, 0)\}$ converge to $(0, 0)$ because $d(u_k, (0, 0)) = d(v_k, (0, 0)) = 1/k \to 0$ as $k \to \infty$. However, step 8 and step 9 yield:
$$
\begin{gather}
\lim_{k \to \infty} \partial_{12} f(v_k) = -1 \neq 1 = \partial_{12} f(0, 0), \qquad \lim_{k \to \infty} \partial_{21} f(u_k) = 1 \neq -1 = \partial_{21} f(0, 0). \tag{10}
\end{gather}
$$
By the [[Proof of the Sequential Characterization of Limits in R^m|sequential characterization of limits]] and the [[Proof of the Uniqueness and Ultimate Boundedness of Limits in R^n|uniqueness of limits]], neither $\lim_{(x^1, x^2) \to (0, 0)} \partial_{12} f(x^1, x^2) = \partial_{12} f(0, 0)$ nor $\lim_{(x^1, x^2) \to (0, 0)} \partial_{21} f(x^1, x^2) = \partial_{21} f(0, 0)$ holds (indeed, neither limit exists at $(0, 0)$). Therefore, both $\partial_{12} f$ and $\partial_{21} f$ are discontinuous at $(0, 0)$.
$$\textbf{Q.E.D.}$$
