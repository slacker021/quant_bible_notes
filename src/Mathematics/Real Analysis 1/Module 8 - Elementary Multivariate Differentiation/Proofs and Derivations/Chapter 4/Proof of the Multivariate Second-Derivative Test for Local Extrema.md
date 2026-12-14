---
dg-publish: true
---
Let $m \in \mathbb{N}$, let $U(x_0) \subseteq \mathbb{R}^m$ be an open neighborhood of $x_0 = (x_0^1, \dots, x_0^m) \in \mathbb{R}^m$, and let $f \in C^2\bigl(U(x_0), \mathbb{R}\bigr)$ have $x_0$ as a [[Chapter 4 - The Basic Facts of Multivariate Differentiation|critical point]], so that $\nabla f(x_0) = 0$ and $\partial_1 f(x_0) = \cdots = \partial_m f(x_0) = 0$. Equip $\mathbb{R}^m$ with its [[Chapter 1 - The Linear Structure on R^m|standard Euclidean norm]] $\|\cdot\|_2$ and metric $d(x, y) = \|x - y\|_2$.

Because $f \in C^2\bigl(U(x_0), \mathbb{R}\bigr)$, [[Proof of Clairaut's Theorem on Mixed Partial Derivatives|Clairaut's Theorem on Mixed Partial Derivatives]] guarantees that $\partial_{ij} f(x_0) = \partial_{ji} f(x_0)$ for all $i, j \in \{1, \dots, m\}$, so the Hessian matrix $H_f(x_0) \in \mathbb{R}^{m, m}$ is symmetric, with quadratic form
$$
\begin{gather}
q_{H_f(x_0)}(h) := h^{\mathrm{t}} H_f(x_0) h = \sum_{i,j=1}^m \frac{\partial^2 f}{\partial x^i \partial x^j}(x_0)\,h^i h^j \qquad (h \in \mathbb{R}^m). \tag{1}
\end{gather}
$$
Because $U(x_0)$ is open in $\mathbb{R}^m$ and $x_0 \in U(x_0)$, there exists $r > 0$ such that the [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|open ball]] $B(x_0; r) \subseteq U(x_0)$. Applying the [[Proof of the Multivariate Taylor Formula with Peano Remainder|Multivariate Taylor Formula with Peano Remainder]] ($n = 2$) to $f$ at $x_0$ together with $\partial_i f(x_0) = 0$ ($i \in \{1, \dots, m\}$) yields, for all $h \in B(0; r)$:
$$
\begin{gather}
f(x_0 + h) - f(x_0) = \frac{1}{2}\,q_{H_f(x_0)}(h) + \alpha(h), \qquad \alpha(h) = o\bigl(\|h\|_2^2\bigr) \quad \text{as } h \to 0. \tag{2}
\end{gather}
$$
For $h \in \mathring{B}(0; r) := B(0; r) \setminus \{0\}$, set $u := \frac{h}{\|h\|_2} \in S(0; 1) := \{v \in \mathbb{R}^m \mid \|v\|_2 = 1\}$ and $\varepsilon(h) := \frac{2\alpha(h)}{\|h\|_2^2}$. Since $q_{H_f(x_0)}(h) = q_{H_f(x_0)}\bigl(\|h\|_2 u\bigr) = \|h\|_2^2\,q_{H_f(x_0)}(u)$ by homogeneity of step 1, step 2 rewrites as:
$$
\begin{gather}
f(x_0 + h) - f(x_0) = \frac{1}{2}\,\|h\|_2^2\Bigl(q_{H_f(x_0)}(u) + \varepsilon(h)\Bigr) \qquad \text{for all } h \in \mathring{B}(0; r). \tag{3}
\end{gather}
$$
Because $\alpha(h) = o\bigl(\|h\|_2^2\bigr)$ as $h \to 0$, the [[Chapter 1 - The Linear Structure on R^m|Landau Asymptotic Comparison (o and O) for Vector-Valued Mappings over a Filter Base]] implies $\lim_{h \to 0} \varepsilon(h) = 0$.

Next establish the compactness of $S(0; 1)$ and extrema of $q_{H_f(x_0)}$ on $S(0; 1)$:
- Because $m \in \mathbb{N}$ ($m \ge 1$), $(1, 0, \dots, 0) \in S(0; 1)$, so $S(0; 1)$ is non-empty. By Part 3 of the [[Proof of the Topological Classification of Euclidean Balls, Exteriors, and Spheres|topological classification of Euclidean balls, exteriors, and spheres]], $S(0; 1)$ is closed in $\mathbb{R}^m$, and $d(0, u) = 1 < 2$ for every $u \in S(0; 1)$ shows that $S(0; 1)$ is bounded; hence $S(0; 1)$ is compact in $\mathbb{R}^m$ by the [[Proof of the Heine-Borel Characterization of Compactness in R^m|Heine-Borel Characterization of Compactness in R^m]].
- Each coordinate projection $h \mapsto h^i$ is [[Proof of the Coordinatewise Characterization of Continuity in R^n|continuous on $\mathbb{R}^m$]], so the finite linear combination of products in step 1 is continuous on $\mathbb{R}^m$ (and hence on $S(0; 1)$) by Part 5 of the [[Proof of the Local Properties of Continuous Mappings in R^m|local properties of continuous mappings in R^m]].
- By Part 3 of the [[Proof of the Global Properties of Continuous Mappings on Compact Sets|global properties of continuous mappings on compact sets]], the restriction of $q_{H_f(x_0)}$ to $S(0; 1)$ attains its global minimum $\mu_{\min}$ at some $e_{\min} \in S(0; 1)$ and its global maximum $\mu_{\max}$ at some $e_{\max} \in S(0; 1)$:
  $$
  \begin{gather}
  \mu_{\min} := q_{H_f(x_0)}(e_{\min}) \le q_{H_f(x_0)}(u) \le q_{H_f(x_0)}(e_{\max}) =: \mu_{\max} \qquad \text{for all } u \in S(0; 1). \tag{4}
  \end{gather}
  $$

---
# Part 1
Assume that $H_f(x_0)$ is positive definite. Because $e_{\min} \in S(0; 1)$ satisfies $\|e_{\min}\|_2 = 1 \neq 0$, step 4 gives $\mu_{\min} = q_{H_f(x_0)}(e_{\min}) > 0$. Since $\lim_{h \to 0} \varepsilon(h) = 0$, there exists $\delta \in (0, r)$ such that $|\varepsilon(h)| < \frac{\mu_{\min}}{2}$ for all $h \in \mathring{B}(0; \delta)$.

Let $x \in B(x_0; \delta) \setminus \{x_0\}$ be arbitrary, and set $h := x - x_0 \in \mathring{B}(0; \delta) \subseteq \mathring{B}(0; r)$ and $u := \frac{h}{\|h\|_2} \in S(0; 1)$. Combining step 3, step 4, and $\varepsilon(h) > -\frac{\mu_{\min}}{2}$ produces:
$$
\begin{gather}
f(x) - f(x_0) = \frac{1}{2}\,\|h\|_2^2\Bigl(q_{H_f(x_0)}(u) + \varepsilon(h)\Bigr) > \frac{1}{2}\,\|h\|_2^2\left(\mu_{\min} - \frac{\mu_{\min}}{2}\right) = \frac{\mu_{\min}}{4}\,\|h\|_2^2 > 0. \tag{5}
\end{gather}
$$
Because $B(x_0; \delta) \subseteq U(x_0)$ and step 5 gives $f(x) > f(x_0)$ for every $x \in B(x_0; \delta) \setminus \{x_0\}$, $x_0$ is a strict local minimum of $f$.

---
# Part 2
Assume that $H_f(x_0)$ is negative definite. Because $e_{\max} \in S(0; 1)$ satisfies $\|e_{\max}\|_2 = 1 \neq 0$, step 4 gives $\mu_{\max} = q_{H_f(x_0)}(e_{\max}) < 0$, so $|\mu_{\max}| = -\mu_{\max} > 0$. Since $\lim_{h \to 0} \varepsilon(h) = 0$, there exists $\delta \in (0, r)$ such that $|\varepsilon(h)| < \frac{|\mu_{\max}|}{2} = -\frac{\mu_{\max}}{2}$ for all $h \in \mathring{B}(0; \delta)$.

Let $x \in B(x_0; \delta) \setminus \{x_0\}$ be arbitrary, and set $h := x - x_0 \in \mathring{B}(0; \delta) \subseteq \mathring{B}(0; r)$ and $u := \frac{h}{\|h\|_2} \in S(0; 1)$. Combining step 3, step 4, and $\varepsilon(h) < -\frac{\mu_{\max}}{2}$ produces:
$$
\begin{gather}
f(x) - f(x_0) = \frac{1}{2}\,\|h\|_2^2\Bigl(q_{H_f(x_0)}(u) + \varepsilon(h)\Bigr) < \frac{1}{2}\,\|h\|_2^2\left(\mu_{\max} - \frac{\mu_{\max}}{2}\right) = \frac{\mu_{\max}}{4}\,\|h\|_2^2 < 0. \tag{6}
\end{gather}
$$
Because $B(x_0; \delta) \subseteq U(x_0)$ and step 6 gives $f(x) < f(x_0)$ for every $x \in B(x_0; \delta) \setminus \{x_0\}$, $x_0$ is a strict local maximum of $f$.

---
# Part 3
Assume that $H_f(x_0)$ is indefinite, so there exist $h_+, h_- \in \mathbb{R}^m$ with $q_{H_f(x_0)}(h_+) > 0$ and $q_{H_f(x_0)}(h_-) < 0$. Because $q_{H_f(x_0)}(0) = 0$, both $h_+ \neq 0$ and $h_- \neq 0$. Setting $u_+ := \frac{h_+}{\|h_+\|_2} \in S(0; 1)$ and $u_- := \frac{h_-}{\|h_-\|_2} \in S(0; 1)$ gives, by step 4 and quadratic homogeneity:
$$
\begin{gather}
\mu_{\min} \le q_{H_f(x_0)}(u_-) = \frac{q_{H_f(x_0)}(h_-)}{\|h_-\|_2^2} < 0 < \frac{q_{H_f(x_0)}(h_+)}{\|h_+\|_2^2} = q_{H_f(x_0)}(u_+) \le \mu_{\max}. \tag{7}
\end{gather}
$$

Let $\delta > 0$ be an arbitrary radius. Because $\lim_{h \to 0} \varepsilon(h) = 0$ and $\eta_0 := \frac{1}{2}\min\bigl(|\mu_{\min}|, \mu_{\max}\bigr) > 0$ by step 7, there exists $\delta_1 \in \bigl(0, \min(\delta, r)\bigr)$ such that $|\varepsilon(h)| < \eta_0$ for all $h \in \mathring{B}(0; \delta_1)$. Choose $t := \frac{\delta_1}{2} \in (0, \delta_1)$, and define:
$$
\begin{gather}
x_+ := x_0 + t e_{\max}, \qquad x_- := x_0 + t e_{\min}. \tag{8}
\end{gather}
$$
Since $\|e_{\max}\|_2 = \|e_{\min}\|_2 = 1$, both displacements $h_+^* := t e_{\max}$ and $h_-^* := t e_{\min}$ have Euclidean norm $t \in (0, \delta_1) \subset (0, \min(\delta, r))$, so $x_+, x_- \in B(x_0; \delta) \cap U(x_0)$. Evaluating step 3 at $x_+$ and $x_-$ in step 8 with $|\varepsilon(h_\pm^*)| < \eta_0 \le \frac{1}{2}\mu_{\max}$ and $|\varepsilon(h_\pm^*)| < \eta_0 \le \frac{1}{2}|\mu_{\min}|$ gives:
$$
\begin{align}
f(x_+) - f(x_0) &= \frac{t^2}{2}\bigl(\mu_{\max} + \varepsilon(t e_{\max})\bigr) > \frac{t^2}{2}\left(\mu_{\max} - \frac{\mu_{\max}}{2}\right) = \frac{\mu_{\max}}{4}\,t^2 > 0, \nonumber \\[2mm]
f(x_-) - f(x_0) &= \frac{t^2}{2}\bigl(\mu_{\min} + \varepsilon(t e_{\min})\bigr) < \frac{t^2}{2}\left(\mu_{\min} - \frac{\mu_{\min}}{2}\right) = \frac{\mu_{\min}}{4}\,t^2 < 0. \tag{9}
\end{align}
$$
Because every open ball $B(x_0; \delta)$ ($\delta > 0$) contains points $x_+, x_- \in U(x_0)$ satisfying step 9, $x_0$ is neither a local minimum nor a local maximum of $f$ (so $x_0$ is a saddle point).
$$\textbf{Q.E.D.}$$