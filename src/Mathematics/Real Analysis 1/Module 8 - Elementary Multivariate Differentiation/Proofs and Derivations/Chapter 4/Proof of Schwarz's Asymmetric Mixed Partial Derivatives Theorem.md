---
dg-publish: true
---
Let $m \in \mathbb{N}$ with $m \ge 2$, let $U \subseteq \mathbb{R}^m$ be an open neighborhood of $x \in \mathbb{R}^m$, and let $i, j \in \{1, \dots, m\}$ be distinct coordinate indices ($i \neq j$). Assume that $f : U \to \mathbb{R}$ possesses both first partial derivatives $\partial_i f$ and $\partial_j f$ everywhere on $U$, and suppose first that the mixed second partial derivative $\partial_{ji} f = \partial_j(\partial_i f)$ exists everywhere on $U$ and is continuous at $x$. Equip $\mathbb{R}^m$ with its standard Euclidean norm $\|\cdot\|_2$ and standard orthonormal basis $\{e_1, \dots, e_m\}$ ([[Chapter 1 - The Linear Structure on R^m]]).

Because $U$ is open in $\mathbb{R}^m$ and $x \in U$, there exists $r > 0$ such that $B(x; r) \subseteq U$ ([[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets]]). Let $\varepsilon > 0$ be an arbitrary error tolerance. Because $\partial_{ji} f : U \to \mathbb{R}$ is continuous at $x$, there exists a radius $\delta \in (0, r]$ such that for every $y \in U$ with $\|y - x\|_2 < \delta$:
$$
\begin{gather}
\bigl|\partial_{ji} f(y) - \partial_{ji} f(x)\bigr| < \frac{\varepsilon}{2}. \tag{1}
\end{gather}
$$

Fix arbitrary non-zero increments $h^i, h^j \in \mathbb{R} \setminus \{0\}$ satisfying $|h^i| < \frac{\delta}{\sqrt{2}}$ and $|h^j| < \frac{\delta}{\sqrt{2}}$. Because $i \neq j$, the basis vectors $e_i$ and $e_j$ are orthogonal, so every point $x + t h^i e_i + s h^j e_j$ with $(t, s) \in [0, 1]^2$ satisfies:
$$
\begin{gather}
\|(x + t h^i e_i + s h^j e_j) - x\|_2 = \sqrt{t^2 (h^i)^2 + s^2 (h^j)^2} \le \sqrt{(h^i)^2 + (h^j)^2} < \sqrt{\frac{\delta^2}{2} + \frac{\delta^2}{2}} = \delta \le r, \tag{2}
\end{gather}
$$
placing the entire closed rectangle $\{x + t h^i e_i + s h^j e_j \mid t, s \in [0, 1]\}$ inside $B(x; \delta) \subseteq B(x; r) \subseteq U$.

Define the rectangular finite difference:
$$
\begin{gather}
F(h^i, h^j) := f(x + h^i e_i + h^j e_j) - f(x + h^i e_i) - f(x + h^j e_j) + f(x). \tag{3}
\end{gather}
$$
Consider the slice function $\phi : [0, 1] \to \mathbb{R}$ given by $\phi(t) := f(x + t h^i e_i + h^j e_j) - f(x + t h^i e_i)$ for $t \in [0, 1]$. For every $t \in [0, 1]$, step 2 places $p_1(t) := x + t h^i e_i + h^j e_j$ and $p_0(t) := x + t h^i e_i$ inside $B(x; r) \subseteq U$; because $\partial_i f$ exists everywhere on $U$ and $h^i \neq 0$, rescaling difference quotients by $h^i$ via Theorem 1 and Theorem 2 of [[Proof of Arithmetic Operations on Limits]] gives:
$$
\begin{gather}
\phi'(t) = h^i \bigl(\partial_i f(x + t h^i e_i + h^j e_j) - \partial_i f(x + t h^i e_i)\bigr) \qquad \text{for all } t \in [0, 1]. \tag{4}
\end{gather}
$$
Hence $\phi$ is differentiable on $[0, 1]$ ([[Proof of the Equivalence of Differentiability and Derivative Existence]]) and continuous on $[0, 1]$ by [[Proof that Differentiability Implies Continuity]] (Module 5, Chapter 1). Applying [[Proof of Lagrange's Finite-Increment Theorem]] (Module 5, Chapter 3) to $\phi$ on $[0, 1]$ ($0 < 1$) yields $\theta_1 \in (0, 1)$ such that:
$$
\begin{gather}
F(h^i, h^j) = \phi(1) - \phi(0) = h^i \bigl(\partial_i f(x + \theta_1 h^i e_i + h^j e_j) - \partial_i f(x + \theta_1 h^i e_i)\bigr). \tag{5}
\end{gather}
$$
Define next $\psi : [0, 1] \to \mathbb{R}$ by $\psi(s) := \partial_i f(x + \theta_1 h^i e_i + s h^j e_j)$ for $s \in [0, 1]$. By step 2, $x + \theta_1 h^i e_i + s h^j e_j \in B(x; r) \subseteq U$ for all $s \in [0, 1]$. Because $\partial_{ji} f = \partial_j(\partial_i f)$ exists everywhere on $U$ (without assuming existence of $\partial_{ij} f$) and $h^j \neq 0$, $\psi$ is differentiable on $[0, 1]$ with $\psi'(s) = h^j\,\partial_{ji} f(x + \theta_1 h^i e_i + s h^j e_j)$ and continuous on $[0, 1]$ by [[Proof that Differentiability Implies Continuity]]. Applying [[Proof of Lagrange's Finite-Increment Theorem]] to $\psi$ on $[0, 1]$ yields $\theta_2 \in (0, 1)$ such that $\psi(1) - \psi(0) = \psi'(\theta_2)$. Substituting into step 5 and dividing by $h^i h^j \neq 0$ produces:
$$
\begin{gather}
\frac{F(h^i, h^j)}{h^i h^j} = \partial_{ji} f(x + \theta_1 h^i e_i + \theta_2 h^j e_j). \tag{6}
\end{gather}
$$

By step 2, the intermediate point $y := x + \theta_1 h^i e_i + \theta_2 h^j e_j$ lies in $B(x; \delta) \subseteq U$. Combining step 1 and step 6 gives the uniform bound:
$$
\begin{gather}
\left|\frac{F(h^i, h^j)}{h^i h^j} - \partial_{ji} f(x)\right| < \frac{\varepsilon}{2} \qquad \text{for all } 0 < |h^i| < \frac{\delta}{\sqrt{2}} \text{ and } 0 < |h^j| < \frac{\delta}{\sqrt{2}}, \tag{7}
\end{gather}
$$
which rewrites equivalently as:
$$
\begin{gather}
\partial_{ji} f(x) - \frac{\varepsilon}{2} < \frac{F(h^i, h^j)}{h^i h^j} < \partial_{ji} f(x) + \frac{\varepsilon}{2} \qquad \text{for all } 0 < |h^i| < \frac{\delta}{\sqrt{2}} \text{ and } 0 < |h^j| < \frac{\delta}{\sqrt{2}}. \tag{8}
\end{gather}
$$

Now hold $h^i$ fixed with $0 < |h^i| < \frac{\delta}{\sqrt{2}}$ and take the limit as $h^j \to 0$ over the punctured filter base $\mathcal{B}_0 := \bigl\{\mathring{B}_{\mathbb{R}}(0; \eta) \;\big|\; 0 < \eta \le \frac{\delta}{\sqrt{2}}\bigr\}$. Regrouping step 3 for $0 < |h^j| < \frac{\delta}{\sqrt{2}}$ yields:
$$
\begin{gather}
\frac{F(h^i, h^j)}{h^i h^j} = \frac{1}{h^i}\left(\frac{f(x + h^i e_i + h^j e_j) - f(x + h^i e_i)}{h^j} - \frac{f(x + h^j e_j) - f(x)}{h^j}\right). \tag{9}
\end{gather}
$$
Because both $x + h^i e_i$ and $x$ belong to $B(x; \delta) \subseteq U$ and $\partial_j f$ exists everywhere on $U$, the limits of the two inner difference quotients in step 9 as $h^j \to 0$ exist and equal $\partial_j f(x + h^i e_i)$ and $\partial_j f(x)$, respectively. By Theorem 1 of [[Proof of General Limit Properties]] and Theorems 1–2 of [[Proof of Arithmetic Operations on Limits]] (Module 3, Chapter 2), passing to the limit as $h^j \to 0$ in step 9 establishes:
$$
\begin{gather}
\lim_{h^j \to 0} \frac{F(h^i, h^j)}{h^i h^j} = \frac{\partial_j f(x + h^i e_i) - \partial_j f(x)}{h^i}. \tag{10}
\end{gather}
$$
Applying Theorem 2 (passage to the limit in non-strict inequalities) of [[Proof of Passage to Limit and Inequalities]] (Module 3, Chapter 2) to step 8 together with step 10 preserves the upper and lower bounds in the limit as $h^j \to 0$:
$$
\begin{gather}
\partial_{ji} f(x) - \frac{\varepsilon}{2} \le \frac{\partial_j f(x + h^i e_i) - \partial_j f(x)}{h^i} \le \partial_{ji} f(x) + \frac{\varepsilon}{2} \qquad \text{for all } 0 < |h^i| < \frac{\delta}{\sqrt{2}}, \tag{11}
\end{gather}
$$
whence:
$$
\begin{gather}
\left|\frac{\partial_j f(x + h^i e_i) - \partial_j f(x)}{h^i} - \partial_{ji} f(x)\right| \le \frac{\varepsilon}{2} < \varepsilon \qquad \text{for all } 0 < |h^i| < \frac{\delta}{\sqrt{2}}. \tag{12}
\end{gather}
$$
Because $\varepsilon > 0$ was arbitrary and step 12 holds for every $h^i \in \mathbb{R}$ with $0 < |h^i| < \frac{\delta}{\sqrt{2}}$ (where $x + h^i e_i \in U$ by step 2), the $\varepsilon$–$\delta$ definition of the limit proves that $\partial_{ij} f(x) = \partial_i(\partial_j f)(x)$ exists as a finite real number and satisfies:
$$
\begin{gather}
\frac{\partial^2 f}{\partial x^i \partial x^j}(x) = \partial_{ij} f(x) := \lim_{h^i \to 0} \frac{\partial_j f(x + h^i e_i) - \partial_j f(x)}{h^i} = \partial_{ji} f(x) = \frac{\partial^2 f}{\partial x^j \partial x^i}(x). \tag{13}
\end{gather}
$$

Symmetrically, if $\partial_{ij} f$ exists everywhere on $U$ and is continuous at $x$, interchanging the roles of the distinct indices $i$ and $j$ in steps 1–13 proves that $\partial_{ji} f(x)$ exists at $x$ and equals $\partial_{ij} f(x)$.

$$\textbf{Q.E.D.}$$
