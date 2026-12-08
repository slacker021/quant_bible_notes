---
dg-publish: true
---
Let $m \in \mathbb{N}$, let $E \subseteq \mathbb{R}^m$ be a subset, and let $x = (x^1, \dots, x^m) \in \operatorname{int}(E)$ be an interior point of $E$. Equip $\mathbb{R}^m$ with its [[Chapter 1 - The Linear Structure on R^m|standard Euclidean norm $\|\cdot\|_2$ and standard basis $\{e_1, \dots, e_m\}$]].

---
# Part 1
Assume that $f : E \to \mathbb{R}$ possesses all $m$ partial derivatives $\partial_1 f, \dots, \partial_m f$ everywhere on an open neighborhood $U(x) \subseteq E$ of $x$, and that every partial derivative $\partial_i f : U(x) \to \mathbb{R}$ ($i \in \{1, \dots, m\}$) is continuous at $x$.

Because $U(x)$ is [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|open in $\mathbb{R}^m$]] and $x \in U(x)$, there exists a radius $r > 0$ such that $B(x; r) \subseteq U(x) \subseteq E$. Equivalently, $B(0; r) \subseteq E - x := \{h \in \mathbb{R}^m \mid x + h \in E\}$, and $x \in E \cap E'$ is a limit point of $E$ with [[Chapter 2 - Limits and Continuity of Functions of Several Variables|punctured displacement filter base]] $\mathcal{B}_{E - x}(0) := \{(E - x) \cap \mathring{B}(0; \delta) \mid \delta > 0\}$.

Define the candidate linear functional $L(x) : T_x\mathbb{R}^m \to \mathbb{R}$ (under [[Chapter 2 - The Differential of a Function of Several Variables|$T_x\mathbb{R}^m \cong \mathbb{R}^m$]]) by:
$$
\begin{gather}
L(x)h := \sum_{i=1}^m \frac{\partial f}{\partial x^i}(x)\,h^i = \partial_i f(x)\,h^i \qquad \text{for all } h = (h^1, \dots, h^m) \in T_x\mathbb{R}^m. \tag{1}
\end{gather}
$$
By [[Proof of the Coordinatewise Characterization of Linearity in Arbitrary Bases|the coordinatewise characterization of linearity]] (Part 3, with $n = 1$, standard basis $\{e_1, \dots, e_m\}$, and $1$-by-$m$ matrix $\bigl(\partial_1 f(x) \;\; \cdots \;\; \partial_m f(x)\bigr)$), $L(x) \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}) = (T_x\mathbb{R}^m)'$. Define the remainder function $R : E - x \to \mathbb{R}$ by:
$$
\begin{gather}
R(h) := f(x + h) - f(x) - L(x)h \qquad \text{for all } h \in E - x. \tag{2}
\end{gather}
$$

Fix an arbitrary displacement $h = (h^1, \dots, h^m) \in B(0; r)$. Define the telescoping chain of points $p_0, p_1, \dots, p_m \in \mathbb{R}^m$ by setting $p_0 := x + h$, $p_m := x$, and for each $i \in \{1, \dots, m - 1\}$:
$$
\begin{gather}
p_i := (x^1, \dots, x^i, x^{i+1} + h^{i+1}, \dots, x^m + h^m) = x + \sum_{k = i + 1}^m h^k e_k. \tag{3}
\end{gather}
$$
For every $i \in \{1, \dots, m\}$, step 3 satisfies $p_{i-1} - p_i = h^i e_i$ (taking the empty sum in step 3 as $0$ when $i = m$). Moreover, for every $i \in \{1, \dots, m\}$ and every $t \in [0, 1]$, the point $p_i + t h^i e_i$ on the closed segment $[p_i, p_{i-1}]$ obeys the Euclidean norm bound:
$$
\begin{gather}
\|(p_i + t h^i e_i) - x\|_2 = \sqrt{(t h^i)^2 + \sum_{k = i + 1}^m (h^k)^2} \le \sqrt{\sum_{k=1}^m (h^k)^2} = \|h\|_2 < r, \tag{4}
\end{gather}
$$
so $[p_i, p_{i-1}] \subseteq B(x; r) \subseteq U(x) \subseteq E$ for all $i \in \{1, \dots, m\}$. Decompose the increment $f(x + h) - f(x)$ into a telescoping sum along step 3:
$$
\begin{gather}
f(x + h) - f(x) = f(p_0) - f(p_m) = \sum_{i=1}^m \bigl(f(p_{i-1}) - f(p_i)\bigr). \tag{5}
\end{gather}
$$

Fix an arbitrary index $i \in \{1, \dots, m\}$ and analyze the $i$-th summand in step 5 across two cases:
- **Case 1 ($h^i = 0$):** Here $p_{i-1} = p_i$, so $f(p_{i-1}) - f(p_i) = 0$. Setting $q_i := x \in B(x; r)$ and $\alpha_i(h) := 0$ yields $f(p_{i-1}) - f(p_i) = \partial_i f(x)\,h^i + \alpha_i(h)\,h^i$ with $\|q_i - x\|_2 = 0 \le \|h\|_2$.
- **Case 2 ($h^i \neq 0$):** Let $a_i := \min(0, h^i)$ and $b_i := \max(0, h^i)$, so $[a_i, b_i] \subset \mathbb{R}$ is a non-degenerate compact interval ($a_i < b_i$) with endpoints $0$ and $h^i$. Define the coordinate slice $\psi_i : [a_i, b_i] \to \mathbb{R}$ by $\psi_i(s) := f(p_i + s e_i)$. For every $s \in [a_i, b_i]$, writing $s = t h^i$ with $t := s / h^i \in [0, 1]$ places $p_i + s e_i \in [p_i, p_{i-1}] \subseteq B(x; r) \subseteq U(x)$ by step 4. Because $U(x)$ is open and $\partial_i f$ exists everywhere on $U(x)$, for every $s_0 \in [a_i, b_i]$ the point $p_i + s_0 e_i \in U(x)$ admits a radius $\eta > 0$ with $p_i + (s_0 + \tau)e_i \in U(x)$ for $|\tau| < \eta$, so $\psi_i'(s_0) = \partial_i f(p_i + s_0 e_i)$ exists as a finite real number; hence $\psi_i$ is [[Proof of the Equivalence of Differentiability and Derivative Existence|differentiable on $[a_i, b_i]$]] and [[Proof that Differentiability Implies Continuity|continuous on $[a_i, b_i]$]]. Applying [[Proof of Lagrange's Finite-Increment Theorem|Lagrange's Finite-Increment Theorem]] to $\psi_i$ on $[a_i, b_i]$ produces an intermediate point $\xi_i \in (a_i, b_i)$ such that $\psi_i(b_i) - \psi_i(a_i) = \psi_i'(\xi_i)(b_i - a_i)$. Whether $h^i > 0$ (so $a_i = 0$, $b_i = h^i$) or $h^i < 0$ (so $a_i = h^i$, $b_i = 0$, and negating both sides switches $b_i - a_i$ to $h^i$), this yields $\psi_i(h^i) - \psi_i(0) = \psi_i'(\xi_i)\,h^i$. Setting $\theta_i := \xi_i / h^i \in (0, 1)$, $q_i := p_i + \theta_i h^i e_i = p_i + \xi_i e_i \in B(x; r)$, and $\alpha_i(h) := \partial_i f(q_i) - \partial_i f(x)$ gives:
  $$
  \begin{gather}
  f(p_{i-1}) - f(p_i) = \partial_i f(q_i)\,h^i = \partial_i f(x)\,h^i + \alpha_i(h)\,h^i, \tag{6}
  \end{gather}
  $$
  where step 4 ensures $\|q_i - x\|_2 \le \|h\|_2$.

Substituting step 1 and step 6 (which holds in both Case 1 and Case 2) into step 2 and step 5 yields:
$$
\begin{gather}
R(h) = \sum_{i=1}^m \bigl(\partial_i f(x)\,h^i + \alpha_i(h)\,h^i\bigr) - \sum_{i=1}^m \partial_i f(x)\,h^i = \sum_{i=1}^m \alpha_i(h)\,h^i \qquad \text{for all } h \in B(0; r). \tag{7}
\end{gather}
$$
By [[Proof of the Equivalence Inequalities for Euclidean, Max, and Taxicab Norms on R^m|the norm equivalence inequalities]] (Part 2), every coordinate satisfies $|h^i| \le \|h\|_2$ ($i \in \{1, \dots, m\}$). Applying the triangle inequality to step 7 produces:
$$
\begin{gather}
|R(h)| \le \sum_{i=1}^m |\alpha_i(h)|\,|h^i| \le \left(\sum_{i=1}^m |\alpha_i(h)|\right)\|h\|_2 \qquad \text{for all } h \in B(0; r). \tag{8}
\end{gather}
$$

Let $\varepsilon > 0$ be an arbitrary tolerance. Because each partial derivative $\partial_i f : U(x) \to \mathbb{R}$ ($i \in \{1, \dots, m\}$) is continuous at $x$, there exists $\delta_i \in (0, r]$ such that for all $y \in U(x)$ with $\|y - x\|_2 < \delta_i$, one has $|\partial_i f(y) - \partial_i f(x)| < \frac{\varepsilon}{m}$. Define $\delta := \min_{1 \le i \le m} \delta_i \in (0, r]$. For every displacement $h \in (E - x) \cap \mathring{B}(0; \delta) = \mathring{B}(0; \delta) \subseteq B(0; r)$, every intermediate point $q_i \in B(x; r) \subseteq U(x)$ satisfies $\|q_i - x\|_2 \le \|h\|_2 < \delta \le \delta_i$, whence $|\alpha_i(h)| = |\partial_i f(q_i) - \partial_i f(x)| < \frac{\varepsilon}{m}$ for every $i \in \{1, \dots, m\}$ (including Case 1 where $|\alpha_i(h)| = 0 < \frac{\varepsilon}{m}$). Dividing step 8 by $\|h\|_2 > 0$ yields:
$$
\begin{gather}
\frac{|R(h)|}{\|h\|_2} \le \sum_{i=1}^m |\alpha_i(h)| < \sum_{i=1}^m \frac{\varepsilon}{m} = \varepsilon \qquad \text{for all } h \in (E - x) \cap \mathring{B}(0; \delta). \tag{9}
\end{gather}
$$
Because $\varepsilon > 0$ was arbitrary, step 9 demonstrates that [[Chapter 1 - The Linear Structure on R^m|$R(h) = o(\|h\|_2)$]] over $\mathcal{B}_{E - x}(0)$. Together with step 1 and step 2, this proves that $f$ is differentiable at $x$, and by [[Proof of Partial Derivative Representation of the Differential of a Real-Valued Function|the partial derivative representation of the differential]] its unique differential $df(x) = L(x)$ satisfies step 1.

---
# Part 2
Assume now that $G \subseteq \mathbb{R}^m$ is an open set and that $f = (f^1, \dots, f^n) : G \to \mathbb{R}^n$ possesses partial derivatives $\partial_i f^j : G \to \mathbb{R}$ continuous on $G$ for every $i \in \{1, \dots, m\}$ and $j \in \{1, \dots, n\}$.

Fix an arbitrary point $x \in G$. Because $G$ is open in $\mathbb{R}^m$, $x \in \operatorname{int}(G) = G$, and $U(x) := G \subseteq G$ is an open neighborhood of $x$ on which every partial derivative $\partial_i f^j$ ($i \in \{1, \dots, m\}$, $j \in \{1, \dots, n\}$) exists and is continuous at $x$. Applying Part 1 to each scalar coordinate function $f^j : G \to \mathbb{R}$ proves that every $f^j$ ($j \in \{1, \dots, n\}$) is differentiable at $x$. Since $x \in \operatorname{int}(G) \subseteq G \cap G'$, [[Proof of the Coordinatewise Characterization of Differentiability in R^n|the coordinatewise characterization of differentiability]] (Part 2) guarantees that $f : G \to \mathbb{R}^n$ is differentiable at $x$. Because $x \in G$ was arbitrary, $f$ is differentiable at every point of $G$.
$$\textbf{Q.E.D.}$$
