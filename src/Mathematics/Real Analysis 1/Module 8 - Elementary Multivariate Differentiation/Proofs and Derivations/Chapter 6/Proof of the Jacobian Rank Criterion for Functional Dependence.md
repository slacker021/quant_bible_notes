---
dg-publish: true
---
Let $m, n \in \mathbb{N}$, let $p \in \mathbb{N} \cup \{\infty\}$ with $p \ge 1$, let $U \subseteq \mathbb{R}^m$ be an open neighborhood of $x_0 \in \mathbb{R}^m$, and let $f = (f^1, \dots, f^n) \in C^p(U, \mathbb{R}^n)$ with $y_0 := f(x_0) \in \mathbb{R}^n$. Assume that the Jacobi matrix $J_f(x) \in \mathbb{R}^{n, m}$ has constant rank $k \in \{0, 1, \dots, \min\{m, n\}\}$ for every $x \in U$. Equip $\mathbb{R}^m$, $\mathbb{R}^n$, and $\mathbb{R}^k$ with their [[Chapter 1 - The Linear Structure on R^m|standard bases]] and [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|standard Euclidean norms and metrics]].

Because $U$ is open in $\mathbb{R}^m$ and $f \in C^p(U, \mathbb{R}^n) \subseteq C^1(U, \mathbb{R}^n)$, [[Proof of Continuous Partial Derivatives Imply Differentiability|continuity of the partial derivatives]] ensures that $f$ is differentiable everywhere on $U$, and the [[Chapter 6 - Some Corollaries of the Implicit Function Theorem|Rank of a Differentiable Mapping at a Point]] together with [[Proof of Equality of Range Dimension and Matrix Rank|the equality of range dimension and matrix rank]] gives $\operatorname{rank} f(x) = \operatorname{rank} J_f(x) = k$ throughout $U$.

---
# Proposition 1
Assume that $k = n$ (which forces $n \le \min\{m, n\} \le m$, so $m \ge n$). Note also that if $\operatorname{rank} J_f(x_0) = n$ is assumed only at the single point $x_0 \in U$, then because $n = \min\{m, n\}$ and $f \in C^1(U, \mathbb{R}^n)$, [[Proof of Lower Semicontinuity of the Rank of a Smooth Mapping|lower semicontinuity of the rank]] immediately supplies an open neighborhood $U_0 \subseteq U$ of $x_0$ on which $\operatorname{rank} J_f(x) = n$ identically.

To verify [[Chapter 6 - Some Corollaries of the Implicit Function Theorem|Functional Independence and Functional Dependence]], let $V \subseteq \mathbb{R}^n$ be an arbitrary open neighborhood of $y_0 = f(x_0)$, let $F \in C(V, \mathbb{R})$, and let $W \subseteq U$ be an arbitrary open neighborhood of $x_0$ satisfying $f(W) \subseteq V$ and:
$$
\begin{gather}
F\bigl(f^1(x), \dots, f^n(x)\bigr) = 0 \qquad \text{for all } x \in W. \tag{1}
\end{gather}
$$
Because $m \ge n$, $f \in C^p(U, \mathbb{R}^n)$, $\operatorname{rank} f(x_0) = n$, and $W \subseteq U$ is an open neighborhood of $x_0$, [[Proof of Local Openness of Smooth Submersions|local openness of smooth submersions]] guarantees that $y_0 = f(x_0) \in \operatorname{int}\bigl(f(W)\bigr)$. By the definition of [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|Neighborhood, Interior, Exterior, and Boundary Points]], there exists an open neighborhood $V_0 \subseteq \mathbb{R}^n$ of $y_0$ satisfying:
$$
\begin{gather}
V_0 \subseteq f(W) \subseteq V. \tag{2}
\end{gather}
$$
For every $y \in V_0$, step 2 ensures that $y \in f(W)$, so there exists $x \in W$ such that $f(x) = y$. Substituting $y = f(x)$ into step 1 yields $F(y) = F\bigl(f(x)\bigr) = 0$ for all $y \in V_0$, that is, $F|_{V_0} \equiv 0$. Therefore $\{f^1, \dots, f^n\}$ is functionally independent in a neighborhood of $x_0$.

---
# Proposition 2
Assume now that $k < n$.

- **Case (a): $k = 0$.** Because $U$ is [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|open in $\mathbb{R}^m$]] and $x_0 \in U$, there exists $r > 0$ such that $W := B_{\mathbb{R}^m}(x_0; r) \subseteq U$. Since Euclidean balls are [[Proof of the Topological Classification of Euclidean Balls, Exteriors, and Spheres|open]] and [[Proof of the Path-Connectedness of Euclidean Balls, Hemispheres, and Spheres|path-connected]], $W$ is a domain in $\mathbb{R}^m$. Because $\operatorname{rank} J_f(x) = 0$ on $U$, every first partial derivative $\partial_j f^i(x) = 0$ ($i \in \{1, \dots, n\}$, $j \in \{1, \dots, m\}$) vanishes identically on $W \subseteq U$. Applying [[Proof of the Multivariate Characterization of Constant Functions on Domains|the characterization of constant functions on domains]] componentwise forces $f(x) = f(x_0) = y_0$ for all $x \in W$.

  Set $V := \mathbb{R}^n$ (an open neighborhood of $y_0$) and define $F : \mathbb{R}^n \to \mathbb{R}$ by:
  $$
  \begin{gather}
  F(y) := \|y - y_0\|_2^2 = \sum_{i=1}^n (y^i - y_0^i)^2 \qquad (y \in \mathbb{R}^n). \tag{3}
  \end{gather}
  $$
  As a polynomial on $\mathbb{R}^n$, $F \in C^\infty(\mathbb{R}^n, \mathbb{R}) \subseteq C(V, \mathbb{R})$, and $f(W) = \{y_0\} \subseteq V$ satisfies $F\bigl(f(x)\bigr) = F(y_0) = 0$ for all $x \in W$. On the other hand, given any open neighborhood $V_0 \subseteq V$ of $y_0$, choosing $\delta > 0$ with $B_{\mathbb{R}^n}(y_0; \delta) \subseteq V_0$ places $y_* := y_0 + \frac{\delta}{2} e_1 \in V_0$, where step 3 evaluates to $F(y_*) = (\delta / 2)^2 > 0$. Thus $F$ does not vanish identically on any neighborhood of $y_0$, proving that $\{f^1, \dots, f^n\}$ is [[Chapter 6 - Some Corollaries of the Implicit Function Theorem|functionally dependent]] near $x_0$.

- **Case (b): $1 \le k < n$.** Because $\operatorname{rank} J_f(x_0) = k \ge 1$, [[Proof of Equality of Column Rank and Row Rank|the equality of column rank and row rank]] and [[Proof that Every Spanning List Contains a Basis|basis extraction]] (with [[Proof of Invariance of Basis Length|invariance of basis length]]) extract $k$ linearly independent rows $1 \le j_1 < \dots < j_k \le n$ of $J_f(x_0)$, and extracting a column basis of those $k$ rows produces $k$ columns $1 \le i_1 < \dots < i_k \le m$ with $\det\bigl(\partial_{i_b} f^{j_a}(x_0)\bigr)_{a,b=1}^k \neq 0$, precisely as in the [[Proof of the Constant Rank Theorem|constant rank theorem]]. Applying the coordinate permutations $P_x, P_y$ and the construction of the [[Proof of the Constant Rank Theorem|constant rank theorem]] to $f \in C^p(U, \mathbb{R}^n)$ at $x_0$ supplies:
  - an open neighborhood $W := O(x_0) \subseteq U$ of $x_0$;
  - an open box $V' := B_1 \subset \mathbb{R}^k$ containing $\bigl(f^{j_1}(x_0), \dots, f^{j_k}(x_0)\bigr)$;
  - a $C^p$-diffeomorphism $\phi : W \to O(\widehat{u}_0)$ onto an open set $O(\widehat{u}_0) \subseteq \mathbb{R}^m$ (equal to $B_1$ if $k = m$, and $B_1 \times B_2$ if $k < m$) whose first $k$ components satisfy $\phi^a(x) = f^{j_a}(x)$ for every $a \in \{1, \dots, k\}$ and $x \in W$;
  - a mapping $h = (h^{k+1}, \dots, h^n) \in C^p(V', \mathbb{R}^{n-k})$ such that for every $u \in O(\widehat{u}_0)$ with first $k$ coordinates $u' \in V'$, $(P_y \circ f \circ \phi^{-1})(u) = \bigl(u', h(u')\bigr)$.

  Evaluating at $u = \phi(x)$ for an arbitrary $x \in W$ gives $u' = \bigl(f^{j_1}(x), \dots, f^{j_k}(x)\bigr) \in V'$ and:
  $$
  \begin{gather}
  (P_y \circ f)(x) = \Bigl(f^{j_1}(x), \dots, f^{j_k}(x),\; h^{k+1}\bigl(f^{j_1}(x), \dots, f^{j_k}(x)\bigr), \dots, h^n\bigl(f^{j_1}(x), \dots, f^{j_k}(x)\bigr)\Bigr). \tag{4}
  \end{gather}
  $$
  By definition of $P_y(y^1, \dots, y^n) = (y^{j_1}, \dots, y^{j_k}, y^{j_{k+1}}, \dots, y^{j_n})$ where $j_{k+1} < \dots < j_n$ enumerates $\{1, \dots, n\} \setminus \{j_1, \dots, j_k\}$, for each $i \in \{1, \dots, n\} \setminus \{j_1, \dots, j_k\}$ there is a unique $r \in \{1, \dots, n - k\}$ with $i = j_{k+r}$; setting $g_i := h^{k+r} \in C^p(V', \mathbb{R})$, reading component $k + r$ of step 4 yields:
  $$
  \begin{gather}
  f^i(x) = g_i\bigl(f^{j_1}(x), \dots, f^{j_k}(x)\bigr) \qquad \text{for all } x \in W. \tag{5}
  \end{gather}
  $$

  Because $k < n$, the index set $\{1, \dots, n\} \setminus \{j_1, \dots, j_k\}$ is non-empty ($n - k \ge 1$). Define the cylinder:
  $$
  \begin{gather}
  V := \bigl\{y = (y^1, \dots, y^n) \in \mathbb{R}^n \;\big|\; (y^{j_1}, \dots, y^{j_k}) \in V'\bigr\} \subseteq \mathbb{R}^n. \tag{6}
  \end{gather}
  $$
  Because $\bigl(f^{j_1}(x_0), \dots, f^{j_k}(x_0)\bigr) \in V'$, step 6 gives $y_0 = f(x_0) \in V$, and for any $x \in W$, $\bigl(f^{j_1}(x), \dots, f^{j_k}(x)\bigr) \in V'$ places $f(x) \in V$, so $f(W) \subseteq V$. Moreover, $V$ is open in $\mathbb{R}^n$: for any $y \in V$, openness of $V' \subseteq \mathbb{R}^k$ supplies $\delta > 0$ with $B_{\mathbb{R}^k}\bigl((y^{j_1}, \dots, y^{j_k}); \delta\bigr) \subseteq V'$, and any $z \in B_{\mathbb{R}^n}(y; \delta)$ satisfies $\sqrt{\sum_{a=1}^k (z^{j_a} - y^{j_a})^2} \le d_{\mathbb{R}^n}(z, y) < \delta$, placing $z \in V$.

  For each $i \in \{1, \dots, n\} \setminus \{j_1, \dots, j_k\}$, define $F_i : V \to \mathbb{R}$ by:
  $$
  \begin{gather}
  F_i(y) := y^i - g_i(y^{j_1}, \dots, y^{j_k}) \qquad (y \in V). \tag{7}
  \end{gather}
  $$
  Because [[Proof of Coordinate Projection Differentials and 1-Form Expansion|coordinate projections are $C^\infty$]] and $g_i \in C^p(V', \mathbb{R})$, [[Proof of Higher-Order Smoothness and Second Derivative of Implicit Mappings|$C^p$-composition closure]] (with [[Chapter 4 - The Basic Facts of Multivariate Differentiation|$C^\infty = \bigcap_{r=1}^\infty C^r$]]) together with [[Proof of Coordinate Partial-Derivative Rules for Linear Combinations, Products, and Quotients|the partial-derivative rules for linear combinations]] (applied inductively up to order $p$) places $F_i \in C^p(V, \mathbb{R}) \subseteq C(V, \mathbb{R})$. By step 5, $F_i\bigl(f(x)\bigr) = f^i(x) - g_i\bigl(f^{j_1}(x), \dots, f^{j_k}(x)\bigr) = 0$ for all $x \in W$. Finally, let $V_0 \subseteq V$ be any open neighborhood of $y_0$, choose $\varepsilon > 0$ such that $B_{\mathbb{R}^n}(y_0; \varepsilon) \subseteq V_0$, and set $y_* := y_0 + \frac{\varepsilon}{2} e_i \in B_{\mathbb{R}^n}(y_0; \varepsilon) \subseteq V_0$. Because $i \notin \{j_1, \dots, j_k\}$, $y_*^{j_a} = y_0^{j_a}$ for every $a \in \{1, \dots, k\}$ while $y_*^i = y_0^i + \frac{\varepsilon}{2}$; combining $F_i(y_0) = F_i\bigl(f(x_0)\bigr) = 0$ with step 7 gives:
  $$
  \begin{gather}
  F_i(y_*) = y_0^i + \frac{\varepsilon}{2} - g_i(y_0^{j_1}, \dots, y_0^{j_k}) = F_i(y_0) + \frac{\varepsilon}{2} = \frac{\varepsilon}{2} \neq 0. \tag{8}
  \end{gather}
  $$
  Step 8 shows that none of the $n - k$ relations $F_i \in C^p(V, \mathbb{R})$ vanishes identically on any neighborhood of $y_0$, establishing that $\{f^1, \dots, f^n\}$ is functionally dependent near $x_0$.
$$\textbf{Q.E.D.}$$
