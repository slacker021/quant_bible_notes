---
dg-publish: true
---
Let $m \in \mathbb{N}$, let $p \in \mathbb{N} \cup \{\infty\}$ with $p \ge 1$, let $G \subseteq \mathbb{R}^m$ be an open set, let $x_0 \in G$, and let $f = (f^1, \dots, f^m) \in C^p(G, \mathbb{R}^m)$ satisfy $y_0 := f(x_0) \in \mathbb{R}^m$ and have an invertible differential $df(x_0) : T_{x_0}\mathbb{R}^m \to T_{y_0}\mathbb{R}^m$. Equip $\mathbb{R}^m$ and $\mathbb{R}^{2m} \cong \mathbb{R}^m \times \mathbb{R}^m$ with their [[Chapter 1 - The Linear Structure on R^m|standard bases]], Euclidean norms $\|\cdot\|_2$, and [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|Euclidean metrics]] $d_{\mathbb{R}^m}$ and $d_{\mathbb{R}^{2m}}$.

Because $G$ is open in $\mathbb{R}^m$ and $f \in C^p(G, \mathbb{R}^m) \subseteq C^1(G, \mathbb{R}^m)$, [[Proof of Continuous Partial Derivatives Imply Differentiability|continuous partial derivatives imply differentiability]], so $f$ is differentiable everywhere on $G$. At any point $x \in G = \operatorname{int}(G)$, [[Proof of Uniqueness and Jacobian Matrix Representation of the Multivariate Differential|the Jacobian matrix representation of the multivariate differential]] ensures that the matrix of $df(x) \in \mathcal{L}(T_x\mathbb{R}^m, T_{f(x)}\mathbb{R}^m)$ relative to the standard bases of $T_x\mathbb{R}^m \cong \mathbb{R}^m$ and $T_{f(x)}\mathbb{R}^m \cong \mathbb{R}^m$ is the Jacobi matrix $J_f(x) = f'(x) \in \mathbb{R}^{m, m}$. By [[Proof of Equality of Operator Determinant and Matrix Determinant|the equality of operator and matrix determinants]] and [[Proof of Invertibility Criterion and Inverse Determinant Identity|the invertibility criterion for linear operators]], $df(x)$ is invertible if and only if $\det J_f(x) \neq 0$; in particular, $\det J_f(x_0) \neq 0$.

---
# Part 1
Define the auxiliary mapping $F : G \times \mathbb{R}^m \to \mathbb{R}^m$ by $F(x, y) := f(x) - y$, and consider its slot-permuted counterpart $\widetilde{F} : \Omega \to \mathbb{R}^m$ on $\Omega := \mathbb{R}^m \times G \subseteq \mathbb{R}^{2m}$ defined by:
$$
\begin{gather}
\widetilde{F}(y, x) := F(x, y) = f(x) - y \qquad \bigl((y, x) \in \Omega := \mathbb{R}^m \times G\bigr). \tag{1}
\end{gather}
$$
First verify that $\Omega$ is open in $\mathbb{R}^{2m}$. Fix an arbitrary point $(y, x) \in \Omega$. Because $G$ is [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|open]] in $\mathbb{R}^m$ and $x \in G$, there exists $r_0 > 0$ such that $B_{\mathbb{R}^m}(x; r_0) \subseteq G$. For every $(y', x') \in B_{\mathbb{R}^{2m}}\bigl((y, x); r_0\bigr)$, one has
$$
\begin{gather}
\|x' - x\|_2 \le \sqrt{\|y' - y\|_2^2 + \|x' - x\|_2^2} = d_{\mathbb{R}^{2m}}\bigl((y', x'), (y, x)\bigr) < r_0, \tag{2}
\end{gather}
$$
so $x' \in B_{\mathbb{R}^m}(x; r_0) \subseteq G$ and hence $(y', x') \in \Omega$. By step 2, $\Omega$ is open in $\mathbb{R}^{2m}$ (and by the same projection bound, $G \times \mathbb{R}^m$ is open in $\mathbb{R}^{2m}$).

Next check the smoothness and Jacobian hypotheses of [[Proof of the Implicit Function Theorem|the Implicit Function Theorem]] for $\widetilde{F}$ at $(y_0, x_0) \in \Omega$. Let $\pi_x : \Omega \to G$ denote the coordinate projection $\pi_x(y, x) := x$, which is continuous on $\Omega$ by [[Proof of the Coordinatewise Characterization of Continuity in R^n|the coordinatewise characterization of continuity]]. For each $j \in \{1, \dots, m\}$, step 1 gives $\widetilde{F}^j(y, x) = f^j(x) - y^j$, whence $\frac{\partial \widetilde{F}^j}{\partial y^i}(y, x) = -\delta^j_i$ and $\frac{\partial \widetilde{F}^j}{\partial x^i}(y, x) = (\partial_i f^j \circ \pi_x)(y, x)$ for all $i \in \{1, \dots, m\}$. By finite induction on partial-derivative order, every partial derivative of $\widetilde{F}^j$ of order $s \ge 2$ involving at least one differentiation with respect to $y$ vanishes identically on $\Omega$, while every pure $x$-partial derivative of order $s$ ($s \le p$ when $p \in \mathbb{N}$, and all $s \in \mathbb{N}$ when $p = \infty$) equals $(\partial_{i_1 \dots i_s} f^j \circ \pi_x)(y, x)$, which is continuous on $\Omega$ by [[Proof of the Local Properties of Continuous Mappings in R^m|the local properties of continuous mappings]]. Consequently, $\widetilde{F} \in [[Chapter 4 - The Basic Facts of Multivariate Differentiation|C^p(\Omega, \mathbb{R}^m)]]$. Moreover, $\widetilde{F}(y_0, x_0) = f(x_0) - y_0 = 0$, the partial Jacobi matrices of $\widetilde{F}$ satisfy:
$$
\begin{gather}
\widetilde{F}'_y(y, x) = -I_m, \qquad \widetilde{F}'_x(y, x) = J_f(x) \qquad \bigl((y, x) \in \Omega\bigr), \tag{3}
\end{gather}
$$
and at $(y_0, x_0)$ one has $\det \widetilde{F}'_x(y_0, x_0) = \det J_f(x_0) \neq 0$.

Now obtain the local implicit resolution $x = g(y)$ of $\widetilde{F}(y, x) = 0$ across both smoothness regimes:
- **Finite Smoothness ($p \in \mathbb{N}$, $p \ge 1$):** Applying [[Proof of the Implicit Function Theorem|the Implicit Function Theorem]] directly to $\widetilde{F} \in C^p(\Omega, \mathbb{R}^m)$ at $(y_0, x_0)$ provides an open product box $I_y^m \times I_x^m \subseteq \Omega$ containing $(y_0, x_0)$ (with $I_y^m \subseteq \mathbb{R}^m$ and $I_x^m \subseteq G$) together with a unique mapping $g : I_y^m \to I_x^m$ belonging to $C^p(I_y^m, \mathbb{R}^m)$ satisfying:
  $$
  \begin{gather}
  f(x) - y = 0 \iff x = g(y) \qquad \text{for all } (y, x) \in I_y^m \times I_x^m, \tag{4}
  \end{gather}
  $$
  $\det J_f(x) = \det \widetilde{F}'_x(y, x) \neq 0$ for every $(y, x) \in I_y^m \times I_x^m$, and by step 3:
  $$
  \begin{gather}
  J_g(y) = -\Bigl[\widetilde{F}'_x\bigl(y, g(y)\bigr)\Bigr]^{-1} \widetilde{F}'_y\bigl(y, g(y)\bigr) = -\Bigl[J_f\bigl(g(y)\bigr)\Bigr]^{-1}(-I_m) = \Bigl[J_f\bigl(g(y)\bigr)\Bigr]^{-1} \qquad \text{for all } y \in I_y^m. \tag{5}
  \end{gather}
  $$
- **Infinite Smoothness ($p = \infty$):** Here $\widetilde{F} \in C^\infty(\Omega, \mathbb{R}^m) = \bigcap_{k=1}^\infty C^k(\Omega, \mathbb{R}^m)$, so in particular $\widetilde{F} \in C^1(\Omega, \mathbb{R}^m)$. Applying [[Proof of the Implicit Function Theorem|the Implicit Function Theorem]] with order $1$ fixes a single open product box $I_y^m \times I_x^m \subseteq \Omega$ containing $(y_0, x_0)$ and a unique mapping $g \in C^1(I_y^m, \mathbb{R}^m)$ with $g(I_y^m) \subseteq I_x^m$ satisfying step 4, step 5, and $\det J_f(x) \neq 0$ throughout $I_y^m \times I_x^m$. For every integer $k \in \mathbb{N}$ ($k \ge 1$), $\widetilde{F} \in C^k(\Omega, \mathbb{R}^m)$ and $g$ satisfy all hypotheses for [[Proof of Higher-Order Smoothness and Second Derivative of Implicit Mappings|higher-order smoothness of implicit mappings]] on the fixed box $I_y^m \times I_x^m$, placing $g \in C^k(I_y^m, \mathbb{R}^m)$ for every $k \in \mathbb{N}$. Hence $g \in \bigcap_{k=1}^\infty C^k(I_y^m, \mathbb{R}^m) = [[Chapter 4 - The Basic Facts of Multivariate Differentiation|C^\infty(I_y^m, \mathbb{R}^m)]]$.

In both cases, $g \in C^p(I_y^m, \mathbb{R}^m)$ with $g(y_0) = x_0$, and steps 4 and 5 hold throughout $I_y^m \times I_x^m$.

---
# Part 2
Observe first that the $C^1$ case of Part 1 implies a general interiority property: if $\Omega_0 \subseteq \mathbb{R}^m$ is open, $h \in C^1(\Omega_0, \mathbb{R}^m)$, and $z_0 \in \Omega_0$ satisfies $\det J_h(z_0) \neq 0$, then applying Part 1 (with $p = 1$) to $h$ at $z_0$ yields open boxes $I_w^m \subseteq \mathbb{R}^m$ containing $w_0 := h(z_0)$ and $I_z^m \subseteq \Omega_0$ containing $z_0$, together with a mapping $\tilde{g} : I_w^m \to I_z^m$ such that $h\bigl(\tilde{g}(w)\bigr) = w$ for every $w \in I_w^m$. Consequently,
$$
\begin{gather}
w_0 \in I_w^m = h\bigl(\tilde{g}(I_w^m)\bigr) \subseteq h(I_z^m) \subseteq h(\Omega_0), \tag{6}
\end{gather}
$$
and because $I_w^m$ is open in $\mathbb{R}^m$, step 6 places $h(z_0)$ in the [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|interior]] $\operatorname{int}\bigl(h(\Omega_0)\bigr)$.

Write $I_y^m = \prod_{j=1}^m (y_0^j - \beta_j, y_0^j + \beta_j)$ with $\beta_1, \dots, \beta_m > 0$, set $r := \min_{1 \le j \le m} \beta_j > 0$, and define:
$$
\begin{gather}
V(y_0) := B_{\mathbb{R}^m}(y_0; r), \qquad U(x_0) := g\bigl(V(y_0)\bigr) \subseteq I_x^m \subseteq G. \tag{7}
\end{gather}
$$
By [[Proof of the Metric Axioms and Coordinate Equivalence of the Euclidean Distance|coordinate equivalence]], every $y \in V(y_0)$ satisfies $|y^j - y_0^j| \le d_{\mathbb{R}^m}(y, y_0) < r \le \beta_j$ for each $j \in \{1, \dots, m\}$, so $V(y_0) \subseteq I_y^m$. Because Euclidean balls are [[Proof of the Topological Classification of Euclidean Balls, Exteriors, and Spheres|open]] and [[Proof of the Path-Connectedness of Euclidean Balls, Hemispheres, and Spheres|path-connected]], $V(y_0)$ is an open, path-connected neighborhood of $y_0$ in $\mathbb{R}^m$. Moreover, $x_0 = g(y_0) \in U(x_0)$, and because $V(y_0) \subseteq I_y^m$ is open, the restriction $g|_{V(y_0)}$ belongs to $C^p\bigl(V(y_0), \mathbb{R}^m\bigr) \subseteq C^1\bigl(V(y_0), \mathbb{R}^m\bigr)$.

For every $y \in V(y_0) \subseteq I_y^m$, step 5 gives $J_g(y) = \bigl[J_f\bigl(g(y)\bigr)\bigr]^{-1}$, where $J_f\bigl(g(y)\bigr)$ is invertible with $\det J_f\bigl(g(y)\bigr) \neq 0$. Identifying the square matrix $J_f\bigl(g(y)\bigr)$ with its linear operator on $\mathbb{R}^m$ via the standard basis, [[Proof of Equality of Operator Determinant and Matrix Determinant|the equality of operator and matrix determinants]] and [[Proof of Invertibility Criterion and Inverse Determinant Identity|the inverse determinant identity]] yield:
$$
\begin{gather}
\det J_g(y) = \det \Bigl(\bigl[J_f\bigl(g(y)\bigr)\bigr]^{-1}\Bigr) = \Bigl[\det J_f\bigl(g(y)\bigr)\Bigr]^{-1} \neq 0 \qquad \text{for all } y \in V(y_0). \tag{8}
\end{gather}
$$
Let $x \in U(x_0)$ be arbitrary, and choose $y \in V(y_0)$ such that $x = g(y)$. Applying the interiority property of step 6 to $h := g|_{V(y_0)} \in C^1\bigl(V(y_0), \mathbb{R}^m\bigr)$ at $z_0 := y \in V(y_0)$—whose precondition $\det J_g(y) \neq 0$ holds by step 8—gives $x = g(y) \in \operatorname{int}\bigl(g(V(y_0))\bigr) = \operatorname{int}\bigl(U(x_0)\bigr)$, so there exists $\delta_x > 0$ such that $B_{\mathbb{R}^m}(x; \delta_x) \subseteq U(x_0)$. Because $x \in U(x_0)$ was arbitrary, $U(x_0) \subseteq G$ is an [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|open neighborhood]] of $x_0$ in $\mathbb{R}^m$. Furthermore, because $g|_{V(y_0)} \in C^1\bigl(V(y_0), \mathbb{R}^m\bigr)$ is [[Proof of Continuous Partial Derivatives Imply Differentiability|differentiable]] and hence [[Proof that Differentiability Implies Continuity of a Multivariate Mapping|continuous]] on $V(y_0)$, and $V(y_0)$ is path-connected, [[Proof of the Preservation and Union of Path-Connected Sets|the continuous image of a path-connected set is path-connected]], ensuring that $U(x_0) = g\bigl(V(y_0)\bigr)$ is path-connected (and hence connected).

Now verify that $f|_{U(x_0)} : U(x_0) \to V(y_0)$ is a $C^p$-diffeomorphism. For every $x \in U(x_0)$, step 7 yields $y \in V(y_0) \subseteq I_y^m$ with $x = g(y) \in I_x^m$, whence step 4 forces $f(x) = y \in V(y_0)$ and $g\bigl(f(x)\bigr) = g(y) = x$; conversely, for every $y \in V(y_0)$, $g(y) \in U(x_0)$ and step 4 gives $f\bigl(g(y)\bigr) = y$. By [[Proof of the Existence of Inverse Mappings|the existence of inverse mappings]], $f|_{U(x_0)} : U(x_0) \to V(y_0)$ is a bijection with inverse $\bigl(f|_{U(x_0)}\bigr)^{-1} = g|_{V(y_0)} : V(y_0) \to U(x_0)$. Because $U(x_0) \subseteq G$ is open, $f|_{U(x_0)} \in C^p\bigl(U(x_0), \mathbb{R}^m\bigr)$ with $f\bigl(U(x_0)\bigr) = V(y_0)$, and $g|_{V(y_0)} \in C^p\bigl(V(y_0), \mathbb{R}^m\bigr)$, $f|_{U(x_0)} : U(x_0) \to V(y_0)$ is a [[Chapter 6 - Some Corollaries of the Implicit Function Theorem|$C^p$-diffeomorphism]], establishing conclusion (a).

---
# Part 3
Fix an arbitrary point $x \in U(x_0)$ and set $y := f(x) \in V(y_0)$. Because $U(x_0) \subseteq I_x^m$ and $V(y_0) \subseteq I_y^m$, $(y, x)$ lies in $I_y^m \times I_x^m$, so Part 1 guarantees $\det J_f(x) \neq 0$. Because $U(x_0)$ is open in $\mathbb{R}^m$, $x \in \operatorname{int}\bigl(U(x_0)\bigr)$, and as established in the opening paragraph via [[Proof of Uniqueness and Jacobian Matrix Representation of the Multivariate Differential|the Jacobian matrix representation]], [[Proof of Equality of Operator Determinant and Matrix Determinant|determinant equality]], and [[Proof of Invertibility Criterion and Inverse Determinant Identity|the invertibility criterion]], $\det J_f(x) \neq 0$ guarantees that $df(x) : T_x\mathbb{R}^m \to T_y\mathbb{R}^m$ is invertible.

Finally, the bijection $f|_{U(x_0)} : U(x_0) \to V(y_0)$ has inverse $\bigl(f|_{U(x_0)}\bigr)^{-1} = g|_{V(y_0)} \in C^p\bigl(V(y_0), \mathbb{R}^m\bigr)$, which is [[Proof of Continuous Partial Derivatives Imply Differentiability|differentiable]] and hence [[Proof that Differentiability Implies Continuity of a Multivariate Mapping|continuous]] at $y \in V(y_0)$, while $f|_{U(x_0)}$ is differentiable at $x \in U(x_0)$ with invertible differential $d(f|_{U(x_0)})(x) = df(x)$. Applying [[Proof of the Derivative of an Inverse Mapping Between Euclidean Spaces|the derivative of an inverse mapping]] (with $d(f|_{U(x_0)})(x) = df(x)$ and $J_{f|_{U(x_0)}}(x) = J_f(x)$) yields:
$$
\begin{gather}
d(f^{-1})(y) = [df(x)]^{-1}, \qquad (f^{-1})'(y) = J_{f^{-1}}(y) = \bigl[J_f(x)\bigr]^{-1} = \Bigl[J_f\bigl(f^{-1}(y)\bigr)\Bigr]^{-1} \in \mathbb{R}^{m, m}, \tag{9}
\end{gather}
$$
matching step 5 and establishing conclusion (b).
$$\textbf{Q.E.D.}$$
