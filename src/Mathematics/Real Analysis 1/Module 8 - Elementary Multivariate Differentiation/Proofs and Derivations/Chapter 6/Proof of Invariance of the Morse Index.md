---
dg-publish: true
---
Let $m \in \mathbb{N}$, let $G \subseteq \mathbb{R}^m$ be an open set, let $f \in C^3(G, \mathbb{R})$, and let $x_0 \in G$ be a [[Chapter 4 - The Basic Facts of Multivariate Differentiation|nondegenerate critical point]] of $f$, so $\nabla f(x_0) = 0$ and $\det H_f(x_0) \neq 0$. Let $n_- \in \{0, 1, \dots, m\}$ denote the negative inertia index of the symmetric Hessian matrix $H_f(x_0) \in \mathbb{R}^{m, m}$. Equip $\mathbb{R}^m$ with its standard basis $\{e_1, \dots, e_m\}$, [[Chapter 1 - The Linear Structure on R^m|Euclidean inner product, Euclidean norm]] $\|\cdot\|_2$, and [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|Euclidean metric]] $d$.

---
# Part 1
Let $V_1, V_2 \subseteq \mathbb{R}^m$ be open neighborhoods of $0$, let $U_1, U_2 \subseteq G$ be open neighborhoods of $x_0$, and let $g_1 : V_1 \to U_1$ and $g_2 : V_2 \to U_2$ be any two $C^1$-diffeomorphisms satisfying $g_1(0) = g_2(0) = x_0$ and bringing $f$ into Morse canonical form for integers $k_1, k_2 \in \{0, 1, \dots, m\}$:
$$
\begin{gather}
(f \circ g_1)(y) = f(x_0) - \sum_{i=1}^{k_1} (y^i)^2 + \sum_{i=k_1+1}^m (y^i)^2 \quad (y \in V_1), \qquad (f \circ g_2)(z) = f(x_0) - \sum_{i=1}^{k_2} (z^i)^2 + \sum_{i=k_2+1}^m (z^i)^2 \quad (z \in V_2). \tag{1}
\end{gather}
$$
Because $f \in C^3(G, \mathbb{R}) \subseteq C^2(G, \mathbb{R})$ on the open set $G$, [[Proof of Clairaut's Theorem on Mixed Partial Derivatives|Clairaut's Theorem on Mixed Partial Derivatives]] ensures that $H_f(x_0)$ is symmetric, and since $\partial_i f(x_0) = 0$ for all $i \in \{1, \dots, m\}$, the [[Proof of the Multivariate Taylor Formula with Peano Remainder|Multivariate Taylor Formula with Peano Remainder]] ($n = 2$) applied at $x_0 \in G$ gives:
$$
\begin{gather}
f(x_0 + h) - f(x_0) = \frac{1}{2}\,h^{\mathrm{t}} H_f(x_0)\,h + \beta(h), \qquad \beta(h) = o\bigl(\|h\|_2^2\bigr) \quad \text{as } h \to 0 \;\; (x_0 + h \in G). \tag{2}
\end{gather}
$$
Write $\beta(h) = \eta(h)\,\|h\|_2^2$ on $G - x_0$, where $\eta(0) := 0$ and $\lim_{h \to 0} \eta(h) = 0$ in the sense of [[Chapter 1 - The Linear Structure on R^m|Landau asymptotic comparison (o and O) for vector-valued mappings over a filter base]].

Fix $r \in \{1, 2\}$, define the diagonal matrix $D_r := \operatorname{diag}(\underbrace{-1, \dots, -1}_{k_r},\, \underbrace{+1, \dots, +1}_{m - k_r}) \in \mathbb{R}^{m, m}$ and its quadratic form $q_r(w) := w^{\mathrm{t}} D_r w = -\sum_{i=1}^{k_r} (w^i)^2 + \sum_{i=k_r+1}^m (w^i)^2$ ($w \in \mathbb{R}^m$), and set $h_r(y) := g_r(y) - x_0$ for $y \in V_r$. Because $g_r \in C^1(V_r, \mathbb{R}^m)$ on the open set $V_r$ with $g_r(0) = x_0$, the [[Proof of Continuous Partial Derivatives Imply Differentiability|differentiability of $C^1$ mappings]] and the [[Proof of Uniqueness and Jacobian Matrix Representation of the Multivariate Differential|Jacobian matrix representation of the multivariate differential]] yield:
$$
\begin{gather}
h_r(y) = g_r(y) - x_0 = L_r y + \alpha_r(y), \qquad L_r := J_{g_r}(0) \in \mathbb{R}^{m, m}, \qquad \alpha_r(y) = o\bigl(\|y\|_2\bigr) \quad (y \to 0). \tag{3}
\end{gather}
$$
By Part 1 of the [[Proof of Boundedness and Uniform Continuity of Linear Maps on R^m|boundedness and uniform continuity of linear maps on $\mathbb{R}^m$]], $\|L_r y\|_2 \le \|L_r\|_{\mathrm{op}}\,\|y\|_2$ for all $y \in \mathbb{R}^m$. Choosing $\delta_0 > 0$ such that $B(0; \delta_0) \subseteq V_r$ and $\|\alpha_r(y)\|_2 \le \|y\|_2$ on $B(0; \delta_0)$ places $\|h_r(y)\|_2 \le (\|L_r\|_{\mathrm{op}} + 1)\|y\|_2 =: C_r \|y\|_2$ for all $y \in B(0; \delta_0)$. Because $g_r$ is [[Proof that Differentiability Implies Continuity of a Multivariate Mapping|continuous at $0$]] with $g_r(0) = x_0$, $\lim_{y \to 0} h_r(y) = 0$, so the [[Proof of the Limit of a Composite Mapping over Filter Bases|limit of a composite mapping over filter bases]] implies $\lim_{y \to 0} \eta\bigl(h_r(y)\bigr) = 0$. Consequently, on $B(0; \delta_0)$:
$$
\begin{gather}
\bigl|\beta\bigl(h_r(y)\bigr)\bigr| = \bigl|\eta\bigl(h_r(y)\bigr)\bigr|\,\|h_r(y)\|_2^2 \le C_r^2\,\bigl|\eta\bigl(h_r(y)\bigr)\bigr|\,\|y\|_2^2 = o\bigl(\|y\|_2^2\bigr) \qquad (y \to 0). \tag{4}
\end{gather}
$$
Expanding $(L_r y + \alpha_r(y))^{\mathrm{t}} \bigl(\frac{1}{2} H_f(x_0)\bigr) (L_r y + \alpha_r(y))$ via symmetry of $H_f(x_0)$ and bounding the remainder terms via the [[Proof of Boundedness and Uniform Continuity of Linear Maps on R^m|boundedness of linear maps on $\mathbb{R}^m$]] and the [[Proof of the Cauchy-Schwarz Inequality|Cauchy-Schwarz inequality]]—namely $\bigl|(L_r y)^{\mathrm{t}} H_f(x_0)\,\alpha_r(y)\bigr| \le \|H_f(x_0)\|_{\mathrm{op}}\,\|L_r\|_{\mathrm{op}}\,\|y\|_2\,\|\alpha_r(y)\|_2 = o(\|y\|_2^2)$ and $\bigl|\alpha_r(y)^{\mathrm{t}} H_f(x_0)\,\alpha_r(y)\bigr| \le \|H_f(x_0)\|_{\mathrm{op}}\,\|\alpha_r(y)\|_2^2 = o(\|y\|_2^2)$—and combining step 1, step 2, step 3, and step 4 produces:
$$
\begin{gather}
q_r(y) = (f \circ g_r)(y) - f(x_0) = y^{\mathrm{t}} \left(\frac{1}{2}\,L_r^{\mathrm{t}} H_f(x_0)\,L_r\right) y + R_r(y), \qquad R_r(y) = o\bigl(\|y\|_2^2\bigr) \quad (y \to 0). \tag{5}
\end{gather}
$$

Fix an arbitrary vector $w \in \mathbb{R}^m$. For $w = 0$, $q_r(0) = 0 = 0^{\mathrm{t}} \bigl(\frac{1}{2} L_r^{\mathrm{t}} H_f(x_0) L_r\bigr) 0$; for $w \neq 0$, setting $y := t w \in B(0; \delta_0) \subseteq V_r$ for $0 < t < \delta_0 / \|w\|_2$ in step 5, dividing by $t^2 > 0$, and taking the limit $t \to 0^+$ (using $|R_r(t w)| / t^2 = \|w\|_2^2\,|R_r(t w)| / \|t w\|_2^2 \to 0$) yields:
$$
\begin{gather}
q_r(w) = w^{\mathrm{t}}\,D_r\,w = w^{\mathrm{t}} \left(\frac{1}{2}\,L_r^{\mathrm{t}} H_f(x_0)\,L_r\right) w \qquad \text{for all } w \in \mathbb{R}^m. \tag{6}
\end{gather}
$$
Because both $D_r$ and $\frac{1}{2}\,L_r^{\mathrm{t}} H_f(x_0)\,L_r$ are symmetric real matrices, the [[Proof of Polarization Characterization of Quadratic Forms|polarization characterization of quadratic forms]] applied to step 6 enforces matrix equality:
$$
\begin{gather}
D_r = \frac{1}{2}\,L_r^{\mathrm{t}} H_f(x_0)\,L_r = \frac{1}{2}\,\bigl[J_{g_r}(0)\bigr]^{\mathrm{t}} H_f(x_0)\,J_{g_r}(0). \tag{7}
\end{gather}
$$
Because $g_r : V_r \to U_r$ is a $C^1$-diffeomorphism, the [[Proof of the Derivative of an Inverse Mapping Between Euclidean Spaces|derivative of an inverse mapping between Euclidean spaces]] gives $\det L_r = \det J_{g_r}(0) \neq 0$, so by the [[Proof of Invertibility Criterion and Inverse Determinant Identity|invertibility criterion]] and [[Proof of Square-Matrix Rank and Injectivity Equivalences|square-matrix rank and injectivity equivalences]] the columns $v_1^{(r)}, \dots, v_m^{(r)} \in \mathbb{R}^m$ of $L_r$ form a basis of $\mathbb{R}^m$. Define the symmetric bilinear form $\rho(u, w) := \frac{1}{2}\,u^{\mathrm{t}} H_f(x_0) w$ on $\mathbb{R}^m$. By step 7, the matrix of $\rho$ relative to $(v_1^{(r)}, \dots, v_m^{(r)})$ is $\mathcal{M}\bigl(\rho, (v_1^{(r)}, \dots, v_m^{(r)})\bigr) = D_r$, which has $k_r$ negative diagonal entries. Because scaling any diagonalized symmetric matrix by $\frac{1}{2} > 0$ preserves the signs of all diagonal entries, the negative inertia index of $\rho$ equals $n_-\bigl(\frac{1}{2} H_f(x_0)\bigr) = n_-\bigl(H_f(x_0)\bigr) = n_-$. Applying [[Proof of Sylvesters Law of Inertia for Real Quadratic Forms|Sylvester's Law of Inertia for Real Quadratic Forms]] to $\rho$ for both $r = 1$ and $r = 2$ yields:
$$
\begin{gather}
k_1 = n_- = k_2. \tag{8}
\end{gather}
$$

---
# Part 2
Set $k := n_- \in \{0, 1, \dots, m\}$. Because $f \in C^3(G, \mathbb{R})$ and $x_0 \in G$ is a nondegenerate critical point of $f$, [[Proof of Morse's Lemma|Morse's Lemma]] ensures the existence of at least one $C^1$-diffeomorphism $g : V \to U \subseteq G$ from an open neighborhood $V \subseteq \mathbb{R}^m$ of $0$ onto an open neighborhood $U \subseteq G$ of $x_0$ satisfying $g(0) = x_0$ and:
$$
\begin{gather}
(f \circ g)(y) = f(x_0) - \sum_{i=1}^k (y^i)^2 + \sum_{i=k+1}^m (y^i)^2 \qquad \text{for all } y = (y^1, \dots, y^m) \in V, \tag{9}
\end{gather}
$$
and by step 8 of Part 1, every $C^1$-diffeomorphic Morse chart $g : V \to U$ with $g(0) = x_0$ exhibits the identical index $k = n_-$. Analyze the three exhaustive cases for $k \in \{0, 1, \dots, m\}$:

- **Case (a): $k = 0$ ($H_f(x_0) \succ 0$):** Here the first sum in step 9 is absent, so $(f \circ g)(y) = f(x_0) + \sum_{i=1}^m (y^i)^2 = f(x_0) + \|y\|_2^2 > f(x_0)$ for every $y \in V \setminus \{0\}$. Because $g : V \to U$ is a bijection with $g(0) = x_0$, every $x \in U \setminus \{x_0\}$ satisfies $y := g^{-1}(x) \in V \setminus \{0\}$, whence $f(x) = (f \circ g)(y) > f(x_0)$. Since $U \subseteq G$ is an open neighborhood of $x_0$, $x_0$ is a strict local minimum of $f$.

- **Case (b): $k = m$ ($H_f(x_0) \prec 0$):** Here the second sum in step 9 is absent, so $(f \circ g)(y) = f(x_0) - \sum_{i=1}^m (y^i)^2 = f(x_0) - \|y\|_2^2 < f(x_0)$ for every $y \in V \setminus \{0\}$. By bijectivity of $g$ with $g(0) = x_0$, every $x \in U \setminus \{x_0\}$ satisfies $f(x) = (f \circ g)\bigl(g^{-1}(x)\bigr) < f(x_0)$, so $x_0$ is a strict local maximum of $f$.

- **Case (c): $1 \le k \le m - 1$ ($H_f(x_0)$ indefinite, requiring $m \ge 2$):** Let $g : V \to U \subseteq G$ be any Morse chart satisfying step 9. Because $V$ is open in $\mathbb{R}^m$ and $0 \in V$, there exists $r > 0$ such that $B(0; r) \subseteq V$. Define the complementary subspaces $E_- := \operatorname{span}(e_1, \dots, e_k)$ (dimension $k$) and $E_+ := \operatorname{span}(e_{k+1}, \dots, e_m)$ (dimension $m - k$), and define the slices $S_- := E_- \cap B(0; r) \subseteq V$ and $S_+ := E_+ \cap B(0; r) \subseteq V$:
  $$
  \begin{align}
  (f \circ g)(y) &= f(x_0) - \sum_{i=1}^k (y^i)^2 = f(x_0) - \|y\|_2^2 < f(x_0) = (f \circ g)(0) \qquad \text{for all } y \in S_- \setminus \{0\}, \nonumber \\[2mm]
  (f \circ g)(y) &= f(x_0) + \sum_{i=k+1}^m (y^i)^2 = f(x_0) + \|y\|_2^2 > f(x_0) = (f \circ g)(0) \qquad \text{for all } y \in S_+ \setminus \{0\}. \tag{10}
  \end{align}
  $$
  Step 10 shows directly that $(f \circ g)|_{E_- \cap V}$ attains a strict local maximum at $0$ on the $k$-dimensional slice $S_-$, while $(f \circ g)|_{E_+ \cap V}$ attains a strict local minimum at $0$ on the $(m - k)$-dimensional complementary slice $S_+$.

  Finally, let $\Omega \subseteq G$ be an arbitrary open neighborhood of $x_0$. Then $\Omega \cap U$ is an open neighborhood of $x_0$ contained in $U$. Because $g$ is continuous at $0$ with $g(0) = x_0$, there exists $\delta \in (0, r)$ such that $g\bigl(B(0; \delta)\bigr) \subseteq \Omega \cap U$. Because $k \ge 1$ and $k \le m - 1$, both $y_- := \frac{\delta}{2} e_1 \in S_- \cap B(0; \delta) \setminus \{0\}$ and $y_+ := \frac{\delta}{2} e_m \in S_+ \cap B(0; \delta) \setminus \{0\}$ are well-defined. Setting $x_- := g(y_-) \in \Omega$ and $x_+ := g(y_+) \in \Omega$ and evaluating step 10 yields:
  $$
  \begin{align}
  f(x_-) &= (f \circ g)(y_-) = f(x_0) - \frac{\delta^2}{4} < f(x_0), \nonumber \\[2mm]
  f(x_+) &= (f \circ g)(y_+) = f(x_0) + \frac{\delta^2}{4} > f(x_0). \tag{11}
  \end{align}
  $$
  Because every open neighborhood $\Omega \subseteq G$ of $x_0$ contains points satisfying step 11, $x_0$ is neither a local minimum nor a local maximum of $f$, making $x_0$ a nondegenerate saddle point, consistent with the [[Proof of the Multivariate Second-Derivative Test for Local Extrema|Multivariate Second-Derivative Test for Local Extrema]].
$$\textbf{Q.E.D.}$$
