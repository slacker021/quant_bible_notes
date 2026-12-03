---
dg-publish: true
---
Let $m, n \in \mathbb{N}$, let $p \in \mathbb{N} \cup \{\infty\}$ with $p \ge 1$, let $U \subseteq \mathbb{R}^m$ be an open neighborhood of $x_0 \in \mathbb{R}^m$, and let $f = (f^1, \dots, f^n) \in C^p(U, \mathbb{R}^n)$ have constant rank $k \in \{0, 1, \dots, \min\{m, n\}\}$ throughout $U$, so that $\operatorname{rank} f(x) = \operatorname{rank} J_f(x) = k$ for every $x \in U$ (`Definition: Rank of a Differentiable Mapping at a Point` in [[Chapter 6 - Some Corollaries of the Implicit Function Theorem]]). Set $y_0 := f(x_0) \in \mathbb{R}^n$, and equip $\mathbb{R}^m$ and $\mathbb{R}^n$ with their standard bases and standard Euclidean structures ([[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets]], [[Chapter 1 - The Linear Structure on R^m]]).

Record two structural properties used throughout the proof:
1. **$C^p$-Composition and Diffeomorphism Closure:** For open sets $W_1 \subseteq \mathbb{R}^{d_1}$ and $W_2 \subseteq \mathbb{R}^{d_2}$ ($d_1, d_2, d_3 \in \mathbb{N}$), if $\alpha \in C^p(W_1, \mathbb{R}^{d_2})$ satisfies $\alpha(W_1) \subseteq W_2$ and $\beta \in C^p(W_2, \mathbb{R}^{d_3})$, then $\beta \circ \alpha \in C^p(W_1, \mathbb{R}^{d_3})$ (established for every finite order $r \in \mathbb{N}_0$ in Part 1 of [[Proof of Higher-Order Smoothness and Second Derivative of Implicit Mappings]], and hence for $p = \infty$ via $C^\infty = \bigcap_{r=1}^\infty C^r$ in [[Chapter 4 - The Basic Facts of Differential Calculus of Real-Valued Functions of Several Variables]]). Whenever $\alpha : W_1 \to W_2$ and $\beta : W_2 \to W_3$ ($W_3 \subseteq \mathbb{R}^{d_2}$ open, with $d_1 = d_2$) are $C^p$-diffeomorphisms, [[Proof of the Existence of Inverse Mappings]] ensures that $\beta \circ \alpha : W_1 \to W_3$ is a bijection with $(\beta \circ \alpha)^{-1} = \alpha^{-1} \circ \beta^{-1}$, and $C^p$-composition closure places both $\beta \circ \alpha$ and $\alpha^{-1} \circ \beta^{-1}$ in $C^p$, making $\beta \circ \alpha$ a $C^p$-diffeomorphism (`Definition: C^p-Diffeomorphism and Homeomorphism` in [[Chapter 6 - Some Corollaries of the Implicit Function Theorem]]).
2. **Coordinate Permutations and Translations:** For any $d \in \mathbb{N}$, any vector $c \in \mathbb{R}^d$, and any permutation $\sigma = (s_1, \dots, s_d) \in \operatorname{perm}_d$, the translation $T_c(z) := z - c$ and the coordinate permutation $P_\sigma(z^1, \dots, z^d) := (z^{s_1}, \dots, z^{s_d})$ are global bijections on $\mathbb{R}^d$ with inverses $T_c^{-1}(w) = w + c$ and $P_{\sigma^{-1}}$; because every coordinate projection is $C^\infty$ by Part 1 of [[Proof of Coordinate Projection Differentials and 1-Form Expansion]], $T_c$ and $P_\sigma$ are $C^\infty$-diffeomorphisms of $\mathbb{R}^d$ onto $\mathbb{R}^d$ (and preserve open sets by [[Proof of the Topological Open-Preimage Characterization of Continuity]] applied to their continuous inverses).

---
# Part 1: Boundary Case ($k = 0$)
Assume first that $k = 0$, so $\operatorname{rank} J_f(x) = 0$ for every $x \in U$. Every partial derivative $\partial_i f^j(x)$ ($j \in \{1, \dots, n\}$, $i \in \{1, \dots, m\}$) must vanish at every $x \in U$, because a nonzero entry in column $i$ would make that column nonzero and force $\operatorname{rank} J_f(x) \ge 1$. Because $U$ is open in $\mathbb{R}^m$ and $x_0 \in U$, there exists $r > 0$ such that $O(x_0) := B_{\mathbb{R}^m}(x_0; r) \subseteq U$ ([[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets]]). By Part 1 of [[Proof of the Topological Classification of Euclidean Balls, Exteriors, and Spheres]] and Part 1 of [[Proof of the Path-Connectedness of Euclidean Balls, Hemispheres, and Spheres]], $O(x_0)$ is open and path-connected (and non-empty since $x_0 \in O(x_0)$), hence a domain in $\mathbb{R}^m$.

For each $j \in \{1, \dots, n\}$, the restriction $f^j|_{O(x_0)} \in C^1(O(x_0), \mathbb{R})$ is differentiable everywhere on $O(x_0)$ ([[Proof of Continuous Partial Derivatives Imply Differentiability]]) with $\partial_1 f^j(x) = \cdots = \partial_m f^j(x) = 0$ for all $x \in O(x_0)$. Applying [[Proof of the Multivariate Characterization of Constant Functions on Domains]] to each $f^j|_{O(x_0)}$ forces $f^j(x) = f^j(x_0) = y_0^j$ on $O(x_0)$, whence $f(x) = y_0$ for all $x \in O(x_0)$. Setting $O(u_0) := O(x_0)$ ($u_0 := x_0$), $\phi := \operatorname{id}_{O(x_0)}$, $O(y_0) := \mathbb{R}^n$, $O(v_0) := \mathbb{R}^n$ ($v_0 := 0 \in \mathbb{R}^n$), and $\psi(y) := y - y_0$ produces $C^p$-diffeomorphisms $\phi$ and $\psi$ satisfying $f(O(x_0)) = \{y_0\} \subseteq O(y_0)$ and $(\psi \circ f \circ \phi^{-1})(u) = \psi(y_0) = 0 \in \mathbb{R}^n$ for all $u \in O(u_0)$ (while replacing $\phi$ by $x \mapsto x - x_0$ onto $B_{\mathbb{R}^m}(0; r)$ centers $u_0$ at $0 \in \mathbb{R}^m$).

---
# Part 2: Coordinate Permutations and Domain Rectification ($1 \le k \le \min\{m, n\}$)
Assume henceforth that $1 \le k \le \min\{m, n\}$. Because $\operatorname{rank} J_f(x_0) = k \ge 1$, [[Proof of Equality of Column Rank and Row Rank]] ensures that the row space $R \subseteq \mathbb{R}^{1, m}$ of $J_f(x_0)$ has dimension $k$. Applying [[Proof that Every Spanning List Contains a Basis]] and [[Proof of Invariance of Basis Length]] to the $n$ rows of $J_f(x_0)$ extracts $k$ strictly increasing row indices $1 \le j_1 < \dots < j_k \le n$ whose rows are linearly independent in $\mathbb{R}^{1, m}$. Form the $k$-by-$m$ submatrix $M_0 := \bigl(\partial_i f^{j_a}(x_0)\bigr)_{1 \le a \le k,\, 1 \le i \le m} \in \mathbb{R}^{k, m}$; its $k$ rows are linearly independent in $\mathbb{R}^{1, m}$, so its row rank equals $k$. By [[Proof of Equality of Column Rank and Row Rank]], [[Proof of Vector Space Structure and Dimension of Matrix Spaces]], and [[Proof that a Subspace of Full Dimension Equals the Ambient Space]], the column space of $M_0$ equals $\mathbb{R}^{k, 1}$, so [[Proof that Every Spanning List Contains a Basis]] and [[Proof of Invariance of Basis Length]] extract $k$ strictly increasing column indices $1 \le i_1 < \dots < i_k \le m$ forming a $k$-by-$k$ submatrix:
$$
\begin{gather}
A := \bigl(\partial_{i_b} f^{j_a}(x_0)\bigr)_{a, b = 1}^k \in \mathbb{R}^{k, k} \tag{1}
\end{gather}
$$
whose columns form a basis of $\mathbb{R}^{k, 1}$. By [[Proof of Square-Matrix Rank and Injectivity Equivalences]], [[Proof of Equality of Operator Determinant and Matrix Determinant]], and [[Proof of Invertibility Criterion and Inverse Determinant Identity]], $\det A \neq 0$.

Enumerate $\{1, \dots, m\} \setminus \{i_1, \dots, i_k\}$ in increasing order as $i_{k+1} < \dots < i_m$ (empty when $k = m$) and $\{1, \dots, n\} \setminus \{j_1, \dots, j_k\}$ in increasing order as $j_{k+1} < \dots < j_n$ (empty when $k = n$). Define the coordinate permutation $C^\infty$-diffeomorphisms $P_x : \mathbb{R}^m \to \mathbb{R}^m$ and $P_y : \mathbb{R}^n \to \mathbb{R}^n$ by:
$$
\begin{gather}
P_x(x^1, \dots, x^m) := (x^{i_1}, \dots, x^{i_m}), \qquad P_y(y^1, \dots, y^n) := (y^{j_1}, \dots, y^{j_n}). \tag{2}
\end{gather}
$$
Set $\widehat{U} := P_x(U) = (P_x^{-1})^{-1}(U)$ (open in $\mathbb{R}^m$ by [[Proof of the Topological Open-Preimage Characterization of Continuity]]), $\widehat{x}_0 := P_x(x_0) \in \widehat{U}$, $\widehat{y}_0 := P_y(y_0)$, and $\widehat{f} := P_y \circ f \circ P_x^{-1}|_{\widehat{U}} \in C^p(\widehat{U}, \mathbb{R}^n)$. For every $\widehat{x} \in \widehat{U}$ (with $x := P_x^{-1}(\widehat{x}) \in U$), [[Proof of the Chain Rule for Mappings Between Euclidean Spaces]] yields $d\widehat{f}(\widehat{x}) = dP_y\bigl(f(x)\bigr) \circ df(x) \circ d(P_x^{-1})(\widehat{x})$, and conversely $df(x) = d(P_y^{-1})(\widehat{f}(\widehat{x})) \circ d\widehat{f}(\widehat{x}) \circ dP_x(x)$. Applying Proposition 2 of [[Proof of Nullity and Rank Inequalities for Compositions]] twice gives $\dim \operatorname{range} d\widehat{f}(\widehat{x}) \le \dim \operatorname{range} df(x) \le \dim \operatorname{range} d\widehat{f}(\widehat{x})$, whence:
$$
\begin{gather}
\operatorname{rank} J_{\widehat{f}}(\widehat{x}) = \operatorname{rank} \widehat{f}(\widehat{x}) = \operatorname{rank} f(x) = k \qquad \text{for all } \widehat{x} \in \widehat{U}. \tag{3}
\end{gather}
$$
Moreover, because $\widehat{f}^a(\widehat{x}) = f^{j_a}\bigl(P_x^{-1}(\widehat{x})\bigr)$ and $\partial_{\widehat{x}^b} (P_x^{-1})^r(\widehat{x}) = \delta^r_{i_b}$ by step 2, Part 1 of [[Proof of the Jacobi Matrix, Componentwise, and Differential-Invariance Chain Rule]] yields $\partial_{\widehat{x}^b} \widehat{f}^a(\widehat{x}_0) = \partial_{i_b} f^{j_a}(x_0)$ for all $a, b \in \{1, \dots, k\}$, so the upper-left $k$-by-$k$ submatrix of $J_{\widehat{f}}(\widehat{x}_0)$ coincides with $A$ in step 1 and has nonzero determinant $\det A \neq 0$.

Now construct the local domain coordinate diffeomorphism $\widehat{\phi}$ around $\widehat{x}_0$ in two cases:
- **Subcase $k = m$:** Define $\widehat{\phi} : \widehat{U} \to \mathbb{R}^m$ by $\widehat{\phi}(\widehat{x}) := \bigl(\widehat{f}^1(\widehat{x}), \dots, \widehat{f}^m(\widehat{x})\bigr) \in C^p(\widehat{U}, \mathbb{R}^m)$. Then $J_{\widehat{\phi}}(\widehat{x}_0) = A$, so $\det J_{\widehat{\phi}}(\widehat{x}_0) = \det A \neq 0$. By `Theorem: The Inverse Function Theorem in \mathbb{R}^m` ([[Proof of the Inverse Function Theorem in R^m]]), there exist open neighborhoods $\widetilde{W} \subseteq \widehat{U}$ of $\widehat{x}_0$ and $\widehat{V} \subseteq \mathbb{R}^m$ of $\widehat{u}_0 := \widehat{\phi}(\widehat{x}_0)$ such that $\widehat{\phi}|_{\widetilde{W}} : \widetilde{W} \to \widehat{V}$ is a $C^p$-diffeomorphism. Choose $\rho > 0$ with $B_{\mathbb{R}^m}(\widehat{u}_0; \rho) \subseteq \widehat{V}$, set $r := \frac{\rho}{2\sqrt{m}} > 0$, and define the open box $B_1 := \prod_{a=1}^m (\widehat{u}_0^a - r, \widehat{u}_0^a + r) \subset \mathbb{R}^m$ (contained in $\widehat{V}$ by Coordinate Equivalence, [[Proof of the Metric Axioms and Coordinate Equivalence of the Euclidean Distance]]). Set $O(\widehat{u}_0) := B_1$ and $\widetilde{O}(\widehat{x}_0) := \bigl(\widehat{\phi}|_{\widetilde{W}}\bigr)^{-1}(B_1) \subseteq \widetilde{W}$.
- **Subcase $1 \le k < m$:** Define $\widehat{\phi} : \widehat{U} \to \mathbb{R}^m$ by:
  $$
  \begin{gather}
  \widehat{\phi}(\widehat{x}) := \bigl(\widehat{f}^1(\widehat{x}), \dots, \widehat{f}^k(\widehat{x}),\, \widehat{x}^{k+1}, \dots, \widehat{x}^m\bigr) \qquad (\widehat{x} \in \widehat{U}). \tag{4}
  \end{gather}
  $$
  Because coordinate projections belong to $C^\infty(\widehat{U}, \mathbb{R})$ ([[Proof of Coordinate Projection Differentials and 1-Form Expansion]]), $\widehat{\phi} \in C^p(\widehat{U}, \mathbb{R}^m)$, and at $\widehat{x}_0$ its Jacobi matrix takes the $2$-by-$2$ block upper-triangular form:
  $$
  \begin{gather}
  J_{\widehat{\phi}}(\widehat{x}_0) = \begin{pmatrix} A & B \\ 0_{m-k, k} & I_{m-k} \end{pmatrix}, \qquad B := \bigl(\partial_{\widehat{x}^b} \widehat{f}^a(\widehat{x}_0)\bigr)_{\substack{1 \le a \le k \\ k + 1 \le b \le m}} \in \mathbb{R}^{k, m-k}. \tag{5}
  \end{gather}
  $$
  Applying [[Proof of Determinant of Upper-Triangular and Block Upper-Triangular Matrices]] to step 5 yields $\det J_{\widehat{\phi}}(\widehat{x}_0) = (\det A)(\det I_{m-k}) = \det A \neq 0$. By `Theorem: The Inverse Function Theorem in \mathbb{R}^m` ([[Proof of the Inverse Function Theorem in R^m]]), there exist open neighborhoods $\widetilde{W} \subseteq \widehat{U}$ of $\widehat{x}_0$ and $\widehat{V} \subseteq \mathbb{R}^m$ of $\widehat{u}_0 := \widehat{\phi}(\widehat{x}_0)$ on which $\widehat{\phi}|_{\widetilde{W}} : \widetilde{W} \to \widehat{V}$ is a $C^p$-diffeomorphism. Choose $\rho > 0$ with $B_{\mathbb{R}^m}(\widehat{u}_0; \rho) \subseteq \widehat{V}$, set $r := \frac{\rho}{2\sqrt{m}} > 0$, and define the open product box $O(\widehat{u}_0) := B_1 \times B_2 \subset \mathbb{R}^m$, where:
  $$
  \begin{gather}
  B_1 := \prod_{a=1}^k (\widehat{u}_0^a - r, \widehat{u}_0^a + r) \subset \mathbb{R}^k, \qquad B_2 := \prod_{b=k+1}^m (\widehat{u}_0^b - r, \widehat{u}_0^b + r) \subset \mathbb{R}^{m-k}, \tag{6}
  \end{gather}
  $$
  writing $\widehat{u}_0 = (\widehat{u}_0', \widehat{u}_0'') \in B_1 \times B_2$. By Coordinate Equivalence ([[Proof of the Metric Axioms and Coordinate Equivalence of the Euclidean Distance]]), every $u \in B_1 \times B_2$ satisfies $\|u - \widehat{u}_0\|_2 \le \sqrt{m}\,r = \frac{\rho}{2} < \rho$, so $O(\widehat{u}_0) \subseteq \widehat{V}$. Set $\widetilde{O}(\widehat{x}_0) := \bigl(\widehat{\phi}|_{\widetilde{W}}\bigr)^{-1}\bigl(O(\widehat{u}_0)\bigr) \subseteq \widetilde{W}$.

In both subcases, $\widetilde{O}(\widehat{x}_0)$ is open in $\mathbb{R}^m$: for any $\widehat{x} \in \widetilde{O}(\widehat{x}_0)$, openness of $O(\widehat{u}_0)$ provides $\eta > 0$ with $B_{\mathbb{R}^m}(\widehat{\phi}(\widehat{x}); \eta) \subseteq O(\widehat{u}_0)$, and continuity of $\widehat{\phi}|_{\widetilde{W}}$ at $\widehat{x}$ ([[Proof of Continuous Partial Derivatives Imply Differentiability]], [[Proof that Differentiability Implies Continuity of a Multivariate Mapping]]) together with openness of $\widetilde{W}$ yields $\delta > 0$ with $B_{\mathbb{R}^m}(\widehat{x}; \delta) \subseteq \widetilde{W}$ and $\widehat{\phi}\bigl(B_{\mathbb{R}^m}(\widehat{x}; \delta)\bigr) \subseteq B_{\mathbb{R}^m}(\widehat{\phi}(\widehat{x}); \eta) \subseteq O(\widehat{u}_0)$, placing $B_{\mathbb{R}^m}(\widehat{x}; \delta) \subseteq \widetilde{O}(\widehat{x}_0)$. Because $\widehat{x}_0 \in \widetilde{O}(\widehat{x}_0)$ and $\widehat{\phi}|_{\widetilde{O}(\widehat{x}_0)} : \widetilde{O}(\widehat{x}_0) \to O(\widehat{u}_0)$ is a restriction of a $C^p$-diffeomorphism to an open subset onto its open image, $\widehat{\phi}|_{\widetilde{O}(\widehat{x}_0)} : \widetilde{O}(\widehat{x}_0) \to O(\widehat{u}_0)$ is a $C^p$-diffeomorphism.

---
# Part 3: Coordinate Elimination, Codomain Rectification, and Coordinate Restoration
Define $g := \widehat{f} \circ \bigl(\widehat{\phi}|_{\widetilde{O}(\widehat{x}_0)}\bigr)^{-1} \in C^p\bigl(O(\widehat{u}_0), \mathbb{R}^n\bigr)$ by $C^p$-composition closure. Because $\bigl(\widehat{\phi}|_{\widetilde{O}(\widehat{x}_0)}\bigr)^{-1}$ is a $C^p$-diffeomorphism, its differential is invertible everywhere on $O(\widehat{u}_0)$ ([[Proof of the Derivative of an Inverse Mapping Between Euclidean Spaces]]); applying Proposition 2 of [[Proof of Nullity and Rank Inequalities for Compositions]] to $dg(u) = d\widehat{f}(\widehat{x}) \circ d(\widehat{\phi}^{-1})(u)$ and $d\widehat{f}(\widehat{x}) = dg(u) \circ d\widehat{\phi}(\widehat{x})$ alongside step 3 yields:
$$
\begin{gather}
\operatorname{rank} J_g(u) = \operatorname{rank} g(u) = \operatorname{rank} \widehat{f}\bigl(\widehat{\phi}^{-1}(u)\bigr) = k \qquad \text{for every } u \in O(\widehat{u}_0). \tag{7}
\end{gather}
$$
Moreover, by definition of $\widehat{\phi}$ in step 4 (and the $k = m$ definition), $g^a(u) = \widehat{f}^a\bigl(\widehat{\phi}^{-1}(u)\bigr) = \widehat{\phi}^a\bigl(\widehat{\phi}^{-1}(u)\bigr) = u^a$ for every $a \in \{1, \dots, k\}$ and every $u \in O(\widehat{u}_0)$. Consequently:
$$
\begin{gather}
\frac{\partial g^a}{\partial u^b}(u) = \delta^a_b \qquad \text{for all } a \in \{1, \dots, k\},\; b \in \{1, \dots, m\},\; u \in O(\widehat{u}_0). \tag{8}
\end{gather}
$$

When $k < n$ and $1 \le k < m$, fix any $u = (u', u'') \in B_1 \times B_2 = O(\widehat{u}_0)$, any $j \in \{k + 1, \dots, n\}$, and any $i \in \{k + 1, \dots, m\}$, and form the $(k + 1)$-by-$(k + 1)$ submatrix $M_{j, i}(u)$ of $J_g(u)$ from rows $\{1, \dots, k, j\}$ and columns $\{1, \dots, k, i\}$. By step 8, $M_{j, i}(u)$ and its transpose take the form:
$$
\begin{gather}
M_{j, i}(u) = \begin{pmatrix} I_k & 0_{k, 1} \\ c^{\mathrm{t}} & \partial_{u^i} g^j(u) \end{pmatrix}, \qquad \bigl(M_{j, i}(u)\bigr)^{\mathrm{t}} = \begin{pmatrix} I_k & c \\ 0_{1, k} & \partial_{u^i} g^j(u) \end{pmatrix}, \qquad c^{\mathrm{t}} := \bigl(\partial_{u^1} g^j(u), \dots, \partial_{u^k} g^j(u)\bigr). \tag{9}
\end{gather}
$$
By [[Proof of Determinant of Transpose, Dual, and Adjoint]] and [[Proof of Determinant of Upper-Triangular and Block Upper-Triangular Matrices]] applied to step 9, $\det M_{j, i}(u) = \det \bigl(M_{j, i}(u)\bigr)^{\mathrm{t}} = (\det I_k)\,\partial_{u^i} g^j(u) = \partial_{u^i} g^j(u)$. If $\partial_{u^i} g^j(u) \neq 0$, then [[Proof of Invertibility Criterion and Inverse Determinant Identity]], [[Proof of Equality of Operator Determinant and Matrix Determinant]], and [[Proof of Square-Matrix Rank and Injectivity Equivalences]] would make the $k + 1$ columns of $M_{j, i}(u)$ linearly independent in $\mathbb{R}^{k+1, 1}$, which by restriction to rows $\{1, \dots, k, j\}$ would force columns $\{1, \dots, k, i\}$ of $J_g(u)$ to be linearly independent in $\mathbb{R}^{n, 1}$ and yield $\operatorname{rank} J_g(u) \ge k + 1$ ([[Proof that Length of Linearly Independent List is at Most Length of Spanning List]]), contradicting step 7. Thus $\partial_{u^i} g^j(u', u'') = 0$ for all $j \in \{k + 1, \dots, n\}$, $i \in \{k + 1, \dots, m\}$, and $(u', u'') \in B_1 \times B_2$.

In step 6, $B_2 \subset \mathbb{R}^{m-k}$ is non-empty, open, and convex (every straight-line path $(1 - t)w_1 + t w_2$ between $w_1, w_2 \in B_2$ remains in $B_2$ by the triangle inequality), hence a domain in $\mathbb{R}^{m-k}$. For each fixed $u' \in B_1$ and $j \in \{k + 1, \dots, n\}$, the slice $u'' \mapsto g^j(u', u'')$ belongs to $C^p(B_2, \mathbb{R}) \subseteq C^1(B_2, \mathbb{R})$ with all partial derivatives vanishing identically on $B_2$, so [[Proof of the Multivariate Characterization of Constant Functions on Domains]] yields:
$$
\begin{gather}
g^j(u', u'') = g^j(u', \widehat{u}_0'') =: h^j(u') \qquad \text{for all } (u', u'') \in B_1 \times B_2,\; j \in \{k + 1, \dots, n\}. \tag{10}
\end{gather}
$$
By step 10 and because $u' \mapsto (u', \widehat{u}_0'')$ belongs to $C^\infty(B_1, \mathbb{R}^m)$ with values in $B_1 \times B_2$, $C^p$-composition closure places $h := (h^{k+1}, \dots, h^n) \in C^p(B_1, \mathbb{R}^{n-k})$ (and when $k = m < n$, defining $h(u') := \bigl(g^{m+1}(u'), \dots, g^n(u')\bigr)$ directly places $h \in C^p(B_1, \mathbb{R}^{n-k})$). In both cases ($k = m$ and $1 \le k < m$), whenever $k < n$:
$$
\begin{gather}
g(u) = \bigl(u',\; h(u')\bigr) \qquad \text{for all } u \in O(\widehat{u}_0), \tag{11}
\end{gather}
$$
where $u' := (u^1, \dots, u^k) \in B_1$; when $k = n$, $g(u) = u' \in B_1 \subseteq \mathbb{R}^n$ directly.

Construct the codomain rectification $\widehat{\psi}$ in both cases:
- **Subcase $k = n$:** Set $O(\widehat{y}_0) := B_1 \subseteq \mathbb{R}^n$, $O(\widehat{v}_0) := B_1 \subseteq \mathbb{R}^n$, and $\widehat{\psi} := \operatorname{id}_{B_1}$. Here $\widehat{\psi}$ is a $C^\infty$-diffeomorphism, $\widehat{y}_0 = g(\widehat{u}_0) = \widehat{u}_0' \in O(\widehat{y}_0)$, $\widehat{f}\bigl(\widetilde{O}(\widehat{x}_0)\bigr) = g\bigl(O(\widehat{u}_0)\bigr) = B_1 \subseteq O(\widehat{y}_0)$, and $(\widehat{\psi} \circ \widehat{f} \circ (\widehat{\phi}|_{\widetilde{O}(\widehat{x}_0)})^{-1})(u) = (u^1, \dots, u^n)$ on $O(\widehat{u}_0)$.
- **Subcase $k < n$:** Set $O(\widehat{y}_0) := B_1 \times \mathbb{R}^{n-k} \subseteq \mathbb{R}^n$ and $O(\widehat{v}_0) := B_1 \times \mathbb{R}^{n-k} \subseteq \mathbb{R}^n$. (Both equal the open cylinder $B_1 \times \mathbb{R}^{n-k}$: for any $(y', y'') \in B_1 \times \mathbb{R}^{n-k}$, openness of $B_1$ supplies $\delta > 0$ with $B_{\mathbb{R}^k}(y'; \delta) \subseteq B_1$, whence $B_{\mathbb{R}^n}\bigl((y', y''); \delta\bigr) \subseteq B_1 \times \mathbb{R}^{n-k}$.) Define $\widehat{\psi} : O(\widehat{y}_0) \to O(\widehat{v}_0)$ and $\widehat{\chi} : O(\widehat{v}_0) \to O(\widehat{y}_0)$ by:
  $$
  \begin{gather}
  \widehat{\psi}(y', y'') := \bigl(y',\; y'' - h(y')\bigr), \qquad \widehat{\chi}(v', v'') := \bigl(v',\; v'' + h(v')\bigr) \qquad \bigl(y', v' \in B_1,\; y'', v'' \in \mathbb{R}^{n-k}\bigr). \tag{12}
  \end{gather}
  Direct substitution verifies $(\widehat{\chi} \circ \widehat{\psi})(y', y'') = (y', y'')$ and $(\widehat{\psi} \circ \widehat{\chi})(v', v'') = (v', v'')$, so $\widehat{\psi}$ is a bijection with inverse $\widehat{\psi}^{-1} = \widehat{\chi}$. Because coordinate projections onto $B_1$ and $\mathbb{R}^{n-k}$ are $C^\infty$ and $h \in C^p(B_1, \mathbb{R}^{n-k})$, $C^p$-composition closure together with Part 1 of [[Proof of Coordinate Partial-Derivative Rules for Linear Combinations, Products, and Quotients]] (applied inductively up to order $p$, or every finite order $r \in \mathbb{N}_0$ when $p = \infty$) places both $\widehat{\psi}$ and $\widehat{\psi}^{-1}$ in $C^p(B_1 \times \mathbb{R}^{n-k}, \mathbb{R}^n)$, so $\widehat{\psi}$ is a $C^p$-diffeomorphism. Moreover, step 11 gives $\widehat{y}_0 = g(\widehat{u}_0) = \bigl(\widehat{u}_0', h(\widehat{u}_0')\bigr) \in O(\widehat{y}_0)$, $\widehat{f}\bigl(\widetilde{O}(\widehat{x}_0)\bigr) = g\bigl(O(\widehat{u}_0)\bigr) \subseteq B_1 \times \mathbb{R}^{n-k} = O(\widehat{y}_0)$, and combining step 11 with step 12 yields for all $u \in O(\widehat{u}_0)$:
  $$
  \begin{gather}
  \bigl(\widehat{\psi} \circ \widehat{f} \circ (\widehat{\phi}|_{\widetilde{O}(\widehat{x}_0)})^{-1}\bigr)(u) = \widehat{\psi}\bigl(u', h(u')\bigr) = \bigl(u',\; h(u') - h(u')\bigr) = (\underbrace{u^1, \dots, u^k}_{k \text{ terms}},\, \underbrace{0, \dots, 0}_{n - k \text{ zeros}}). \tag{13}
  \end{gather}
  $$

Finally, restore the original unpermuted coordinates by defining:
$$
\begin{gather}
O(x_0) := P_x^{-1}\bigl(\widetilde{O}(\widehat{x}_0)\bigr) \subseteq U, \qquad O(u_0) := O(\widehat{u}_0), \qquad O(y_0) := P_y^{-1}\bigl(O(\widehat{y}_0)\bigr) \subseteq \mathbb{R}^n, \qquad O(v_0) := O(\widehat{v}_0), \tag{14}
\end{gather}
$$
together with:
$$
\begin{gather}
\phi := \widehat{\phi}|_{\widetilde{O}(\widehat{x}_0)} \circ P_x|_{O(x_0)} : O(x_0) \longrightarrow O(u_0), \qquad \psi := \widehat{\psi} \circ P_y|_{O(y_0)} : O(y_0) \longrightarrow O(v_0). \tag{15}
\end{gather}
$$
Because $P_x$ and $P_y$ are continuous on $\mathbb{R}^m$ and $\mathbb{R}^n$, [[Proof of the Topological Open-Preimage Characterization of Continuity]] guarantees that $O(x_0)$ and $O(y_0)$ in step 14 are open neighborhoods of $x_0 = P_x^{-1}(\widehat{x}_0)$ and $y_0 = P_y^{-1}(\widehat{y}_0)$, respectively, with $f\bigl(O(x_0)\bigr) = P_y^{-1}\bigl(\widehat{f}(\widetilde{O}(\widehat{x}_0))\bigr) \subseteq P_y^{-1}\bigl(O(\widehat{y}_0)\bigr) = O(y_0)$. By diffeomorphism composition closure, $\phi$ and $\psi$ in step 15 are $C^p$-diffeomorphisms with $u_0 := \phi(x_0) = \widehat{u}_0$ and $v_0 := \psi(y_0) = \widehat{\psi}(\widehat{y}_0)$, and for every $u = (u^1, \dots, u^m) \in O(u_0)$ step 13 (when $k < n$) and the $k = n$ subcase yield:
$$
\begin{gather}
(\psi \circ f \circ \phi^{-1})(u^1, \dots, u^m) = \bigl(\widehat{\psi} \circ \widehat{f} \circ (\widehat{\phi}|_{\widetilde{O}(\widehat{x}_0)})^{-1}\bigr)(u^1, \dots, u^m) = (\underbrace{u^1, \dots, u^k}_{k \text{ terms}},\, \underbrace{0, \dots, 0}_{n - k \text{ zeros}}), \tag{16}
\end{gather}
$$
where the $n - k$ trailing zeros are absent when $k = n$. Evaluating step 16 at $u = u_0$ gives $v_0 = \psi(y_0) = (u_0^1, \dots, u_0^k, 0, \dots, 0)$ (or $(u_0^1, \dots, u_0^n)$ when $k = n$); composing $\phi$ with $T_{u_0}(u) := u - u_0$ and $\psi$ with $T_{v_0}(v) := v - v_0$ yields $C^p$-diffeomorphisms $\tilde{\phi} := T_{u_0} \circ \phi$ onto $O(u_0) - u_0$ and $\tilde{\psi} := T_{v_0} \circ \psi$ onto $O(v_0) - v_0$ sending $x_0 \mapsto 0 \in \mathbb{R}^m$ and $y_0 \mapsto 0 \in \mathbb{R}^n$ while preserving the canonical formula $(\tilde{\psi} \circ f \circ \tilde{\phi}^{-1})(\tilde{u}^1, \dots, \tilde{u}^m) = (\tilde{u}^1, \dots, \tilde{u}^k, 0, \dots, 0)$ (with trailing zeros absent when $k = n$) throughout $O(u_0) - u_0$.

$$\textbf{Q.E.D.}$$
