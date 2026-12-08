---
dg-publish: true
---
Let $m \in \mathbb{N}$, let $p \in \mathbb{N} \cup \{\infty\}$ with $p \ge 3$, let $G \subseteq \mathbb{R}^m$ be an open set, let $f \in C^p(G, \mathbb{R})$, and let $x_0 = (x_0^1, \dots, x_0^m) \in G$ be a nondegenerate critical point of $f$, so $\nabla f(x_0) = 0$ (meaning $\partial_i f(x_0) = 0$ for all $i \in \{1, \dots, m\}$) and the symmetric [[Chapter 4 - The Basic Facts of Multivariate Differentiation|Hessian matrix]] $H_f(x_0) = \bigl(\partial_{ij} f(x_0)\bigr)_{i,j=1}^m \in \mathbb{R}^{m, m}$ satisfies $\det H_f(x_0) \neq 0$ with Sylvester inertia triple $(n_+, n_-, 0)$ and Morse index $k := n_- \in \{0, 1, \dots, m\}$. Equip $\mathbb{R}^m$ with its [[Chapter 1 - The Linear Structure on R^m|standard basis $\{e_1, \dots, e_m\}$, Euclidean inner product, Euclidean norm $\|\cdot\|_2$]], and [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|Euclidean metric $d$]].

---
# Part 1
Because $G$ is open in $\mathbb{R}^m$ and $x_0 \in G$, there exists a radius $r_0 > 0$ such that $B(x_0; r_0) \subseteq G$. Define the translated and shifted function $\tilde{f} : B(0; r_0) \to \mathbb{R}$ by:
$$
\tilde{f}(z) := f(x_0 + z) - f(x_0) \qquad \bigl(z \in B(0; r_0)\bigr). \tag{1}
$$
Every open Euclidean ball $B(0; r_0)$ is convex (for $z_1, z_2 \in B(0; r_0)$ and $t \in [0, 1]$, the triangle inequality gives $\|(1 - t)z_1 + t z_2\|_2 \le (1 - t)\|z_1\|_2 + t\|z_2\|_2 < r_0$) and hence star-shaped with respect to $0$. Because translation $z \mapsto x_0 + z$ preserves all partial derivatives, step 1 satisfies $\tilde{f} \in C^p\bigl(B(0; r_0), \mathbb{R}\bigr)$, $\tilde{f}(0) = 0$, $\frac{\partial \tilde{f}}{\partial z^i}(0) = \frac{\partial f}{\partial x^i}(x_0) = 0$, and $\frac{\partial^2 \tilde{f}}{\partial z^i \partial z^j}(0) = \frac{\partial^2 f}{\partial x^i \partial x^j}(x_0)$ for all $i, j \in \{1, \dots, m\}$.

Applying [[Proof of Smooth Hadamard's Factorization Lemma|Smooth Hadamard's Factorization Lemma]] to $\tilde{f} \in C^p\bigl(B(0; r_0), \mathbb{R}\bigr)$ ($p \ge 3 \ge 1$) yields functions $g_1, \dots, g_m \in C^{p-1}\bigl(B(0; r_0), \mathbb{R}\bigr)$ defined by:
$$
g_i(z) := \int_0^1 \frac{\partial \tilde{f}}{\partial z^i}(t z)\,dt, \qquad \tilde{f}(z) = \sum_{i=1}^m z^i\,g_i(z), \qquad g_i(0) = \frac{\partial \tilde{f}}{\partial z^i}(0) = 0 \qquad \bigl(z \in B(0; r_0),\; i \in \{1, \dots, m\}\bigr). \tag{2}
$$
Because $p - 1 \ge 2 \ge 1$ (with $\infty - 1 := \infty$) and $g_i(0) = 0$ in step 2, applying [[Proof of Smooth Hadamard's Factorization Lemma|Smooth Hadamard's Factorization Lemma]] a second time to each $g_i \in C^{p-1}\bigl(B(0; r_0), \mathbb{R}\bigr)$ yields functions $\tilde{h}_{ij} \in C^{p-2}\bigl(B(0; r_0), \mathbb{R}\bigr)$ ($i, j \in \{1, \dots, m\}$; here $p - 2 \ge 1$ when $p \in \mathbb{N}$ and $\infty - 2 := \infty$) given by:
$$
\tilde{h}_{ij}(z) := \int_0^1 \frac{\partial g_i}{\partial z^j}(s z)\,ds, \qquad g_i(z) = \sum_{j=1}^m z^j\,\tilde{h}_{ij}(z), \qquad \tilde{h}_{ij}(0) = \frac{\partial g_i}{\partial z^j}(0) \qquad \bigl(z \in B(0; r_0)\bigr). \tag{3}
$$

By Part 3 (inductive derivative formula at order $r = 1$) of [[Proof of Smooth Hadamard's Factorization Lemma|Smooth Hadamard's Factorization Lemma]] applied to step 2 (valid since $p \ge 3 \ge 2$), $\frac{\partial g_i}{\partial z^j}(z) = \int_0^1 t\,\frac{\partial^2 \tilde{f}}{\partial z^j \partial z^i}(t z)\,dt$ for all $z \in B(0; r_0)$. Evaluating at $z = 0$ in step 3 yields:
$$
\tilde{h}_{ij}(0) = \frac{\partial g_i}{\partial z^j}(0) = \int_0^1 t\,\frac{\partial^2 \tilde{f}}{\partial z^j \partial z^i}(0)\,dt = \frac{\partial^2 \tilde{f}}{\partial z^j \partial z^i}(0) \int_0^1 t\,dt = \frac{1}{2}\,\frac{\partial^2 f}{\partial x^j \partial x^i}(x_0). \tag{4}
$$
Symmetrize by defining $h_{ij} : B(0; r_0) \to \mathbb{R}$ and $H(z) := \bigl(h_{ij}(z)\bigr)_{i,j=1}^m \in \mathbb{R}^{m, m}$ via:
$$
h_{ij}(z) := \frac{1}{2}\bigl(\tilde{h}_{ij}(z) + \tilde{h}_{ji}(z)\bigr) \qquad \bigl(z \in B(0; r_0),\; i, j \in \{1, \dots, m\}\bigr). \tag{5}
$$
By [[Proof of Smoothness of Matrix Inversion on the General Linear Group|linear-combination closure of $C^{p-2}$ functions]], $h_{ij} \in C^{p-2}\bigl(B(0; r_0), \mathbb{R}\bigr)$ satisfies $h_{ij} = h_{ji}$. Substituting step 3 into step 2 and averaging over swapped dummy indices $i \leftrightarrow j$ gives:
$$
\tilde{f}(z) = \sum_{i,j=1}^m z^i z^j\,\tilde{h}_{ij}(z) = \sum_{i,j=1}^m z^i z^j\,h_{ij}(z) = z^{\mathrm{t}} H(z)\,z \qquad \text{for all } z \in B(0; r_0). \tag{6}
$$
Because $f \in C^p(G, \mathbb{R}) \subseteq C^2(G, \mathbb{R})$, [[Proof of Clairaut's Theorem on Mixed Partial Derivatives|Clairaut's Theorem on Mixed Partial Derivatives]] guarantees $\partial_{ji} f(x_0) = \partial_{ij} f(x_0)$ for all $i \neq j$ (and identically for $i = j$). Combining step 4 and step 5 therefore gives:
$$
h_{ij}(0) = \frac{1}{2}\left(\frac{1}{2}\partial_{ji} f(x_0) + \frac{1}{2}\partial_{ij} f(x_0)\right) = \frac{1}{2}\partial_{ij} f(x_0), \qquad \text{so} \qquad H(0) = \frac{1}{2} H_f(x_0). \tag{7}
$$
Scaling every row of $H_f(x_0)$ by $\frac{1}{2}$ via [[Proof of Elementary Row and Column Operations on Determinants|the determinant scaling property]] yields $\det H(0) = 2^{-m}\det H_f(x_0) \neq 0$.

---
# Part 2
Prove by finite induction on $r \in \{1, \dots, m + 1\}$ (applying [[Proof that Induction Works|mathematical induction]] to the statement for $r \in \mathbb{N}$: either $r > m + 1$, or $1 \le r \le m + 1$ and the claim $S(r)$ holds) the assertion $S(r)$: *there exist an open neighborhood $U_r \subseteq \mathbb{R}^m$ of $0$, a $C^{p-2}$-diffeomorphism $\phi_r : U_r \to \phi_r(U_r) \subseteq B(0; r_0)$ onto an open neighborhood $\phi_r(U_r)$ of $0$ with $\phi_r(0) = 0$, signs $\varepsilon_1, \dots, \varepsilon_{r-1} \in \{+1, -1\}$ (empty when $r = 1$), and functions $H_{ij} \in C^{p-2}(U_r, \mathbb{R})$ ($i, j \in \{r, \dots, m\}$) satisfying $H_{ij} = H_{ji}$ (empty when $r = m + 1$) such that for all $u = (u^1, \dots, u^m) \in U_r$:*
$$
(\tilde{f} \circ \phi_r)(u) = \sum_{a=1}^{r-1} \varepsilon_a (u^a)^2 + \sum_{i,j=r}^m u^i u^j\,H_{ij}(u). \tag{8}
$$

- **Base Case ($r = 1$):** Set $U_1 := B(0; r_0)$, $\phi_1 := \operatorname{id}_{U_1}$, and $H_{ij} := h_{ij} \in C^{p-2}(U_1, \mathbb{R})$ ($i, j \in \{1, \dots, m\}$). By step 5 and step 6, $S(1)$ holds.

- **Inductive Step ($r \to r + 1$, with $1 \le r \le m$):** Assume $S(r)$ holds for a fixed $r \in \{1, \dots, m\}$.
  1. **Quadratic Congruence and Invertibility of the Remaining Block:** Set $M_r := \bigl(H_{ij}(0)\bigr)_{i,j=r}^m \in \mathbb{R}^{m-r+1,\, m-r+1}$ and form the symmetric block-diagonal matrix:
     $$
     A_r := \begin{pmatrix} \operatorname{diag}(\varepsilon_1, \dots, \varepsilon_{r-1}) & 0 \\ 0 & M_r \end{pmatrix} \in \mathbb{R}^{m, m} \qquad \bigl(A_1 := M_1 \text{ when } r = 1\bigr). \tag{9}
     \end{gather}
     For $i, j \in \{r, \dots, m\}$, continuity of $H_{ij}$ at $0$ gives $H_{ij}(u) - H_{ij}(0) \to 0$ as $u \to 0$; by [[Proof of the Equivalence Inequalities for Euclidean, Max, and Taxicab Norms on R^m|the norm equivalence inequalities on $\mathbb{R}^m$]], $|u^i u^j| \le \|u\|_2^2$, whence $\bigl|\sum_{i,j=r}^m u^i u^j \bigl(H_{ij}(u) - H_{ij}(0)\bigr)\bigr| \le \|u\|_2^2 \sum_{i,j=r}^m |H_{ij}(u) - H_{ij}(0)| = o\bigl(\|u\|_2^2\bigr)$ as $u \to 0$ ([[Chapter 1 - The Linear Structure on R^m|Landau asymptotic comparison]]). Thus step 8 and step 9 yield:
     $$
     (\tilde{f} \circ \phi_r)(u) = u^{\mathrm{t}} A_r u + o\bigl(\|u\|_2^2\bigr) \qquad (u \to 0). \tag{10}
     \end{gather}
     On the other hand, because $\phi_r \in C^{p-2}(U_r, \mathbb{R}^m) \subseteq C^1(U_r, \mathbb{R}^m)$ ($p \ge 3 \implies p - 2 \ge 1$) with $\phi_r(0) = 0$, [[Proof of Continuous Partial Derivatives Imply Differentiability|continuous partial derivatives implying differentiability]] and [[Proof of Uniqueness and Jacobian Matrix Representation of the Multivariate Differential|the Jacobian matrix representation of the multivariate differential]] yield $\phi_r(u) = L u + \alpha(u)$ on $U_r$, where $L := J_{\phi_r}(0) \in \mathbb{R}^{m, m}$ and $\alpha(u) = o(\|u\|_2)$ as $u \to 0$. By [[Proof of Boundedness and Uniform Continuity of Linear Maps on R^m|the boundedness of linear maps on $\mathbb{R}^m$]], $\|L u\|_2 \le \|L\|_{\mathrm{op}}\,\|u\|_2$; choosing $\delta_1 > 0$ with $B(0; \delta_1) \subseteq U_r$ and $\|\alpha(u)\|_2 \le \|u\|_2$ on $B(0; \delta_1)$ places $\|\phi_r(u)\|_2 \le (\|L\|_{\mathrm{op}} + 1)\|u\|_2$ on $B(0; \delta_1)$. Writing $E(u) := H(\phi_r(u)) - H(0)$, continuity of $\phi_r$ and $h_{ij}$ at $0$ ([[Proof of the Local Properties of Continuous Mappings in R^m|local properties of continuous mappings]]) ensures $E_{ij}(u) \to 0$ as $u \to 0$, so $\bigl|\phi_r(u)^{\mathrm{t}} E(u)\,\phi_r(u)\bigr| \le \|\phi_r(u)\|_2^2 \sum_{i,j=1}^m |E_{ij}(u)| = o(\|u\|_2^2)$. Likewise, by [[Proof of Boundedness and Uniform Continuity of Linear Maps on R^m|the boundedness of linear maps on $\mathbb{R}^m$]] and [[Proof of the Cauchy-Schwarz Inequality|the Cauchy–Schwarz inequality]], both $\bigl|(Lu)^{\mathrm{t}} H(0)\alpha(u)\bigr| \le \|H(0)\|_{\mathrm{op}}\,\|L\|_{\mathrm{op}}\,\|u\|_2\,\|\alpha(u)\|_2$ and $\bigl|\alpha(u)^{\mathrm{t}} H(0)\alpha(u)\bigr| \le \|H(0)\|_{\mathrm{op}}\,\|\alpha(u)\|_2^2$ are $o(\|u\|_2^2)$ as $u \to 0$. Expanding $\tilde{f}(\phi_r(u)) = \phi_r(u)^{\mathrm{t}} H(\phi_r(u))\,\phi_r(u)$ from step 6 therefore yields:
     $$
     (\tilde{f} \circ \phi_r)(u) = u^{\mathrm{t}} \bigl(L^{\mathrm{t}} H(0)\,L\bigr) u + o\bigl(\|u\|_2^2\bigr) \qquad (u \to 0). \tag{11}
     \end{gather}
     Fix an arbitrary $w \in \mathbb{R}^m$. For $w = 0$, $w^{\mathrm{t}} A_r w = 0 = w^{\mathrm{t}}(L^{\mathrm{t}} H(0) L) w$; for $w \neq 0$, subtracting step 11 from step 10 at $u = t w \in U_r$ ($0 < t < \delta_1 / \|w\|_2$), dividing by $t^2 > 0$, and letting $t \to 0^+$ establishes $w^{\mathrm{t}} A_r w = w^{\mathrm{t}} \bigl(L^{\mathrm{t}} H(0) L\bigr) w$ for all $w \in \mathbb{R}^m$. Because both $A_r$ and $L^{\mathrm{t}} H(0) L$ are symmetric matrices, [[Proof of Polarization Characterization of Quadratic Forms|the polarization characterization of quadratic forms]] (uniqueness of the symmetric bilinear form representing a quadratic form) together with step 7 forces:
     $$
     A_r = \bigl[J_{\phi_r}(0)\bigr]^{\mathrm{t}} H(0)\,J_{\phi_r}(0) = \frac{1}{2}\,\bigl[J_{\phi_r}(0)\bigr]^{\mathrm{t}} H_f(x_0)\,J_{\phi_r}(0). \tag{12}
     \end{gather}
     Because $\phi_r$ is a $C^{p-2}$-diffeomorphism ($p - 2 \ge 1$), [[Proof of the Derivative of an Inverse Mapping Between Euclidean Spaces|the derivative of an inverse mapping]] gives $\det J_{\phi_r}(0) \neq 0$. Applying [[Proof of Multiplicativity of the Determinant for Operators and Matrices|determinant multiplicativity]] and [[Proof of Determinant of Transpose, Dual, and Adjoint|the determinant of a transpose]] to step 12 gives $\det A_r = \bigl(\det J_{\phi_r}(0)\bigr)^2 \det H(0) \neq 0$. By step 9 and [[Proof of Determinant of Upper-Triangular and Block Upper-Triangular Matrices|the determinant of block upper-triangular matrices]], $\det A_r = (\prod_{a=1}^{r-1} \varepsilon_a)\,\det M_r = \pm \det M_r$ (or $\det A_1 = \det M_1$ when $r = 1$), forcing $\det M_r \neq 0$.

  2. **Coordinate Pivot Ensuring a Nonzero Diagonal Entry:** If $H_{rr}(0) \neq 0$ already holds (in particular, always when $r = m$, since $\det M_m = H_{mm}(0) \neq 0$), set $U_r' := U_r$, $\hat{\phi}_r := \phi_r$, and $\widehat{H}_{ij} := H_{ij}$. Suppose instead that $r < m$ and $H_{rr}(0) = 0$. Because $\det M_r \neq 0$, $M_r$ cannot be the zero matrix, so some entry $H_{jk}(0)$ ($r \le j \le k \le m$, using symmetry $H_{jk} = H_{kj}$) is nonzero:
     - *Case A:* There exists $k \in \{r + 1, \dots, m\}$ with $H_{kk}(0) \neq 0$. Let $T : \mathbb{R}^m \to \mathbb{R}^m$ be the linear coordinate swap exchanging $u^r \leftrightarrow u^k$ (fixing $u^a$ for $a \notin \{r, k\}$). Then $T = T^{-1} \in C^\infty(\mathbb{R}^m, \mathbb{R}^m)$, $U_r' := T(U_r)$ is an open neighborhood of $0$, $\hat{\phi}_r := \phi_r \circ T|_{U_r'}$ is a $C^{p-2}$-diffeomorphism preserving $\sum_{a=1}^{r-1} \varepsilon_a (u^a)^2$, and $\widehat{H}_{rr}(u) := H_{kk}(T(u))$ satisfies $\widehat{H}_{rr}(0) = H_{kk}(0) \neq 0$ (with $\widehat{H}_{ij}$ obtained by swapping index labels $r \leftrightarrow k$ and precomposing with $T$).
     - *Case B:* $H_{ii}(0) = 0$ for all $i \in \{r, \dots, m\}$, so there exist $r \le j < k \le m$ with $H_{jk}(0) \neq 0$. If $j > r$, first apply the coordinate swap $u^r \leftrightarrow u^j$ as in Case A so that without loss of generality $j = r < k$, with symmetric coefficients $B_{il} \in C^{p-2}(U_r^{(0)}, \mathbb{R})$ ($i, l \in \{r, \dots, m\}$) satisfying $B_{ii}(0) = 0$ for all $i \ge r$ and $B_{rk}(0) = B_{kr}(0) \neq 0$. Define the linear shear $S : \mathbb{R}^m \to \mathbb{R}^m$ by $S^k(\tilde{u}) := \tilde{u}^k + \tilde{u}^r$ and $S^i(\tilde{u}) := \tilde{u}^i$ ($i \neq k$), with explicit inverse $(S^{-1}(u))^k = u^k - u^r$ and $(S^{-1}(u))^i = u^i$ ($i \neq k$). Since $k > r$, $S$ fixes $\tilde{u}^1, \dots, \tilde{u}^{r-1}$. Writing $u^i = \sum_{a=r}^m \sigma_{i, a} \tilde{u}^a$ for $u = S(\tilde{u})$ (where $\sigma_{i, a} := \delta_{i, a}$ except $\sigma_{k, r} := 1$) on the open neighborhood $U_r' := S^{-1}(U_r^{(0)})$ of $0$ produces $\hat{\phi}_r := \phi_r^{(0)} \circ S|_{U_r'}$ and symmetric functions $\widehat{H}_{ab} \in C^{p-2}(U_r', \mathbb{R})$ ($a, b \in \{r, \dots, m\}$):
       $$
       \widehat{H}_{ab}(\tilde{u}) := \sum_{i,l=r}^m \sigma_{i, a}\,B_{il}\bigl(S(\tilde{u})\bigr)\,\sigma_{l, b}, \qquad \widehat{H}_{rr}(0) = B_{rr}(0) + 2 B_{rk}(0) + B_{kk}(0) = 2 B_{rk}(0) \neq 0. \tag{13}
       $$
     In all cases, $(\tilde{f} \circ \hat{\phi}_r)(u) = \sum_{a=1}^{r-1} \varepsilon_a (u^a)^2 + \sum_{i,j=r}^m u^i u^j \widehat{H}_{ij}(u)$ on $U_r'$, with $\widehat{H}_{ij} = \widehat{H}_{ji} \in C^{p-2}(U_r', \mathbb{R})$ and $\widehat{H}_{rr}(0) \neq 0$ by step 13.

  3. **Completing the Square:** Because $\widehat{H}_{rr} \in C^{p-2}(U_r', \mathbb{R}) \subseteq C(U_r', \mathbb{R})$ satisfies $\widehat{H}_{rr}(0) \neq 0$, [[Proof of the Local Properties of Continuous Mappings in R^m|local sign preservation for continuous mappings]] provides an open neighborhood $U_r'' \subseteq U_r'$ of $0$ on which $\widehat{H}_{rr}(u) \neq 0$ has constant sign $\varepsilon_r := \operatorname{sgn}\bigl(\widehat{H}_{rr}(0)\bigr) \in \{+1, -1\}$, meaning $\varepsilon_r\,\widehat{H}_{rr}(u) > 0$ for all $u \in U_r''$. Define $\rho_r : U_r'' \to (0, \infty)$ and $\Psi_r : U_r'' \to \mathbb{R}^m$ by:
     $$
     \rho_r(u) := \sqrt{\varepsilon_r\,\widehat{H}_{rr}(u)}, \qquad \Psi_r^a(u) := u^a \;\; (a \neq r), \qquad \Psi_r^r(u) := \rho_r(u)\left(u^r + \sum_{j=r+1}^m \frac{\widehat{H}_{rj}(u)}{\widehat{H}_{rr}(u)}\,u^j\right), \tag{14}
     $$
     where the sum over $j \in \{r + 1, \dots, m\}$ is zero when $r = m$. Because $s(t) := \sqrt{t}$ on $(0, \infty)$ is the inverse of $x \mapsto x^2$ on $(0, \infty)$, [[Proof of The Derivative of an Inverse Function|the inverse function derivative rule]] gives $s'(t) = \frac{1}{2 s(t)}$, and inductively [[Proof of The Quotient Rule of Differentiation|the quotient rule]] shows $s \in C^\infty((0, \infty), \mathbb{R})$. By [[Proof of the Implicit Function Theorem|$C^1$-composition closure]] and [[Proof of Higher-Order Smoothness and Second Derivative of Implicit Mappings|higher-order smoothness of compositions]], $\rho_r \in C^{p-2}(U_r'', \mathbb{R})$; by [[Proof of Smoothness of Matrix Inversion on the General Linear Group|product and non-vanishing quotient closure of $C^{p-2}$]], $\Psi_r \in C^{p-2}(U_r'', \mathbb{R}^m)$.

     Directly from step 14, $\Psi_r(0) = 0$. Setting $q_r(u) := u^r + \sum_{j=r+1}^m \frac{\widehat{H}_{rj}(u)}{\widehat{H}_{rr}(u)} u^j$ gives $q_r(0) = 0$, $\partial_b q_r(0) = 0$ for $1 \le b < r$, and $\partial_r q_r(0) = 1$, so [[Proof of Coordinate Partial-Derivative Rules for Linear Combinations, Products, and Quotients|the coordinate partial-derivative rules]] yield $\partial_b \Psi_r^r(0) = \rho_r(0)\,\delta_{b, r}$ for $1 \le b \le r$. Since $\partial_b \Psi_r^a(0) = \delta_{a, b}$ for $a \neq r$, $J_{\Psi_r}(0)$ is upper-triangular with diagonal entries $(1, \dots, 1, \rho_r(0), 1, \dots, 1)$, whence [[Proof of Determinant of Upper-Triangular and Block Upper-Triangular Matrices|the determinant of an upper-triangular matrix]] gives $\det J_{\Psi_r}(0) = \rho_r(0) > 0$. Because $p - 2 \ge 1$, [[Proof of the Inverse Function Theorem in R^m|the Inverse Function Theorem in $\mathbb{R}^m$]] provides an open neighborhood $W_r \subseteq U_r''$ of $0$ and an open neighborhood $U_{r+1} := \Psi_r(W_r) \subseteq \mathbb{R}^m$ of $0$ on which $\Psi_r|_{W_r} : W_r \to U_{r+1}$ is a $C^{p-2}$-diffeomorphism.

     For every $u \in W_r$, $\widehat{H}_{rr}(u) = \varepsilon_r \bigl(\rho_r(u)\bigr)^2$ and symmetry $\widehat{H}_{rj} = \widehat{H}_{jr}$ expand step 14 as:
     $$
     \begin{aligned}
     \varepsilon_r\,\bigl(\Psi_r^r(u)\bigr)^2 &= \widehat{H}_{rr}(u)(u^r)^2 + 2 u^r \sum_{j=r+1}^m \widehat{H}_{rj}(u)\,u^j + \sum_{i,j=r+1}^m \frac{\widehat{H}_{ri}(u)\widehat{H}_{rj}(u)}{\widehat{H}_{rr}(u)}\,u^i u^j \\[2mm]
     &= \sum_{i,j=r}^m u^i u^j\,\widehat{H}_{ij}(u) - \sum_{i,j=r+1}^m u^i u^j \left(\widehat{H}_{ij}(u) - \frac{\widehat{H}_{ri}(u)\widehat{H}_{rj}(u)}{\widehat{H}_{rr}(u)}\right).
     \end{aligned} \tag{15}
     $$
     Define $\phi_{r+1} := \hat{\phi}_r|_{W_r} \circ (\Psi_r|_{W_r})^{-1} : U_{r+1} \to \hat{\phi}_r(W_r) \subseteq B(0; r_0)$ and, for $i, j \in \{r + 1, \dots, m\}$ and $v \in U_{r+1}$,
     $$
     \widetilde{H}_{ij}(v) := \left(\widehat{H}_{ij} - \frac{\widehat{H}_{ri}\widehat{H}_{rj}}{\widehat{H}_{rr}}\right)\!\bigl((\Psi_r|_{W_r})^{-1}(v)\bigr). \tag{16}
     $$
     Because $\hat{\phi}_r$ is a diffeomorphism on $U_r'$, $\hat{\phi}_r(W_r) = (\hat{\phi}_r^{-1})^{-1}(W_r)$ is open in $\mathbb{R}^m$, $\phi_{r+1}$ is a $C^{p-2}$-diffeomorphism with $\phi_{r+1}(0) = 0$, and $\widetilde{H}_{ij} = \widetilde{H}_{ji} \in C^{p-2}(U_{r+1}, \mathbb{R})$ by arithmetic and composition closure of $C^{p-2}$. Setting $u := (\Psi_r|_{W_r})^{-1}(v)$ (so $v^a = \Psi_r^a(u) = u^a$ for all $a \neq r$ and $v^r = \Psi_r^r(u)$) and substituting step 15 and step 16 yields:
     $$
     (\tilde{f} \circ \phi_{r+1})(v) = \sum_{a=1}^r \varepsilon_a (v^a)^2 + \sum_{i,j=r+1}^m v^i v^j\,\widetilde{H}_{ij}(v) \qquad \text{for all } v \in U_{r+1}, \tag{17}
     $$
     completing the inductive step $S(r + 1)$ (with step 17 matching step 8 at index $r + 1$).

By [[Proof that Induction Works|mathematical induction]], $S(m + 1)$ holds.

---
# Part 3
At $r = m + 1$, the second sum in step 8 is empty, producing an open neighborhood $U_{m+1} \subseteq \mathbb{R}^m$ of $0$, a $C^{p-2}$-diffeomorphism $\phi_{m+1} : U_{m+1} \to \phi_{m+1}(U_{m+1}) \subseteq B(0; r_0)$ with $\phi_{m+1}(0) = 0$, and signs $\varepsilon_1, \dots, \varepsilon_m \in \{+1, -1\}$ satisfying:
$$
(\tilde{f} \circ \phi_{m+1})(v) = \sum_{a=1}^m \varepsilon_a (v^a)^2 = v^{\mathrm{t}} D v \qquad \text{for all } v \in U_{m+1}, \qquad D := \operatorname{diag}(\varepsilon_1, \dots, \varepsilon_m). \tag{18}
$$
Repeating the exact quadratic congruence argument of steps 10–12 (with $r = m + 1$ and $A_{m+1} := D$) shows that $(\tilde{f} \circ \phi_{m+1})(v) = v^{\mathrm{t}} \bigl(L_{m+1}^{\mathrm{t}} H(0) L_{m+1}\bigr) v + o(\|v\|_2^2)$ as $v \to 0$ with $L_{m+1} := J_{\phi_{m+1}}(0)$, whence comparing with step 18 and applying [[Proof of Polarization Characterization of Quadratic Forms|the polarization characterization of quadratic forms]] alongside step 7 establishes:
$$
D = \bigl[J_{\phi_{m+1}}(0)\bigr]^{\mathrm{t}} H(0)\,J_{\phi_{m+1}}(0) = \frac{1}{2}\,\bigl[J_{\phi_{m+1}}(0)\bigr]^{\mathrm{t}} H_f(x_0)\,J_{\phi_{m+1}}(0). \tag{19}
$$
Because $\phi_{m+1}$ is a $C^{p-2}$-diffeomorphism ($p - 2 \ge 1$), [[Proof of the Derivative of an Inverse Mapping Between Euclidean Spaces|the derivative of an inverse mapping]] gives $\det J_{\phi_{m+1}}(0) \neq 0$, so the columns $w_1, \dots, w_m \in \mathbb{R}^m$ of $L_{m+1} = J_{\phi_{m+1}}(0)$ form a basis of $\mathbb{R}^m$ by [[Proof of Invertibility Criterion and Inverse Determinant Identity|the invertibility criterion]] and [[Proof of Square-Matrix Rank and Injectivity Equivalences|square-matrix rank equivalences]]. Consider the symmetric bilinear form $\rho(u, v) := \frac{1}{2}\,u^{\mathrm{t}} H_f(x_0) v$ on $\mathbb{R}^m$. By step 19, $\mathcal{M}\bigl(\rho, (w_1, \dots, w_m)\bigr) = D = \operatorname{diag}(\varepsilon_1, \dots, \varepsilon_m)$. Because scaling any basis diagonalization of $H_f(x_0)$ by $\frac{1}{2} > 0$ preserves the signs of all diagonal entries, the negative inertia index of $\rho$ equals $n_-\bigl(\frac{1}{2} H_f(x_0)\bigr) = n_-\bigl(H_f(x_0)\bigr) = k$. Applying [[Proof of Sylvesters Law of Inertia for Real Quadratic Forms|Sylvester's Law of Inertia]] to $\rho$ shows that the count of $-1$ signs among $\varepsilon_1, \dots, \varepsilon_m$ is exactly $k$.

List $\{a \in \{1, \dots, m\} \mid \varepsilon_a = -1\} = \{a_1, \dots, a_k\}$ (empty if $k = 0$) and $\{a \in \{1, \dots, m\} \mid \varepsilon_a = +1\} = \{b_1, \dots, b_{m-k}\}$ (empty if $k = m$), and define the linear coordinate permutation $P : \mathbb{R}^m \to \mathbb{R}^m$ by $(P v)^i := v^{a_i}$ ($1 \le i \le k$) and $(P v)^{k+j} := v^{b_j}$ ($1 \le j \le m - k$). Set $V := P(U_{m+1}) \subseteq \mathbb{R}^m$, $U := x_0 + \phi_{m+1}(U_{m+1}) \subseteq B(x_0; r_0) \subseteq G$, and define $g : V \to U$ by:
$$
g(y) := x_0 + \phi_{m+1}\bigl(P^{-1} y\bigr) \qquad (y \in V). \tag{20}
$$
Because $P$ and $z \mapsto x_0 + z$ are invertible affine $C^\infty$-diffeomorphisms of $\mathbb{R}^m$, both $V$ (an open neighborhood of $P(0) = 0$) and $U$ (an open neighborhood of $x_0$) are open in $\mathbb{R}^m$, $g$ in step 20 is a $C^{p-2}$-diffeomorphism onto $U$ (with inverse $g^{-1}(x) = P\bigl(\phi_{m+1}^{-1}(x - x_0)\bigr)$) satisfying $g(0) = x_0$, and substituting $v := P^{-1} y \in U_{m+1}$ into step 1, step 18, and step 20 produces for every $y = (y^1, \dots, y^m) \in V$:
$$
(f \circ g)(y) = f\bigl(x_0 + \phi_{m+1}(v)\bigr) = f(x_0) + (\tilde{f} \circ \phi_{m+1})(v) = f(x_0) + \sum_{a=1}^m \varepsilon_a (v^a)^2 = f(x_0) - \sum_{i=1}^k (y^i)^2 + \sum_{i=k+1}^m (y^i)^2. \tag{21}
$$
Step 20 and step 21 establish the theorem.

$$\textbf{Q.E.D.}$$
