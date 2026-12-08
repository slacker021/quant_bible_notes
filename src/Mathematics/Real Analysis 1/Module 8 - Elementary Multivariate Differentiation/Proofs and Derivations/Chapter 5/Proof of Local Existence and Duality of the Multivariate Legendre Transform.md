---
dg-publish: true
---
Let $m, p \in \mathbb{N}$ with $p \ge 2$, let $U \subseteq \mathbb{R}^m$ be an open neighborhood of $x_0 = (x_0^1, \dots, x_0^m) \in \mathbb{R}^m$, let $f \in C^p(U, \mathbb{R})$, set $\xi_0 := \nabla f(x_0) \in \mathbb{R}^m$, and assume that the Hessian matrix $H_f(x_0) = \bigl(\frac{\partial^2 f}{\partial x^i \partial x^j}(x_0)\bigr)_{i,j=1}^m \in \mathbb{R}^{m, m}$ satisfies [[Chapter 4 - The Basic Facts of Multivariate Differentiation|$d(x_0) := \det H_f(x_0) \neq 0$]] by [[Chapter 3 - The Basic Laws of Multivariate Differentiation|the basic laws of multivariate differentiation]]. Equip $\mathbb{R}^m$ with its [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|standard Euclidean norm]] $\|\cdot\|_2$ and [[Chapter 1 - The Linear Structure on R^m|inner product]] $\langle \cdot, \cdot \rangle$.

---
# Part 1
First verify that the product set $\mathbb{R}^m \times U \subseteq \mathbb{R}^{2m}$ is open in $\mathbb{R}^{2m}$: for any $(\xi, x) \in \mathbb{R}^m \times U$, openness of $U$ gives $r > 0$ with $B_{\mathbb{R}^m}(x; r) \subseteq U$, and any $(\tilde{\xi}, \tilde{x}) \in B_{\mathbb{R}^{2m}}((\xi, x); r)$ satisfies $\|\tilde{x} - x\|_2 \le \|(\tilde{\xi} - \xi, \tilde{x} - x)\|_2 < r$, placing $B_{\mathbb{R}^{2m}}((\xi, x); r) \subseteq \mathbb{R}^m \times U$. Define the mapping $F = (F^1, \dots, F^m) : \mathbb{R}^m \times U \to \mathbb{R}^m$ by:
$$
\begin{gather}
F^i(\xi, x) := \frac{\partial f}{\partial x^i}(x) - \xi_i \qquad \bigl(i \in \{1, \dots, m\},\; (\xi, x) \in \mathbb{R}^m \times U\bigr). \tag{1}
\end{gather}
$$
Because $f \in C^p(U, \mathbb{R})$ with $p \ge 2$, each partial derivative $\frac{\partial f}{\partial x^i}$ belongs to $C^{p-1}(U, \mathbb{R})$ with $p - 1 \ge 1$, while $(\xi, x) \mapsto -\xi_i$ is smooth on $\mathbb{R}^{2m}$; thus $F \in C^{p-1}(\mathbb{R}^m \times U, \mathbb{R}^m)$. Evaluating step 1 at $(\xi_0, x_0)$ yields $F(\xi_0, x_0) = \nabla f(x_0) - \xi_0 = 0$. Computing the partial Jacobi matrices of $F$ with respect to $\xi$ and $x$ on $\mathbb{R}^m \times U$ gives $F'_\xi(\xi, x) = -I_m$ and:
$$
\begin{gather}
\bigl(F'_x(\xi, x)\bigr)_{i,j} = \frac{\partial F^i}{\partial x^j}(\xi, x) = \frac{\partial^2 f}{\partial x^j \partial x^i}(x) = \frac{\partial^2 f}{\partial x^i \partial x^j}(x) = \bigl(H_f(x)\bigr)_{i,j}, \tag{2}
\end{gather}
$$
where the third equality follows from [[Proof of Clairaut's Theorem on Mixed Partial Derivatives|Clairaut's theorem on mixed partial derivatives]] (valid since $f \in C^p(U, \mathbb{R}) \subseteq C^2(U, \mathbb{R})$). In particular, $\det F'_x(\xi_0, x_0) = \det H_f(x_0) = d(x_0) \neq 0$.

Applying [[Proof of the Implicit Function Theorem|the Implicit Function Theorem]] to $F(\xi, x) = 0$ at $(\xi_0, x_0)$ yields an open product box $I_\xi^m \times I_x^m \subseteq \mathbb{R}^m \times U$ containing $(\xi_0, x_0)$ and a unique mapping $\psi = (\psi^1, \dots, \psi^m) \in C^{p-1}(I_\xi^m, I_x^m)$ (so $\psi(I_\xi^m) \subseteq I_x^m \subseteq U$) such that:
1. For all $(\xi, x) \in I_\xi^m \times I_x^m$, $\xi = \nabla f(x) \iff F(\xi, x) = 0 \iff x = \psi(\xi)$ (with $\psi(\xi_0) = x_0$);
2. For all $(\xi, x) \in I_\xi^m \times I_x^m$, $H_f(x) = F'_x(\xi, x)$ is invertible ($\det H_f(x) \neq 0$), and for every $\xi \in I_\xi^m$:
   $$
   \begin{gather}
   \psi'(\xi) = -\Bigl[F'_x\bigl(\xi, \psi(\xi)\bigr)\Bigr]^{-1} F'_\xi\bigl(\xi, \psi(\xi)\bigr) = -\Bigl[H_f\bigl(\psi(\xi)\bigr)\Bigr]^{-1}(-I_m) = \Bigl[H_f\bigl(\psi(\xi)\bigr)\Bigr]^{-1}. \tag{3}
   \end{gather}
   $$

Define the local Legendre transform $f^* : I_\xi^m \to \mathbb{R}$ by $f^*(\xi) := \sum_{i=1}^m \xi_i \psi^i(\xi) - f\bigl(\psi(\xi)\bigr)$. Because $p - 1 \ge 1$ and $I_\xi^m$, $I_x^m$ are open, [[Proof of Continuous Partial Derivatives Imply Differentiability|continuous partial derivatives imply differentiability]], so $\psi$ is differentiable on $I_\xi^m$ and $f$ is differentiable on $I_x^m$. Fix $\xi \in I_\xi^m$ and $j \in \{1, \dots, m\}$, and differentiate $f^*(\xi)$ partially with respect to $\xi_j$ via [[Proof of Coordinate Partial-Derivative Rules for Linear Combinations, Products, and Quotients|the coordinate partial-derivative rules]] and [[Proof of the Jacobi Matrix, Componentwise, and Differential-Invariance Chain Rule|the componentwise chain rule]]:
$$
\begin{align}
\frac{\partial f^*}{\partial \xi_j}(\xi) &= \psi^j(\xi) + \sum_{i=1}^m \xi_i\,\frac{\partial \psi^i}{\partial \xi_j}(\xi) - \sum_{i=1}^m \frac{\partial f}{\partial x^i}\bigl(\psi(\xi)\bigr)\,\frac{\partial \psi^i}{\partial \xi_j}(\xi) \nonumber \\[2mm]
&= \psi^j(\xi) + \sum_{i=1}^m \Bigl(\xi_i - \frac{\partial f}{\partial x^i}\bigl(\psi(\xi)\bigr)\Bigr)\frac{\partial \psi^i}{\partial \xi_j}(\xi) = \psi^j(\xi), \tag{4}
\end{align}
$$
where the sum vanishes identically because $\nabla f\bigl(\psi(\xi)\bigr) = \xi$ for every $\xi \in I_\xi^m$. Since every component $\psi^j$ ($j \in \{1, \dots, m\}$) belongs to $C^{p-1}(I_\xi^m, \mathbb{R})$, every partial derivative of $f^*$ of order $r \in \{1, \dots, p\}$ is a partial derivative of order $r - 1 \le p - 1$ of some $\psi^j$, hence exists and is continuous on $I_\xi^m$. Therefore [[Chapter 4 - The Basic Facts of Multivariate Differentiation|$f^* \in C^p(I_\xi^m, \mathbb{R})$]]. By [[Proof of Partial Derivative Representation of the Differential of a Real-Valued Function|the partial-derivative representation of the differential]] and [[Proof of Coordinate Projection Differentials and 1-Form Expansion|the 1-form expansion in coordinate projection differentials]], step 4 establishes $df^*(\xi) = \sum_{i=1}^m \psi^i(\xi)\,d\xi_i$ and $\nabla_\xi f^*(\xi) = \psi(\xi)$ on $I_\xi^m$.

---
# Part 2
For every pair $(x, \xi) \in I_x^m \times I_\xi^m$ satisfying $\xi = \nabla f(x)$, Part 1 gives $x = \psi(\xi)$, $f^*(\xi) = \sum_{i=1}^m \xi_i x^i - f(x) = \langle \xi, x \rangle - f(x)$, and step 4 gives $\frac{\partial f^*}{\partial \xi_i}(\xi) = \psi^i(\xi) = x^i$ ($i \in \{1, \dots, m\}$), establishing the symmetric duality relations:
$$
\begin{gather}
f^*(\xi) + f(x) = \sum_{i=1}^m \xi_i x^i = \langle \xi, x \rangle, \qquad \xi_i = \frac{\partial f}{\partial x^i}(x), \qquad x^i = \frac{\partial f^*}{\partial \xi_i}(\xi) \qquad \bigl(i \in \{1, \dots, m\}\bigr). \tag{5}
\end{gather}
$$

To establish local involutivity, define $G : I_x^m \times I_\xi^m \to \mathbb{R}^m$ on the open product neighborhood $I_x^m \times I_\xi^m$ of $(x_0, \xi_0)$ by:
$$
\begin{gather}
G(x, \xi) := \nabla_\xi f^*(\xi) - x = \psi(\xi) - x. \tag{6}
\end{gather}
$$
Because $\psi \in C^{p-1}(I_\xi^m, I_x^m)$ with $p - 1 \ge 1$, $G \in C^{p-1}(I_x^m \times I_\xi^m, \mathbb{R}^m)$, $G(x_0, \xi_0) = \psi(\xi_0) - x_0 = 0$, and step 3 yields:
$$
\begin{gather}
G'_\xi(x_0, \xi_0) = \psi'(\xi_0) = \bigl[H_f(x_0)\bigr]^{-1}, \tag{7}
\end{gather}
$$
which is invertible with [[Proof of Invertibility Criterion and Inverse Determinant Identity|$\det G'_\xi(x_0, \xi_0) = \bigl(\det H_f(x_0)\bigr)^{-1} \neq 0$]]. Applying [[Proof of the Implicit Function Theorem|the Implicit Function Theorem]] to $G(x, \xi) = 0$ at $(x_0, \xi_0)$ produces smaller open product boxes $J_x^m \subseteq I_x^m$ around $x_0$ and $J_\xi^m \subseteq I_\xi^m$ around $\xi_0$ together with a unique mapping $\tilde{\psi} \in C^{p-1}(J_x^m, J_\xi^m)$ such that for all $(x, \xi) \in J_x^m \times J_\xi^m$:
$$
\begin{gather}
\nabla_\xi f^*(\xi) = x \iff G(x, \xi) = 0 \iff \xi = \tilde{\psi}(x). \tag{8}
\end{gather}
$$
Consequently, the local Legendre transform $(f^*)^* : J_x^m \to \mathbb{R}$ exists on $J_x^m$ and is given by $(f^*)^*(x) = \langle x, \tilde{\psi}(x) \rangle - f^*\bigl(\tilde{\psi}(x)\bigr)$. For any $x \in J_x^m \subseteq I_x^m$, set $\xi := \tilde{\psi}(x) \in J_\xi^m \subseteq I_\xi^m$. By step 6 and step 8, $\psi(\xi) = \nabla_\xi f^*(\xi) = x$; since $(\xi, x) \in I_\xi^m \times I_x^m$, Part 1 forces $\xi = \nabla f(x)$ (so $\tilde{\psi}(x) = \nabla f(x)$), and substituting step 5 yields:
$$
\begin{gather}
(f^*)^*(x) = \langle x, \xi \rangle - f^*(\xi) = \langle \xi, x \rangle - \bigl(\langle \xi, x \rangle - f(x)\bigr) = f(x) \qquad \text{for all } x \in J_x^m. \tag{9}
\end{gather}
$$

---
# Part 3
Let $(x, \xi) \in I_x^m \times I_\xi^m$ be any corresponding pair with $\xi = \nabla f(x)$, so that $x = \psi(\xi)$. Because $f \in C^p(U, \mathbb{R}) \subseteq C^2(U, \mathbb{R})$ and $f^* \in C^p(I_\xi^m, \mathbb{R}) \subseteq C^2(I_\xi^m, \mathbb{R})$, [[Proof of Clairaut's Theorem on Mixed Partial Derivatives|Clairaut's theorem on mixed partial derivatives]] guarantees that both $H_f(x)$ and $H_{f^*}(\xi)$ are symmetric: $H_f(x)^{\mathrm{t}} = H_f(x)$ and $H_{f^*}(\xi)^{\mathrm{t}} = H_{f^*}(\xi)$.

Differentiating step 4 ($\partial_{\xi_j} f^* = \psi^j$) with respect to $\xi_i$ ($i, j \in \{1, \dots, m\}$) gives $\bigl(H_{f^*}(\xi)\bigr)_{i,j} = \frac{\partial^2 f^*}{\partial \xi_i \partial \xi_j}(\xi) = \frac{\partial \psi^j}{\partial \xi_i}(\xi) = \bigl(\psi'(\xi)^{\mathrm{t}}\bigr)_{i,j}$. Combining this with symmetry of $H_{f^*}(\xi)$, step 3, [[Proof of Algebraic Properties of Matrix Transposition|the algebraic properties of matrix transposition]], and symmetry of $H_f(x)$ yields:
$$
\begin{gather}
H_{f^*}(\xi) = H_{f^*}(\xi)^{\mathrm{t}} = \psi'(\xi) = \bigl[H_f(\psi(\xi))\bigr]^{-1} = \bigl[H_f(x)\bigr]^{-1}. \tag{10}
\end{gather}
$$
By [[Proof of Algebraic Laws and One-Sided Invertibility of Square Matrices|the algebraic laws of square matrices]], $H_f(x)$ and $H_{f^*}(\xi)$ are mutually inverse symmetric matrices. Because $H_f(x) H_{f^*}(\xi) = I_m$, [[Proof of Invertibility Criterion and Inverse Determinant Identity|the inverse determinant identity]] and [[Proof of Multiplicativity of the Determinant for Operators and Matrices|multiplicativity of the determinant]] give $d(x) \neq 0$, $d^*(\xi) = \det H_{f^*}(\xi) = \frac{1}{d(x)} \neq 0$, and:
$$
\begin{gather}
d(x) \cdot d^*(\xi) = \det H_f(x) \cdot \det H_{f^*}(\xi) = \det\bigl(H_f(x) H_{f^*}(\xi)\bigr) = \det I_m = 1. \tag{11}
\end{gather}
$$

For the cofactor formulas, when $m = 1$, $H_f(x) = \bigl(\partial_{11} f(x)\bigr)$ and $H_{f^*}(\xi) = \bigl(\partial_{\xi_1 \xi_1} f^*(\xi)\bigr)$ have cofactors $d_{11}(x) = 1$ and $d^*_{11}(\xi) = 1$, so step 10 and step 11 immediately give $\partial_{\xi_1 \xi_1} f^*(\xi) = 1/d(x) = d_{11}(x)/d(x)$ and $\partial_{11} f(x) = 1/d^*(\xi) = d^*_{11}(\xi)/d^*(\xi)$. When $m \ge 2$, applying [[Proof of Cofactor Expansion, Classical Adjugate Identity, and Cramers Rule|the classical adjugate identity]] to $H_f(x)$ and $H_{f^*}(\xi)$ in step 10 gives:
$$
\begin{gather}
H_{f^*}(\xi) = \frac{1}{d(x)}\,\operatorname{adj}\bigl(H_f(x)\bigr), \qquad H_f(x) = \frac{1}{d^*(\xi)}\,\operatorname{adj}\bigl(H_{f^*}(\xi)\bigr), \tag{12}
\end{gather}
$$
where $\bigl(\operatorname{adj}(H_f(x))\bigr)_{i,j} = d_{ji}(x)$ and $\bigl(\operatorname{adj}(H_{f^*}(\xi))\bigr)_{i,j} = d^*_{ji}(\xi)$. Because $H_f(x)$ and $H_{f^*}(\xi)$ are symmetric, deleting row $j$ and column $i$ produces the transpose of deleting row $i$ and column $j$; by [[Proof of Determinant of Transpose, Dual, and Adjoint|the determinant of the transpose]], $d_{ji}(x) = d_{ij}(x)$ and $d^*_{ji}(\xi) = d^*_{ij}(\xi)$ for all $i, j \in \{1, \dots, m\}$. Reading the $(i, j)$-entry of both matrix equalities in step 12 therefore yields:
$$
\begin{gather}
\frac{\partial^2 f^*}{\partial \xi_i \partial \xi_j}(\xi) = \frac{d_{ij}(x)}{d(x)}, \qquad \frac{\partial^2 f}{\partial x^i \partial x^j}(x) = \frac{d^*_{ij}(\xi)}{d^*(\xi)} \qquad \bigl(i, j \in \{1, \dots, m\}\bigr). \tag{13}
\end{gather}
$$

---
# Part 4
Assume now that $f$ is convex on a convex open neighborhood $W_0 \subseteq U$ of $x_0$. Choose a radius $r > 0$ such that the open ball $B(x_0; r)$ satisfies $B(x_0; r) \subseteq W_0 \cap I_x^m \subseteq U$ (which is [[Proof of the Topological Classification of Euclidean Balls, Exteriors, and Spheres|open]] and convex because for any $u, v \in B(x_0; r)$ and $t \in [0, 1]$, $\|(1-t)u + t v - x_0\|_2 \le (1-t)\|u - x_0\|_2 + t\|v - x_0\|_2 < r$).

Fix an arbitrary $x \in B(x_0; r)$ and any non-zero direction $h \in \mathbb{R}^m \setminus \{0\}$. Set $\delta := \frac{r - \|x - x_0\|_2}{\|h\|_2} > 0$, so that $x + t h \in B(x_0; r)$ for every $t \in (-\delta, \delta)$, and define $\phi : (-\delta, \delta) \to \mathbb{R}$ by $\phi(t) := f(x + t h)$. For all $t_1, t_2 \in (-\delta, \delta)$ and $\alpha_1, \alpha_2 \ge 0$ with $\alpha_1 + \alpha_2 = 1$, convexity of $f$ on $W_0 \supseteq B(x_0; r)$ yields:
$$
\begin{gather}
\phi(\alpha_1 t_1 + \alpha_2 t_2) = f\bigl(\alpha_1(x + t_1 h) + \alpha_2(x + t_2 h)\bigr) \le \alpha_1 f(x + t_1 h) + \alpha_2 f(x + t_2 h) = \alpha_1 \phi(t_1) + \alpha_2 \phi(t_2), \tag{14}
\end{gather}
$$
so $\phi$ is convex on $(-\delta, \delta)$. Because $f \in C^p(U, \mathbb{R}) \subseteq C^2(U, \mathbb{R})$, applying [[Proof of Higher-Order Derivatives of Affine-Line Restrictions|the higher-order derivative formula for affine-line restrictions]] on every compact subinterval of $(-\delta, \delta)$ (with $k = 2$) shows that $\phi \in C^2\bigl((-\delta, \delta), \mathbb{R}\bigr)$ with $\phi''(t) = \sum_{i,j=1}^m \partial_{ij} f(x + t h)\,h^i h^j = h^{\mathrm{t}} H_f(x + t h)\,h$. By [[Proof of Second-Order Differential Criterion for Convexity|the second-order differential criterion for convexity]], convexity of $\phi$ in step 14 forces $\phi''(0) = h^{\mathrm{t}} H_f(x)\,h \ge 0$. Since $0^{\mathrm{t}} H_f(x)\,0 = 0$, $H_f(x)$ is [[Chapter 4 - The Basic Facts of Multivariate Differentiation|positive semidefinite]] for every $x \in B(x_0; r)$.

Furthermore, because $B(x_0; r) \subseteq I_x^m$ and $(\xi_0, x) \in I_\xi^m \times I_x^m$, Part 1 ensures that $H_f(x)$ is invertible ($\det H_f(x) \neq 0$) for every $x \in B(x_0; r)$. If $h \in \mathbb{R}^m$ satisfies $q(h) := h^{\mathrm{t}} H_f(x)\,h = 0$, then $q(u) \ge 0 = q(h)$ for all $u \in \mathbb{R}^m$, so $h$ is an interior global minimum of the smooth quadratic form $q$ on $\mathbb{R}^m$. By [[Proof of the Multivariate First-Order Necessary Condition for Interior Extrema|the multivariate first-order necessary condition for interior extrema]] and symmetry of $H_f(x)$, $0 = \nabla q(h) = 2 H_f(x)\,h$, and multiplying by $\frac{1}{2}[H_f(x)]^{-1}$ forces $h = 0$. Consequently, $h^{\mathrm{t}} H_f(x)\,h > 0$ for all $h \in \mathbb{R}^m \setminus \{0\}$ and all $x \in B(x_0; r)$; in particular, $H_f(x_0) \succ 0$ is positive definite.

Because $\psi : I_\xi^m \to I_x^m$ is continuous at $\xi_0$ with $\psi(\xi_0) = x_0 \in B(x_0; r)$ and both $I_\xi^m$ and $B(x_0; r)$ are open, there exists $\rho > 0$ such that $B(\xi_0; \rho) \subseteq I_\xi^m$ and $\psi\bigl(B(\xi_0; \rho)\bigr) \subseteq B(x_0; r)$. Note that $B(\xi_0; \rho)$ is open and convex. Fix any $\xi \in B(\xi_0; \rho)$ and set $x := \psi(\xi) \in B(x_0; r)$. By step 10, $H_{f^*}(\xi) = [H_f(x)]^{-1}$. For every $w \in \mathbb{R}^m \setminus \{0\}$, the vector $u := [H_f(x)]^{-1} w$ is non-zero (since $[H_f(x)]^{-1}$ is invertible) and satisfies $H_f(x)\,u = w$; using symmetry of $H_f(x)$ and $[H_f(x)]^{-1}$ gives:
$$
\begin{gather}
w^{\mathrm{t}} H_{f^*}(\xi)\,w = \bigl(H_f(x)\,u\bigr)^{\mathrm{t}} [H_f(x)]^{-1} \bigl(H_f(x)\,u\bigr) = u^{\mathrm{t}} H_f(x)^{\mathrm{t}} u = u^{\mathrm{t}} H_f(x)\,u > 0. \tag{15}
\end{gather}
$$
Thus $H_{f^*}(\xi) \succ 0$ everywhere on $B(\xi_0; \rho)$.

To prove strict convexity of $f^*$ on $B(\xi_0; \rho)$, let $\xi_1, \xi_2 \in B(\xi_0; \rho)$ with $\xi_1 \neq \xi_2$. Choose $\varepsilon := \frac{1}{2}\min\bigl(\frac{\rho - \|\xi_1 - \xi_0\|_2}{\|\xi_2 - \xi_1\|_2},\, \frac{\rho - \|\xi_2 - \xi_0\|_2}{\|\xi_2 - \xi_1\|_2}\bigr) > 0$, so that $\gamma(t) := (1 - t)\xi_1 + t\xi_2 \in B(\xi_0; \rho)$ for all $t \in (-\varepsilon, 1 + \varepsilon)$. Defining $g(t) := f^*\bigl(\gamma(t)\bigr)$ on $(-\varepsilon, 1 + \varepsilon)$, [[Proof of Higher-Order Derivatives of Affine-Line Restrictions|the higher-order derivative formula for affine-line restrictions]] gives $g \in C^2\bigl((-\varepsilon, 1 + \varepsilon), \mathbb{R}\bigr)$, and step 15 with $\xi_2 - \xi_1 \neq 0$ yields:
$$
\begin{gather}
g''(t) = (\xi_2 - \xi_1)^{\mathrm{t}} H_{f^*}\bigl(\gamma(t)\bigr)(\xi_2 - \xi_1) > 0 \qquad \text{for all } t \in (-\varepsilon, 1 + \varepsilon). \tag{16}
\end{gather}
$$
By [[Proof of Second-Order Differential Criterion for Convexity|the second-order differential criterion for convexity]] applied to step 16, $g$ is strictly convex on $(-\varepsilon, 1 + \varepsilon)$; evaluating at $t \in (0, 1)$ gives $f^*\bigl((1 - t)\xi_1 + t\xi_2\bigr) = g(t) < (1 - t)g(0) + t g(1) = (1 - t)f^*(\xi_1) + t f^*(\xi_2)$, establishing strict convexity of $f^*$ on $B(\xi_0; \rho)$.

Finally, fix any $\xi \in B(\xi_0; \rho)$ and set $x_\xi := \psi(\xi) \in B(x_0; r)$, so that $\nabla f(x_\xi) = \xi$ and $\langle \xi, x_\xi \rangle - f(x_\xi) = f^*(\xi)$. For any $x \in B(x_0; r) \setminus \{x_\xi\}$, choose $\eta > 0$ so small that $(1 - t)x_\xi + t x \in B(x_0; r)$ for all $t \in (-\eta, 1 + \eta)$, and set $h(t) := f\bigl((1 - t)x_\xi + t x\bigr)$. Because $x - x_\xi \neq 0$ and $H_f \succ 0$ on $B(x_0; r)$, $h''(t) = (x - x_\xi)^{\mathrm{t}} H_f\bigl((1 - t)x_\xi + t x\bigr)(x - x_\xi) > 0$ on $(-\eta, 1 + \eta)$, so $h$ is strictly convex on $(-\eta, 1 + \eta)$ by [[Proof of Second-Order Differential Criterion for Convexity|the second-order differential criterion for convexity]]. Applying [[Proof of Supporting Tangent Characterization of Convexity|the supporting tangent characterization of convexity]] to $h$ at $0$ and $1$ gives:
$$
\begin{gather}
f(x) = h(1) > h(0) + h'(0)(1 - 0) = f(x_\xi) + \bigl\langle \nabla f(x_\xi),\, x - x_\xi \bigr\rangle = f(x_\xi) + \langle \xi, x - x_\xi \rangle. \tag{17}
\end{gather}
$$
Rearranging step 17 produces $\langle \xi, x \rangle - f(x) < \langle \xi, x_\xi \rangle - f(x_\xi) = f^*(\xi)$ for all $x \in B(x_0; r) \setminus \{x_\xi\}$, with equality at $x = x_\xi \in B(x_0; r)$, proving $f^*(\xi) = \max_{x \in B(x_0; r)} \bigl(\langle \xi, x \rangle - f(x)\bigr)$.
$$\textbf{Q.E.D.}$$
