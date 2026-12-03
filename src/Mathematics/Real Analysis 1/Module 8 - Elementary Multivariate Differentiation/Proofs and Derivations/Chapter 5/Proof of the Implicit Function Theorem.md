---
dg-publish: true
---
Let $m, n, p \in \mathbb{N}$ with $p \ge 1$, let $U \subseteq \mathbb{R}^{m+n} \cong \mathbb{R}^m \times \mathbb{R}^n$ be an open neighborhood of $(x_0, y_0) \in \mathbb{R}^m \times \mathbb{R}^n$ with $x_0 = (x_0^1, \dots, x_0^m)$ and $y_0 = (y_0^1, \dots, y_0^n)$, and let $F = (F^1, \dots, F^n) : U \to \mathbb{R}^n$ belong to $C^p(U, \mathbb{R}^n)$ and satisfy $F(x_0, y_0) = 0$ and $\det F'_y(x_0, y_0) \neq 0$ (equivalently, $F'_y(x_0, y_0)$ is invertible by [[Proof of Invertibility Criterion and Inverse Determinant Identity]]). Equip Euclidean spaces with their standard bases, Euclidean inner products, Euclidean norms $\|\cdot\|_2$, and Euclidean distances $d$ ([[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets]], [[Chapter 1 - The Linear Structure on R^m]]).

---
# Part 1: Primary Proof via Induction on Output Dimension
First establish an auxiliary closure property for smooth compositions. Let $d_1, d_2, d_3 \in \mathbb{N}$, let $W_h \subseteq \mathbb{R}^{d_1}$ and $W_g \subseteq \mathbb{R}^{d_2}$ be open sets, and let $r \in \mathbb{N}_0$. It is claimed that whenever $h = (h^1, \dots, h^{d_2}) \in C^r(W_h, \mathbb{R}^{d_2})$ satisfies $h(W_h) \subseteq W_g$ and $g = (g^1, \dots, g^{d_3}) \in C^r(W_g, \mathbb{R}^{d_3})$, the composite mapping $g \circ h$ belongs to $C^r(W_h, \mathbb{R}^{d_3})$. Proceed by induction on $r \in \mathbb{N}_0$ ([[Proof that Induction Works]]):
- **Base Case ($r = 0$):** For each $\ell \in \{1, \dots, d_3\}$, $g^\ell \in C(W_g, \mathbb{R})$ and $h \in C(W_h, \mathbb{R}^{d_2})$, so $g^\ell \circ h \in C(W_h, \mathbb{R})$ by Part 3 of [[Proof of the Local Properties of Continuous Mappings in R^m]]. By `Definition: Higher-Order Partial Derivatives and Smoothness Classes C^k(G, \mathbb{R})` ([[Chapter 4 - The Basic Facts of Differential Calculus of Real-Valued Functions of Several Variables]]), $g \circ h \in C^0(W_h, \mathbb{R}^{d_3})$.
- **Inductive Step ($r - 1 \to r$, $r \ge 1$):** Assume the composition property holds at order $r - 1$. Let $h \in C^r(W_h, \mathbb{R}^{d_2})$ with $h(W_h) \subseteq W_g$ and $g \in C^r(W_g, \mathbb{R}^{d_3})$. Because $h \in C^1(W_h, \mathbb{R}^{d_2})$ and $g \in C^1(W_g, \mathbb{R}^{d_3})$ on open sets, Part 2 of [[Proof of Continuous Partial Derivatives Imply Differentiability]] ensures that $h$ is differentiable everywhere on $W_h$ and $g$ is differentiable everywhere on $W_g$. Applying Part 1 of [[Proof of the Jacobi Matrix, Componentwise, and Differential-Invariance Chain Rule]] yields, for every $\ell \in \{1, \dots, d_3\}$, $i \in \{1, \dots, d_1\}$, and $u \in W_h$:
  $$
  \begin{gather}
  \frac{\partial (g^\ell \circ h)}{\partial u^i}(u) = \sum_{j=1}^{d_2} \frac{\partial g^\ell}{\partial v^j}\bigl(h(u)\bigr)\,\frac{\partial h^j}{\partial u^i}(u). \tag{1}
  \end{gather}
  $$
  Because $\frac{\partial g^\ell}{\partial v^j} \in C^{r-1}(W_g, \mathbb{R})$ and $h \in C^r(W_h, \mathbb{R}^{d_2}) \subseteq C^{r-1}(W_h, \mathbb{R}^{d_2})$, the induction hypothesis places $u \mapsto \frac{\partial g^\ell}{\partial v^j}\bigl(h(u)\bigr)$ in $C^{r-1}(W_h, \mathbb{R})$. Since $\frac{\partial h^j}{\partial u^i} \in C^{r-1}(W_h, \mathbb{R})$ and $C^{r-1}(W_h, \mathbb{R})$ is closed under finite products and sums (verified inductively by order via Part 5 of [[Proof of the Local Properties of Continuous Mappings in R^m]] and Parts 1 and 2 of [[Proof of Coordinate Partial-Derivative Rules for Linear Combinations, Products, and Quotients]] together with [[Proof of Continuous Partial Derivatives Imply Differentiability]]), step 1 places $\frac{\partial (g^\ell \circ h)}{\partial u^i} \in C^{r-1}(W_h, \mathbb{R})$ for every $i \in \{1, \dots, d_1\}$ and $\ell \in \{1, \dots, d_3\}$, whence $g \circ h \in C^r(W_h, \mathbb{R}^{d_3})$.

Now prove the theorem by mathematical induction on the output dimension $n \in \mathbb{N}$ ([[Proof that Induction Works]]) across all $m, p \in \mathbb{N}$ ($p \ge 1$), open neighborhoods $U \subseteq \mathbb{R}^{m+n}$, anchor points $(x_0, y_0) \in U$, and mappings $F \in C^p(U, \mathbb{R}^n)$ satisfying $F(x_0, y_0) = 0$ and $\det F'_y(x_0, y_0) \neq 0$.

- **Base Case ($n = 1$):** Here $F : U \to \mathbb{R}$ is a scalar $C^p$-function on $U \subseteq \mathbb{R}^{m+1}$ with $F(x_0, y_0) = 0$ and $\det F'_y(x_0, y_0) = \frac{\partial F}{\partial y^1}(x_0, y_0) \neq 0$. Applying [[Proof of the Scalar Multivariate Implicit Function Theorem]] provides an open product box $I = I_x^m \times I_y^1 \subseteq U$ containing $(x_0, y_0)$ and a unique function $f : I_x^m \to I_y^1$ belonging to $C^p(I_x^m, \mathbb{R})$ such that $F(x, y) = 0 \iff y = f(x)$ for all $(x, y) \in I_x^m \times I_y^1$, $\det F'_y(x, y) = \frac{\partial F}{\partial y^1}(x, y) \neq 0$ (so $F'_y(x, y)$ is invertible) for all $(x, y) \in I_x^m \times I_y^1$, and by [[Proof of Uniqueness and Jacobian Matrix Representation of the Multivariate Differential]] the $1$-by-$m$ Jacobi matrix $J_f(x)$ satisfies $f'(x) = J_f(x) = -\bigl[F'_y\bigl(x, f(x)\bigr)\bigr]^{-1} F'_x\bigl(x, f(x)\bigr) \in \mathbb{R}^{1, m}$ for all $x \in I_x^m$.

- **Inductive Step ($n - 1 \to n$, $n \ge 2$):** Fix $n \ge 2$ and assume that the theorem holds for $n - 1$ equations and unknowns across all input dimensions $m' \in \mathbb{N}$ and smoothness orders $p \ge 1$. Let $m, p \in \mathbb{N}$ ($p \ge 1$), let $U \subseteq \mathbb{R}^{m+n}$ be an open neighborhood of $(x_0, y_0)$, and let $F = (F^1, \dots, F^n) \in C^p(U, \mathbb{R}^n)$ satisfy $F(x_0, y_0) = 0$ and $\det F'_y(x_0, y_0) \neq 0$.

  **Step A (Pre-Induction Neighborhood Shrinkage):** Because $F \in C^p(U, \mathbb{R}^n)$ with $p \ge 1$, every entry $(x, y) \mapsto \frac{\partial F^k}{\partial y^j}(x, y)$ ($k, j \in \{1, \dots, n\}$) belongs to $C^{p-1}(U, \mathbb{R}) \subseteq C(U, \mathbb{R})$. By [[Proof of Leibniz Permutation Expansion Formula for the Matrix Determinant]] ([[Chapter 3 - Determinants]]), $(x, y) \mapsto \det F'_y(x, y)$ is a finite linear combination of finite products of these continuous partial derivatives, hence continuous on $U$ by repeated application of Part 5 of [[Proof of the Local Properties of Continuous Mappings in R^m]]. Because $\det F'_y(x_0, y_0) \neq 0$, Part 4 (Local Sign Preservation) of [[Proof of the Local Properties of Continuous Mappings in R^m]] provides an open neighborhood $U_0 \subseteq U$ of $(x_0, y_0)$ such that:
  $$
  \begin{gather}
  \det F'_y(x, y) \neq 0 \qquad \text{for all } (x, y) \in U_0, \tag{2}
  \end{gather}
  $$
  and therefore $F'_y(x, y)$ is invertible everywhere on $U_0$ by [[Proof of Invertibility Criterion and Inverse Determinant Identity]].

  **Step B (Coordinate Permutation):** Applying Laplace row cofactor expansion along row $n$ of $F'_y(x_0, y_0)$ ([[Proof of Cofactor Expansion, Classical Adjugate Identity, and Cramers Rule]]) yields:
  $$
  \begin{gather}
  \det F'_y(x_0, y_0) = \sum_{j=1}^n \frac{\partial F^n}{\partial y^j}(x_0, y_0)\,C_{n, j}\bigl(F'_y(x_0, y_0)\bigr) \neq 0. \tag{3}
  \end{gather}
  $$
  If $\frac{\partial F^n}{\partial y^j}(x_0, y_0) = 0$ for every $j \in \{1, \dots, n\}$, step 3 would vanish, a contradiction. Hence there exists at least one index $j_0 \in \{1, \dots, n\}$ such that $\frac{\partial F^n}{\partial y^{j_0}}(x_0, y_0) \neq 0$. If $j_0 < n$, let $\tau : \mathbb{R}^n \to \mathbb{R}^n$ be the linear involution interchanging coordinates $y^{j_0}$ and $y^n$; replacing $U_0$ by $\widehat{U}_0 := \{(x, \tau(y)) \mid (x, y) \in U_0\}$, $y_0$ by $\tau(y_0)$, and $F$ by $\widehat{F}(x, \hat{y}) := F\bigl(x, \tau(\hat{y})\bigr)$ swaps columns $j_0$ and $n$ of $F'_y$, which multiplies $\det F'_y$ by $-1$ (Part (b) of [[Proof of Elementary Row and Column Operations on Determinants]]) so step 2 remains valid on $\widehat{U}_0$ while placing the non-zero partial derivative in $\partial_{\hat{y}^n} \widehat{F}^n\bigl(x_0, \tau(y_0)\bigr) \neq 0$. Because $\tau$ merely permutes the $y$-box factors and the component functions $(f^1, \dots, f^n)$ without affecting openness, box geometry, graph equivalence, or $C^p$ regularity, it may be assumed without loss of generality that:
  $$
  \begin{gather}
  \frac{\partial F^n}{\partial y^n}(x_0, y_0) \neq 0. \tag{4}
  \end{gather}
  $$

  **Step C (Scalar Elimination of $y^n$):** Write $y = (y', y^n) \in \mathbb{R}^{n-1} \times \mathbb{R}$ with $y' := (y^1, \dots, y^{n-1})$ and $y'_0 := (y_0^1, \dots, y_0^{n-1})$, and view $U_0 \subseteq \mathbb{R}^{m + n - 1} \times \mathbb{R}$ as an open neighborhood of $\bigl((x_0, y'_0), y_0^n\bigr)$. Because $F^n \in C^p(U_0, \mathbb{R})$ satisfies $F^n(x_0, y'_0, y_0^n) = 0$ and step 4 holds, [[Proof of the Scalar Multivariate Implicit Function Theorem]] (with $m' = m + n - 1 \in \mathbb{N}$ independent variables) provides open boxes $\tilde{I}_x^m \subset \mathbb{R}^m$ containing $x_0$, $\tilde{I}_y^{n-1} \subset \mathbb{R}^{n-1}$ containing $y'_0$, and $I_y^1 \subset \mathbb{R}$ containing $y_0^n$ such that $\tilde{I}^{m+n} := \tilde{I}_x^m \times \tilde{I}_y^{n-1} \times I_y^1 \subseteq U_0$, together with a unique function $\tilde{f} : \tilde{I}_x^m \times \tilde{I}_y^{n-1} \to I_y^1$ in $C^p(\tilde{I}_x^m \times \tilde{I}_y^{n-1}, \mathbb{R})$ such that:
  $$
  \begin{gather}
  F^n(x, y', y^n) = 0 \iff y^n = \tilde{f}(x, y') \qquad \text{for all } (x, y', y^n) \in \tilde{I}_x^m \times \tilde{I}_y^{n-1} \times I_y^1, \tag{5}
  \end{gather}
  $$
  with $\tilde{f}(x_0, y'_0) = y_0^n$, $\frac{\partial F^n}{\partial y^n}(x, y', y^n) \neq 0$ everywhere on $\tilde{I}^{m+n}$, and for every $(x, y') \in \tilde{I}_x^m \times \tilde{I}_y^{n-1}$ and $i \in \{1, \dots, n - 1\}$:
  $$
  \begin{gather}
  \frac{\partial F^n}{\partial y^i}\bigl(x, y', \tilde{f}(x, y')\bigr) + \frac{\partial F^n}{\partial y^n}\bigl(x, y', \tilde{f}(x, y')\bigr)\,\frac{\partial \tilde{f}}{\partial y^i}(x, y') = 0. \tag{6}
  \end{gather}
  $$

  **Step D (Reduced $(n - 1)$-System and Determinant Factorization):** Define the mapping $\Phi = (\Phi^1, \dots, \Phi^{n-1}) : \tilde{I}_x^m \times \tilde{I}_y^{n-1} \to \mathbb{R}^{n-1}$ by:
  $$
  \begin{gather}
  \Phi^k(x, y') := F^k\bigl(x, y', \tilde{f}(x, y')\bigr) \qquad \bigl(k \in \{1, \dots, n - 1\},\; (x, y') \in \tilde{I}_x^m \times \tilde{I}_y^{n-1}\bigr). \tag{7}
  \end{gather}
  Define $\Psi : \tilde{I}_x^m \times \tilde{I}_y^{n-1} \to \tilde{I}^{m+n} \subseteq U_0$ by $\Psi(x, y') := \bigl(x, y', \tilde{f}(x, y')\bigr)$. Because each of the first $m + n - 1$ components of $\Psi$ is a coordinate projection (hence $C^\infty$) and the last component $\tilde{f}$ belongs to $C^p(\tilde{I}_x^m \times \tilde{I}_y^{n-1}, \mathbb{R})$, one has $\Psi \in C^p(\tilde{I}_x^m \times \tilde{I}_y^{n-1}, \mathbb{R}^{m+n})$ with $\Psi(\tilde{I}_x^m \times \tilde{I}_y^{n-1}) \subseteq \tilde{I}^{m+n} \subseteq U_0$. Applying the $C^r$ composition property (step 1) with $r = p$ to $F^k \circ \Psi$ places $\Phi \in C^p(\tilde{I}_x^m \times \tilde{I}_y^{n-1}, \mathbb{R}^{n-1})$. Moreover, $\Phi^k(x_0, y'_0) = F^k(x_0, y'_0, y_0^n) = 0$ for every $k \in \{1, \dots, n - 1\}$, so $\Phi(x_0, y'_0) = 0 \in \mathbb{R}^{n-1}$.

  Fix $(x, y') \in \tilde{I}_x^m \times \tilde{I}_y^{n-1}$. Because $F^k \in C^1(U_0, \mathbb{R})$ and $\Psi \in C^1(\tilde{I}_x^m \times \tilde{I}_y^{n-1}, \mathbb{R}^{m+n})$ are differentiable on open sets ([[Proof of Continuous Partial Derivatives Imply Differentiability]]), Part 2 of [[Proof of the Jacobi Matrix, Componentwise, and Differential-Invariance Chain Rule]] applied to $\Phi^k = F^k \circ \Psi$ yields, for every $k, i \in \{1, \dots, n - 1\}$:
  $$
  \begin{gather}
  \frac{\partial \Phi^k}{\partial y^i}(x, y') = \frac{\partial F^k}{\partial y^i}\bigl(x, y', \tilde{f}(x, y')\bigr) + \frac{\partial F^k}{\partial y^n}\bigl(x, y', \tilde{f}(x, y')\bigr)\,\frac{\partial \tilde{f}}{\partial y^i}(x, y'). \tag{8}
  \end{gather}
  $$
  Now form the matrix $M(x, y') \in \mathbb{R}^{n, n}$ from $F'_y\bigl(x, y', \tilde{f}(x, y')\bigr)$ by adding $\frac{\partial \tilde{f}}{\partial y^i}(x, y')$ times column $n$ to column $i$ for each $i = 1, \dots, n - 1$. By Part (d) of [[Proof of Elementary Row and Column Operations on Determinants]], $\det M(x, y') = \det F'_y\bigl(x, y', \tilde{f}(x, y')\bigr)$. By step 6 and step 8, the first $n - 1$ columns of row $n$ of $M(x, y')$ vanish identically, while the upper-left $(n - 1)$-by-$(n - 1)$ block equals $\Phi'_{y'}(x, y') := \bigl(\frac{\partial \Phi^k}{\partial y^i}(x, y')\bigr)_{k, i = 1}^{n-1}$ and the $(n, n)$-entry equals $\frac{\partial F^n}{\partial y^n}\bigl(x, y', \tilde{f}(x, y')\bigr)$. By [[Proof of Determinant of Upper-Triangular and Block Upper-Triangular Matrices]]:
  $$
  \begin{gather}
  \det F'_y\bigl(x, y', \tilde{f}(x, y')\bigr) = \det M(x, y') = \det \Phi'_{y'}(x, y') \cdot \frac{\partial F^n}{\partial y^n}\bigl(x, y', \tilde{f}(x, y')\bigr). \tag{9}
  \end{gather}
  $$
  Evaluating step 9 at $(x_0, y'_0)$, where $\bigl(x_0, y'_0, \tilde{f}(x_0, y'_0)\bigr) = (x_0, y_0) \in U_0$, step 2 gives $\det F'_y(x_0, y_0) \neq 0$, forcing $\det \Phi'_{y'}(x_0, y'_0) \neq 0$.

  **Step E (Application of Inductive Hypothesis, Graph Equivalence, and Jacobi Formula):** By the induction hypothesis applied to $\Phi \in C^p(\tilde{I}_x^m \times \tilde{I}_y^{n-1}, \mathbb{R}^{n-1})$ at $(x_0, y'_0)$, there exist open boxes $I_x^m \subseteq \tilde{I}_x^m$ containing $x_0$ and $I_y^{n-1} \subseteq \tilde{I}_y^{n-1}$ containing $y'_0$, together with a unique mapping $f' = (f^1, \dots, f^{n-1}) : I_x^m \to I_y^{n-1}$ in $C^p(I_x^m, \mathbb{R}^{n-1})$, such that for every $(x, y') \in I_x^m \times I_y^{n-1}$:
  $$
  \begin{gather}
  \Phi(x, y') = 0 \iff y' = f'(x). \tag{10}
  \end{gather}
  $$
  Set $I_y^n := I_y^{n-1} \times I_y^1 \subset \mathbb{R}^n$ (an open $n$-dimensional product interval containing $y_0 = (y'_0, y_0^n)$) and $I := I_x^m \times I_y^n \subseteq \tilde{I}^{m+n} \subseteq U_0 \subseteq U$. Define $f^n : I_x^m \to I_y^1$ by:
  $$
  \begin{gather}
  f^n(x) := \tilde{f}\bigl(x, f'(x)\bigr) = \tilde{f}\bigl(x, f^1(x), \dots, f^{n-1}(x)\bigr) \qquad (x \in I_x^m). \tag{11}
  \end{gather}
  Because $x \mapsto \bigl(x, f'(x)\bigr)$ belongs to $C^p(I_x^m, \mathbb{R}^{m + n - 1})$ with values in $I_x^m \times I_y^{n-1} \subseteq \tilde{I}_x^m \times \tilde{I}_y^{n-1}$, the $C^r$ composition property (step 1) with $r = p$ gives $f^n \in C^p(I_x^m, \mathbb{R})$. Setting $f := (f^1, \dots, f^{n-1}, f^n) : I_x^m \to I_y^n$ places $f \in C^p(I_x^m, \mathbb{R}^n)$.

  For any $(x, y) = (x, y', y^n) \in I_x^m \times I_y^n = I_x^m \times I_y^{n-1} \times I_y^1 \subseteq \tilde{I}^{m+n}$, combining step 5, step 7, step 10, and step 11 yields:
  $$
  \begin{align}
  F(x, y) = 0 &\iff \Bigl(F^k(x, y', y^n) = 0 \;\text{ for } k \in \{1, \dots, n - 1\}, \;\text{ and }\; F^n(x, y', y^n) = 0\Bigr) \nonumber \\[1.5mm]
  &\iff \Bigl(F^k\bigl(x, y', \tilde{f}(x, y')\bigr) = 0 \;\text{ for } k \in \{1, \dots, n - 1\}, \;\text{ and }\; y^n = \tilde{f}(x, y')\Bigr) \nonumber \\[1.5mm]
  &\iff \Bigl(\Phi(x, y') = 0 \;\text{ and }\; y^n = \tilde{f}(x, y')\Bigr) \nonumber \\[1.5mm]
  &\iff \Bigl(y' = f'(x) \;\text{ and }\; y^n = \tilde{f}\bigl(x, f'(x)\bigr)\Bigr) \iff y = f(x). \tag{12}
  \end{align}
  $$
  In particular, evaluating step 12 at $(x_0, y_0) \in I$ gives $f(x_0) = y_0$, and if any mapping $g : I_x^m \to I_y^n$ satisfies $F\bigl(x, g(x)\bigr) = 0$ for all $x \in I_x^m$, step 12 forces $g(x) = f(x)$ everywhere on $I_x^m$, establishing uniqueness of $f$. Moreover, because $I \subseteq U_0$, step 2 ensures that $\det F'_y(x, y) \neq 0$ and $F'_y(x, y)$ is invertible at every $(x, y) \in I_x^m \times I_y^n$ (if a coordinate swap $\tau$ was performed in Step B, undoing $\tau$ multiplies $\det F'_y$ by $-1$ and conjugates $F'_y$ by a permutation matrix, preserving invertibility and non-vanishing of the determinant across the unswapped box $I$).

  Finally, define $\Gamma : I_x^m \to I \subseteq U$ by $\Gamma(x) := \bigl(x, f(x)\bigr)$. Because $f \in C^1(I_x^m, \mathbb{R}^n)$ and $F \in C^1(U, \mathbb{R}^n)$, [[Proof of Continuous Partial Derivatives Imply Differentiability]] implies that $\Gamma$ is differentiable at every $x \in I_x^m$ and $F$ is differentiable at $\Gamma(x) \in I \subseteq U$. By step 12, $(F \circ \Gamma)(x) = F\bigl(x, f(x)\bigr) = 0$ identically on $I_x^m$, so $J_{F \circ \Gamma}(x) = 0 \in \mathbb{R}^{n, m}$. Applying Part 1 of [[Proof of the Jacobi Matrix, Componentwise, and Differential-Invariance Chain Rule]] and block matrix multiplication ([[Proof of Entry of a Matrix Product as Row-Times-Column]]) produces:
  $$
  \begin{gather}
  0 = J_{F \circ \Gamma}(x) = J_F\bigl(x, f(x)\bigr)\,J_\Gamma(x) = \Bigl(F'_x\bigl(x, f(x)\bigr) \;\; F'_y\bigl(x, f(x)\bigr)\Bigr)\begin{pmatrix} I_m \\ J_f(x) \end{pmatrix} = F'_x\bigl(x, f(x)\bigr) + F'_y\bigl(x, f(x)\bigr)\,J_f(x). \tag{13}
  \end{gather}
  $$
  Because $\bigl(x, f(x)\bigr) \in I_x^m \times I_y^n$ has invertible matrix $F'_y\bigl(x, f(x)\bigr)$, multiplying step 13 on the left by $\bigl[F'_y\bigl(x, f(x)\bigr)\bigr]^{-1}$ gives:
  $$
  \begin{gather}
  f'(x) = J_f(x) = -\Bigl[F'_y\bigl(x, f(x)\bigr)\Bigr]^{-1} F'_x\bigl(x, f(x)\bigr) \in \mathbb{R}^{n, m} \qquad \text{for all } x \in I_x^m. \tag{14}
  \end{gather}
  By finite induction on $n \in \mathbb{N}$, all assertions of the theorem hold.

---
# Part 2: Alternative Proof via Compactness and Norm Minimization
An independent non-inductive proof is obtained by combining [[Proof of Row-Perturbed Jacobian Invertibility]] and [[Proof of Global Uniqueness of Implicit Solutions on Convex Product Neighborhoods]] with compactness and norm minimization (followed by [[Proof of Smoothness of Matrix Inversion on the General Linear Group]] and [[Proof of Higher-Order Smoothness and Second Derivative of Implicit Mappings]] for higher-order regularity).

Because $F \in C^p(U, \mathbb{R}^n) \subseteq C^1(U, \mathbb{R}^n)$ satisfies $\det F'_y(x_0, y_0) \neq 0$, Part 1 of [[Proof of Row-Perturbed Jacobian Invertibility]] provides an open product box $I_0 = W_x \times V_y \subseteq U$ containing $(x_0, y_0)$, with $W_x = \prod_{i=1}^m (x_0^i - \tilde{\alpha}_i, x_0^i + \tilde{\alpha}_i)$ and $V_y = \prod_{j=1}^n (y_0^j - \tilde{\beta}_j, y_0^j + \tilde{\beta}_j)$ ($\tilde{\alpha}_i, \tilde{\beta}_j > 0$), such that $\det \widetilde{F}'_y(P_1, \dots, P_n) \neq 0$ for all $P_1, \dots, P_n \in I_0$. In particular, setting $P_1 = \dots = P_n = (x, y) \in I_0$ shows $\det F'_y(x, y) \neq 0$ (hence $F'_y(x, y)$ is invertible by [[Proof of Invertibility Criterion and Inverse Determinant Identity]]) throughout $I_0$. Moreover, $V_y$ is open and convex, so [[Proof of Global Uniqueness of Implicit Solutions on Convex Product Neighborhoods]] guarantees that for every $x \in W_x$, the equation $F(x, y) = 0$ admits at most one solution $y \in V_y$.

Choose $r := \frac{1}{2}\min_{1 \le j \le n} \tilde{\beta}_j > 0$. By Coordinate Equivalence ([[Proof of the Metric Axioms and Coordinate Equivalence of the Euclidean Distance]]), every $y \in \overline{B}(y_0; r) \subset \mathbb{R}^n$ satisfies $|y^j - y_0^j| \le d(y, y_0) \le r < \tilde{\beta}_j$ for all $j \in \{1, \dots, n\}$, so the closed ball $\overline{B}(y_0; r)$—and hence its boundary sphere $S(y_0; r)$—lies strictly inside $V_y$. For every $y \in S(y_0; r)$, $d(y, y_0) = r > 0$ forces $y \neq y_0$; since $F(x_0, y_0) = 0$, uniqueness on $W_x \times V_y$ implies $F(x_0, y) \neq 0$, whence $\|F(x_0, y)\|_2^2 > 0$. By Part 3 of [[Proof of the Topological Classification of Euclidean Balls, Exteriors, and Spheres]] and [[Proof of the Heine-Borel Characterization of Compactness in R^m]], $S(y_0; r)$ is non-empty and compact in $\mathbb{R}^n$. Because $F$ is continuous on $U$ ([[Proof of Continuous Partial Derivatives Imply Differentiability]], [[Proof that Differentiability Implies Continuity of a Multivariate Mapping]]), Part 5 of [[Proof of the Local Properties of Continuous Mappings in R^m]] ensures continuity of $y \mapsto \|F(x_0, y)\|_2^2 = \sum_{k=1}^n \bigl(F^k(x_0, y)\bigr)^2$ on $S(y_0; r)$. By Part 3 (Extreme Value Attainment) of [[Proof of the Global Properties of Continuous Mappings on Compact Sets]], there exists a strictly positive minimum:
$$
\begin{gather}
\mu := \min_{y \in S(y_0; r)} \|F(x_0, y)\|_2^2 > 0. \tag{15}
\end{gather}
$$

Choose $\delta_0 := \frac{1}{2}\min_{1 \le i \le m} \tilde{\alpha}_i > 0$, so that $\overline{B}(x_0; \delta_0) \subset W_x$ by Coordinate Equivalence and $K_0 := \overline{B}(x_0; \delta_0) \times \overline{B}(y_0; r) \subset W_x \times V_y = I_0$. Because $K_0$ is the intersection of the closed sublevel sets $\{(x, y) \in \mathbb{R}^{m+n} \mid \|x - x_0\|_2 \le \delta_0\}$ and $\{(x, y) \in \mathbb{R}^{m+n} \mid \|y - y_0\|_2 \le r\}$ (Part 2 of [[Proof of the Sublevel, Level, and Coercive Compactness Properties of Continuous Functions]] and Part 3 of [[Proof of the Closure of Open and Closed Set Families under Unions and Intersections]]) and satisfies $d\bigl((x, y), (x_0, y_0)\bigr) \le \sqrt{\delta_0^2 + r^2}$ for all $(x, y) \in K_0$, [[Proof of the Heine-Borel Characterization of Compactness in R^m]] establishes that $K_0$ is non-empty and compact in $\mathbb{R}^{m+n}$. Applying Part 1 (Heine–Cantor uniform continuity) of [[Proof of the Global Properties of Continuous Mappings on Compact Sets]] to $(x, y) \mapsto \|F(x, y)\|_2^2$ on $K_0$ produces $\delta_1 > 0$ such that for all $(x_1, y_1), (x_2, y_2) \in K_0$:
$$
\begin{gather}
d\bigl((x_1, y_1), (x_2, y_2)\bigr) < \delta_1 \implies \bigl|\|F(x_1, y_1)\|_2^2 - \|F(x_2, y_2)\|_2^2\bigr| < \frac{\mu}{2}. \tag{16}
\end{gather}
$$
Set $\delta := \min(\delta_0, \delta_1) > 0$. For every $x \in B(x_0; \delta) \subseteq \overline{B}(x_0; \delta_0)$, step 15 and step 16 (at $y \in S(y_0; r)$ and at $y = y_0$ with $\|F(x_0, y_0)\|_2^2 = 0$) yield:
$$
\begin{gather}
\|F(x, y_0)\|_2^2 < \frac{\mu}{2}, \qquad \text{whereas} \qquad \|F(x, y)\|_2^2 > \|F(x_0, y)\|_2^2 - \frac{\mu}{2} \ge \mu - \frac{\mu}{2} = \frac{\mu}{2} \quad \text{for all } y \in S(y_0; r). \tag{17}
\end{gather}
$$

Fix an arbitrary $x \in B(x_0; \delta)$. Because $\overline{B}(y_0; r)$ is non-empty and compact in $\mathbb{R}^n$ ([[Proof of the Topological Classification of Euclidean Balls, Exteriors, and Spheres]], [[Proof of the Heine-Borel Characterization of Compactness in R^m]]), Part 3 of [[Proof of the Global Properties of Continuous Mappings on Compact Sets]] guarantees that $y \mapsto \|F(x, y)\|_2^2$ attains its global minimum on $\overline{B}(y_0; r)$ at some point $y_* \in \overline{B}(y_0; r)$. By step 17, $\|F(x, y_*)\|_2^2 \le \|F(x, y_0)\|_2^2 < \frac{\mu}{2} < \|F(x, y)\|_2^2$ for every $y \in S(y_0; r)$, so $y_* \notin S(y_0; r)$ and thus $y_*$ belongs to the open interior $B(y_0; r) = \overline{B}(y_0; r) \setminus S(y_0; r)$ of the compact closed ball $\overline{B}(y_0; r)$. Applying Part 1 of [[Proof of the Multivariate First-Order Necessary Condition for Interior Extrema]] to $y \mapsto \|F(x, y)\|_2^2 = \sum_{k=1}^n \bigl(F^k(x, y)\bigr)^2$ on $V_y$ at the interior local minimum $y_* \in B(y_0; r)$ and differentiating via Parts 1 and 2 of [[Proof of Coordinate Partial-Derivative Rules for Linear Combinations, Products, and Quotients]] yields:
$$
\begin{gather}
0 = \frac{1}{2}\frac{\partial}{\partial y^j}\bigl(\|F(x, y)\|_2^2\bigr)\Big|_{y = y_*} = \sum_{k=1}^n F^k(x, y_*)\,\frac{\partial F^k}{\partial y^j}(x, y_*) \qquad \bigl(j \in \{1, \dots, n\}\bigr), \tag{18}
\end{gather}
$$
which in matrix notation reads $\bigl[F'_y(x, y_*)\bigr]^{\mathrm{t}}\,F(x, y_*) = 0$. Because $(x, y_*) \in B(x_0; \delta) \times B(y_0; r) \subseteq I_0$, $\det F'_y(x, y_*) \neq 0$, so [[Proof of Determinant of Transpose, Dual, and Adjoint]] and [[Proof of Invertibility Criterion and Inverse Determinant Identity]] ensure that $\bigl[F'_y(x, y_*)\bigr]^{\mathrm{t}}$ is invertible, forcing $F(x, y_*) = 0$ in step 18. By global uniqueness on $W_x \times V_y$, setting $f(x) := y_*$ produces a mapping $f : B(x_0; \delta) \to B(y_0; r)$ such that for all $(x, y) \in B(x_0; \delta) \times B(y_0; r)$, $F(x, y) = 0 \iff y = f(x)$ (with $f(x_0) = y_0$).

To establish $C^1$ regularity on $B(x_0; \delta / 2)$, set $K := \overline{B}(x_0; \delta / 2) \times \overline{B}(y_0; r) \subset I_0$. Since $K$ is non-empty and compact, Part 2 of [[Proof of Row-Perturbed Jacobian Invertibility]] yields $M_K > 0$ such that $\bigl\|\bigl[\widetilde{F}'_y(P_1, \dots, P_n)\bigr]^{-1}\bigr\|_{\mathrm{op}} \le M_K$ for all $P_1, \dots, P_n \in K$. Moreover, continuity of each $\partial_{x^i} F^k$ on $K$ together with Part 2 of [[Proof of the Global Properties of Continuous Mappings on Compact Sets]] and step 5 of Part 1 of [[Proof of Boundedness and Uniform Continuity of Linear Maps on R^m]] provides $C_K > 0$ such that the row-perturbed matrix $\widetilde{F}'_x(P_1, \dots, P_n) := \bigl(\partial_{x^i} F^k(P_k)\bigr)_{1 \le k \le n,\, 1 \le i \le m} \in \mathbb{R}^{n, m}$ satisfies $\|\widetilde{F}'_x(P_1, \dots, P_n)\|_{\mathrm{op}} \le C_K$ for all $P_1, \dots, P_n \in K$.

Fix any $x \in B(x_0; \delta / 2)$ and any $\Delta x \in \mathbb{R}^m$ with $x + \Delta x \in B(x_0; \delta / 2)$, and set $y := f(x) \in B(y_0; r)$ and $\Delta y := f(x + \Delta x) - f(x)$. Because open Euclidean balls are convex (if $u, v \in B(a; \rho)$ and $t \in [0, 1]$, the triangle inequality gives $d((1 - t)u + tv, a) \le (1 - t)d(u, a) + t\,d(v, a) < \rho$), the closed segment $\bigl[(x, y), (x + \Delta x, y + \Delta y)\bigr]$ lies inside $B(x_0; \delta / 2) \times B(y_0; r) \subset K \subset I_0 \subseteq U$. Applying [[Proof of the Multivariate Mean-Value Theorem]] to each component $F^k$ ($k \in \{1, \dots, n\}$) along $\bigl[(x, y), (x + \Delta x, y + \Delta y)\bigr]$ supplies $\theta_k \in (0, 1)$ and $P_k := (x + \theta_k \Delta x, y + \theta_k \Delta y) \in K$ (handling $(\Delta x, \Delta y) = (0, 0)$ identically as $0 = 0$) such that:
$$
\begin{gather}
\widetilde{F}'_y(P_1, \dots, P_n)\,\Delta y + \widetilde{F}'_x(P_1, \dots, P_n)\,\Delta x = 0 \implies \Delta y = -\bigl[\widetilde{F}'_y(P_1, \dots, P_n)\bigr]^{-1} \widetilde{F}'_x(P_1, \dots, P_n)\,\Delta x. \tag{19}
\end{gather}
$$
Applying Part 1 of [[Proof of Boundedness and Uniform Continuity of Linear Maps on R^m]] to step 19 yields the Lipschitz estimate:
$$
\begin{gather}
\|f(x + \Delta x) - f(x)\|_2 = \|\Delta y\|_2 \le M_K C_K \|\Delta x\|_2 \qquad \text{for all } x, x + \Delta x \in B(x_0; \delta / 2). \tag{20}
\end{gather}
$$
By step 20, as $\Delta x \to 0$ one has $d\bigl(P_k, (x, y)\bigr) \le \sqrt{1 + M_K^2 C_K^2}\,\|\Delta x\|_2 \to 0$ for every $k \in \{1, \dots, n\}$. Defining $L(x) := -\bigl[F'_y(x, y)\bigr]^{-1} F'_x(x, y) \in \mathbb{R}^{n, m}$ and $\mathcal{E}(P_1, \dots, P_n) := \bigl[\widetilde{F}'_y(P_1, \dots, P_n)\bigr]^{-1} \widetilde{F}'_x(P_1, \dots, P_n) - \bigl[F'_y(x, y)\bigr]^{-1} F'_x(x, y)$, continuity of $\widetilde{F}'_y$, $\widetilde{F}'_x$, and matrix inversion $\operatorname{Inv}$ on $\mathrm{GL}_n(\mathbb{R})$ ([[Proof of Smoothness of Matrix Inversion on the General Linear Group]]) together with the Hilbert–Schmidt operator-norm bound of [[Proof of Boundedness and Uniform Continuity of Linear Maps on R^m]] ensures $\|\mathcal{E}(P_1, \dots, P_n)\|_{\mathrm{op}} \to 0$ as $\Delta x \to 0$. Subtracting $L(x)\,\Delta x$ in step 19 gives $\|\Delta y - L(x)\,\Delta x\|_2 \le \|\mathcal{E}(P_1, \dots, P_n)\|_{\mathrm{op}}\,\|\Delta x\|_2 = o\bigl(\|\Delta x\|_2\bigr)$ as $\Delta x \to 0$, proving that $f$ is differentiable at every $x \in B(x_0; \delta / 2)$ with $f'(x) = J_f(x) = -\bigl[F'_y\bigl(x, f(x)\bigr)\bigr]^{-1} F'_x\bigl(x, f(x)\bigr)$. Because $x \mapsto \bigl(x, f(x)\bigr)$ is continuous ([[Proof that Differentiability Implies Continuity of a Multivariate Mapping]]) and $\operatorname{Inv}$, $F'_y$, and $F'_x$ are continuous, every entry of $f'$ is continuous on $B(x_0; \delta / 2)$, so $f \in C^1\bigl(B(x_0; \delta / 2), \mathbb{R}^n\bigr)$.

Finally, set $\beta_1 = \cdots = \beta_n = \beta := \frac{r}{2\sqrt{n}} > 0$ and $I_y^n := \prod_{j=1}^n (y_0^j - \beta, y_0^j + \beta)$, so $I_y^n \subseteq B(y_0; r) \subset V_y$. By continuity of $f$ at $x_0$ with $f(x_0) = y_0$, choose $\alpha \in \bigl(0, \frac{\delta}{2\sqrt{m}}\bigr)$ such that $x \in I_x^m := \prod_{i=1}^m (x_0^i - \alpha, x_0^i + \alpha)$ implies $d(x, x_0) < \frac{\delta}{2}$ (so $I_x^m \subseteq B(x_0; \delta / 2)$) and $\|f(x) - y_0\|_2 < \beta$ (so $f(I_x^m) \subseteq I_y^n$). On the open product box $I := I_x^m \times I_y^n \subseteq B(x_0; \delta) \times B(y_0; r) \subseteq I_0 \subseteq U$, one retains $F(x, y) = 0 \iff y = f(x)$, uniqueness of $f : I_x^m \to I_y^n$, $\det F'_y(x, y) \neq 0$ everywhere on $I$, and $f \in C^1(I_x^m, \mathbb{R}^n)$ satisfying $f'(x) = -\bigl[F'_y\bigl(x, f(x)\bigr)\bigr]^{-1} F'_x\bigl(x, f(x)\bigr)$. Applying Part 1 of [[Proof of Higher-Order Smoothness and Second Derivative of Implicit Mappings]] upgrades $f$ to $C^p(I_x^m, \mathbb{R}^n)$.

$$\textbf{Q.E.D.}$$
