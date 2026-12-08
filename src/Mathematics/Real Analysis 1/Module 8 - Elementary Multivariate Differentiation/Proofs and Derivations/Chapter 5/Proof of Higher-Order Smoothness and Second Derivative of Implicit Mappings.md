---
dg-publish: true
---
Let $m, n, p \in \mathbb{N}$ with $p \ge 1$, let $U \subseteq \mathbb{R}^{m+n} \cong \mathbb{R}^m \times \mathbb{R}^n$ be an open neighborhood of $(x_0, y_0)$, let $F = (F^1, \dots, F^n) \in C^p(U, \mathbb{R}^n)$ satisfy $F(x_0, y_0) = 0$ and $\det F'_y(x_0, y_0) \neq 0$, and let $f = (f^1, \dots, f^n) : I_x^m \to I_y^n$ be a $C^1$-mapping resolving $F(x, y) = 0$ on an open product box $I = I_x^m \times I_y^n \subseteq U$ on which $\det F'_y(x, y) \neq 0$ everywhere, satisfying:
$$
\begin{gather}
f'(x) = -\Bigl[F'_y\bigl(x, f(x)\bigr)\Bigr]^{-1} F'_x\bigl(x, f(x)\bigr) \qquad \text{for all } x \in I_x^m. \tag{1}
\end{gather}
$$
Equip $\mathbb{R}^m$, $\mathbb{R}^n$, and $\mathbb{R}^{m+n}$ with their [[Chapter 1 - The Linear Structure on R^m|standard bases]] and [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|standard Euclidean norms]] $\|\cdot\|_2$.

---
# Proposition 1
First establish by [[Proof that Induction Works|induction]] on $r \in \mathbb{N}_0$ (initialized at $r = 0$) the general [[Chapter 4 - The Basic Facts of Multivariate Differentiation|$C^r$-composition property]]: for any $d_1, d_2, d_3 \in \mathbb{N}$, any open sets $W_1 \subseteq \mathbb{R}^{d_1}$ and $W_2 \subseteq \mathbb{R}^{d_2}$, and any mappings $h \in C^r(W_1, \mathbb{R}^{d_2})$ with $h(W_1) \subseteq W_2$ and $g \in C^r(W_2, \mathbb{R}^{d_3})$, the composite mapping $g \circ h$ belongs to $C^r(W_1, \mathbb{R}^{d_3})$.
- **Base Case ($r = 0$):** Here $h$ is [[Chapter 2 - Limits and Continuity of Functions of Several Variables|continuous]] on $W_1$ and $g$ is continuous on $W_2$. For each $\ell \in \{1, \dots, d_3\}$, [[Proof of the Local Properties of Continuous Mappings in R^m|local properties of continuous mappings]] (Part 3) show that $g^\ell \circ h$ is continuous on $W_1$; by the [[Proof of the Coordinatewise Characterization of Continuity in R^n|coordinatewise characterization of continuity]], $g \circ h \in C^0(W_1, \mathbb{R}^{d_3})$.
- **Inductive Step ($r - 1 \to r$, $r \ge 1$):** Assume the composition property holds at order $r - 1$, and let $h \in C^r(W_1, \mathbb{R}^{d_2})$ ($h(W_1) \subseteq W_2$) and $g \in C^r(W_2, \mathbb{R}^{d_3})$. Since $r \ge 1$ and $W_1, W_2$ are open, [[Proof of Continuous Partial Derivatives Imply Differentiability|continuous partial derivatives imply differentiability]] (Part 2), so $h$ is differentiable everywhere on $W_1$ and $g$ is differentiable everywhere on $W_2$. Fix $\ell \in \{1, \dots, d_3\}$ and $i \in \{1, \dots, d_1\}$. By the [[Proof of the Jacobi Matrix, Componentwise, and Differential-Invariance Chain Rule|componentwise chain rule]] (Part 1), for all $x \in W_1$:
  $$
  \begin{gather}
  \frac{\partial (g^\ell \circ h)}{\partial x^i}(x) = \sum_{j=1}^{d_2} \bigl(\partial_j g^\ell \circ h\bigr)(x)\,\frac{\partial h^j}{\partial x^i}(x). \tag{2}
  \end{gather}
  $$
  Because $g \in C^r(W_2, \mathbb{R}^{d_3})$ and $h \in C^r(W_1, \mathbb{R}^{d_2})$, each partial derivative $\partial_j g^\ell$ belongs to $C^{r-1}(W_2, \mathbb{R})$ and each $\partial_i h^j$ belongs to $C^{r-1}(W_1, \mathbb{R})$. By the induction hypothesis at order $r - 1$, $\partial_j g^\ell \circ h \in C^{r-1}(W_1, \mathbb{R})$. By the closure of $C^{r-1}(W_1, \mathbb{R})$ under linear combinations and products (from [[Proof of Smoothness of Matrix Inversion on the General Linear Group|the smoothness of matrix inversion]] Part 2 for $r - 1 \ge 1$, and [[Proof of the Local Properties of Continuous Mappings in R^m|local properties of continuous mappings]] Part 5 when $r - 1 = 0$), step 2 places $\partial_i(g^\ell \circ h) \in C^{r-1}(W_1, \mathbb{R})$. Consequently, every partial derivative of $g^\ell \circ h$ of order $s \in \{1, \dots, r\}$ exists and is continuous on $W_1$, proving $g \circ h \in C^r(W_1, \mathbb{R}^{d_3})$.

Now verify that $f \in C^k(I_x^m, \mathbb{R}^n)$ for every $k \in \{1, \dots, p\}$ by finite [[Proof that Induction Works|induction]] on $k$ applied to the statement "$k \le p \implies f \in C^k(I_x^m, \mathbb{R}^n)$".
- **Base Case ($k = 1$):** By assumption, $f \in C^1(I_x^m, \mathbb{R}^n)$.
- **Inductive Step ($k \to k + 1$, $1 \le k \le p - 1$):** Assume $k + 1 \le p$ and $f \in C^k(I_x^m, \mathbb{R}^n)$. Define the graph-lift mapping $\Gamma : I_x^m \to I_x^m \times I_y^n = I$ by $\Gamma(x) := (x, f(x)) = (x^1, \dots, x^m, f^1(x), \dots, f^n(x))$. Each coordinate projection $x \mapsto x^i$ ($i \in \{1, \dots, m\}$) belongs to $C^\infty(I_x^m, \mathbb{R}) \subset C^k(I_x^m, \mathbb{R})$ and each $f^a$ belongs to $C^k(I_x^m, \mathbb{R})$, so $\Gamma \in C^k(I_x^m, \mathbb{R}^{m+n})$ with $\Gamma(I_x^m) \subseteq I$.

  Because $F \in C^p(U, \mathbb{R}^n)$ and $k \le p - 1$, every first partial derivative $\partial_{x^i} F^r$ and $\partial_{y^j} F^r$ belongs to $C^{p-1}(U, \mathbb{R}) \subseteq C^k(U, \mathbb{R})$, hence by restriction to $C^k(I, \mathbb{R})$ on the open box $I \subseteq U$. Identifying $\mathbb{R}^{n,m} \cong \mathbb{R}^{nm}$ and $\mathbb{R}^{n,n} \cong \mathbb{R}^{n^2}$, the restricted partial Jacobi matrix mappings satisfy $F'_x|_I \in C^k(I, \mathbb{R}^{nm})$ and $F'_y|_I \in C^k(I, \mathbb{R}^{n^2})$. Because $\det F'_y(x, y) \neq 0$ everywhere on $I$, the image $F'_y(I)$ lies inside the [[Proof of Smoothness of Matrix Inversion on the General Linear Group|open set]] $\mathrm{GL}_n(\mathbb{R}) \subseteq \mathbb{R}^{n^2}$ (Part 1).

  By [[Proof of Smoothness of Matrix Inversion on the General Linear Group|the smoothness of matrix inversion]] (Part 2), $\operatorname{Inv} \in C^\infty(\mathrm{GL}_n(\mathbb{R}), \mathbb{R}^{n^2}) \subseteq C^k(\mathrm{GL}_n(\mathbb{R}), \mathbb{R}^{n^2})$. Applying the $C^k$-composition property established above twice yields:
  $$
  \begin{gather}
  x \longmapsto \Bigl[F'_y\bigl(x, f(x)\bigr)\Bigr]^{-1} = \bigl(\operatorname{Inv} \circ F'_y|_I \circ \Gamma\bigr)(x) \in C^k(I_x^m, \mathbb{R}^{n^2}), \qquad x \longmapsto F'_x\bigl(x, f(x)\bigr) = \bigl(F'_x|_I \circ \Gamma\bigr)(x) \in C^k(I_x^m, \mathbb{R}^{nm}). \tag{3}
  \end{gather}
  $$
  By step 1 and the definition of [[Chapter 3 - Matrices|matrix multiplication]], for every $a \in \{1, \dots, n\}$ and $i \in \{1, \dots, m\}$, the $(a, i)$-entry of $f'(x)$ is:
  $$
  \begin{gather}
  \frac{\partial f^a}{\partial x^i}(x) = -\sum_{r=1}^n \Bigl(\bigl[F'_y(x, f(x))\bigr]^{-1}\Bigr)_{a,r}\,\frac{\partial F^r}{\partial x^i}\bigl(x, f(x)\bigr). \tag{4}
  \end{gather}
  $$
  Because $C^k(I_x^m, \mathbb{R})$ is closed under linear combinations and products, step 3 and step 4 place every $\partial_i f^a \in C^k(I_x^m, \mathbb{R})$, whence $f \in C^{k+1}(I_x^m, \mathbb{R}^n)$.

Setting $k = p$ proves $f \in C^p(I_x^m, \mathbb{R}^n)$. Moreover, if $F \in C^\infty(U, \mathbb{R}^n)$, then $F \in C^p(U, \mathbb{R}^n)$ for every $p \in \mathbb{N}$, so $f \in C^p(I_x^m, \mathbb{R}^n)$ for every $p \in \mathbb{N}$ and hence [[Chapter 4 - The Basic Facts of Multivariate Differentiation|$f \in C^\infty(I_x^m, \mathbb{R}^n)$]].

---
# Proposition 2
Assume now that $p \ge 2$. By Part 1, $f \in C^2(I_x^m, \mathbb{R}^n)$, so both $f$ and all its first partial derivatives $\partial_i f^a$ ($i \in \{1, \dots, m\}$, $a \in \{1, \dots, n\}$) are differentiable everywhere on $I_x^m$ since [[Proof of Continuous Partial Derivatives Imply Differentiability|continuous partial derivatives imply differentiability]] (Part 2). Likewise, because $F \in C^2(U, \mathbb{R}^n)$ on the open set $U$, every component $F^r$ ($r \in \{1, \dots, n\}$) and every first partial derivative $\partial_{x^i} F^r, \partial_{y^a} F^r$ are differentiable everywhere on $U$.

For every $x \in I_x^m$ and every component $r \in \{1, \dots, n\}$, $F^r(x, f(x)) = 0$. Fix $i \in \{1, \dots, m\}$ and differentiate $x \mapsto F^r(x, f(x)) = (F^r \circ \Gamma)(x) \equiv 0$ with respect to $x^i$ via the [[Proof of the Jacobi Matrix, Componentwise, and Differential-Invariance Chain Rule|componentwise chain rule]] (Part 2):
$$
\begin{gather}
\frac{\partial F^r}{\partial x^i}\bigl(x, f(x)\bigr) + \sum_{a=1}^n \frac{\partial F^r}{\partial y^a}\bigl(x, f(x)\bigr)\,\frac{\partial f^a}{\partial x^i}(x) = 0 \qquad \text{for all } x \in I_x^m. \tag{5}
\end{gather}
$$
Fix $k \in \{1, \dots, m\}$ and differentiate step 5 again with respect to $x^k$ at $x \in I_x^m$ (setting $y := f(x)$) by applying the [[Proof of Coordinate Partial-Derivative Rules for Linear Combinations, Products, and Quotients|coordinate partial-derivative rules]] and the [[Proof of the Jacobi Matrix, Componentwise, and Differential-Invariance Chain Rule|componentwise chain rule]] (Part 2) to each composite term $\partial_{x^i} F^r \circ \Gamma$ and $\partial_{y^a} F^r \circ \Gamma$:
$$
\begin{gather}
\partial_{x^k x^i} F^r(x, y) + \sum_{j=1}^n \partial_{y^j x^i} F^r(x, y)\,\partial_k f^j(x) + \sum_{a=1}^n \left(\partial_{x^k y^a} F^r(x, y) + \sum_{j=1}^n \partial_{y^j y^a} F^r(x, y)\,\partial_k f^j(x)\right)\partial_i f^a(x) + \sum_{j=1}^n \partial_{y^j} F^r(x, y)\,\partial_{ki} f^j(x) = 0. \tag{6}
\end{gather}
$$
Isolating $\sum_{j=1}^n \partial_{y^j} F^r(x, y)\,\partial_{ki} f^j(x)$ on the left-hand side of step 6 gives the vector equality in $\mathbb{R}^n$:
$$
\begin{gather}
F'_y(x, y)\,\partial_{ki} f(x) = -\Bigl[\partial_{x^k x^i} F(x, y) + \partial_{y^j x^i} F(x, y)\,\partial_k f^j(x) + \partial_{x^k y^a} F(x, y)\,\partial_i f^a(x) + \partial_{y^j y^a} F(x, y)\,\partial_i f^a(x)\,\partial_k f^j(x)\Bigr], \tag{7}
\end{gather}
$$
with [[Chapter 1 - The Linear Structure on R^m|Einstein summation]] over $a, j \in \{1, \dots, n\}$. Because $(x, y) = (x, f(x)) \in I$ satisfies $\det F'_y(x, y) \neq 0$, $F'_y(x, y)$ is [[Proof of Invertibility Criterion and Inverse Determinant Identity|invertible]]; left-multiplying step 7 by $[F'_y(x, y)]^{-1}$ yields:
$$
\begin{gather}
\partial_{ki} f(x) = -\Bigl[F'_y(x, y)\Bigr]^{-1}\Bigl[\partial_{x^k x^i} F(x, y) + \partial_{y^j x^i} F(x, y)\,\partial_k f^j(x) + \partial_{x^k y^a} F(x, y)\,\partial_i f^a(x) + \partial_{y^j y^a} F(x, y)\,\partial_i f^a(x)\,\partial_k f^j(x)\Bigr]. \tag{8}
\end{gather}
$$

To convert step 8 into coordinate-free bilinear form, let $h_1, h_2 \in \mathbb{R}^m$ be arbitrary, and denote by $d^2 f(x)(h_1, h_2) \in \mathbb{R}^n$ the vector whose $b$-th component ($b \in \{1, \dots, n\}$) is $h_1^{\mathrm{t}} H_{f^b}(x) h_2 = \sum_{i,k=1}^m \partial_{ik} f^b(x)\,h_1^i h_2^k$. Because $f \in C^2(I_x^m, \mathbb{R}^n)$, [[Proof of Clairaut's Theorem on Mixed Partial Derivatives|Clairaut's theorem on mixed partial derivatives]] guarantees $\partial_{ik} f^b(x) = \partial_{ki} f^b(x)$ for all $i, k \in \{1, \dots, m\}$, so $d^2 f(x)(h_1, h_2) = \sum_{i,k=1}^m \partial_{ki} f(x)\,h_1^i h_2^k$. Likewise, because $F \in C^2(U, \mathbb{R}^n)$, [[Proof of Clairaut's Theorem on Mixed Partial Derivatives|Clairaut's theorem]] guarantees $\partial_{x^k x^i} F^r = \partial_{x^i x^k} F^r$, $\partial_{y^j x^i} F^r = \partial_{x^i y^j} F^r$, $\partial_{x^k y^a} F^r = \partial_{y^a x^k} F^r$, and $\partial_{y^j y^a} F^r = \partial_{y^a y^j} F^r$ at $(x, y)$.

Set $u_1 := \bigl(h_1, df(x)h_1\bigr) \in \mathbb{R}^{m+n}$ and $u_2 := \bigl(h_2, df(x)h_2\bigr) \in \mathbb{R}^{m+n}$, whose last $n$ components are $(df(x)h_1)^a = \sum_{i=1}^m \partial_i f^a(x)\,h_1^i$ and $(df(x)h_2)^j = \sum_{k=1}^m \partial_k f^j(x)\,h_2^k$ by the [[Proof of Uniqueness and Jacobian Matrix Representation of the Multivariate Differential|Jacobian matrix representation of the differential]]. Multiplying step 8 by $h_1^i h_2^k$, summing over $i, k \in \{1, \dots, m\}$ by linearity of $[F'_y(x, y)]^{-1}$, and expanding $D^2 F^r(x, y)(u_1, u_2) := u_1^{\mathrm{t}} H_{F^r}(x, y)\,u_2$ (from [[Chapter 4 - The Basic Facts of Multivariate Differentiation|the Hessian matrix definition]]) gives for each $r \in \{1, \dots, n\}$:
$$
\begin{align}
D^2 F^r(x, y)(u_1, u_2) &= \sum_{i,k=1}^m \partial_{x^i x^k} F^r(x, y)\,h_1^i h_2^k + \sum_{i=1}^m \sum_{j=1}^n \partial_{x^i y^j} F^r(x, y)\,h_1^i \bigl(df(x)h_2\bigr)^j \nonumber \\[2mm]
&\quad + \sum_{a=1}^n \sum_{k=1}^m \partial_{y^a x^k} F^r(x, y)\,\bigl(df(x)h_1\bigr)^a h_2^k + \sum_{a,j=1}^n \partial_{y^a y^j} F^r(x, y)\,\bigl(df(x)h_1\bigr)^a \bigl(df(x)h_2\bigr)^j \nonumber \\[2mm]
&= \sum_{i,k=1}^m \Bigl[\partial_{x^k x^i} F^r + \partial_{y^j x^i} F^r\,\partial_k f^j + \partial_{x^k y^a} F^r\,\partial_i f^a + \partial_{y^j y^a} F^r\,\partial_i f^a\,\partial_k f^j\Bigr]\!h_1^i h_2^k. \tag{9}
\end{align}
$$
Substituting step 9 into the $(h_1^i h_2^k)$-weighted sum of step 8 yields:
$$
\begin{gather}
d^2 f(x)(h_1, h_2) = -\Bigl[F'_y(x, y)\Bigr]^{-1} D^2 F(x, y)\Bigl(\bigl(h_1, df(x)h_1\bigr),\; \bigl(h_2, df(x)h_2\bigr)\Bigr). \tag{10}
\end{gather}
$$

---
# Proposition 3
Specialize to $m = n = 1$ with $p \ge 2$, and fix $x \in I_x$ with $y = f(x)$. Then $F'_y(x, y) = \bigl(\partial_y F(x, y)\bigr) \in \mathbb{R}^{1,1}$, $[F'_y(x, y)]^{-1} = \bigl(\partial_y F(x, y)\bigr)^{-1}$, and step 1 reads $f'(x) = -\partial_x F(x, y) / \partial_y F(x, y)$. Because $F \in C^2(U, \mathbb{R})$, [[Proof of Clairaut's Theorem on Mixed Partial Derivatives|Clairaut's theorem]] yields $\partial_{yx} F(x, y) = \partial_{xy} F(x, y)$. Specializing step 8 to $m = n = 1$ ($i = k = a = j = 1$) therefore gives:
$$
\begin{gather}
f''(x) = -\frac{\partial_{xx} F + 2\,\partial_{xy} F\,f'(x) + \partial_{yy} F\,\bigl(f'(x)\bigr)^2}{\partial_y F}, \tag{11}
\end{gather}
$$
with all partial derivatives of $F$ evaluated at $(x, f(x))$. Substituting $f'(x) = -\partial_x F / \partial_y F$ into step 11 and clearing the inner denominators $(\partial_y F)^2$ yields:
$$
\begin{gather}
f''(x) = -\frac{\partial_{xx} F - 2\,\partial_{xy} F\,\dfrac{\partial_x F}{\partial_y F} + \partial_{yy} F\,\dfrac{(\partial_x F)^2}{(\partial_y F)^2}}{\partial_y F} = -\frac{\partial_{xx} F\,(\partial_y F)^2 - 2\,\partial_{xy} F\,(\partial_x F)(\partial_y F) + \partial_{yy} F\,(\partial_x F)^2}{(\partial_y F)^3}. \tag{12}
\end{gather}
$$
Steps 11 and 12 establish both planar second-derivative formulas.
$$\textbf{Q.E.D.}$$
