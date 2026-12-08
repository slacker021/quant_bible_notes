---
dg-publish: true
---
Let $m, n, k \in \mathbb{N}$, let $X \subseteq \mathbb{R}^m$ and $Y \subseteq \mathbb{R}^n$, and let $f = (f^1, \dots, f^n) : X \to Y$ and $g = (g^1, \dots, g^k) : Y \to \mathbb{R}^k$. Assume that $x \in \operatorname{int}(X)$ and $y := f(x) \in \operatorname{int}(Y)$ are interior points, that $f$ is differentiable at $x$, and that $g$ is differentiable at $y$. Equip [[Chapter 1 - The Linear Structure on R^m|$T_x\mathbb{R}^m \cong \mathbb{R}^m$]], $T_y\mathbb{R}^n \cong \mathbb{R}^n$, and $T_{g(y)}\mathbb{R}^k \cong \mathbb{R}^k$ with their [[Chapter 2 - The Differential of a Function of Several Variables|standard bases]] $\{e_1, \dots, e_m\}$, $\{\tilde{e}_1, \dots, \tilde{e}_n\}$, and $\{\hat{e}_1, \dots, \hat{e}_k\}$, respectively. Because $x \in \operatorname{int}(X)$ and $y \in \operatorname{int}(Y)$, one has $x \in X \cap X'$ and $y \in Y \cap Y'$.

---
# Part 1
Because $x \in \operatorname{int}(X)$ and $y = f(x) \in \operatorname{int}(Y)$, [[Proof of the Chain Rule for Mappings Between Euclidean Spaces|Part 2 of the chain rule for mappings between Euclidean spaces]] guarantees that the composite mapping $g \circ f : X \to \mathbb{R}^k$ is differentiable at $x$ with unique differential:
$$
\begin{gather}
d(g \circ f)(x) = dg(y) \circ df(x) \in \mathcal{L}\bigl(T_x\mathbb{R}^m, T_{g(y)}\mathbb{R}^k\bigr). \tag{1}
\end{gather}
$$
Applying [[Proof of Uniqueness and Jacobian Matrix Representation of the Multivariate Differential|the uniqueness and Jacobian matrix representation of the multivariate differential]] to $f$ at $x \in \operatorname{int}(X)$, to $g$ at $y \in \operatorname{int}(Y)$, and to $g \circ f$ at $x \in \operatorname{int}(X)$ guarantees that all partial derivatives $\partial_i f^j(x)$, $\partial_j g^\ell(y)$, and $\partial_i(g^\ell \circ f)(x)$ ($i \in \{1, \dots, m\}$, $j \in \{1, \dots, n\}$, $\ell \in \{1, \dots, k\}$) exist as finite real numbers and that, relative to the standard bases $\{e_1, \dots, e_m\}$, $\{\tilde{e}_1, \dots, \tilde{e}_n\}$, and $\{\hat{e}_1, \dots, \hat{e}_k\}$, the matrices of these differentials are their respective Jacobi matrices:
$$
\begin{gather}
\mathcal{M}\bigl(df(x)\bigr) = J_f(x) \in \mathbb{R}^{n, m}, \qquad \mathcal{M}\bigl(dg(y)\bigr) = J_g(y) \in \mathbb{R}^{k, n}, \qquad \mathcal{M}\bigl(d(g \circ f)(x)\bigr) = J_{g \circ f}(x) \in \mathbb{R}^{k, m}, \tag{2}
\end{gather}
$$
with entries $(J_f(x))_{j, i} = \partial_i f^j(x)$, $(J_g(y))_{\ell, j} = \partial_j g^\ell(y)$, and $(J_{g \circ f}(x))_{\ell, i} = \partial_i(g^\ell \circ f)(x)$, by [[Chapter 2 - The Differential of a Function of Several Variables|The Jacobi Matrix (Jacobian Matrix) of a Mapping]].

Applying [[Proof of Matrix of a Product of Linear Maps|the matrix of a product of linear maps]] from [[Chapter 3 - Matrices|linear algebra]] to the linear composition in step 1 and substituting step 2 establishes the $k$-by-$m$ Jacobi matrix product:
$$
\begin{gather}
J_{g \circ f}(x) = \mathcal{M}\bigl(dg(y) \circ df(x)\bigr) = \mathcal{M}\bigl(dg(y)\bigr)\,\mathcal{M}\bigl(df(x)\bigr) = J_g\bigl(f(x)\bigr)\,J_f(x) \in \mathbb{R}^{k, m}. \tag{3}
\end{gather}
$$
For each $\ell \in \{1, \dots, k\}$ and $i \in \{1, \dots, m\}$, reading the $(\ell, i)$-entry of step 3 via [[Chapter 3 - Matrices|the definition of matrix multiplication]] and [[Proof of Entry of a Matrix Product as Row-Times-Column|its row-times-column entry formula]] yields:
$$
\begin{gather}
\frac{\partial (g^\ell \circ f)}{\partial x^i}(x) = \bigl(J_{g \circ f}(x)\bigr)_{\ell, i} = \sum_{j=1}^n \bigl(J_g(y)\bigr)_{\ell, j}\,\bigl(J_f(x)\bigr)_{j, i} = \sum_{j=1}^n \frac{\partial g^\ell}{\partial y^j}\bigl(f(x)\bigr)\,\frac{\partial f^j}{\partial x^i}(x) = \partial_j g^\ell\bigl(f(x)\bigr)\,\partial_i f^j(x). \tag{4}
\end{gather}
$$

---
# Part 2
Specialize to $k = 1$, where $g = g^1 : Y \to \mathbb{R}$ is a real-valued function and $g \circ f = g^1 \circ f : X \to \mathbb{R}$. Setting $\ell = 1$ in step 4 yields, for every coordinate index $i \in \{1, \dots, m\}$:
$$
\begin{gather}
\frac{\partial (g \circ f)}{\partial x^i}(x) = \sum_{j=1}^n \frac{\partial g}{\partial y^j}\bigl(f(x)\bigr)\,\frac{\partial f^j}{\partial x^i}(x) = \partial_j g\bigl(f(x)\bigr)\,\partial_i f^j(x). \tag{5}
\end{gather}
$$

---
# Part 3
Fix an arbitrary output coordinate index $\ell \in \{1, \dots, k\}$. Because $g \circ f$ and $f$ are differentiable at $x \in \operatorname{int}(X)$ and $g$ is differentiable at $y \in \operatorname{int}(Y)$, [[Proof of the Coordinatewise Characterization of Differentiability in R^n|the coordinatewise characterization of differentiability]] ensures that the scalar component functions $g^\ell \circ f : X \to \mathbb{R}$, $f^1, \dots, f^n : X \to \mathbb{R}$, and $g^\ell : Y \to \mathbb{R}$ are differentiable at $x$ and $y$, respectively. Let $(dx^1, \dots, dx^m)$ be the dual basis of $(e_1, \dots, e_m)$ in $(T_x\mathbb{R}^m)'$, and let $(dy^1, \dots, dy^n)$ be the dual basis of $(\tilde{e}_1, \dots, \tilde{e}_n)$ in $(T_y\mathbb{R}^n)'$. Applying [[Proof of Coordinate Projection Differentials and 1-Form Expansion|Part 3 of coordinate projection differentials and 1-form expansion]] to $g^\ell \circ f$ and each $f^j$ at $x \in \operatorname{int}(X)$ yields the 1-form expansions in $(T_x\mathbb{R}^m)'$:
$$
\begin{gather}
d(g^\ell \circ f)(x) = \sum_{i=1}^m \frac{\partial (g^\ell \circ f)}{\partial x^i}(x)\,dx^i, \qquad df^j(x) = \sum_{i=1}^m \frac{\partial f^j}{\partial x^i}(x)\,dx^i \quad \bigl(j \in \{1, \dots, n\}\bigr). \tag{6}
\end{gather}
$$
Substituting step 4 into step 6 and rearranging the finite sum using associativity, commutativity, and scalar distributivity in [[Chapter 2 - Axiomatic Vector Spaces and Elementary Properties|the vector space]] [[Proof of Vector Space Structure of the Space of Linear Maps|$(T_x\mathbb{R}^m)'$]] gives:
$$
\begin{align}
d(g^\ell \circ f)(x) &= \sum_{i=1}^m \left(\sum_{j=1}^n \frac{\partial g^\ell}{\partial y^j}(y)\,\frac{\partial f^j}{\partial x^i}(x)\right) dx^i \nonumber \\[2mm]
&= \sum_{j=1}^n \frac{\partial g^\ell}{\partial y^j}(y) \left(\sum_{i=1}^m \frac{\partial f^j}{\partial x^i}(x)\,dx^i\right) = \sum_{j=1}^n \frac{\partial g^\ell}{\partial y^j}(y)\,df^j(x). \tag{7}
\end{align}
$$

Finally, verify the identity $df^j(x) = dy^j \circ df(x)$ in $(T_x\mathbb{R}^m)'$ for each $j \in \{1, \dots, n\}$. By [[Proof of Coordinate Projection Differentials and 1-Form Expansion|Part 1 of coordinate projection differentials and 1-form expansion]] applied to the $j$-th coordinate projection $y^j = \pi^j : \mathbb{R}^n \to \mathbb{R}$, $dy^j \in (T_y\mathbb{R}^n)'$ extracts the $j$-th component $dy^j(w) = w^j$ of every vector $w = \sum_{r=1}^n w^r \tilde{e}_r \in T_y\mathbb{R}^n$. Evaluating $dy^j \circ df(x)$ on an arbitrary displacement $h = \sum_{i=1}^m h^i e_i \in T_x\mathbb{R}^m$ via [[Proof of Uniqueness and Jacobian Matrix Representation of the Multivariate Differential|the Jacobian matrix representation of the multivariate differential]] and [[Proof of Partial Derivative Representation of the Differential of a Real-Valued Function|the partial derivative representation of the differential of a real-valued function]] gives:
$$
\begin{gather}
\bigl(dy^j \circ df(x)\bigr)h = dy^j\bigl(df(x)h\bigr) = \sum_{i=1}^m \frac{\partial f^j}{\partial x^i}(x)\,h^i = df^j(x)h. \tag{8}
\end{gather}
$$
By [[Chapter 4 - Functions and Cardinality|function equality]], step 8 yields $df^j(x) = dy^j \circ df(x)$ in $(T_x\mathbb{R}^m)'$. Combining step 6, step 7, and step 8 establishes:
$$
\begin{gather}
d(g^\ell \circ f)(x) = \sum_{i=1}^m \frac{\partial (g^\ell \circ f)}{\partial x^i}(x)\,dx^i = \sum_{j=1}^n \frac{\partial g^\ell}{\partial y^j}(y)\,df^j(x) = \sum_{j=1}^n \frac{\partial g^\ell}{\partial y^j}(y)\bigl(dy^j \circ df(x)\bigr), \tag{9}
\end{gather}
$$
preserving the formal 1-form expression $\sum_{j=1}^n \partial_j g^\ell(y)\,dy^j$ whether $y^1, \dots, y^n$ serve as independent coordinates on $Y$ or as intermediate differentiable coordinate functions of $x$.
$$\textbf{Q.E.D.}$$