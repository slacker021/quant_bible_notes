---
dg-publish: true
---
Let $m \in \mathbb{N}$, let $U(x) \subseteq \mathbb{R}^m$ be an open neighborhood of $x \in \mathbb{R}^m$, and let $V(y) \subseteq \mathbb{R}^m$ be an open neighborhood of $y := f(x) \in \mathbb{R}^m$. Assume that $f : U(x) \to V(y)$ is a bijection whose inverse mapping $f^{-1} : V(y) \to U(x)$ is continuous at $y$, and assume that $f$ is differentiable at $x$ with invertible differential $df(x) : T_x\mathbb{R}^m \to T_y\mathbb{R}^m$ (under canonical identifications $T_x\mathbb{R}^m \cong \mathbb{R}^m$ and $T_y\mathbb{R}^m \cong \mathbb{R}^m$, an [[Chapter 4 - Invertibility and Isomorphisms|invertible operator]] $df(x) \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}^m)$ with inverse $[df(x)]^{-1} \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}^m)$ as in [[Chapter 2 - The Differential of a Function of Several Variables|the theory of differentials]]).

Because $U(x)$ and $V(y)$ are open neighborhoods in $\mathbb{R}^m$, both $x \in \operatorname{int}\bigl(U(x)\bigr)$ and $y \in \operatorname{int}\bigl(V(y)\bigr)$ are [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|interior points]], so there exist radii $r_U > 0$ and $r_V > 0$ satisfying $B(x; r_U) \subseteq U(x)$ and $B(y; r_V) \subseteq V(y)$. Equivalently, $B(0; r_U) \subseteq U(x) - x$ and $B(0; r_V) \subseteq V(y) - y$, and since $m \ge 1$, both $x \in U(x) \cap U(x)'$ and $y \in V(y) \cap V(y)'$ are limit points, making $\mathcal{B}_{U(x)-x}(0) := \{(U(x) - x) \cap \mathring{B}(0; \delta) \mid \delta > 0\}$ and $\mathcal{B}_{V(y)-y}(0) := \{(V(y) - y) \cap \mathring{B}(0; \delta) \mid \delta > 0\}$ [[Chapter 2 - Limits and Continuity of Functions of Several Variables|filter bases]]. Moreover, differentiability of $f$ at $x$ guarantees [[Proof that Differentiability Implies Continuity of a Multivariate Mapping|continuity of $f$ at $x$]] and [[Proof of Uniqueness and Jacobian Matrix Representation of the Multivariate Differential|uniqueness of $df(x)$]].

---
# Part 1
Set $A := df(x) \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}^m)$, and let $A^{-1} := [df(x)]^{-1} \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}^m)$ denote its [[Proof of Uniqueness and Algebraic Laws of Operator Inverses|unique linear inverse]]. By [[Proof of Boundedness and Uniform Continuity of Linear Maps on R^m|boundedness of linear maps on $\mathbb{R}^m$]], the operator norm $M := \|A^{-1}\|_{\mathrm{op}}$ exists in $[0, \infty)$ and satisfies:
$$
\begin{gather}
\|A^{-1} u\|_2 \le M\,\|u\|_2 \qquad \text{for all } u \in \mathbb{R}^m. \tag{1}
\end{gather}
$$
Because $m \ge 1$, the first standard basis vector $e_1 \in \mathbb{R}^m$ satisfies $\|e_1\|_2 = 1$ and $e_1 \neq 0$; invertibility (and hence [[Chapter 4 - Invertibility and Isomorphisms|injectivity]]) of $A^{-1}$ forces $A^{-1} e_1 \neq 0$, whence $M \ge \|A^{-1} e_1\|_2 > 0$.

Define the displacement functions $t : U(x) - x \to V(y) - y$ and $h : V(y) - y \to U(x) - x$ by:
$$
\begin{gather}
t(h) := f(x + h) - f(x), \qquad h(t) := f^{-1}(y + t) - f^{-1}(y). \tag{2}
\end{gather}
$$
Because $f : U(x) \to V(y)$ is a bijection with $y = f(x)$ and $x = f^{-1}(y)$, for every $t \in V(y) - y$ one has $y + t \in V(y)$ and $f\bigl(x + h(t)\bigr) = f\bigl(f^{-1}(y + t)\bigr) = y + t = f(x) + t$, giving $t\bigl(h(t)\bigr) = t$; symmetrically, for every $h \in U(x) - x$ one has $h\bigl(t(h)\bigr) = h$.

By differentiability of $f$ at $x$, the increment $t(h)$ in step 2 expands as:
$$
\begin{gather}
t(h) = A h + \alpha(x; h) \qquad \text{for all } h \in U(x) - x, \tag{3}
\end{gather}
$$
where $\alpha(x; h) = o(\|h\|_2)$ over $\mathcal{B}_{U(x)-x}(0)$ in the sense of [[Chapter 1 - The Linear Structure on R^m|asymptotic comparison on $\mathbb{R}^m$]]. Applying the linear map $A^{-1}$ to step 3 and using $A^{-1} A = I_{\mathbb{R}^m}$ yields:
$$
\begin{gather}
A^{-1} t(h) = h + A^{-1}\alpha(x; h), \qquad \text{or equivalently} \qquad h = A^{-1} t(h) - A^{-1}\alpha(x; h) \qquad \text{for all } h \in U(x) - x. \tag{4}
\end{gather}
$$

Applying the $\varepsilon$-formulation of [[Chapter 1 - The Linear Structure on R^m|Landau asymptotic comparison ($o$ and $O$) for vector-valued mappings over a filter base]] to $\alpha(x; h) = o(\|h\|_2)$ with tolerance $\frac{1}{2M} > 0$ produces $\tilde{\delta}_0 > 0$ such that $\|\alpha(x; h)\|_2 \le \frac{1}{2M}\|h\|_2$ for all $h \in (U(x) - x) \cap \mathring{B}(0; \tilde{\delta}_0)$. Setting $\delta_0 := \min(\tilde{\delta}_0, r_U) > 0$ ensures $B(0; \delta_0) \subseteq U(x) - x$, and since $\alpha(x; 0) = 0$ satisfies $\|\alpha(x; 0)\|_2 = 0 = \frac{1}{2M}\|0\|_2$, it follows from step 1 that for every $h \in B(0; \delta_0)$:
$$
\begin{gather}
\|A^{-1}\alpha(x; h)\|_2 \le M\,\|\alpha(x; h)\|_2 \le M \cdot \frac{1}{2M}\|h\|_2 = \frac{1}{2}\|h\|_2. \tag{5}
\end{gather}
$$
Applying the [[Proof of the Triangle Inequality and Reverse Triangle Inequality|Reverse Triangle Inequality]] to $A^{-1} t(h) = h - \bigl(-A^{-1}\alpha(x; h)\bigr)$ from step 4 together with step 1 and step 5 gives, for all $h \in B(0; \delta_0)$:
$$
\begin{gather}
M\,\|t(h)\|_2 \ge \|A^{-1} t(h)\|_2 \ge \bigl|\|h\|_2 - \|A^{-1}\alpha(x; h)\|_2\bigr| \ge \|h\|_2 - \frac{1}{2}\|h\|_2 = \frac{1}{2}\|h\|_2, \tag{6}
\end{gather}
$$
whence $\|h\|_2 \le 2M\,\|t(h)\|_2$ for all $h \in B(0; \delta_0)$. Because $f^{-1}$ is [[Chapter 2 - Limits and Continuity of Functions of Several Variables|continuous at $y$]] with $f^{-1}(y) = x$, there exists $\delta_1 \in (0, r_V]$ such that every $t \in B(0; \delta_1) \subseteq V(y) - y$ satisfies $\|h(t)\|_2 = d\bigl(f^{-1}(y + t), f^{-1}(y)\bigr) < \delta_0$. Evaluating step 6 at $h = h(t) \in B(0; \delta_0)$ and using $t\bigl(h(t)\bigr) = t$ establishes the local asymptotic dominance bound:
$$
\begin{gather}
\|h(t)\|_2 \le 2M\,\|t\|_2 \qquad \text{for all } t \in B(0; \delta_1) \subseteq V(y) - y. \tag{7}
\end{gather}
$$

Substituting $h = h(t)$ and $t\bigl(h(t)\bigr) = t$ into step 4 yields, for every $t \in V(y) - y$:
$$
\begin{gather}
f^{-1}(y + t) - f^{-1}(y) = h(t) = A^{-1} t + \beta(y; t), \qquad \beta(y; t) := -A^{-1}\alpha\bigl(x; h(t)\bigr). \tag{8}
\end{gather}
$$
To prove that $\beta(y; t) = o(\|t\|_2)$ over $\mathcal{B}_{V(y)-y}(0)$, let $\varepsilon > 0$ be arbitrary. Because $\alpha(x; h) = o(\|h\|_2)$ over $\mathcal{B}_{U(x)-x}(0)$ and $2M^2 > 0$, there exists $\tilde{\delta}_2 > 0$ such that $\|\alpha(x; h)\|_2 \le \frac{\varepsilon}{2M^2}\|h\|_2$ for all $h \in (U(x) - x) \cap \mathring{B}(0; \tilde{\delta}_2)$. Setting $\delta_2 := \min(\tilde{\delta}_2, r_U) > 0$ and noting $\alpha(x; 0) = 0$ ensures that:
$$
\begin{gather}
\|\alpha(x; h)\|_2 \le \frac{\varepsilon}{2M^2}\|h\|_2 \qquad \text{for all } h \in B(0; \delta_2) \subseteq U(x) - x. \tag{9}
\end{gather}
$$
Again invoking continuity of $f^{-1}$ at $y$, choose $\delta \in (0, \delta_1]$ such that every $t \in B(0; \delta)$ satisfies $\|h(t)\|_2 < \delta_2$. Then for every $t \in (V(y) - y) \cap \mathring{B}(0; \delta) = \mathring{B}(0; \delta)$, one has both $t \in B(0; \delta_1)$ and $h(t) \in B(0; \delta_2)$, so step 1, step 7, step 8, and step 9 combine to produce:
$$
\begin{gather}
\|\beta(y; t)\|_2 = \bigl\|A^{-1}\alpha\bigl(x; h(t)\bigr)\bigr\|_2 \le M\,\bigl\|\alpha\bigl(x; h(t)\bigr)\bigr\|_2 \le M \cdot \frac{\varepsilon}{2M^2}\|h(t)\|_2 \le \frac{\varepsilon}{2M}(2M\,\|t\|_2) = \varepsilon\,\|t\|_2. \tag{10}
\end{gather}
$$
Because $\varepsilon > 0$ was arbitrary, step 10 proves $\beta(y; t) = o(\|t\|_2)$ over $\mathcal{B}_{V(y)-y}(0)$. Since $A^{-1} = [df(x)]^{-1} \in \mathcal{L}(T_y\mathbb{R}^m, T_x\mathbb{R}^m)$ is linear and $y \in \operatorname{int}\bigl(V(y)\bigr)$, step 8 and [[Proof of Uniqueness and Jacobian Matrix Representation of the Multivariate Differential|uniqueness of the multivariate differential]] establish that $f^{-1}$ is differentiable at $y = f(x)$ and that its unique differential satisfies:
$$
\begin{gather}
d(f^{-1})(y) = [df(x)]^{-1} : T_y\mathbb{R}^m \longrightarrow T_x\mathbb{R}^m, \qquad (f^{-1})'(y) = [f'(x)]^{-1}. \tag{11}
\end{gather}
$$

---
# Part 2
Because $x \in \operatorname{int}\bigl(U(x)\bigr)$ and $f$ is differentiable at $x$, [[Proof of Uniqueness and Jacobian Matrix Representation of the Multivariate Differential|the Jacobian matrix representation of the multivariate differential]] guarantees that all partial derivatives of $f$ exist at $x$ and that the matrix of $df(x)$ relative to the standard basis $\{e_1, \dots, e_m\}$ of $T_x\mathbb{R}^m \cong \mathbb{R}^m$ and $T_y\mathbb{R}^m \cong \mathbb{R}^m$ is the square Jacobi matrix $J_f(x) \in \mathbb{R}^{m, m}$. Likewise, because $y \in \operatorname{int}\bigl(V(y)\bigr)$ and $f^{-1}$ is differentiable at $y$ by Part 1, the matrix of $d(f^{-1})(y)$ relative to the same standard basis is the Jacobi matrix $J_{f^{-1}}(y) \in \mathbb{R}^{m, m}$.

Under the canonical identification $T_x\mathbb{R}^m \cong \mathbb{R}^m \cong T_y\mathbb{R}^m$ with the single ordered standard basis $(e_1, \dots, e_m)$, $df(x) \in \mathcal{L}(\mathbb{R}^m)$ is an invertible linear operator with inverse $d(f^{-1})(y) = [df(x)]^{-1}$ by step 11. Taking [[Proof of Matrix of an Inverse Operator|the matrix of an inverse operator]] directly shows that $J_f(x)$ is an invertible matrix and that:
$$
\begin{gather}
J_{f^{-1}}(y) = \mathcal{M}\bigl([df(x)]^{-1}, (e_1, \dots, e_m)\bigr) = \bigl(\mathcal{M}(df(x), (e_1, \dots, e_m))\bigr)^{-1} = \bigl(J_f(x)\bigr)^{-1} \in \mathbb{R}^{m, m}. \tag{12}
\end{gather}
$$
Finally, applying [[Proof of Invertibility Criterion and Inverse Determinant Identity|the invertibility criterion for determinants]] from [[Chapter 3 - Determinants|determinant theory]] to the invertible square matrix $J_f(x)$ in step 12 ensures that $\det J_f(x) \neq 0$.
$$\textbf{Q.E.D.}$$