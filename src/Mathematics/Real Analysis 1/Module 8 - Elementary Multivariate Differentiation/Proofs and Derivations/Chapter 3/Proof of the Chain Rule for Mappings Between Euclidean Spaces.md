---
dg-publish: true
---
Let $m, n, k \in \mathbb{N}$, let $X \subseteq \mathbb{R}^m$ and $Y \subseteq \mathbb{R}^n$ be non-empty subsets, let $f : X \to Y$ and $g : Y \to \mathbb{R}^k$ be mappings, let $x \in X \cap X'$ be a limit point of $X$, and assume that $y := f(x) \in Y \cap Y'$ is a limit point of $Y$. Suppose that $f$ is differentiable at $x$ with differential $L_f(x) \in \mathcal{L}(T_x\mathbb{R}^m, T_y\mathbb{R}^n)$ and $g$ is differentiable at $y$ with differential $L_g(y) \in \mathcal{L}(T_y\mathbb{R}^n, T_{g(y)}\mathbb{R}^k)$. Under the canonical tangent-space identifications $T_x\mathbb{R}^m \cong \mathbb{R}^m$, $T_y\mathbb{R}^n \cong \mathbb{R}^n$, and $T_{g(y)}\mathbb{R}^k \cong \mathbb{R}^k$ ([[Chapter 2 - The Differential of a Function of Several Variables]]), view $L_f(x) \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}^n)$ and $L_g(y) \in \mathcal{L}(\mathbb{R}^n, \mathbb{R}^k)$, with standard Euclidean norms $\|\cdot\|_2$ on $\mathbb{R}^m$, $\mathbb{R}^n$, and $\mathbb{R}^k$ ([[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets]], [[Chapter 1 - The Linear Structure on R^m]]). Because $x \in X'$ and $y \in Y'$, both $\mathcal{B}_{X - x}(0) := \{(X - x) \cap \mathring{B}(0; \delta) \mid \delta > 0\}$ and $\mathcal{B}_{Y - y}(0) := \{(Y - y) \cap \mathring{B}(0; \delta) \mid \delta > 0\}$ are well-defined filter bases in $X - x := \{h \in \mathbb{R}^m \mid x + h \in X\}$ and $Y - y := \{t \in \mathbb{R}^n \mid y + t \in Y\}$, respectively ([[Chapter 2 - Limits and Continuity of Functions of Several Variables]]).

---
# Part 1: Differentiability and Differential Composition at Limit Points
By `Definition: Pointwise Differentiability, Increments, and the Differential of a Multivariate Mapping` in [[Chapter 2 - The Differential of a Function of Several Variables]], there exist remainder mappings $\alpha(x; \cdot) : X - x \to \mathbb{R}^n$ and $\beta(y; \cdot) : Y - y \to \mathbb{R}^k$ satisfying:
$$
\begin{gather}
f(x + h) - f(x) = L_f(x)h + \alpha(x; h) \quad (h \in X - x), \qquad g(y + t) - g(y) = L_g(y)t + \beta(y; t) \quad (t \in Y - y), \tag{1}
\end{gather}
$$
where $\alpha(x; h) = o(\|h\|_2)$ over $\mathcal{B}_{X - x}(0)$ and $\beta(y; t) = o(\|t\|_2)$ over $\mathcal{B}_{Y - y}(0)$. Evaluating step 1 at $t = 0 \in Y - y$ using $L_g(y)0 = 0$ (Proposition 1 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]]) gives $\beta(y; 0) = 0$. Moreover, by Proposition 1 of [[Proof of Algebraic Properties of Products of Linear Maps]] ([[Chapter 1 - Vector Space of Linear Maps]]), the linear composition
$$
\begin{gather}
L(x) := L_g(y) \circ L_f(x) \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}^k) \tag{2}
\end{gather}
$$
is a linear transformation from $T_x\mathbb{R}^m$ to $T_{g(y)}\mathbb{R}^k$.

For every $h \in X - x$, define the intermediate displacement $t(h) := f(x + h) - f(x)$. Because $f(X) \subseteq Y$, one has $y + t(h) = f(x + h) \in Y$, so $t(h) \in Y - y$ (with $t(0) = 0$). Substituting $y = f(x)$ and $t = t(h)$ into step 1 and applying linearity of $L_g(y)$ yields, for every $h \in X - x$:
$$
\begin{align}
(g \circ f)(x + h) - (g \circ f)(x) &= g\bigl(y + t(h)\bigr) - g(y) \nonumber \\[2mm]
&= L_g(y)t(h) + \beta\bigl(y; t(h)\bigr) \nonumber \\[2mm]
&= L_g(y)\bigl(L_f(x)h + \alpha(x; h)\bigr) + \beta\bigl(y; t(h)\bigr) \nonumber \\[2mm]
&= \bigl(L_g(y) \circ L_f(x)\bigr)h + \gamma(x; h), \tag{3}
\end{align}
$$
where $\gamma(x; h) := L_g(y)\alpha(x; h) + \beta\bigl(y; t(h)\bigr) \in \mathbb{R}^k$.

To handle displacements $h \in (X - x) \setminus \{0\}$ for which $t(h) = f(x + h) - f(x) = 0$, invoke the norm-factorization criterion of `Definition: Landau Asymptotic Comparison (o and O) for Vector-Valued Mappings over a Filter Base` ([[Chapter 1 - The Linear Structure on R^m]]) for $\beta(y; t) = o(\|t\|_2)$ over $\mathcal{B}_{Y - y}(0)$: there exist a radius $\delta_1 > 0$ and a scalar function $\tilde{\eta} : Y - y \to \mathbb{R}$ satisfying $\lim_{\mathcal{B}_{Y - y}(0)} \tilde{\eta}(t) = 0$ such that $\|\beta(y; t)\|_2 = \tilde{\eta}(t)\,\|t\|_2$ for all $t \in (Y - y) \cap \mathring{B}(0; \delta_1)$. Defining $\eta : Y - y \to \mathbb{R}$ by
$$
\begin{gather}
\eta(t) := \begin{cases} \tilde{\eta}(t), & t \in (Y - y) \setminus \{0\}, \\[1.5mm] 0, & t = 0 \end{cases} \tag{4}
\end{gather}
$$
extends the norm factorization to the unpunctured intersection $(Y - y) \cap B(0; \delta_1)$:
$$
\begin{gather}
\|\beta(y; t)\|_2 = \eta(t)\,\|t\|_2 \qquad \text{for all } t \in (Y - y) \cap B(0; \delta_1), \tag{5}
\end{gather}
$$
holding identically at $t = 0$ because $\beta(y; 0) = 0 = 0 \cdot \|0\|_2$. Furthermore, step 4 gives $\lim_{\mathcal{B}_{Y - y}(0)} \eta(t) = \lim_{\mathcal{B}_{Y - y}(0)} \tilde{\eta}(t) = 0 = \eta(0)$, so $\eta : Y - y \to \mathbb{R}$ is continuous at $0 \in Y - y$ ([[Chapter 2 - Limits and Continuity of Functions of Several Variables]]).

Because $f$ is differentiable at $x$, [[Proof that Differentiability Implies Continuity of a Multivariate Mapping]] ensures that $f$ is continuous at $x$, so $t : X - x \to Y - y$ is continuous at $0 \in X - x$ with $t(0) = 0$. Consequently, there exists $\delta_2 > 0$ such that $\|t(h)\|_2 < \delta_1$ for all $h \in (X - x) \cap B(0; \delta_2)$, placing $t(h) \in (Y - y) \cap B(0; \delta_1)$ so that step 5 applies regardless of whether $t(h) = 0$. In addition, applying Part 3 (Continuity of Composition) of [[Proof of the Local Properties of Continuous Mappings in R^m]] to the continuous composition $\eta \circ t : X - x \to \mathbb{R}$ at $0 \in X - x$ establishes continuity of $\eta \circ t$ at $0$ with $(\eta \circ t)(0) = \eta(0) = 0$.

By Part 1 of [[Proof of Boundedness and Uniform Continuity of Linear Maps on R^m]], the operator norms $\|L_f(x)\|_{\mathrm{op}}, \|L_g(y)\|_{\mathrm{op}} \ge 0$ satisfy $\|L_f(x)h\|_2 \le \|L_f(x)\|_{\mathrm{op}}\,\|h\|_2$ ($h \in \mathbb{R}^m$) and $\|L_g(y)u\|_2 \le \|L_g(y)\|_{\mathrm{op}}\,\|u\|_2$ ($u \in \mathbb{R}^n$). Using $\alpha(x; h) = o(\|h\|_2)$ over $\mathcal{B}_{X - x}(0)$ with tolerance $1 > 0$ yields $\delta_3 > 0$ such that $\|\alpha(x; h)\|_2 \le \|h\|_2$ on $(X - x) \cap \mathring{B}(0; \delta_3)$. Setting $C_f := \|L_f(x)\|_{\mathrm{op}} + 1 \ge 1$, the triangle inequality on step 1 gives, for every $h \in (X - x) \cap \mathring{B}(0; \delta_3)$:
$$
\begin{gather}
\|t(h)\|_2 = \|L_f(x)h + \alpha(x; h)\|_2 \le \|L_f(x)\|_{\mathrm{op}}\,\|h\|_2 + \|\alpha(x; h)\|_2 \le C_f\,\|h\|_2. \tag{6}
\end{gather}
$$

To prove $\gamma(x; h) = o(\|h\|_2)$ over $\mathcal{B}_{X - x}(0)$, let $\varepsilon > 0$ be arbitrary. Choose $\delta_4 > 0$ via $\alpha(x; h) = o(\|h\|_2)$ so that $\|\alpha(x; h)\|_2 \le \frac{\varepsilon}{2(\|L_g(y)\|_{\mathrm{op}} + 1)}\,\|h\|_2$ on $(X - x) \cap \mathring{B}(0; \delta_4)$, and choose $\delta_5 > 0$ via continuity of $\eta \circ t$ at $0$ so that $|\eta(t(h))| < \frac{\varepsilon}{2 C_f}$ on $(X - x) \cap B(0; \delta_5)$. Define $\delta := \min(\delta_2, \delta_3, \delta_4, \delta_5) > 0$. For every $h \in (X - x) \cap \mathring{B}(0; \delta) \in \mathcal{B}_{X - x}(0)$, combining the triangle inequality in $\mathbb{R}^k$, operator-norm boundedness of $L_g(y)$, step 5, and step 6 produces:
$$
\begin{align}
\|\gamma(x; h)\|_2 &= \bigl\|L_g(y)\alpha(x; h) + \beta\bigl(y; t(h)\bigr)\bigr\|_2 \nonumber \\[2mm]
&\le \|L_g(y)\|_{\mathrm{op}}\,\|\alpha(x; h)\|_2 + \bigl|\eta\bigl(t(h)\bigr)\bigr|\,\|t(h)\|_2 \nonumber \\[2mm]
&\le \frac{\|L_g(y)\|_{\mathrm{op}}}{\|L_g(y)\|_{\mathrm{op}} + 1}\,\frac{\varepsilon}{2}\,\|h\|_2 + \frac{\varepsilon}{2 C_f}\,C_f\,\|h\|_2 \le \frac{\varepsilon}{2}\,\|h\|_2 + \frac{\varepsilon}{2}\,\|h\|_2 = \varepsilon\,\|h\|_2. \tag{7}
\end{align}
$$
Because $\varepsilon > 0$ was arbitrary, step 7 establishes $\gamma(x; h) = o(\|h\|_2)$ over $\mathcal{B}_{X - x}(0)$. By step 2 and step 3, $g \circ f : X \to \mathbb{R}^k$ is differentiable at $x$, and $L_g(y) \circ L_f(x) \in \mathcal{L}(T_x\mathbb{R}^m, T_{g(y)}\mathbb{R}^k)$ is a differential of $g \circ f$ at $x$.

---
# Part 2: Uniqueness at Interior Points $x \in \operatorname{int}(X)$ and $y \in \operatorname{int}(Y)$
Assume now that $x \in \operatorname{int}(X)$ and $y = f(x) \in \operatorname{int}(Y)$ are interior points. By [[Proof of Uniqueness and Jacobian Matrix Representation of the Multivariate Differential]], $df(x) \in \mathcal{L}(T_x\mathbb{R}^m, T_y\mathbb{R}^n)$ and $dg(y) \in \mathcal{L}(T_y\mathbb{R}^n, T_{g(y)}\mathbb{R}^k)$ are uniquely determined (whence $L_f(x) = df(x)$ and $L_g(y) = dg(f(x))$), and because $g \circ f : X \to \mathbb{R}^k$ is differentiable at the interior point $x \in \operatorname{int}(X)$ by Part 1, its differential $d(g \circ f)(x) \in \mathcal{L}(T_x\mathbb{R}^m, T_{g(f(x))}\mathbb{R}^k)$ is also uniquely determined. Because Part 1 demonstrates that $dg(f(x)) \circ df(x)$ fulfills the differentiability condition for $g \circ f$ at $x$, uniqueness forces:
$$
\begin{gather}
d(g \circ f)(x) = dg\bigl(f(x)\bigr) \circ df(x) : T_x\mathbb{R}^m \longrightarrow T_{g(f(x))}\mathbb{R}^k, \qquad (g \circ f)'(x) = g'\bigl(f(x)\bigr) \circ f'(x). \tag{8}
\end{gather}
$$

$$\textbf{Q.E.D.}$$