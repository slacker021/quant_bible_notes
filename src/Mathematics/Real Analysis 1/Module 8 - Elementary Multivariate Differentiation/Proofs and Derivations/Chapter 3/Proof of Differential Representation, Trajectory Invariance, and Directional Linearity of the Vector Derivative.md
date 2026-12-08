---
dg-publish: true
---
Let $m \in \mathbb{N}$, let $E \subseteq \mathbb{R}^m$, let $x_0 \in \operatorname{int}(E)$ be an interior point of $E$, and let $f : E \to \mathbb{R}$ be differentiable at $x_0$. Equip $T_{x_0}\mathbb{R}^m \cong \mathbb{R}^m$ with its [[Chapter 1 - The Linear Structure on R^m|standard basis]] $\{e_1, \dots, e_m\}$ and [[Chapter 2 - The Differential of a Function of Several Variables|standard Euclidean norm]] $\|\cdot\|_2$. Because $x_0 \in \operatorname{int}(E)$, there exists a radius $r > 0$ such that [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|$B(x_0; r) \subseteq E$]], so $x_0 \in E \cap E'$ and the differential $df(x_0) \in (T_{x_0}\mathbb{R}^m)' = \mathcal{L}(T_{x_0}\mathbb{R}^m, \mathbb{R})$ is [[Proof of Partial Derivative Representation of the Differential of a Real-Valued Function|uniquely determined]].

---
# Proposition 1
Let $I \subseteq \mathbb{R}$ be an open interval containing $0$ (so $0 \in \operatorname{int}(I) = I$ and $I - 0 = I$), and let $\gamma = (\gamma^1, \dots, \gamma^m) : I \to E \subseteq \mathbb{R}^m$ be a curve satisfying $\gamma(0) = x_0$.

First confirm the equivalence of the two velocity hypotheses at $t = 0$. By the [[Proof of the Coordinatewise Characterization of Differentiability in R^n|coordinatewise characterization of differentiability in $\mathbb{R}^n$]] (applied with domain dimension $1$ and codomain dimension $m$), $\gamma$ is differentiable at $0$ with linear approximation $L_\gamma(0) \in \mathcal{L}(\mathbb{R}, \mathbb{R}^m)$ satisfying $\gamma(t) - \gamma(0) = L_\gamma(0)t + \alpha(t)$ with $\alpha(t) = o(|t|)$ over $\mathcal{B}_I(0)$ if and only if every coordinate function $\gamma^i : I \to \mathbb{R}$ ($i \in \{1, \dots, m\}$) is differentiable at $0$ with coordinate functional $L_\gamma^i(0)t = a^i t$ ($a^i := L_\gamma^i(0)(1) \in \mathbb{R}$). By the [[Proof of the Equivalence of Differentiability and Derivative Existence|equivalence of differentiability and derivative existence]], each $\gamma^i$ is differentiable at $0$ if and only if the finite derivative $(\gamma^i)'(0) = \lim_{t \to 0} \frac{\gamma^i(t) - \gamma^i(0)}{t}$ exists and equals $a^i$. By the [[Proof of the Coordinatewise Characterization of Convergence in R^n|coordinatewise characterization of convergence]] in [[Chapter 2 - Limits and Continuity of Functions of Several Variables|$\mathbb{R}^n$]], existence of $(\gamma^i)'(0) = v^i$ for all $i \in \{1, \dots, m\}$ is equivalent to existence of the velocity vector $\gamma'(0) := \lim_{t \to 0} \frac{\gamma(t) - \gamma(0)}{t} = v = (v^1, \dots, v^m) \in \mathbb{R}^m \cong T_{x_0}\mathbb{R}^m$. Under this equivalence, [[Proof of Uniqueness and Jacobian Matrix Representation of the Multivariate Differential|uniqueness and Jacobian matrix representation of the multivariate differential]] forces the unique differential $d\gamma(0) : \mathbb{R} \to T_{x_0}\mathbb{R}^m$ to act by
$$
\begin{gather}
d\gamma(0)h = \sum_{i=1}^m (\gamma^i)'(0)h\,e_i = h v \qquad (h \in \mathbb{R}), \tag{1}
\end{gather}
$$
and $\gamma(t) = x_0 + t v + \alpha(t)$ holds with $\alpha(t) = o(t)$ as $t \to 0$ (meaning $\alpha(t) = o(|t|)$ over $\mathcal{B}_I(0)$).

Assume now that $\gamma$ is differentiable at $0$ with $\gamma(0) = x_0$ and $\gamma'(0) = v$. Because $0 \in \operatorname{int}(I)$ and $\gamma(0) = x_0 \in \operatorname{int}(E)$, Part 2 of the [[Proof of the Chain Rule for Mappings Between Euclidean Spaces|chain rule for mappings between Euclidean spaces]] applies to the composition $f \circ \gamma : I \to \mathbb{R}$ at $0$, proving that $f \circ \gamma$ is differentiable at $0$ with unique differential:
$$
\begin{gather}
d(f \circ \gamma)(0) = df\bigl(\gamma(0)\bigr) \circ d\gamma(0) = df(x_0) \circ d\gamma(0) \in \mathcal{L}(\mathbb{R}, \mathbb{R}). \tag{2}
\end{gather}
$$
Evaluating step 2 on any $h \in \mathbb{R}$ via step 1 and linearity of $df(x_0)$ produces:
$$
\begin{gather}
d(f \circ \gamma)(0)h = df(x_0)(h v) = \bigl(df(x_0)v\bigr)h. \tag{3}
\end{gather}
$$
Applying the [[Proof of the Equivalence of Differentiability and Derivative Existence|equivalence of differentiability and derivative existence]] to step 3 confirms that the single-variable derivative $(f \circ \gamma)'(0)$ exists in $\mathbb{R}$ and satisfies:
$$
\begin{gather}
(f \circ \gamma)'(0) = \left.\frac{d}{dt}\bigl(f(\gamma(t))\bigr)\right|_{t=0} = df(x_0)v. \tag{4}
\end{gather}
$$

---
# Proposition 2
Let $v = (v^1, \dots, v^m) = v^i e_i \in T_{x_0}\mathbb{R}^m$ be an arbitrary vector. Because $B(x_0; r) \subseteq E$ ($r > 0$), define:
$$
\begin{gather}
\delta := \frac{r}{\|v\|_2 + 1} > 0, \qquad I_v := (-\delta, \delta), \qquad \gamma_v(t) := x_0 + t v \quad (t \in I_v). \tag{5}
\end{gather}
$$
For every $t \in I_v$, $d(\gamma_v(t), x_0) = \|t v\|_2 = |t|\,\|v\|_2 < \delta(\|v\|_2 + 1) = r$, so $\gamma_v(I_v) \subseteq B(x_0; r) \subseteq E$. Moreover, $\gamma_v(0) = x_0$ and $\gamma_v(t) - \gamma_v(0) = t v + 0$, where $0 = o(t)$ as $t \to 0$, so by Proposition 2 $\gamma_v$ is differentiable at $0$ with $\gamma_v'(0) = v$.

Applying step 4 from Proposition 2 to $I = I_v$ and $\gamma = \gamma_v$ guarantees that the derivative of $f$ at $x_0$ along $v$ exists as a finite real number and satisfies:
$$
\begin{gather}
D_v f(x_0) := \lim_{t \to 0} \frac{f(x_0 + t v) - f(x_0)}{t} = (f \circ \gamma_v)'(0) = df(x_0)v. \tag{6}
\end{gather}
$$
Combining step 6 with Part 2 of the [[Proof of Partial Derivative Representation of the Differential of a Real-Valued Function|partial derivative representation of the differential]] yields the coordinate representation:
$$
\begin{gather}
D_v f(x_0) = df(x_0)v = \sum_{i=1}^m \frac{\partial f}{\partial x^i}(x_0)\,v^i = \partial_i f(x_0)\,v^i. \tag{7}
\end{gather}
$$
Specializing step 7 to each standard basis vector $v = e_i$ ($i \in \{1, \dots, m\}$), whose coordinates satisfy $(e_i)^k = \delta^k_i$, yields $D_{e_i} f(x_0) = \partial_i f(x_0)$. Furthermore, combining step 4 and step 6 gives $(f \circ \gamma)'(0) = df(x_0)v = D_v f(x_0)$ for every differentiable curve $\gamma$ in Proposition 2, completing the trajectory-invariance identity.

---
# Proposition 3
Let $v_1, v_2 \in T_{x_0}\mathbb{R}^m$ and $\lambda_1, \lambda_2 \in \mathbb{R}$ be arbitrary. By Proposition 1, the derivatives $D_{\lambda_1 v_1 + \lambda_2 v_2} f(x_0)$, $D_{v_1} f(x_0)$, and $D_{v_2} f(x_0)$ all exist as finite real numbers. Applying step 6 together with [[Chapter 1 - Vector Space of Linear Maps|linearity]] of $df(x_0) \in \mathcal{L}(T_{x_0}\mathbb{R}^m, \mathbb{R})$ yields:
$$
\begin{gather}
D_{\lambda_1 v_1 + \lambda_2 v_2} f(x_0) = df(x_0)(\lambda_1 v_1 + \lambda_2 v_2) = \lambda_1\,df(x_0)v_1 + \lambda_2\,df(x_0)v_2 = \lambda_1 D_{v_1} f(x_0) + \lambda_2 D_{v_2} f(x_0). \tag{8}
\end{gather}
$$
$$\textbf{Q.E.D.}$$