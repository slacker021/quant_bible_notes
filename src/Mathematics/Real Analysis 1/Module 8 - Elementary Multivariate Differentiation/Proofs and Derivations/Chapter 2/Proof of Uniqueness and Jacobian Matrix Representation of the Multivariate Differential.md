---
dg-publish: true
---
Let $m, n \in \mathbb{N}$, let $E \subseteq \mathbb{R}^m$, let $f = (f^1, \dots, f^n) : E \to \mathbb{R}^n$ be a mapping, and let $x \in \operatorname{int}(E)$ be an interior point of $E$. Equip $T_x\mathbb{R}^m \cong \mathbb{R}^m$ and $T_{f(x)}\mathbb{R}^n \cong \mathbb{R}^n$ with their [[Chapter 1 - The Linear Structure on R^m|standard bases]] $\{e_1, \dots, e_m\}$ and $\{\tilde{e}_1, \dots, \tilde{e}_n\}$, respectively. Because $x \in \operatorname{int}(E)$ is an [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|interior point]], there exists $r > 0$ such that $B(x; r) \subseteq E$, so every deleted ball $\mathring{B}(x; \delta)$ ($\delta > 0$) contains $x + t e_1$ for $0 < t < \min(\delta, r)$, ensuring that $x \in E \cap E'$ is a limit point of $E$.

Assume that $f$ is differentiable at $x$, and let $L(x) \in \mathcal{L}(T_x\mathbb{R}^m, T_{f(x)}\mathbb{R}^n)$ (under canonical tangent-space identification, $L(x) \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}^n)$) be any linear transformation satisfying the differentiability condition for $f$ at $x$, with coordinate functionals $L^1(x), \dots, L^n(x) \in \mathcal{L}(\mathbb{R}^m, \mathbb{R})$ defined by $L(x)h = \sum_{j=1}^n \bigl(L^j(x)h\bigr)\tilde{e}_j$.

---
# Proposition 1
Because $x \in \operatorname{int}(E) \subseteq E \cap E'$ and $f$ is differentiable at $x$ with linear approximation $L(x)$, the [[Proof of the Coordinatewise Characterization of Differentiability in R^n|coordinatewise characterization of differentiability in $\mathbb{R}^n$]] guarantees that every scalar coordinate function $f^j : E \to \mathbb{R}$ ($j \in \{1, \dots, n\}$) is differentiable at $x$ with $j$-th coordinate functional $L^j(x) \in \mathcal{L}(\mathbb{R}^m, \mathbb{R})$ satisfying the differentiability condition for $f^j$ at $x$.

Fix an arbitrary index $j \in \{1, \dots, n\}$. Because $x \in \operatorname{int}(E)$, the [[Proof of Partial Derivative Representation of the Differential of a Real-Valued Function|partial derivative representation of the differential of a real-valued function]] applies to $f^j$ at $x$, proving that every partial derivative $\partial_i f^j(x) = \frac{\partial f^j}{\partial x^i}(x)$ ($i \in \{1, \dots, m\}$) exists as a finite real number and that $L^j(x)$ acts on every displacement $h = h^i e_i = \sum_{i=1}^m h^i e_i \in T_x\mathbb{R}^m$ by:
$$
\begin{gather}
L^j(x)h = \sum_{i=1}^m \partial_i f^j(x)\,h^i = \partial_i f^j(x)\,h^i. \tag{1}
\end{gather}
$$
Because every partial derivative $\partial_i f^j(x)$ ($j \in \{1, \dots, n\}$, $i \in \{1, \dots, m\}$) exists in $\mathbb{R}$, the $n$-by-$m$ Jacobi matrix $J_f(x) := \bigl(\partial_i f^j(x)\bigr)_{1 \le j \le n,\, 1 \le i \le m} \in \mathbb{R}^{n, m}$ is well-defined.

---
# Proposition 2
Now let $\tilde{L}(x) \in \mathcal{L}(T_x\mathbb{R}^m, T_{f(x)}\mathbb{R}^n)$ be any linear map satisfying the differentiability condition for $f$ at $x$, with coordinate functionals $\tilde{L}^1(x), \dots, \tilde{L}^n(x)$. Applying the [[Proof of the Coordinatewise Characterization of Differentiability in R^n|coordinatewise characterization of differentiability]] and the uniqueness established in the [[Proof of Partial Derivative Representation of the Differential of a Real-Valued Function|partial derivative representation of the differential of a real-valued function]] to each $f^j$ forces $\tilde{L}^j(x)h = \sum_{i=1}^m \partial_i f^j(x)\,h^i = L^j(x)h$ for all $j \in \{1, \dots, n\}$ and $h \in T_x\mathbb{R}^m$. Hence, for every $h \in T_x\mathbb{R}^m$:
$$
\begin{gather}
\tilde{L}(x)h = \sum_{j=1}^n \bigl(\tilde{L}^j(x)h\bigr)\tilde{e}_j = \sum_{j=1}^n \bigl(L^j(x)h\bigr)\tilde{e}_j = L(x)h. \tag{2}
\end{gather}
$$
By [[Chapter 4 - Functions and Cardinality|function equality]], step 2 gives $\tilde{L}(x) = L(x)$, so the differential $df(x) := L(x) \in \mathcal{L}(T_x\mathbb{R}^m, T_{f(x)}\mathbb{R}^n)$ is uniquely determined.

---
# Proposition 3
Let $k \in \{1, \dots, m\}$ be arbitrary and evaluate $df(x) = L(x)$ on the standard basis vector $e_k \in T_x\mathbb{R}^m$, whose coordinates satisfy $(e_k)^i = \delta^i_k$. By step 1, the $j$-th coordinate of $df(x)e_k$ is $(df(x))^j(e_k) = \partial_k f^j(x)$ for each $j \in \{1, \dots, n\}$, whence:
$$
\begin{gather}
df(x)e_k = \sum_{j=1}^n \partial_k f^j(x)\,\tilde{e}_j \qquad \text{for every } k \in \{1, \dots, m\}. \tag{3}
\end{gather}
$$
By the [[Chapter 3 - Matrices|Matrix of a Linear Map]] and Part 2 of the [[Proof of the Coordinatewise Characterization of Linearity in Arbitrary Bases|coordinatewise characterization of linearity in arbitrary bases]], step 3 identifies the entry in row $j$ and column $k$ of the $n$-by-$m$ matrix $\mathcal{M}\bigl(df(x), (e_1, \dots, e_m), (\tilde{e}_1, \dots, \tilde{e}_n)\bigr) \in \mathbb{R}^{n, m}$ as $\partial_k f^j(x)$, which coincides entrywise with the Jacobi matrix $J_f(x)$:
$$
\begin{gather}
\mathcal{M}\bigl(df(x), (e_1, \dots, e_m), (\tilde{e}_1, \dots, \tilde{e}_n)\bigr) = J_f(x) \in \mathbb{R}^{n, m}. \tag{4}
\end{gather}
$$

For an arbitrary displacement $h = h^i e_i \in T_x\mathbb{R}^m$, substituting step 1 into $df(x)h = \sum_{j=1}^n \bigl((df(x))^j h\bigr)\tilde{e}_j$ produces:
$$
\begin{gather}
df(x)h = \sum_{j=1}^n \left(\sum_{i=1}^m \partial_i f^j(x)\,h^i\right)\tilde{e}_j = \bigl(\partial_i f^j(x)\,h^i\bigr)\tilde{e}_j. \tag{5}
\end{gather}
$$
Finally, applying the [[Proof of Action of a Linear Map via Matrix Multiplication|action of a linear map via matrix multiplication]] (in [[Chapter 4 - Invertibility and Isomorphisms|Invertibility and Isomorphisms]]) together with step 4 to the coordinate column $\mathcal{M}(h) = (h^1, \dots, h^m)^{\mathrm{t}} \in \mathbb{R}^{m, 1}$ yields:
$$
\begin{gather}
\mathcal{M}\bigl(df(x)h\bigr) = \mathcal{M}\bigl(df(x), (e_1, \dots, e_m), (\tilde{e}_1, \dots, \tilde{e}_n)\bigr)\mathcal{M}(h) = J_f(x)\mathcal{M}(h) = \begin{pmatrix} \dfrac{\partial f^1}{\partial x^1}(x) & \cdots & \dfrac{\partial f^1}{\partial x^m}(x) \\[2.5mm] \vdots & \ddots & \vdots \\[2mm] \dfrac{\partial f^n}{\partial x^1}(x) & \cdots & \dfrac{\partial f^n}{\partial x^m}(x) \end{pmatrix} \begin{pmatrix} h^1 \\ \vdots \\ h^m \end{pmatrix}. \tag{6}
\end{gather}
$$
Steps 4–6 establish the required coordinate and matrix representations of $df(x)$.
$$\textbf{Q.E.D.}$$
