---
dg-publish: true
---
Let $m, n \in \mathbb{N}$, let $E \subseteq \mathbb{R}^m$ be a non-empty subset, let $x \in E \cap E'$ be a limit point of $E$, and let $f = (f^1, \dots, f^n) : E \to \mathbb{R}^n$ be a mapping with scalar coordinate functions $f^j : E \to \mathbb{R}$ ($j \in \{1, \dots, n\}$) relative to the [[Chapter 1 - The Linear Structure on R^m|standard basis]] $\{\tilde{e}_1, \dots, \tilde{e}_n\}$ of $\mathbb{R}^n$. Equip $\mathbb{R}^m$ and $\mathbb{R}^n$ with their [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|standard Euclidean]] [[Chapter 1 - The Linear Structure on R^m|norms]] $\|\cdot\|_2$.

Because $x \in E'$ is a limit point of $E$, every deleted ball $\mathring{B}(x; \delta)$ ($\delta > 0$) intersects $E$. Under the displacement translation $h = y - x$, the Euclidean identity $\|h\|_2 = d(x + h, x)$ ensures that $(E - x) \cap \mathring{B}(0; \delta)$ is non-empty for every $\delta > 0$, where $E - x := \{h \in \mathbb{R}^m \mid x + h \in E\}$; moreover, for any $\delta_1, \delta_2 > 0$, setting $\delta_3 := \min(\delta_1, \delta_2) > 0$ gives $(E - x) \cap \mathring{B}(0; \delta_3) \subseteq \bigl((E - x) \cap \mathring{B}(0; \delta_1)\bigr) \cap \bigl((E - x) \cap \mathring{B}(0; \delta_2)\bigr)$. Thus $\mathcal{B}_{E - x}(0) := \{(E - x) \cap \mathring{B}(0; \delta) \mid \delta > 0\}$ is a well-defined [[Chapter 2 - Limits and Continuity of Functions of Several Variables|filter base]] in $E - x$. Because $h \neq 0$ (so $\|h\|_2 > 0$) on every $B \in \mathcal{B}_{E - x}(0)$, the condition $\alpha(x; h) = o(\|h\|_2)$ as $h \to 0$ with $x + h \in E$ coincides with $\alpha(x; h) = o(h)$ over $\mathcal{B}_{E - x}(0)$ under Part 3 of [[Chapter 1 - The Linear Structure on R^m|Landau Asymptotic Comparison (o and O) for Vector-Valued Mappings over a Filter Base]].

By the [[Proof of the Unique Representation Criterion for a Basis|unique representation criterion for a basis]], every vector in $\mathbb{R}^n$ admits a unique coordinate expansion in $\{\tilde{e}_1, \dots, \tilde{e}_n\}$, and [[Chapter 1 - Scalar Fields and Coordinate Spaces|coordinatewise vector operations]] on $\mathbb{R}^n$ give:
$$
\begin{gather}
f(x + h) - f(x) = \sum_{j=1}^n \bigl(f^j(x + h) - f^j(x)\bigr)\tilde{e}_j \qquad \text{for all } h \in E - x. \tag{1}
\end{gather}
$$

---
# Proposition 1
Let $L(x) \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}^n)$ be an arbitrary [[Chapter 1 - Vector Space of Linear Maps|linear transformation]], and let $L^1(x), \dots, L^n(x) : \mathbb{R}^m \to \mathbb{R}$ denote its unique coordinate functions relative to $\{\tilde{e}_1, \dots, \tilde{e}_n\}$, so that
$$
\begin{gather}
L(x)h = \sum_{j=1}^n \bigl(L^j(x)h\bigr)\tilde{e}_j \qquad \text{for all } h \in \mathbb{R}^m. \tag{2}
\end{gather}
$$
By Part 1 of the [[Proof of the Coordinatewise Characterization of Linearity in Arbitrary Bases|coordinatewise characterization of linearity in arbitrary bases]] (applied to the standard bases of $\mathbb{R}^m$ and $\mathbb{R}^n$), $L^j(x) \in \mathcal{L}(\mathbb{R}^m, \mathbb{R})$ is a linear functional for every $j \in \{1, \dots, n\}$.

For any mapping $\alpha(x; \cdot) : E - x \to \mathbb{R}^n$ with unique coordinate expansion $\alpha(x; h) = \sum_{j=1}^n \alpha^j(x; h)\tilde{e}_j$, combining step 1, step 2, and the [[Proof of the Unique Representation Criterion for a Basis|unique representation criterion for a basis]] yields that the vector equation
$$
\begin{gather}
f(x + h) - f(x) = L(x)h + \alpha(x; h) \qquad \text{for all } h \in E - x \tag{3}
\end{gather}
$$
holds if and only if the scalar coordinate equations
$$
\begin{gather}
f^j(x + h) - f^j(x) = L^j(x)h + \alpha^j(x; h) \qquad \text{for all } h \in E - x \tag{4}
\end{gather}
$$
hold simultaneously for every $j \in \{1, \dots, n\}$.

Now apply Part 1 of the [[Proof of the Coordinatewise Characterization of Vector Landau Asymptotics|coordinatewise characterization of vector Landau asymptotics]] to the set $X := E - x$, the filter base $\mathcal{B} := \mathcal{B}_{E - x}(0)$, the remainder mapping $\alpha(x; \cdot) : E - x \to \mathbb{R}^n$, and the displacement mapping $g : E - x \to \mathbb{R}^m$ defined by $g(h) := h$. Because $\|g(h)\|_2 = \|h\|_2$, Part 1 of the [[Proof of the Coordinatewise Characterization of Vector Landau Asymptotics|coordinatewise characterization of vector Landau asymptotics]] (together with Part 3 of [[Chapter 1 - The Linear Structure on R^m|Landau Asymptotic Comparison (o and O) for Vector-Valued Mappings over a Filter Base]]) yields:
$$
\begin{gather}
\alpha(x; h) = o(\|h\|_2) \text{ over } \mathcal{B}_{E - x}(0) \iff \alpha^j(x; h) = o(\|h\|_2) \text{ over } \mathcal{B}_{E - x}(0) \text{ for every } j \in \{1, \dots, n\}. \tag{5}
\end{gather}
$$
Equivalently, a linear transformation $L(x) \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}^n)$ fulfills step 3 with $\alpha(x; h) = o(\|h\|_2)$ over $\mathcal{B}_{E - x}(0)$ if and only if every coordinate functional $L^j(x) \in \mathcal{L}(\mathbb{R}^m, \mathbb{R})$ fulfills step 4 with $\alpha^j(x; h) = o(\|h\|_2)$ over $\mathcal{B}_{E - x}(0)$, proving the second assertion.

---
# Proposition 2
### Forward Direction
Suppose that $f$ is differentiable at $x$. By definition, there exists a linear transformation $L(x) \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}^n)$ satisfying step 3 with $\alpha(x; h) = o(\|h\|_2)$ over $\mathcal{B}_{E - x}(0)$. By Proposition 2, each coordinate functional $L^j(x)$ ($j \in \{1, \dots, n\}$) belongs to $\mathcal{L}(\mathbb{R}^m, \mathbb{R})$ and satisfies step 4 with $\alpha^j(x; h) = o(\|h\|_2)$ over $\mathcal{B}_{E - x}(0)$. Therefore, every coordinate function $f^j : E \to \mathbb{R}$ ($j \in \{1, \dots, n\}$) is differentiable at $x$.

### Backward Direction
Suppose conversely that every coordinate function $f^j : E \to \mathbb{R}$ ($j \in \{1, \dots, n\}$) is differentiable at $x$. Then for each $j \in \{1, \dots, n\}$ there exist a linear functional $L^j(x) \in \mathcal{L}(\mathbb{R}^m, \mathbb{R})$ and a remainder $\alpha^j(x; \cdot) : E - x \to \mathbb{R}$ satisfying step 4 with $\alpha^j(x; h) = o(\|h\|_2)$ over $\mathcal{B}_{E - x}(0)$. Define $L(x) : \mathbb{R}^m \to \mathbb{R}^n$ and $\alpha(x; \cdot) : E - x \to \mathbb{R}^n$ by:
$$
\begin{gather}
L(x)h := \sum_{j=1}^n \bigl(L^j(x)h\bigr)\tilde{e}_j \qquad (h \in \mathbb{R}^m), \qquad \alpha(x; h) := \sum_{j=1}^n \alpha^j(x; h)\tilde{e}_j \qquad (h \in E - x). \tag{6}
\end{gather}
$$
Because $L^j(x) \in \mathcal{L}(\mathbb{R}^m, \mathbb{R})$ for every $j \in \{1, \dots, n\}$, Part 1 of the [[Proof of the Coordinatewise Characterization of Linearity in Arbitrary Bases|coordinatewise characterization of linearity in arbitrary bases]] ensures that $L(x) \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}^n)$ with coordinate functions $L^1(x), \dots, L^n(x)$. By Proposition 2 (specifically steps 3–5), step 6 satisfies $f(x + h) - f(x) = L(x)h + \alpha(x; h)$ for all $h \in E - x$ with $\alpha(x; h) = o(\|h\|_2)$ over $\mathcal{B}_{E - x}(0)$. Hence $f$ is differentiable at $x$, establishing the first assertion.
$$\textbf{Q.E.D.}$$
