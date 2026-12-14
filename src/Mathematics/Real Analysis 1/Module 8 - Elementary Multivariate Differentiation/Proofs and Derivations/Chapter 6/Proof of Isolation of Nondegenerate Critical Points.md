---
dg-publish: true
---
Let $m \in \mathbb{N}$, let $G \subseteq \mathbb{R}^m$ be an open set, let $f \in C^2(G, \mathbb{R})$, and let $x_0 \in G$ be a [[Chapter 4 - The Basic Facts of Multivariate Differentiation|nondegenerate critical point]] of $f$, so that $\nabla f(x_0) = 0$ and $\det H_f(x_0) \neq 0$. Equip $\mathbb{R}^m$ with its [[Chapter 1 - The Linear Structure on R^m|standard basis]] $\{e_1, \dots, e_m\}$, [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|Euclidean inner product $\langle \cdot, \cdot \rangle$, and Euclidean norm $\|\cdot\|_2$]].

---
# Part 1
Define the [[Chapter 3 - The Basic Laws of Multivariate Differentiation|gradient]] mapping $F : G \to \mathbb{R}^m$ via [[Proof of Cartesian Representation and Extremal Ascent Property of the Gradient|Part 1 of the Cartesian representation of the gradient]] by:
$$
\begin{gather}
F(x) := \nabla f(x) = \left(\frac{\partial f}{\partial x^1}(x), \dots, \frac{\partial f}{\partial x^m}(x)\right) \qquad \text{for all } x \in G. \tag{1}
\end{gather}
$$
Because $f \in C^2(G, \mathbb{R})$, every component $F^i = \partial_i f$ ($i \in \{1, \dots, m\}$) belongs to $C^1(G, \mathbb{R})$ (by [[Chapter 4 - The Basic Facts of Multivariate Differentiation|Higher-Order Partial Derivatives and Smoothness Classes $C^k(G, \mathbb{R})$]]), whence $F \in C^1(G, \mathbb{R}^m)$. Furthermore, $F(x_0) = \nabla f(x_0) = 0$.

Compute the [[Chapter 2 - The Differential of a Function of Several Variables|Jacobi matrix]] $J_F(x_0) \in \mathbb{R}^{m, m}$: for every $i, j \in \{1, \dots, m\}$, its $(i, j)$-entry is $\frac{\partial F^i}{\partial x^j}(x_0) = \partial_{ji} f(x_0)$. When $i = j$, $\partial_{ii} f(x_0) = \bigl(H_f(x_0)\bigr)_{i, i}$ identically; when $i \neq j$, because $f \in C^2(G, \mathbb{R})$ on the open set $G$, [[Proof of Clairaut's Theorem on Mixed Partial Derivatives|Clairaut's theorem on mixed partial derivatives]] guarantees $\partial_{ji} f(x_0) = \partial_{ij} f(x_0) = \bigl(H_f(x_0)\bigr)_{i, j}$. Hence:
$$
\begin{gather}
J_F(x_0) = H_f(x_0), \qquad \det J_F(x_0) = \det H_f(x_0) \neq 0. \tag{2}
\end{gather}
$$
Applying [[Proof of the Inverse Function Theorem in R^m|the Inverse Function Theorem in $\mathbb{R}^m$]] (with smoothness order $p = 1$) to $F \in C^1(G, \mathbb{R}^m)$ at $x_0 \in G$ via step 2 yields an open neighborhood $U \subseteq G$ of $x_0$ and an open neighborhood $V \subseteq \mathbb{R}^m$ of $0 = F(x_0)$ such that $F|_U : U \to V$ is a $C^1$-diffeomorphism, and in particular a bijection onto $V$.

For any point $x \in U \setminus \{x_0\}$, injectivity of $F|_U$ combined with $F(x_0) = 0$ and step 1 forces:
$$
\begin{gather}
\nabla f(x) = F(x) \neq F(x_0) = 0 \qquad \text{for all } x \in U \setminus \{x_0\}. \tag{3}
\end{gather}
$$
Because $f \in C^2(G, \mathbb{R}) \subseteq C^1(G, \mathbb{R})$ on the open set $G$, [[Proof of Continuous Partial Derivatives Imply Differentiability|continuous partial derivatives imply differentiability]], ensuring that $f$ is differentiable at every $x \in U$; by [[Proof of Cartesian Representation and Extremal Ascent Property of the Gradient|step 1 of the Cartesian representation of the gradient]], $df(x)v = \langle \nabla f(x), v \rangle$ for all $v \in T_x\mathbb{R}^m$, so evaluating at $v = \nabla f(x)$ gives $df(x)\bigl(\nabla f(x)\bigr) = \|\nabla f(x)\|_2^2 > 0$ by step 3, forcing $df(x) \neq 0$ for all $x \in U \setminus \{x_0\}$ as well. Thus $x_0$ is the unique critical point of $f$ in $U$.

---
# Part 2
Assume now that $f \in C^p(G, \mathbb{R})$ with $p \in \mathbb{N} \cup \{\infty\}$ and $p \ge 3$. Applying [[Proof of Morse's Lemma|Morse's Lemma]] at the nondegenerate critical point $x_0 \in G$ produces an open neighborhood $V \subseteq \mathbb{R}^m$ of $0$, an open neighborhood $U \subseteq G$ of $x_0$, and a $C^{p-2}$-diffeomorphism $g : V \to U$ ($p - 2 \ge 1$) satisfying $g(0) = x_0$ such that:
$$
\begin{gather}
(f \circ g)(y) = f(x_0) - \sum_{i=1}^k (y^i)^2 + \sum_{i=k+1}^m (y^i)^2 \qquad \text{for all } y = (y^1, \dots, y^m) \in V, \tag{4}
\end{gather}
$$
where $k := n_- \in \{0, 1, \dots, m\}$ is the Morse index of $f$ at $x_0$.

Fix an arbitrary point $x \in U \setminus \{x_0\}$, and set $y := g^{-1}(x) \in V$. Because $g : V \to U$ is bijective and $g(0) = x_0$, the condition $x \neq x_0$ forces $y \neq 0$. Because $g \in C^{p-2}(V, \mathbb{R}^m) \subseteq C^1(V, \mathbb{R}^m)$ and $f \in C^p(G, \mathbb{R}) \subseteq C^1(G, \mathbb{R})$ on open sets, [[Proof of Continuous Partial Derivatives Imply Differentiability|continuous partial derivatives imply differentiability]], ensuring that $g$ is differentiable at $y \in \operatorname{int}(V)$ and $f$ is differentiable at $x = g(y) \in \operatorname{int}(U)$. By [[Proof of the Derivative of an Inverse Mapping Between Euclidean Spaces|the derivative of an inverse mapping between Euclidean spaces]], the differential $dg(y) : T_y\mathbb{R}^m \to T_x\mathbb{R}^m$ is an invertible linear map. Applying [[Proof of the Jacobi Matrix, Componentwise, and Differential-Invariance Chain Rule|Part 1 of the differential-invariance chain rule]] (or [[Proof of the Chain Rule for Mappings Between Euclidean Spaces|the chain rule for mappings between Euclidean spaces]]) to $f \circ g$ at $y \in V$ yields:
$$
\begin{gather}
d(f \circ g)(y) = df(x) \circ dg(y). \tag{5}
\end{gather}
$$
Differentiating step 4 partially with respect to each $y^i$ ($i \in \{1, \dots, m\}$) and invoking [[Proof of Cartesian Representation and Extremal Ascent Property of the Gradient|Part 1 of the Cartesian representation of the gradient]] gives:
$$
\begin{gather}
\nabla(f \circ g)(y) = 2\bigl(-y^1, \dots, -y^k,\, y^{k+1}, \dots, y^m\bigr) \neq 0, \tag{6}
\end{gather}
$$
since $y \neq 0$. Evaluating $d(f \circ g)(y)$ on $v := \nabla(f \circ g)(y)$ via [[Proof of Cartesian Representation and Extremal Ascent Property of the Gradient|step 1 of the Cartesian representation of the gradient]] and step 6 gives $d(f \circ g)(y)v = 4\|y\|_2^2 > 0$, so $d(f \circ g)(y) \neq 0$. Composing step 5 on the right with $[dg(y)]^{-1}$ yields $df(x) = d(f \circ g)(y) \circ [dg(y)]^{-1} \neq 0$ (if $df(x)$ were $0$, step 5 would force $d(f \circ g)(y) = 0$), and hence $\nabla f(x) \neq 0$ for every $x \in U \setminus \{x_0\}$.
$$\textbf{Q.E.D.}$$
