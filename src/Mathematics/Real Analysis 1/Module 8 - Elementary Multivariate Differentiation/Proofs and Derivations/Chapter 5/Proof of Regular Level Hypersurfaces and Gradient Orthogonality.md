---
dg-publish: true
---
Let $m, p \in \mathbb{N}$ with $m \ge 2$ and $p \ge 1$, let $G \subseteq \mathbb{R}^m$ be an open set, let $F \in C^p(G, \mathbb{R})$, let $c \in \mathbb{R}$, and let $x_0 = (x_0^1, \dots, x_0^m) \in S_c := \{x \in G \mid F(x) = c\}$ satisfy $\nabla F(x_0) \neq 0$. Equip $\mathbb{R}^m$, $\mathbb{R}^{m-1}$, and $T_{x_0}\mathbb{R}^m \cong \mathbb{R}^m$ with their [[Chapter 1 - The Linear Structure on R^m|standard bases and standard Euclidean inner products and norms]] $\|\cdot\|_2$ on [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|Euclidean space]]. Because $G$ is open in $\mathbb{R}^m$ and $F \in C^p(G, \mathbb{R}) \subseteq C^1(G, \mathbb{R})$, [[Proof of Continuous Partial Derivatives Imply Differentiability|continuous partial derivatives imply differentiability]], so $F$ is differentiable everywhere on $G$, and the [[Proof of Cartesian Representation and Extremal Ascent Property of the Gradient|Cartesian representation of the gradient]] from [[Chapter 3 - The Basic Laws of Multivariate Differentiation|the basic laws of multivariate differentiation]] identifies $\nabla F(x_0) = \bigl(\frac{\partial F}{\partial x^1}(x_0), \dots, \frac{\partial F}{\partial x^m}(x_0)\bigr) \neq 0$, so at least one index $k \in \{1, \dots, m\}$ satisfies $\frac{\partial F}{\partial x^k}(x_0) \neq 0$.

---
# Part 1
Fix an index $k \in \{1, \dots, m\}$ satisfying $\frac{\partial F}{\partial x^k}(x_0) \neq 0$. For every $x = (x^1, \dots, x^m) \in \mathbb{R}^m$, write $\hat{x} := (x^1, \dots, x^{k-1}, x^{k+1}, \dots, x^m) \in \mathbb{R}^{m-1}$, and set $\hat{x}_0 := (x_0^1, \dots, x_0^{k-1}, x_0^{k+1}, \dots, x_0^m) \in \mathbb{R}^{m-1}$. Define the coordinate-permutation map $\sigma : \mathbb{R}^{m-1} \times \mathbb{R} \to \mathbb{R}^m$ by inserting the final scalar variable into the $k$-th coordinate slot:
$$
\begin{gather}
\sigma(u, y) := (u^1, \dots, u^{k-1}, y, u^k, \dots, u^{m-1}) \qquad \bigl(u = (u^1, \dots, u^{m-1}) \in \mathbb{R}^{m-1},\; y \in \mathbb{R}\bigr), \tag{1}
\end{gather}
$$
taking $\sigma(u, y) = (y, u^1, \dots, u^{m-1})$ when $k = 1$ and $\sigma(u, y) = (u^1, \dots, u^{m-1}, y)$ when $k = m$. Because $\sigma$ is a bijection permuting the $m$ standard coordinates, it preserves Euclidean distances and is continuous with continuous inverse $\sigma^{-1}(x) = (\hat{x}, x^k)$. Consequently, $\widetilde{U} := \sigma^{-1}(G) \subseteq \mathbb{R}^{m-1} \times \mathbb{R}$ is [[Proof of the Topological Open-Preimage Characterization of Continuity|open in $\mathbb{R}^m$]] and contains $(\hat{x}_0, x_0^k)$.

Define $\widetilde{F} : \widetilde{U} \to \mathbb{R}$ by $\widetilde{F}(u, y) := F\bigl(\sigma(u, y)\bigr) - c$ for all $(u, y) \in \widetilde{U}$. Because $\sigma$ simply reorders the coordinates of $x = \sigma(u, y)$ and subtracting the constant $c$ does not alter partial derivatives, for every $(u, y) \in \widetilde{U}$ with $x = \sigma(u, y)$:
$$
\begin{gather}
\frac{\partial \widetilde{F}}{\partial y}(u, y) = \frac{\partial F}{\partial x^k}(x), \qquad \frac{\partial \widetilde{F}}{\partial u^{\hat{i}}}(u, y) = \frac{\partial F}{\partial x^i}(x) \quad \bigl(i \in \{1, \dots, m\} \setminus \{k\}\bigr), \tag{2}
\end{gather}
$$
where $\hat{i} := i$ for $1 \le i < k$ and $\hat{i} := i - 1$ for $k < i \le m$. Iterating step 2 inductively to partial derivatives of order at most $p$ and applying the [[Proof of the Local Properties of Continuous Mappings in R^m|local properties of continuous mappings]] with the continuous map $\sigma$ places $\widetilde{F} \in C^p(\widetilde{U}, \mathbb{R})$. Furthermore, $\widetilde{F}(\hat{x}_0, x_0^k) = F(x_0) - c = 0$ because $x_0 \in S_c$, and step 2 yields $\frac{\partial \widetilde{F}}{\partial y}(\hat{x}_0, x_0^k) = \frac{\partial F}{\partial x^k}(x_0) \neq 0$.

Applying the [[Proof of the Scalar Multivariate Implicit Function Theorem|scalar multivariate implicit function theorem]] (with $m - 1 \in \mathbb{N}$ independent variables) to $\widetilde{F}$ at $(\hat{x}_0, x_0^k) \in \widetilde{U}$ produces an open $(m - 1)$-dimensional box $I_{\hat{k}}^{m-1} \subset \mathbb{R}^{m-1}$ containing $\hat{x}_0$ and an open interval $I_k^1 = (x_0^k - \beta, x_0^k + \beta) \subset \mathbb{R}$ ($\beta > 0$) with $I_{\hat{k}}^{m-1} \times I_k^1 \subseteq \widetilde{U}$, together with a unique mapping $f : I_{\hat{k}}^{m-1} \to I_k^1$ in $C^p(I_{\hat{k}}^{m-1}, \mathbb{R})$ such that:
- The permuted open product box $I := \sigma(I_{\hat{k}}^{m-1} \times I_k^1) = \{x \in \mathbb{R}^m \mid \hat{x} \in I_{\hat{k}}^{m-1},\; x^k \in I_k^1\} \subseteq G$ contains $x_0$;
- For every $x \in I$, $(\hat{x}, x^k) \in I_{\hat{k}}^{m-1} \times I_k^1$, whence
  $$
  \begin{gather}
  F(x) = c \iff \widetilde{F}(\hat{x}, x^k) = 0 \iff x^k = f(\hat{x}) = f(x^1, \dots, x^{k-1}, x^{k+1}, \dots, x^m); \tag{3}
  \end{gather}
  $$
- In particular, $f(\hat{x}_0) = x_0^k$, and combining step 2 with the implicit partial-derivative formula gives, for every $i \in \{1, \dots, m\} \setminus \{k\}$:
  $$
  \begin{gather}
  \frac{\partial f}{\partial u^{\hat{i}}}(\hat{x}_0) = -\left[\frac{\partial \widetilde{F}}{\partial y}(\hat{x}_0, x_0^k)\right]^{-1}\frac{\partial \widetilde{F}}{\partial u^{\hat{i}}}(\hat{x}_0, x_0^k) = -\frac{\partial_i F(x_0)}{\partial_k F(x_0)}. \tag{4}
  \end{gather}
  $$

---
# Part 2
Because $f \in C^p(I_{\hat{k}}^{m-1}, \mathbb{R}) \subseteq C^1(I_{\hat{k}}^{m-1}, \mathbb{R})$ on the open box $I_{\hat{k}}^{m-1}$, [[Proof of Continuous Partial Derivatives Imply Differentiability|continuous partial derivatives imply differentiability]], so $f$ is differentiable at $\hat{x}_0$. By the [[Chapter 4 - The Basic Facts of Multivariate Differentiation|definition of graph, tangent hyperplane, normal vector, and Laplacian operator]] and the [[Proof of Equivalence of Differentiability and Tangent Hyperplane Existence|equivalence of differentiability and tangent hyperplane existence]], the unique $(m - 1)$-dimensional affine tangent hyperplane to the graph $\Gamma_f \subset \mathbb{R}^{m-1} \times \mathbb{R}$ at $(\hat{x}_0, f(\hat{x}_0)) = (\hat{x}_0, x_0^k)$ is given by $y = x_0^k + \sum_{i \neq k} \frac{\partial f}{\partial u^{\hat{i}}}(\hat{x}_0)\,(u^{\hat{i}} - x_0^i)$. Under the isometric coordinate permutation $\sigma$ of step 1, $\sigma(\Gamma_f) = S_c \cap I$ by step 3, and the affine tangent hyperplane $\Pi_{x_0} \subset \mathbb{R}^m$ to the local graph $S_c \cap I$ at $x_0 = \sigma(\hat{x}_0, x_0^k)$ consists of all points $x \in \mathbb{R}^m$ satisfying:
$$
\begin{gather}
x^k - x_0^k = \sum_{i \neq k} \frac{\partial f}{\partial u^{\hat{i}}}(\hat{x}_0)\,(x^i - x_0^i). \tag{5}
\end{gather}
$$
Substituting step 4 into step 5 and multiplying both sides by $\frac{\partial F}{\partial x^k}(x_0) \neq 0$ produces:
$$
\begin{gather}
\frac{\partial F}{\partial x^k}(x_0)\,(x^k - x_0^k) = -\sum_{i \neq k} \frac{\partial F}{\partial x^i}(x_0)\,(x^i - x_0^i) \iff \sum_{i=1}^m \frac{\partial F}{\partial x^i}(x_0)\,(x^i - x_0^i) = 0. \tag{6}
\end{gather}
$$
Because $x_0 \in G = \operatorname{int}(G)$ and $F$ is differentiable at $x_0$, the [[Proof of Partial Derivative Representation of the Differential of a Real-Valued Function|partial derivative representation of the differential]] and the [[Proof of Cartesian Representation and Extremal Ascent Property of the Gradient|Cartesian representation of the gradient]] identify the symmetric sum in step 6 with both the differential and the Euclidean inner product with the gradient:
$$
\begin{gather}
\sum_{i=1}^m \frac{\partial F}{\partial x^i}(x_0)\,(x^i - x_0^i) = dF(x_0)(x - x_0) = \bigl\langle \nabla F(x_0),\, x - x_0 \bigr\rangle = 0. \tag{7}
\end{gather}
$$
Step 7 establishes the coordinate-symmetric equation of $\Pi_{x_0}$.

---
# Part 3
Let $v \in \Pi_{x_0} - x_0$ be an arbitrary vector in the [[Proof of Kinematic Characterization of the Tangent Hyperplane to a Graph|linear tangent subspace parallel to $\Pi_{x_0}$]]. Then $v = x - x_0$ for some $x \in \Pi_{x_0}$, so step 7 gives $\langle \nabla F(x_0), v \rangle = \langle \nabla F(x_0), x - x_0 \rangle = 0$. Therefore $\nabla F(x_0)$ is orthogonal to $\Pi_{x_0} - x_0$ in $T_{x_0}\mathbb{R}^m \cong \mathbb{R}^m$.

Now let $\delta > 0$ and let $\gamma : (-\delta, \delta) \to S_c \subseteq G$ be any curve differentiable at $0$ with $\gamma(0) = x_0$. Because $\gamma(t) \in S_c = \{x \in G \mid F(x) = c\}$ for all $t \in (-\delta, \delta)$, the composite scalar function $F \circ \gamma : (-\delta, \delta) \to \mathbb{R}$ is constant on $(-\delta, \delta)$: $(F \circ \gamma)(t) = c$ for all $t \in (-\delta, \delta)$. By the [[Proof of Differential Criteria for Interval Monotonicity|differential criteria for interval monotonicity]], $(F \circ \gamma)'(0) = 0$. Because $0 \in \operatorname{int}\bigl((-\delta, \delta)\bigr)$, $x_0 = \gamma(0) \in \operatorname{int}(G)$, $F$ is differentiable at $x_0$, and $\gamma$ is differentiable at $0$, the [[Proof of Differential Representation, Trajectory Invariance, and Directional Linearity of the Vector Derivative|differential representation of the vector derivative]] together with the [[Chapter 3 - The Basic Laws of Multivariate Differentiation|definition of the gradient of a differentiable function at a point]] yields:
$$
\begin{gather}
0 = (F \circ \gamma)'(0) = dF(x_0)\gamma'(0) = \bigl\langle \nabla F(x_0),\, \gamma'(0) \bigr\rangle. \tag{8}
\end{gather}
$$
Step 8 proves that $\nabla F(x_0)$ is orthogonal to $\gamma'(0)$ in $T_{x_0}\mathbb{R}^m \cong \mathbb{R}^m$.
$$\textbf{Q.E.D.}$$
