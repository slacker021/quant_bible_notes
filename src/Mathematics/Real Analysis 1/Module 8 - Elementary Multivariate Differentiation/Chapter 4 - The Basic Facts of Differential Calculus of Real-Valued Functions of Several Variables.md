---
dg-publish: true
---
# The Multivariate Mean-Value Theorem and $C^1$ Differentiability
In single-variable calculus, Lagrange's finite-increment theorem converts infinitesimal derivative bounds into finite increment estimates, characterizing constant functions and grounding Taylor's theorem ([[Chapter 3 - The Basic Theorems of Differential Calculus|Module 5, Chapter 3]]). Extending these global consequences to real-valued functions on $\mathbb{R}^m$ begins by restricting a multivariate function along a line segment connecting two points and invoking the Chain Rule of [[Chapter 3 - The Basic Laws of Differentiation]].

### The Multivariate Mean-Value Theorem
When a closed line segment $[x, x + h]$ lies within the domain $E \subseteq \mathbb{R}^m$ of a real-valued function $f : E \to \mathbb{R}$ and its open interior $(x, x + h)$ lies inside $\operatorname{int}(E)$, the one-dimensional composition $t \mapsto f(x + th)$ inherits continuity on $[0, 1]$ and differentiability on $(0, 1)$, yielding a multivariate exact mean-value identity.

$$
\begin{align}
& \textbf{Theorem: The Multivariate Mean-Value Theorem} \\[5mm]
& \quad \text{Let } m \in \mathbb{N}, \text{ let } E \subseteq \mathbb{R}^m \text{ be a non-empty subset (in particular, an open set or domain } G \subseteq \mathbb{R}^m\text{),} \\[2mm]
& \quad \text{let } x \in E, \text{ and let } h = (h^1, \dots, h^m) \in \mathbb{R}^m \setminus \{0\} \text{ be a non-zero displacement such that the closed} \\[2mm]
& \quad \text{line segment } [x, x + h] := \{x + t h \mid t \in [0, 1]\} \text{ satisfies } [x, x + h] \subseteq E \text{ and its open interior segment} \\[2mm]
& \quad (x, x + h) := \{x + t h \mid t \in (0, 1)\} \text{ satisfies } (x, x + h) \subseteq \operatorname{int}(E). \\[3.5mm]
& \quad \text{Suppose that the real-valued function } f : E \to \mathbb{R} \text{ is continuous at every point of } [x, x + h] \\[2mm]
& \quad \text{and differentiable at every point of } (x, x + h). \text{ Then there exists a scalar } \theta \in (0, 1) \\[2mm]
& \quad \text{(equivalently, an intermediate point } \xi := x + \theta h \in (x, x + h)\text{) such that:} \\[3.5mm]
& \qquad \qquad f(x + h) - f(x) = df(\xi)h = f'(\xi)h = \sum_{i=1}^m \frac{\partial f}{\partial x^i}(x + \theta h)\,h^i = \partial_i f(x + \theta h)\,h^i. \\[3.5mm]
& \quad \text{(When } h = 0 \text{ and } f \text{ is differentiable at } x \in \operatorname{int}(E)\text{, the equality } f(x + h) - f(x) = df(x + \theta h)h \\[2mm]
& \quad \text{holds trivially as } 0 = 0 \text{ for every } \theta \in (0, 1)\text{, even though } (x, x) = \emptyset\text{.)}
\end{align}
$$
(see [[Proof of the Multivariate Mean-Value Theorem]])

>[!danger]+ Intuition: Slicing Along a Line Segment to Apply Lagrange's Theorem
>Although $\mathbb{R}^m$ carries no linear order, the straight line segment $[x, x + h]$ joining $x$ to $x + h$ is parameterized by a single scalar $t \in [0, 1]$. Viewing $F(t) := f(x + t h)$ as an elevation profile along that straight walk reduces the total change $f(x + h) - f(x) = F(1) - F(0)$ to a one-dimensional finite increment. By [[Proof of Differential Representation, Trajectory Invariance, and Directional Linearity of the Vector Derivative]], the slope $F'(\theta)$ at the intermediate point $\xi = x + \theta h$ matches the directional differential $df(\xi)h$.

>[!warning]+ Warning: Non-Zero Displacement, Segment Containment, and Vector-Valued Failure
>Three hypotheses in *Theorem: The Multivariate Mean-Value Theorem* cannot be neglected:
>1. **Non-zero displacement and interiority of the open segment:** When $h = 0$, the open segment $(x, x) = \emptyset$ contains no points, so existence of $\xi \in (x, x + h)$ requires $h \neq 0$ (with $h = 0$ handled separately as $0 = 0$). Furthermore, requiring $(x, x + h) \subseteq \operatorname{int}(E)$ ensures that $df(\xi)$ is uniquely defined and every coordinate partial derivative $\partial_i f(\xi)$ exists ([[Proof of Partial Derivative Representation of the Differential of a Real-Valued Function]]), while permitting endpoints $x, x + h \in \partial E$ where only continuity is required.
>2. **Segment containment inside $E$:** Even when $x, x + h \in E$ lie in the same open domain, the straight segment $[x, x + h]$ may exit $E$ if $E$ is non-convex, invalidating the parameterization $t \mapsto f(x + th)$.
>3. **Failure for vector-valued mappings ($n \ge 2$):** Exact equality fails as soon as the codomain has dimension $n \ge 2$. For $\gamma : [0, 2\pi] \to \mathbb{R}^2$ defined by:
>   $$
>   \begin{gather}
>   \gamma(t) := (\cos t,\, \sin t) \qquad (t \in [0, 2\pi]), \tag{1}
>   \end{gather}
>   $$
>   the endpoints coincide ($\gamma(2\pi) - \gamma(0) = (0, 0)$), yet $\gamma'(\theta) = (-\sin\theta, \cos\theta) \neq (0, 0)$ at every $\theta \in (0, 2\pi)$, so no single intermediate point satisfies $\gamma(2\pi) - \gamma(0) = d\gamma(\theta)(2\pi)$. (For vector-valued maps, exact equality is replaced by norm inequalities derived in multivariable integral calculus.)

### Constancy on Domains and Coordinate-Slice Connectedness
On a single interval in $\mathbb{R}$, vanishing derivative forces a function to be constant ([[Proof of the Characterization of Constant Functions]]). In $\mathbb{R}^m$, the Multivariate Mean-Value Theorem first yields local constancy on convex open balls inside an open set; extending local constancy globally across the entire set requires *path-connectedness*, which together with openness and non-emptiness defines a *domain* in $\mathbb{R}^m$ ([[Chapter 2 - Limits and Continuity of Functions of Several Variables]]).

$$
\begin{align}
& \textbf{Corollary: Characterization of Constant Functions on Domains in } \mathbb{R}^m \\[5mm]
& \quad \text{Let } m \in \mathbb{N} \text{ and let } G \subseteq \mathbb{R}^m \text{ be a domain in } \mathbb{R}^m \text{ (meaning a non-empty, open, and path-connected} \\[2mm]
& \quad \text{subset of } \mathbb{R}^m\text{). Let } f : G \to \mathbb{R} \text{ be differentiable everywhere on } G. \text{ Then the following three} \\[2mm]
& \quad \text{statements are equivalent:} \\[3.5mm]
& \qquad \text{1. } f \text{ is constant on } G \text{ (there exists } c \in \mathbb{R} \text{ such that } f(x) = c \text{ for all } x \in G\text{).} \\[2mm]
& \qquad \text{2. } df(x) = 0 \in (T_x\mathbb{R}^m)' \text{ for every } x \in G. \\[2mm]
& \qquad \text{3. } \frac{\partial f}{\partial x^1}(x) = \cdots = \frac{\partial f}{\partial x^m}(x) = 0 \text{ for every } x \in G.
\end{align}
$$
(see [[Proof of the Multivariate Characterization of Constant Functions on Domains]])

>[!warning]+ Warning: Why Openness and Path-Connectedness Cannot Be Relaxed
>Both topological hypotheses defining a domain in *Corollary: Characterization of Constant Functions on Domains in $\mathbb{R}^m$* are essential:
>1. **Path-connectedness cannot be dropped:** On the disconnected open subset $G_1 \subset \mathbb{R}^m$ given by:
>   $$
>   \begin{gather}
>   G_1 := \{x \in \mathbb{R}^m \mid x^1 < 0\} \cup \{x \in \mathbb{R}^m \mid x^1 > 0\}, \qquad f(x) := \begin{cases} 0, & x^1 < 0, \\ 1, & x^1 > 0, \end{cases} \tag{2}
>   \end{gather}
>   $$
>   every point admits an open ball on which $f$ in step 2 is constant, so $df(x) = 0$ everywhere on $G_1$, yet $f$ assumes two distinct values across the two components.
>2. **Openness cannot be dropped arbitrarily:** On non-open subsets where $df$ is non-unique or where points fail to admit interior segments in $E$ (for instance, a disconnected discrete set of two points, or sets lacking open balls around boundary points), vanishing of a differential need not force constancy unless the set is path-connected by differentiable segments or open neighborhoods.

Whereas vanishing of *all* partial derivatives on a domain forces global constancy regardless of the domain's shape, vanishing of a *single* partial derivative $\partial_k f \equiv 0$ only guarantees constancy along connected segments parallel to the $k$-th coordinate axis. On non-convex domains, a single coordinate line may intersect the domain in multiple disconnected pieces, allowing $f$ to take different values on distinct branches even when the domain itself is path-connected.

$$
\begin{align}
& \textbf{Proposition: Coordinate-Slice Connectedness Criterion for Partial Constancy} \\[5mm]
& \quad \text{Let } m \in \mathbb{N} \text{ with } m \ge 2, \text{ let } G \subseteq \mathbb{R}^m \text{ be an open set, fix a coordinate index } k \in \{1, \dots, m\}, \\[2mm]
& \quad \text{and let } \pi_{\hat{k}} : \mathbb{R}^m \to \mathbb{R}^{m-1} \text{ denote the projection omitting the } k\text{-th coordinate:} \\[3.5mm]
& \qquad \qquad \pi_{\hat{k}}(x^1, \dots, x^m) := (x^1, \dots, x^{k-1}, x^{k+1}, \dots, x^m). \\[3.5mm]
& \quad \text{For each } u \in \pi_{\hat{k}}(G) \text{ (representing a point } x \in G \text{ with } \pi_{\hat{k}}(x) = u\text{), define the } k\text{-th coordinate slice} \\[2mm]
& \quad I_k(u) := \{t \in \mathbb{R} \mid (u^1, \dots, u^{k-1}, t, u^k, \dots, u^{m-1}) \in G\} \subseteq \mathbb{R}. \text{ Let } f : G \to \mathbb{R} \text{ satisfy } \partial_k f(x) = 0 \text{ for all } x \in G. \\[3.5mm]
& \qquad \text{1. \textit{Componentwise Slice Constancy:}} \quad \text{For every } u \in \pi_{\hat{k}}(G), \text{ } I_k(u) \text{ is a non-empty open subset of } \mathbb{R}, \\[2mm]
& \qquad \quad \text{and } f \text{ is constant on every connected component (open subinterval) of } I_k(u). \\[3.5mm]
& \qquad \text{2. \textit{Sufficiency of Connected Coordinate Slices:}} \quad \text{If every coordinate slice } I_k(u) \text{ (} u \in \pi_{\hat{k}}(G) \text{) is} \\[2mm]
& \qquad \quad \text{connected in } \mathbb{R} \text{ (equivalently, an open interval in } \mathbb{R}\text{; in particular, whenever } G \text{ is convex), then } f \\[2mm]
& \qquad \quad \text{is globally independent of } x^k \text{ on } G\text{: } f(x_1) = f(x_2) \text{ for all } x_1, x_2 \in G \text{ with } \pi_{\hat{k}}(x_1) = \pi_{\hat{k}}(x_2). \\[3.5mm]
& \qquad \text{3. \textit{Failure on Non-Convex Domains with Disconnected Slices:}} \quad \text{Connectedness (or path-connectedness)} \\[2mm]
& \qquad \quad \text{of } G \text{ alone does not suffice. Explicitly, on the open slit domain } G_0 := \mathbb{R}^2 \setminus \{(x^1, 0) \mid x^1 \ge 0\}, \\[2mm]
& \qquad \quad \text{the function } f_0 \in C^1(G_0, \mathbb{R}) \text{ defined by } f_0(x^1, x^2) := (x^1)^2 \text{ for } x^1 > 0,\; x^2 > 0, \\[2mm]
& \qquad \quad f_0(x^1, x^2) := -(x^1)^2 \text{ for } x^1 > 0,\; x^2 < 0, \text{ and } f_0(x^1, x^2) := 0 \text{ for } x^1 \le 0 \text{ satisfies } \partial_2 f_0 \equiv 0 \text{ on } G_0 \\[2mm]
& \qquad \quad \text{yet } f_0(1, 1) = 1 \neq -1 = f_0(1, -1).
\end{align}
$$
(see [[Proof of the Coordinate-Slice Connectedness Criterion for Partial Constancy]])

>[!info]+ Remark: Coordinate-Slice Disconnectedness at Isolated Points
>Part 2 of *Proposition: Coordinate-Slice Connectedness Criterion for Partial Constancy* gives a sufficient—not necessary—condition for global independence of $x^k$. On the punctured plane $G := \mathbb{R}^2 \setminus \{(0, 0)\}$, the vertical slice $I_2(0) = (-\infty, 0) \cup (0, \infty)$ is disconnected. Yet if $\partial_2 f \equiv 0$ on $G$ and $f$ is continuous on $G$, then for every $x^2 > 0$ and $y^2 < 0$, the neighboring slices $I_2(x^1) = \mathbb{R}$ ($x^1 > 0$) are connected, forcing $f(x^1, x^2) = f(x^1, y^2)$ for all $x^1 > 0$; passing to the limit as $x^1 \to 0^+$ yields $f(0, x^2) = f(0, y^2)$ as well. It is therefore extended slits or barriers separating neighboring slices (as in $G_0$) that break global independence of $x^k$.

##### Slit Domain, Path-Connected Constancy, and Disconnected Coordinate Slices
```easy-tikz
title $\text{Slit Domain } G_0 = \mathbb{R}^2 \setminus \{x^1 \ge 0, x^2 = 0\}\text{: MVT, Path Constancy, and Disconnected Slice}$
xlabel $x^1$
ylabel $x^2$
show x from -3.5 to 4.8 and y from -2.6 to 2.8
axes on the edges
size 12 x 8
draw a circle at (-1.8, 1.0) with radius 1.1, in teal, thick
draw an arrow from (-2.4, 0.7) to (-1.1, 1.45), in orange, very thick
draw a point at (-1.75, 1.075) with label $\xi \in (x_0, x_0 + h)$, in orange
draw a point at (-2.5, 1.85) with label $B(x_0; r) \subseteq G_0$, in teal
draw a line from (0.0, 0.0) to (4.5, 0.0), in red, very thick
draw a point at (3.2, -0.3) with label $\text{Slit } \{(x^1, 0) \mid x^1 \ge 0\} \notin G_0$, in red
draw a line from (2.2, -1.5) to (0.2, -1.4), in purple, very thick
draw a line from (0.2, -1.4) to (-0.8, 0.0), in purple, very thick
draw a line from (-0.8, 0.0) to (0.2, 1.4), in purple, very thick
draw an arrow from (0.2, 1.4) to (2.2, 1.5), in purple, very thick
draw a point at (-0.95, -0.75) with label $\text{Path } \Gamma \subset G_0 \text{ (if } df \equiv 0\text{)}$, in purple
draw a line from (2.2, -2.35) to (2.2, -0.15), in green, dashed
draw a line from (2.2, 0.15) to (2.2, 2.35), in green, dashed
draw a point at (2.2, 1.5) with label $p_+ = (2.2, 1.5) \;\; (\partial_2 f_0 \equiv 0,\; f_0 > 0)$, in green
draw a point at (2.2, -1.5) with label $p_- = (2.2, -1.5) \;\; (\text{Disconnected slice } I_2,\; f_0 < 0)$, in green
```

### Continuous Partial Derivatives Imply Differentiability
[[Proof of Non-Sufficiency of Continuity and Partial Derivatives for Multivariate Differentiability]] demonstrates that mere existence of all partial derivatives at $x$—even coupled with global continuity—does not guarantee multivariate differentiability. Upgrading partial-derivative existence on an open neighborhood $U(x)$ to *continuity* of each partial derivative at $x$ closes this gap completely, providing the standard operational criterion for differentiability in applications.

$$
\begin{align}
& \textbf{Theorem: Continuous Partial Derivatives Imply Differentiability} \\[5mm]
& \quad \text{Let } m \in \mathbb{N}, \text{ let } E \subseteq \mathbb{R}^m \text{ be a subset, and let } x = (x^1, \dots, x^m) \in \operatorname{int}(E) \text{ be an interior point of } E. \\[2mm]
& \quad \text{Suppose that a real-valued function } f : E \to \mathbb{R} \text{ possesses all } m \text{ partial derivatives} \\[2mm]
& \quad \frac{\partial f}{\partial x^1}, \dots, \frac{\partial f}{\partial x^m} \text{ at every point of some open neighborhood } U(x) \subseteq E \text{ of } x, \text{ and that every} \\[2mm]
& \quad \text{partial derivative } \partial_i f : U(x) \to \mathbb{R} \text{ (} i \in \{1, \dots, m\} \text{) is continuous at } x. \\[3.5mm]
& \quad \text{Then:} \\[3.5mm]
& \qquad \text{1. } f \text{ is differentiable at } x, \text{ and its differential acts on } h = (h^1, \dots, h^m) \in T_x\mathbb{R}^m \text{ by} \\[3.5mm]
& \qquad \qquad df(x)h = \sum_{i=1}^m \frac{\partial f}{\partial x^i}(x)\,h^i = \partial_i f(x)\,h^i. \\[3.5mm]
& \qquad \text{2. More generally, if } G \subseteq \mathbb{R}^m \text{ is open and } f = (f^1, \dots, f^n) : G \to \mathbb{R}^n \text{ has partial derivatives} \\[2mm]
& \qquad \quad \partial_i f^j : G \to \mathbb{R} \text{ continuous on } G \text{ for all } i \in \{1, \dots, m\} \text{ and } j \in \{1, \dots, n\}, \text{ then } f \text{ is} \\[2mm]
& \qquad \quad \text{differentiable at every point of } G.
\end{align}
$$
(see [[Proof of Continuous Partial Derivatives Imply Differentiability]])

>[!danger]+ Intuition: Axis-by-Axis Telescoping with Uniform Slope Control
>Moving from $x$ to $x + h$ along $m$ orthogonal steps parallel to the coordinate axes decomposes the total increment $f(x + h) - f(x)$ into $m$ one-dimensional increments along segments lying inside a convex ball $B(x; r) \subseteq U(x)$. For each non-zero coordinate increment $h^i$, Lagrange's theorem equates the $i$-th step to $\partial_i f(q_i)\,h^i$ at a nearby point $q_i$ with $\|q_i - x\|_2 \le \|h\|_2$. Continuity of $\partial_i f$ at $x$ forces $\alpha_i(h) := \partial_i f(q_i) - \partial_i f(x) \to 0$ as $h \to 0$, trapping the aggregate remainder $\bigl|\sum_{i=1}^m \alpha_i(h) h^i\bigr|$ inside $\bigl(\sum_{i=1}^m |\alpha_i(h)|\bigr)\|h\|_2 = o(\|h\|_2)$.

>[!info]+ Remark: Strict Hierarchy Between $C^1$, Differentiability, and Partial Existence
>Continuity of all partial derivatives at $x$ is sufficient for differentiability, yet not necessary. Consider $f : \mathbb{R}^2 \to \mathbb{R}$ defined by:
>
>$$
>\begin{gather}
>f(x^1, x^2) := \phi(x^1) + \phi(x^2), \qquad \phi(t) := \begin{cases} t^2 \sin(1/t), & t \neq 0, \\ 0, & t = 0. \end{cases} \tag{3}
>\end{gather}
>$$
>
>At $(0, 0)$, $|f(h^1, h^2) - f(0, 0)| \le (h^1)^2 + (h^2)^2 = \|h\|_2^2 = o(\|h\|_2)$, so $f$ in step 3 is differentiable at $(0, 0)$ with $df(0, 0) = 0$. Nevertheless, $\partial_1 f(x^1, 0) = 2x^1 \sin(1/x^1) - \cos(1/x^1)$ for $x^1 \neq 0$ oscillates between $-1$ and $+1$ arbitrarily close to $(0, 0)$, so $\partial_1 f$ and $\partial_2 f$ are discontinuous at $(0, 0)$. The strict hierarchy of pointwise regularity at an interior point is therefore:
>
>$$
>\text{continuous partial derivatives near } x \implies \text{differentiable at } x \implies \text{continuous at } x \text{ and all } \partial_i f(x) \text{ exist},
>$$
>
>with neither implication reversible in general.

### Higher-Order Partial Derivatives, Smoothness Classes, and $C^1$ Hadamard Factorization
Whenever a partial derivative $\partial_i f$ exists on an open set $G \subseteq \mathbb{R}^m$, it defines a new real-valued function on $G$ that may itself be differentiated partially with respect to any coordinate $x^j$. Iterating this process inductively produces partial derivatives of arbitrary order and defines the hierarchy of smoothness classes $C^k(G, \mathbb{R})$.

$$
\begin{align}
& \textbf{Definition: Higher-Order Partial Derivatives and Smoothness Classes } C^k(G, \mathbb{R}) \\[5mm]
& \quad \text{Let } m \in \mathbb{N}, \text{ let } G \subseteq \mathbb{R}^m \text{ be an open set (in particular, a domain in } \mathbb{R}^m\text{), and let } f : G \to \mathbb{R}. \\[3.5mm]
& \qquad \text{1. \textit{Inductive Definition of Partial Derivatives of Order } } k\text{:} \\[2mm]
& \qquad \quad \text{(a) \textit{Order } } 1\text{:} \quad \text{For } i_1 \in \{1, \dots, m\}, \text{ the first partial derivative is } \partial_{i_1} f(x) := \frac{\partial f}{\partial x^{i_1}}(x) \\[2mm]
& \qquad \qquad \text{(whenever defined on } G\text{).} \\[2mm]
& \qquad \quad \text{(b) \textit{Inductive Step (Order } } k + 1 \ge 2\text{):} \quad \text{Given an ordered } k\text{-tuple } (i_1, \dots, i_k) \in \{1, \dots, m\}^k \\[2mm]
& \qquad \qquad \text{for which the } k\text{-th order partial derivative } \partial_{i_1 \dots i_k} f := \frac{\partial^k f}{\partial x^{i_1} \cdots \partial x^{i_k}} \text{ exists on a neighborhood} \\[2mm]
& \qquad \qquad \text{of } x \in G, \text{ if } \partial_{i_1 \dots i_k} f \text{ admits a partial derivative with respect to } x^i \text{ at } x, \text{ the } (k+1)\text{-th order} \\[2mm]
& \qquad \qquad \text{partial derivative of } f \text{ at } x \text{ along } (i, i_1, \dots, i_k) \text{ is defined by right-to-left composition:} \\[3.5mm]
& \qquad \qquad \qquad \partial_{i i_1 \dots i_k} f(x) = \frac{\partial^{k+1} f}{\partial x^i \partial x^{i_1} \cdots \partial x^{i_k}}(x) := \partial_i\bigl(\partial_{i_1 \dots i_k} f\bigr)(x). \\[3.5mm]
& \qquad \text{2. \textit{Smoothness Classes } } C^k(G, \mathbb{R}) \text{ \textit{and} } C^k(G, \mathbb{R}^n)\text{:} \\[2mm]
& \qquad \quad \text{Set } C^0(G, \mathbb{R}) := C(G, \mathbb{R}). \text{ For each } k \in \mathbb{N}, \text{ the \textit{class} } C^k(G, \mathbb{R}) \text{ (also written } C^k(G)\text{, or} \\[2mm]
& \qquad \quad C^{(k)}(G; \mathbb{R}) \text{ in classical notation) is the set of all functions } f : G \to \mathbb{R} \text{ for which every} \\[2mm]
& \qquad \quad \text{partial derivative } \partial_{i_1 \dots i_r} f \text{ of order } r \in \{1, \dots, k\} \text{ exists everywhere on } G \text{ and is continuous on } G. \\[2mm]
& \qquad \quad \text{Define } C^\infty(G, \mathbb{R}) := \bigcap_{k=1}^\infty C^k(G, \mathbb{R}) \text{ (smooth functions). For } f = (f^1, \dots, f^n) : G \to \mathbb{R}^n, \\[2mm]
& \qquad \quad f \in C^k(G, \mathbb{R}^n) \text{ if and only if } f^j \in C^k(G, \mathbb{R}) \text{ for every } j \in \{1, \dots, n\}. \\[3.5mm]
& \qquad \text{3. \textit{Closed-Block Extension } } C^k(K, \mathbb{R})\text{:} \quad \text{For a compact } m\text{-dimensional block } K \subset \mathbb{R}^m \text{ with} \\[2mm]
& \qquad \quad \text{non-empty interior } \operatorname{int}(K), \text{ } f \in C^k(K, \mathbb{R}) \text{ denotes that } f \in C(K, \mathbb{R}) \cap C^k(\operatorname{int}(K), \mathbb{R}) \text{ and every} \\[2mm]
& \qquad \quad \text{partial derivative of order } \le k \text{ extends continuously to } K \text{ (in particular, if } f \in C^k(U, \mathbb{R}) \text{ on an open } U \supseteq K\text{).}
\end{align}
$$

>[!info]+ Remark: Right-to-Left Index Order and Smoothness Notation Bridge
>In the operator notation $\partial_{i i_1 \dots i_k} f = \frac{\partial^{k+1} f}{\partial x^i \partial x^{i_1} \cdots \partial x^{i_k}}$, differentiation acts from right to left: the rightmost variable $x^{i_k}$ is differentiated first, and the leftmost variable $x^i$ is differentiated last, matching the operator composition $\frac{\partial}{\partial x^i} \circ \frac{\partial}{\partial x^{i_1}} \circ \cdots \circ \frac{\partial}{\partial x^{i_k}}$. Thus $\partial_{21} f = \partial_2(\partial_1 f) = \frac{\partial}{\partial x^2}\left(\frac{\partial f}{\partial x^1}\right)$ differentiates with respect to $x^1$ first and $x^2$ second. Likewise, $C^k(G, \mathbb{R})$ aligns the unparenthesized superscript notation of Module 5 and Module 6 with classical $C^{(k)}(G; \mathbb{R})$ conventions; by *Theorem: Continuous Partial Derivatives Imply Differentiability*, every $f \in C^1(G, \mathbb{R})$ is automatically differentiable (and hence continuous) everywhere on $G$, establishing the nested inclusions $C^\infty(G, \mathbb{R}) \subset \cdots \subset C^2(G, \mathbb{R}) \subset C^1(G, \mathbb{R}) \subset C^0(G, \mathbb{R})$.

A central tool for analyzing $C^1$ functions globally near a zero—such as proving Hadamard's factorization lemma below—is integrating partial derivatives along radial rays. Doing so requires verifying that integrating a continuous function on a product block $I^m \times [a, b]$ with respect to $y \in [a, b]$ produces a continuous function of the parameter $x \in I^m$, an immediate consequence of compactness and Heine–Cantor uniform continuity ([[Proof of the Global Properties of Continuous Mappings on Compact Sets]]).

$$
\begin{align}
& \textbf{Proposition: Continuity of Parameter-Dependent Integrals on Compact Blocks} \\[5mm]
& \quad \text{Let } m \in \mathbb{N}, \text{ let } I^m := \{x = (x^1, \dots, x^m) \in \mathbb{R}^m \mid a^i \le x^i \le b^i,\; i = 1, \dots, m\} \text{ (} a^i \le b^i \text{) be a} \\[2mm]
& \quad \text{closed } m\text{-dimensional block in } \mathbb{R}^m, \text{ let } I := [a, b] \subset \mathbb{R} \text{ (} a \le b \text{) be a compact interval, and let} \\[2mm]
& \quad f : I^m \times I \to \mathbb{R} \text{ be continuous on the product block } I^m \times I \subset \mathbb{R}^{m+1}. \text{ Then:} \\[3.5mm]
& \qquad \text{1. \textit{Joint and Parameter-Uniform Continuity:}} \quad \text{For every } \varepsilon > 0, \text{ there exists } \delta > 0 \text{ such that} \\[2mm]
& \qquad \quad \text{for all } x_1, x_2 \in I^m \text{ and all } y_1, y_2 \in I \text{ satisfying } d_{\mathbb{R}^{m+1}}\bigl((x_1, y_1), (x_2, y_2)\bigr) < \delta\text{:} \\[3.5mm]
& \qquad \qquad |f(x_1, y_1) - f(x_2, y_2)| < \varepsilon. \\[3.5mm]
& \qquad \quad \text{In particular, } |y_1 - y_2| < \delta \implies |f(x, y_1) - f(x, y_2)| < \varepsilon \text{ uniformly for all } x \in I^m, \\[2mm]
& \qquad \quad \text{and } \|x_1 - x_2\|_2 < \delta \implies |f(x_1, y) - f(x_2, y)| < \varepsilon \text{ uniformly for all } y \in I. \\[3.5mm]
& \qquad \text{2. \textit{Continuity of the Integral Function:}} \quad \text{For each } x \in I^m, \text{ the slice } y \mapsto f(x, y) \text{ is Riemann integrable} \\[2mm]
& \qquad \quad \text{on } [a, b], \text{ and the function } F : I^m \to \mathbb{R} \text{ defined by} \\[3.5mm]
& \qquad \qquad F(x) := \int_a^b f(x, y)\,dy \qquad (x \in I^m) \\[3.5mm]
& \qquad \quad \text{is uniformly continuous (and hence continuous) on } I^m.
\end{align}
$$
(see [[Proof of Continuity of Parameter-Dependent Integrals on Compact Blocks]])

Combining *Proposition: Continuity of Parameter-Dependent Integrals on Compact Blocks* with the Newton–Leibniz formula ([[Chapter 3 - The Integral and the Derivative|Module 6, Chapter 3]]) produces Hadamard's representation: any $C^1$ function vanishing at the origin factors exactly as a linear combination of the coordinate functions with continuous coefficient functions.

$$
\begin{align}
& \textbf{Lemma: Hadamard's Factorization Lemma for Continuously Differentiable Functions} \\[5mm]
& \quad \text{Let } m \in \mathbb{N}, \text{ let } c_1, \dots, c_m > 0, \text{ and let } I^m := \{x = (x^1, \dots, x^m) \in \mathbb{R}^m \mid |x^i| \le c_i,\; i = 1, \dots, m\} \\[2mm]
& \quad \text{be a centered closed } m\text{-dimensional block with } I_1 := [-1, 1] \subset \mathbb{R}. \\[3.5mm]
& \qquad \text{1. \textit{Continuity of the Radial Scaling Map:}} \quad \text{If } f \in C(I^m, \mathbb{R}), \text{ then the radial pullback} \\[2mm]
& \qquad \quad F : I^m \times I_1 \to \mathbb{R} \text{ given by } F(x, t) := f(t x) \text{ is well-defined and continuous on } I^m \times I_1. \\[3.5mm]
& \qquad \text{2. \textit{Hadamard Factorization on } } I^m\text{:} \quad \text{If } f \in C^1(I^m, \mathbb{R}) \text{ (i.e., } f \in C(I^m, \mathbb{R}) \cap C^1(\operatorname{int}(I^m), \mathbb{R}) \\[2mm]
& \qquad \quad \text{with continuous extensions of } \partial_1 f, \dots, \partial_m f \text{ to } I^m\text{; in particular, if } f \in C^1(U, \mathbb{R}) \text{ on an open } U \supseteq I^m\text{)} \\[2mm]
& \qquad \quad \text{and } f(0) = 0, \text{ then there exist continuous functions } g_1, \dots, g_m \in C(I^m, \mathbb{R}) \text{—explicitly} \\[3.5mm]
& \qquad \qquad g_i(x) := \int_0^1 \frac{\partial f}{\partial x^i}(t x)\,dt \qquad (x \in I^m,\; i \in \{1, \dots, m\}) \\[3.5mm]
& \qquad \quad \text{—such that for all } x = (x^1, \dots, x^m) \in I^m: \\[3.5mm]
& \qquad \qquad f(x^1, \dots, x^m) = \sum_{i=1}^m x^i g_i(x^1, \dots, x^m) = x^i g_i(x) \qquad \text{and} \qquad g_i(0) = \frac{\partial f}{\partial x^i}(0).
\end{align}
$$
(see [[Proof of Hadamard's Factorization Lemma for Continuously Differentiable Functions]])

>[!info]+ Remark: Centered Shifts and Higher-Order Smoothness Upgrade
>Translating coordinates via $x \mapsto a + x$ transforms *Lemma: Hadamard's Factorization Lemma for Continuously Differentiable Functions* to any point $a \in \mathbb{R}^m$: if $f \in C^1$ on a closed block $K$ centered at $a$, then:
>
>$$
>\begin{gather}
>f(x) - f(a) = \sum_{i=1}^m (x^i - a^i)\,g_i(x), \qquad g_i(x) := \int_0^1 \frac{\partial f}{\partial x^i}\bigl(a + t(x - a)\bigr)\,dt \in C(K, \mathbb{R}). \tag{4}
>\end{gather}
>$$
>
>Notice that step 4 yields an *exact* identity rather than an asymptotic Taylor approximation with $o(\|x - a\|_2)$ error. When $f \in C^p(U, \mathbb{R})$ for $p \ge 2$, differentiating under the integral sign upgrades each factor to $g_i \in C^{p-1}$ on the block—a higher-order refinement established later via parameter-dependent integral differentiation and applied directly to prove Morse's lemma.

---
# Mixed Partial Derivatives: Clairaut, Schwarz, and Permutation Invariance
Because differentiation along distinct coordinate axes operates on independent variables, a fundamental question arises: does the order of differentiation affect the resulting mixed partial derivative? Under continuity hypotheses on the second-order derivatives, the answer is no.

### Clairaut's and Schwarz's Mixed-Derivative Theorems
Clairaut's theorem establishes commutativity $\partial_{ij} f(x) = \partial_{ji} f(x)$ whenever both mixed partial derivatives exist in a neighborhood of $x$ and are continuous at $x$.

$$
\begin{align}
& \textbf{Theorem: Clairaut's Theorem on Mixed Partial Derivatives} \\[5mm]
& \quad \text{Let } m \in \mathbb{N} \text{ with } m \ge 2, \text{ let } G \subseteq \mathbb{R}^m \text{ be an open set, let } i, j \in \{1, \dots, m\} \text{ with } i \neq j, \\[2mm]
& \quad \text{and let } f : G \to \mathbb{R} \text{ possess the first partial derivatives } \partial_i f, \partial_j f \text{ and both mixed second} \\[2mm]
& \quad \text{partial derivatives } \partial_{ij} f \text{ and } \partial_{ji} f \text{ everywhere on } G. \\[3.5mm]
& \quad \text{At every point } x \in G \text{ at which both } \partial_{ij} f : G \to \mathbb{R} \text{ and } \partial_{ji} f : G \to \mathbb{R} \text{ are continuous,} \\[2mm]
& \quad \text{their values coincide:} \\[3.5mm]
& \qquad \qquad \frac{\partial^2 f}{\partial x^i \partial x^j}(x) = \partial_{ij} f(x) = \partial_{ji} f(x) = \frac{\partial^2 f}{\partial x^j \partial x^i}(x).
\end{align}
$$
(see [[Proof of Clairaut's Theorem on Mixed Partial Derivatives]])

>[!danger]+ Intuition: Rectangular Finite Differences Independent of Traversal Order
>Consider the symmetric rectangular difference $F(h^i, h^j) := f(x + h^i e_i + h^j e_j) - f(x + h^i e_i) - f(x + h^j e_j) + f(x)$ across an axis-aligned rectangle inside $B(x; r) \subseteq G$. Grouping corners horizontally first measures the change of the $x^i$-increment across height $h^j$, which Lagrange's theorem twice compresses to $\partial_{ji} f(p_1)\,h^i h^j$ at an interior point $p_1$ of the rectangle. Grouping corners vertically first compresses the exact same four-corner quantity $F(h^i, h^j)$ to $\partial_{ij} f(p_2)\,h^i h^j$ at another interior point $p_2$. Shrinking $h^i, h^j \to 0$ drives both $p_1$ and $p_2$ to $x$, forcing their continuous limits $\partial_{ji} f(x)$ and $\partial_{ij} f(x)$ to match.

##### Clairaut–Schwarz Rectangular Finite Difference Inside $B(x; r)$
```easy-tikz
title $\text{Clairaut–Schwarz Finite-Difference Rectangle in } B(x; r) \subseteq G$
xlabel $x^i$
ylabel $x^j$
show x from -0.5 to 8.5 and y from -0.5 to 6.5
axes on the edges
size 12 x 8
draw a circle at (3.8, 3.0) with radius 2.75, in teal, thick
draw a point at (1.75, 5.15) with label $B(x; r) \subseteq G$, in teal
draw an arrow from (2.2, 1.6) to (5.6, 1.6), in orange, very thick
draw an arrow from (2.2, 1.6) to (2.2, 4.4), in green, very thick
draw a line from (5.6, 1.6) to (5.6, 4.4), in orange, dashed
draw a line from (2.2, 4.4) to (5.6, 4.4), in green, dashed
draw a line from (3.3, 1.6) to (3.3, 4.4), in red, dotted
draw a line from (2.2, 3.55) to (5.6, 3.55), in pink, dotted
draw a point at (2.2, 1.6) with label $x$, in teal
draw a point at (5.6, 1.6) with label $x + h^i e_i$, in orange
draw a point at (2.2, 4.4) with label $x + h^j e_j$, in green
draw a point at (5.6, 4.4) with label $x + h^i e_i + h^j e_j$, in purple
draw a point at (3.3, 2.35) with label $\partial_{ji} f(x + \theta_1 h^i e_i + \theta_2 h^j e_j)$, in red
draw a point at (4.65, 3.55) with label $\partial_{ij} f(x + \tilde{\theta}_1 h^i e_i + \tilde{\theta}_2 h^j e_j)$, in pink
```

A sharper asymmetric formulation due to Hermann Amandus Schwarz shows that one need not assume in advance that *both* mixed partials exist and are continuous: existence of $\partial_i f$, $\partial_j f$, and just *one* mixed partial $\partial_{ji} f$ on a neighborhood $U$ of $x$, together with continuity of that single mixed partial at $x$, already guarantees existence and equality of the opposite mixed partial $\partial_{ij} f(x)$ at $x$.

$$
\begin{align}
& \textbf{Theorem: Schwarz's Asymmetric Criterion for Mixed Partial Derivatives} \\[5mm]
& \quad \text{Let } m \in \mathbb{N} \text{ with } m \ge 2, \text{ let } U \subseteq \mathbb{R}^m \text{ be an open neighborhood of } x \in \mathbb{R}^m, \text{ and let } i, j \in \{1, \dots, m\} \\[2mm]
& \quad \text{be distinct coordinate indices (} i \neq j \text{). Suppose } f : U \to \mathbb{R} \text{ satisfies:} \\[3.5mm]
& \qquad \text{1. Both first partial derivatives } \partial_i f \text{ and } \partial_j f \text{ exist everywhere on } U; \\[2mm]
& \qquad \text{2. One of the mixed second partial derivatives—say } \partial_{ji} f = \partial_j(\partial_i f)\text{—exists everywhere on } U \\[2mm]
& \qquad \quad \text{and is continuous at the point } x. \\[3.5mm]
& \quad \text{Then the other mixed second partial derivative } \partial_{ij} f(x) = \partial_i(\partial_j f)(x) \text{ also exists at } x \text{ and satisfies:} \\[3.5mm]
& \qquad \qquad \frac{\partial^2 f}{\partial x^i \partial x^j}(x) = \partial_{ij} f(x) = \partial_{ji} f(x) = \frac{\partial^2 f}{\partial x^j \partial x^i}(x). \\[3.5mm]
& \quad \text{(Symmetrically, if } \partial_{ij} f \text{ exists on } U \text{ and is continuous at } x, \text{ then } \partial_{ji} f(x) \text{ exists and equals } \partial_{ij} f(x)\text{.)}
\end{align}
$$
(see [[Proof of Schwarz's Asymmetric Mixed Partial Derivatives Theorem]])

### Discontinuous Counterexample and Higher-Order Symmetry
If continuity of the mixed partial derivatives fails at $x$, then $\partial_{12} f(x)$ and $\partial_{21} f(x)$ can both exist everywhere yet differ at $x$, even when $f$ is globally continuously differentiable ($f \in C^1(\mathbb{R}^2, \mathbb{R})$). Peano's classic counterexample demonstrates the exact boundary of Clairaut's and Schwarz's theorems.

$$
\begin{align}
& \textbf{Proposition: Non-Commutativity of Discontinuous Mixed Partial Derivatives} \\[5mm]
& \quad \text{Continuity of at least one mixed partial derivative at } x \text{ in Clairaut's and Schwarz's theorems} \\[2mm]
& \quad \text{cannot be omitted. Specifically, the Peano function } f : \mathbb{R}^2 \to \mathbb{R} \text{ defined by} \\[3.5mm]
& \qquad \qquad f(x^1, x^2) := \begin{cases} x^1 x^2 \dfrac{(x^1)^2 - (x^2)^2}{(x^1)^2 + (x^2)^2}, & (x^1, x^2) \neq (0, 0), \\[3mm] 0, & (x^1, x^2) = (0, 0) \end{cases} \\[3.5mm]
& \quad \text{satisfies all three of the following properties:} \\[3.5mm]
& \qquad \text{1. } f \in C^1(\mathbb{R}^2, \mathbb{R}) \text{ (so } f \text{ is differentiable everywhere on } \mathbb{R}^2 \text{ with continuous first partials).} \\[2mm]
& \qquad \text{2. Both mixed second partial derivatives } \partial_{12} f \text{ and } \partial_{21} f \text{ exist everywhere on } \mathbb{R}^2, \\[2mm]
& \qquad \quad \text{yet fail to commute at the origin:} \\[3.5mm]
& \qquad \qquad \frac{\partial^2 f}{\partial x^1 \partial x^2}(0, 0) = \partial_{12} f(0, 0) = 1 \neq -1 = \partial_{21} f(0, 0) = \frac{\partial^2 f}{\partial x^2 \partial x^1}(0, 0). \\[3.5mm]
& \qquad \text{3. Both } \partial_{12} f \text{ and } \partial_{21} f \text{ are discontinuous at } (0, 0).
\end{align}
$$
(see [[Proof of Non-Commutativity of Discontinuous Mixed Partial Derivatives]])

>[!warning]+ Warning: Continuity of Mixed Partials Is Indispensable
>Peano's counterexample resolves a frequent misconception: global continuity of $f$ and all first partial derivatives ($f \in C^1(\mathbb{R}^2, \mathbb{R})$), combined with everywhere existence of both $\partial_{12} f$ and $\partial_{21} f$, is still insufficient for mixed-derivative symmetry at $(0, 0)$. Along the $x^1$-axis ($x^2 = 0$), $\partial_2 f(x^1, 0) = x^1$ gives $\partial_{12} f(0, 0) = +1$, whereas along the $x^2$-axis ($x^1 = 0$), $\partial_1 f(0, x^2) = -x^2$ gives $\partial_{21} f(0, 0) = -1$. Consequently, whenever mixed derivatives are transposed in mathematical analysis or physical partial differential equations, $C^2$ regularity—or at minimum the asymmetric continuity hypothesis of Schwarz's theorem—must be verified.

On the class $C^k(G, \mathbb{R})$, continuity holds for every partial derivative up to order $k$, so repeated adjacent transpositions via Clairaut's theorem render every $k$-th order partial derivative completely invariant under arbitrary permutations of its coordinate indices.

$$
\begin{align}
& \textbf{Proposition: Permutation Invariance of Higher-Order Partial Derivatives} \\[5mm]
& \quad \text{Let } m, k \in \mathbb{N} \text{ with } k \ge 2, \text{ let } G \subseteq \mathbb{R}^m \text{ be an open set, and let } f \in C^k(G, \mathbb{R}). \\[2mm]
& \quad \text{Then for every point } x \in G, \text{ every ordered } k\text{-tuple of coordinate indices } (i_1, \dots, i_k) \in \{1, \dots, m\}^k, \\[2mm]
& \quad \text{and every permutation (bijection) } \sigma : \{1, \dots, k\} \to \{1, \dots, k\}\text{:} \\[3.5mm]
& \qquad \qquad \frac{\partial^k f}{\partial x^{i_{\sigma(1)}} \cdots \partial x^{i_{\sigma(k)}}}(x) = \partial_{i_{\sigma(1)} \dots i_{\sigma(k)}} f(x) = \partial_{i_1 \dots i_k} f(x) = \frac{\partial^k f}{\partial x^{i_1} \cdots \partial x^{i_k}}(x).
\end{align}
$$
(see [[Proof of Permutation Invariance of Higher-Order Partial Derivatives]])

>[!example]- Example: Maxwell Relations and Internal-Energy Volume Dependence from van der Waals Helmholtz Free Energy (Chemical Thermodynamics)
>**Premise:** For one mole of a non-ideal gas with van der Waals attraction parameter $a > 0$, covolume $b > 0$, universal gas constant $R > 0$, and constant molar heat capacity $c_V = \frac{3}{2} R$, consider the open convex thermodynamic state domain $G := \{(V, T) \in \mathbb{R}^2 \mid V > b,\; T > 0\} \subset \mathbb{R}^2$ anchored at a reference state $(V_0, T_0) \in G$. The molar Helmholtz free energy $F : G \to \mathbb{R}$ is given by:
>$$
>\begin{gather}
>F(V, T) := c_V T \left(1 - \ln\frac{T}{T_0}\right) - R T \ln\frac{V - b}{V_0 - b} - \frac{a}{V}. \tag{5}
>\end{gather}
>$$
>The thermodynamic entropy $S$ and equilibrium pressure $P$ are defined by $S(V, T) := -\partial_T F(V, T)$ and $P(V, T) := -\partial_V F(V, T)$, and the molar internal energy is $U(V, T) := F(V, T) + T S(V, T)$.
>1. Verify that $F \in C^2(G, \mathbb{R})$, compute $S(V, T)$ and $P(V, T)$ explicitly, and apply *Theorem: Clairaut's Theorem on Mixed Partial Derivatives* to derive the thermodynamic *Maxwell relation* $\left(\frac{\partial S}{\partial V}\right)_T = \left(\frac{\partial P}{\partial T}\right)_V$ on $G$, verifying that both mixed derivatives agree identically.
>2. Compute the isothermal volume rate $\partial_V U(V, T)$ directly and confirm the thermodynamic energy-volume identity $\partial_V U = T\partial_T P - P$, demonstrating why ideal-gas energy depends only on $T$ ($a = 0 \implies \partial_V U \equiv 0$) via *Proposition: Coordinate-Slice Connectedness Criterion for Partial Constancy*.
>3. Evaluate $S$, $P$, $\partial_V S = \partial_T P$, and $\partial_V U$ numerically for carbon dioxide ($a = 0.3640\,\mathrm{Pa\cdot m^6\cdot mol^{-2}}$, $b = 4.267 \times 10^{-5}\,\mathrm{m^3\cdot mol^{-1}}$, $R = 8.314\,\mathrm{J\cdot mol^{-1}\cdot K^{-1}}$) at $V = 5.0 \times 10^{-4}\,\mathrm{m^3\cdot mol^{-1}}$ and $T = 300\,\mathrm{K}$ (with $V_0 = V$, $T_0 = T$).
>
>**Solution:**
>**Step 1: Verification of $C^2$ Regularity, Conjugate Equations, and Maxwell Relation:**
>On the open domain $G = (b, \infty) \times (0, \infty)$, the factors $T > 0$, $V - b > 0$, and $V > b > 0$ remain strictly positive. Because coordinate projections, rational functions with non-vanishing denominators, and $\ln$ on $(0, \infty)$ possess continuous derivatives of all orders ([[Proof of the Structural and Analytic Properties of the Natural Logarithm]]), $F \in C^\infty(G, \mathbb{R}) \subset C^2(G, \mathbb{R})$. Differentiating step 5 partially with respect to $T$ and $V$ yields:
>$$
>\begin{align}
>S(V, T) &= -\frac{\partial F}{\partial T}(V, T) = -c_V\left(1 - \ln\frac{T}{T_0} - 1\right) + R \ln\frac{V - b}{V_0 - b} = c_V \ln\frac{T}{T_0} + R \ln\frac{V - b}{V_0 - b}, \nonumber \\[2mm]
>P(V, T) &= -\frac{\partial F}{\partial V}(V, T) = \frac{R T}{V - b} - \frac{a}{V^2}, \tag{6}
>\end{align}
>$$
>recovering the van der Waals equation of state in step 6. Differentiating $S$ with respect to $V$ and $P$ with respect to $T$ gives:
>$$
>\begin{gather}
>-\partial_{VT} F(V, T) = \frac{\partial S}{\partial V}(V, T) = \frac{R}{V - b}, \qquad -\partial_{TV} F(V, T) = \frac{\partial P}{\partial T}(V, T) = \frac{R}{V - b}. \tag{7}
>\end{gather}
>$$
>Because both $\partial_{VT} F$ and $\partial_{TV} F$ are continuous on $G$, *Theorem: Clairaut's Theorem on Mixed Partial Derivatives* guarantees $\partial_{VT} F = \partial_{TV} F$ everywhere on $G$, establishing the Maxwell relation $\partial_V S(V, T) = \partial_T P(V, T)$ confirmed explicitly in step 7.
>
>**Step 2: Internal-Energy Volume Identity and Coordinate-Slice Constancy:**
>Substituting step 5 and step 6 into $U = F + T S$ cancels the logarithmic terms identically:
>$$
>\begin{gather}
>U(V, T) = c_V T\left(1 - \ln\frac{T}{T_0}\right) - R T \ln\frac{V - b}{V_0 - b} - \frac{a}{V} + T\left(c_V \ln\frac{T}{T_0} + R \ln\frac{V - b}{V_0 - b}\right) = c_V T - \frac{a}{V}. \tag{8}
>\end{gather}
>$$
>Differentiating step 8 with respect to $V$ and comparing against step 6 and step 7 gives:
>$$
>\begin{gather}
>\frac{\partial U}{\partial V}(V, T) = \frac{a}{V^2} = \frac{R T}{V - b} - \left(\frac{R T}{V - b} - \frac{a}{V^2}\right) = T\frac{\partial P}{\partial T}(V, T) - P(V, T), \tag{9}
>\end{gather}
>$$
>confirming $\partial_V U = T\partial_T P - P$ (and showing via *Proposition: Coordinate-Slice Connectedness Criterion for Partial Constancy* on the convex domain $G$ that when $a = 0$—the ideal gas—$\partial_V U \equiv 0$ on connected $V$-slices $(b, \infty)$ forces $U$ to depend solely on $T$).
>
>**Step 3: Carbon Dioxide Numerical Evaluation:**
>At $V = 5.0 \times 10^{-4}\,\mathrm{m^3\cdot mol^{-1}}$, $T = 300\,\mathrm{K}$, $a = 0.3640$, $b = 4.267 \times 10^{-5}$, and $R = 8.314$, steps 6, 7, and 9 yield $S = 0$, $V - b = 4.5733 \times 10^{-4}\,\mathrm{m^3\cdot mol^{-1}}$, and:
>$$
>\begin{gather}
>\frac{\partial S}{\partial V} = \frac{\partial P}{\partial T} = \frac{8.314}{4.5733 \times 10^{-4}} \approx 18179.43\,\mathrm{J\cdot m^{-3}\cdot K^{-1}\cdot mol^{-1}}, \qquad P \approx 3.9978 \times 10^6\,\mathrm{Pa}, \nonumber \\[2mm]
>\frac{\partial U}{\partial V} = \frac{0.3640}{(5.0 \times 10^{-4})^2} = 1.456 \times 10^6\,\mathrm{J\cdot m^{-3}\cdot mol^{-1}}, \qquad T\frac{\partial P}{\partial T} - P \approx 5.4538 \times 10^6 - 3.9978 \times 10^6 = 1.456 \times 10^6\,\mathrm{J\cdot m^{-3}\cdot mol^{-1}}, \tag{10}
>\end{gather}
>$$
>verifying the thermodynamic Maxwell and energy-volume identities of step 7 and step 9 to full precision.

---
# Higher-Order Directional Derivatives and Multivariate Taylor's Formula
Just as the multivariate mean-value theorem reduces first-order differences along a segment to a one-dimensional derivative via $t \mapsto f(x + th)$, higher-order polynomial approximation in $\mathbb{R}^m$ proceeds by computing the $r$-th derivative $\varphi^{(r)}(t)$ of the affine-line restriction $\varphi(t) := f(x + th)$ and invoking the single-variable Taylor expansions of [[Chapter 3 - The Basic Theorems of Differential Calculus|Module 5, Chapter 3]] and [[Chapter 3 - The Integral and the Derivative|Module 6, Chapter 3]].

### Affine-Line Restrictions and Multi-Index Calculus
When $f \in C^k(G, \mathbb{R})$ and the compact segment $[x, x + h]$ lies inside $G$, positive separation between compact and closed sets guarantees an open margin $(-\delta, 1 + \delta)$ on which $\varphi(t) = f(x + th)$ belongs to $C^k((-\delta, 1 + \delta), \mathbb{R})$ and has derivatives generated by powers of the directional operator $h^1 \partial_1 + \cdots + h^m \partial_m$.

$$
\begin{align}
& \textbf{Lemma: Higher-Order Derivatives of Affine-Line Restrictions} \\[5mm]
& \quad \text{Let } m, k \in \mathbb{N}, \text{ let } G \subseteq \mathbb{R}^m \text{ be an open set, let } f \in C^k(G, \mathbb{R}), \text{ and let } x \in G \text{ and } h = (h^1, \dots, h^m) \in \mathbb{R}^m \\[2mm]
& \quad \text{satisfy the closed line-segment containment } [x, x + h] := \{x + t h \mid t \in [0, 1]\} \subseteq G. \\[3.5mm]
& \quad \text{Define the affine-line restriction } \varphi(t) := f(x + t h) \text{ for } t \in [0, 1]. \text{ Then there exists } \delta > 0 \text{ such that} \\[2mm]
& \quad x + t h \in G \text{ for all } t \in (-\delta, 1 + \delta), \text{ } \varphi \in C^k\bigl((-\delta, 1 + \delta), \mathbb{R}\bigr) \text{ (and hence } \varphi \in C^k[0, 1]\text{), and for every} \\[2mm]
& \quad r \in \{1, \dots, k\} \text{ and every } t \in [0, 1]\text{:} \\[3.5mm]
& \qquad \varphi^{(r)}(t) = \sum_{i_1=1}^m \cdots \sum_{i_r=1}^m \partial_{i_1 \dots i_r} f(x + t h)\,h^{i_1} \cdots h^{i_r} = h^{i_1} \cdots h^{i_r}\,\partial_{i_1 \dots i_r} f(x + t h) = (h^1 \partial_1 + \cdots + h^m \partial_m)^r f(x + t h).
\end{align}
$$
(see [[Proof of Higher-Order Derivatives of Affine-Line Restrictions]])

Because permutation invariance (*Proposition: Permutation Invariance of Higher-Order Partial Derivatives*) identifies all $k$-th order partial derivatives that differentiate each coordinate $x^r$ the same number $\alpha_r$ of times, grouping repeated terms in the $k$-fold sum of *Lemma: Higher-Order Derivatives of Affine-Line Restrictions* motivates *multi-index notation*, which compresses multivariate polynomials and Taylor series into expressions formally indistinguishable from univariate calculus.

$$
\begin{align}
& \textbf{Definition: Multi-Index Notation and Multi-Index Differential Operators} \\[5mm]
& \quad \text{Let } m \in \mathbb{N}. \text{ An } m\text{-dimensional \textit{multi-index}} \text{ is an ordered } m\text{-tuple } \alpha = (\alpha_1, \dots, \alpha_m) \in \mathbb{N}_0^m \\[2mm]
& \quad \text{of non-negative integers } \alpha_i \in \{0, 1, 2, \dots\}. \text{ The following conventions govern multi-index algebra:} \\[3.5mm]
& \qquad \text{1. \textit{Order (Length):}} \quad |\alpha| := \alpha_1 + \alpha_2 + \cdots + \alpha_m \in \mathbb{N}_0. \\[3mm]
& \qquad \text{2. \textit{Multi-Index Factorial:}} \quad \alpha! := \alpha_1!\,\alpha_2! \cdots \alpha_m! \in \mathbb{N} \quad (\text{with } 0! := 1). \\[3mm]
& \qquad \text{3. \textit{Multi-Index Power:}} \quad \text{For } a = (a^1, \dots, a^m) \in \mathbb{R}^m, \quad a^\alpha := (a^1)^{\alpha_1} (a^2)^{\alpha_2} \cdots (a^m)^{\alpha_m}, \\[2mm]
& \qquad \quad \text{where } 0^0 := 1 \text{ by convention inside every multi-index monomial (so } a^{(0, \dots, 0)} = 1 \text{ for all } a \in \mathbb{R}^m\text{).} \\[3mm]
& \qquad \text{4. \textit{Multi-Index Differential Operator:}} \quad \text{For an open set } G \subseteq \mathbb{R}^m, \text{ a function } f \in C^k(G, \mathbb{R}) \text{ (} k \in \mathbb{N}_0 \text{),} \\[2mm]
& \qquad \quad \text{and any multi-index } \alpha = (\alpha_1, \dots, \alpha_m) \in \mathbb{N}_0^m \text{ with } |\alpha| \le k: \\[3.5mm]
& \qquad \qquad D^\alpha f(x) := \frac{\partial^{|\alpha|} f}{(\partial x^1)^{\alpha_1} \cdots (\partial x^m)^{\alpha_m}}(x) = \partial_1^{\alpha_1} \cdots \partial_m^{\alpha_m} f(x), \\[3.5mm]
& \qquad \quad \text{where } \partial_i^0 \text{ denotes the identity operator and } D^{(0, \dots, 0)} f(x) := f(x). \text{ (By permutation invariance} \\[2mm]
& \qquad \quad \text{for } f \in C^k(G, \mathbb{R}), \text{ } D^\alpha f(x) \text{ equals every mixed partial derivative } \partial_{i_1 \dots i_{|\alpha|}} f(x) \text{ in which} \\[2mm]
& \qquad \quad \text{each coordinate } r \in \{1, \dots, m\} \text{ appears exactly } \alpha_r \text{ times.)}
\end{align}
$$

Counting the ordered $k$-tuples $(i_1, \dots, i_k) \in \{1, \dots, m\}^k$ with occupation counts $(\alpha_1, \dots, \alpha_m)$ recovers both the classical multinomial theorem and the compact multi-index representation of $(h^1 \partial_1 + \cdots + h^m \partial_m)^k f(x)$.

$$
\begin{align}
& \textbf{Proposition: Multinomial Expansion and Multi-Index Differential Formula} \\[5mm]
& \quad \text{Let } m, k \in \mathbb{N}. \\[3.5mm]
& \qquad \text{1. \textit{Multinomial Theorem:}} \quad \text{For every vector } a = (a^1, \dots, a^m) \in \mathbb{R}^m: \\[3.5mm]
& \qquad \qquad (a^1 + \cdots + a^m)^k = \sum_{|\alpha| = k} \frac{k!}{\alpha!}\,a^\alpha = \sum_{\alpha_1 + \cdots + \alpha_m = k} \frac{k!}{\alpha_1! \cdots \alpha_m!}\,(a^1)^{\alpha_1} \cdots (a^m)^{\alpha_m}. \\[3.5mm]
& \qquad \text{2. \textit{Multi-Index Directional Differential Identity:}} \quad \text{For any open set } G \subseteq \mathbb{R}^m, \text{ any function} \\[2mm]
& \qquad \quad f \in C^k(G, \mathbb{R}), \text{ any } x \in G, \text{ and any } h = (h^1, \dots, h^m) \in \mathbb{R}^m: \\[3.5mm]
& \qquad \qquad (h^1 \partial_1 + \cdots + h^m \partial_m)^k f(x) = \sum_{i_1 = 1}^m \cdots \sum_{i_k = 1}^m \partial_{i_1 \dots i_k} f(x)\,h^{i_1} \cdots h^{i_k} = \sum_{|\alpha| = k} \frac{k!}{\alpha!}\,D^\alpha f(x)\,h^\alpha.
\end{align}
$$
(see [[Proof of the Multinomial Expansion and Multi-Index Differential Formula]])

### Multivariate Taylor Expansions with Integral, Lagrange, and Peano Remainders
Applying the univariate Taylor formula with integral remainder ([[Chapter 3 - The Integral and the Derivative|Module 6, Chapter 3]]) to $\varphi(t) = f(x + th)$ on $[0, 1]$ yields the exact integral form of multivariate Taylor's theorem, from which both the Lagrange and Peano remainder forms follow directly.

$$
\begin{align}
& \textbf{Theorem: Multivariate Taylor's Formula with Integral Remainder} \\[5mm]
& \quad \text{Let } m, n \in \mathbb{N}, \text{ let } U(x) \subseteq \mathbb{R}^m \text{ be an open neighborhood of } x = (x^1, \dots, x^m) \in \mathbb{R}^m, \\[2mm]
& \quad \text{let } f \in C^n\bigl(U(x), \mathbb{R}\bigr), \text{ and let } h = (h^1, \dots, h^m) \in \mathbb{R}^m \text{ satisfy the closed segment containment } [x, x + h] \subseteq U(x). \\[3.5mm]
& \quad \text{Then:} \\[3.5mm]
& \qquad f(x + h) - f(x) = \sum_{k=1}^{n-1} \frac{1}{k!}\bigl(h^1 \partial_1 + \cdots + h^m \partial_m\bigr)^k f(x) + r_{n-1}(x; h) = \sum_{1 \le |\alpha| \le n - 1} \frac{1}{\alpha!}\,D^\alpha f(x)\,h^\alpha + r_{n-1}(x; h), \\[3.5mm]
& \quad \text{where the sum over } k \in \{1, \dots, n - 1\} \text{ is zero when } n = 1, \text{ and the \textit{integral remainder}} \\[2mm]
& \quad r_{n-1}(x; h) \text{ \textit{of degree} } n - 1 \text{ is given by:} \\[3.5mm]
& \qquad r_{n-1}(x; h) = \int_0^1 \frac{(1 - t)^{n-1}}{(n - 1)!}\,(h^1 \partial_1 + \cdots + h^m \partial_m)^n f(x + t h)\,dt = n \int_0^1 (1 - t)^{n-1} \sum_{|\alpha| = n} \frac{1}{\alpha!}\,D^\alpha f(x + t h)\,h^\alpha\,dt.
\end{align}
$$
(see [[Proof of the Multivariate Taylor Formula with Integral Remainder]])

>[!info]+ Remark: Index-Shift Bridge Between $r_{n-1}$ and Module 5/6's $r_n$
>In [[Chapter 3 - The Basic Theorems of Differential Calculus|Module 5, Chapter 3]] and [[Chapter 3 - The Integral and the Derivative|Module 6, Chapter 3]], a univariate function of class $C^{N+1}$ ($N \in \mathbb{N}_0$) produces a degree-$N$ Taylor polynomial whose remainder of derivative order $N + 1$ is denoted $r_N$. In the present multivariate formulation, $f \in C^n(U(x), \mathbb{R})$ ($n \in \mathbb{N}$) produces a degree-$(n - 1)$ polynomial with remainder $r_{n-1}(x; h)$ of derivative order $n$. Setting
>
>$$
>\begin{gather}
>N := n - 1 \in \mathbb{N}_0 \qquad (\text{equivalently, } n = N + 1 \in \mathbb{N}) \tag{11}
>\end{gather}
>$$
>
>aligns $f \in C^{N+1}(U(x), \mathbb{R})$ and $r_N(x; h)$ in step 11 identically with the single-variable indexing of Modules 5 and 6.

Evaluating the univariate Taylor remainder in Lagrange's form ([[Proof of Lagrange's Form of the Taylor Remainder]]) along $\varphi(t) = f(x + t h)$ compresses the integral remainder into a single intermediate derivative evaluation on the open segment $(x, x + h)$.

$$
\begin{align}
& \textbf{Corollary: Multivariate Taylor's Formula with Lagrange Remainder} \\[5mm]
& \quad \text{Under the hypotheses of Theorem: Multivariate Taylor's Formula with Integral Remainder} \\[2mm]
& \quad \bigl(m, n \in \mathbb{N},\; f \in C^n(U(x), \mathbb{R}),\; [x, x + h] \subseteq U(x)\bigr), \text{ for every } h \in \mathbb{R}^m \setminus \{0\} \text{ there exists } \theta \in (0, 1) \\[2mm]
& \quad \text{(depending on } x, h, n\text{) such that:} \\[3.5mm]
& \qquad f(x + h) - f(x) = \sum_{k=1}^{n-1} \frac{1}{k!}\bigl(h^1 \partial_1 + \cdots + h^m \partial_m\bigr)^k f(x) + r_{n-1}(x; h) = \sum_{1 \le |\alpha| \le n - 1} \frac{1}{\alpha!}\,D^\alpha f(x)\,h^\alpha + r_{n-1}(x; h), \\[3.5mm]
& \quad \text{where the \textit{Lagrange remainder} of degree } n - 1 \text{ is:} \\[3.5mm]
& \qquad r_{n-1}(x; h) = \frac{1}{n!}\bigl(h^1 \partial_1 + \cdots + h^m \partial_m\bigr)^n f(x + \theta h) = \sum_{|\alpha| = n} \frac{1}{\alpha!}\,D^\alpha f(x + \theta h)\,h^\alpha. \\[3.5mm]
& \quad \text{(When } h = 0\text{, } r_{n-1}(x; 0) = 0 \text{ holds identically for any } \theta \in (0, 1)\text{.)}
\end{align}
$$
(see [[Proof of the Multivariate Taylor Formula with Lagrange Remainder]])

When local asymptotic behavior as $h \to 0$ is needed without bounding derivatives across a finite segment, continuity of the $n$-th order partial derivatives at $x$ converts the $n$-th order Lagrange term evaluated at $x + \theta h$ into its value at $x$ up to an error of order $o(\|h\|_2^n)$.

$$
\begin{align}
& \textbf{Corollary: Multivariate Taylor's Formula with Peano Remainder} \\[5mm]
& \quad \text{Let } m, n \in \mathbb{N}, \text{ let } U(x) \subseteq \mathbb{R}^m \text{ be an open neighborhood of } x = (x^1, \dots, x^m) \in \mathbb{R}^m, \\[2mm]
& \quad \text{and let } f \in C^n\bigl(U(x), \mathbb{R}\bigr). \text{ Then as } h \to 0 \text{ in } \mathbb{R}^m \text{ (with } x + h \in U(x)\text{):} \\[3.5mm]
& \qquad f(x + h) - f(x) = \sum_{k=1}^{n} \frac{1}{k!}\bigl(h^1 \partial_1 + \cdots + h^m \partial_m\bigr)^k f(x) + o\bigl(\|h\|_2^n\bigr) = \sum_{1 \le |\alpha| \le n} \frac{1}{\alpha!}\,D^\alpha f(x)\,h^\alpha + o\bigl(\|h\|_2^n\bigr).
\end{align}
$$
(see [[Proof of the Multivariate Taylor Formula with Peano Remainder]])

>[!info]+ Remark: Advancing the Expansion Degree from $n - 1$ to $n$ Under Peano's Remainder
>Notice why *Corollary: Multivariate Taylor's Formula with Lagrange Remainder* terminates the explicit sum at degree $n - 1$ whereas *Corollary: Multivariate Taylor's Formula with Peano Remainder* includes degree $n$ under the same $f \in C^n(U(x), \mathbb{R})$ hypothesis. Subtracting the $n$-th order term evaluated at $x$ from the Lagrange remainder at $x + \theta_h h$ yields:
>
>$$
>\begin{gather}
>R_n(x; h) := \frac{1}{n!} \sum_{i_1, \dots, i_n = 1}^m \Bigl[\partial_{i_1 \dots i_n} f(x + \theta_h h) - \partial_{i_1 \dots i_n} f(x)\Bigr] h^{i_1} \cdots h^{i_n}. \tag{12}
>\end{gather}
>$$
>
>Because each $n$-th order partial derivative $\partial_{i_1 \dots i_n} f$ is continuous at $x$ (no $(n+1)$-th derivatives are required) and $|h^{i_1} \cdots h^{i_n}| \le \|h\|_2^n$, the bracketed difference in step 12 vanishes as $h \to 0$, forcing $R_n(x; h) = o(\|h\|_2^n)$. In particular, for $n = 2$ and $f \in C^2(U(x), \mathbb{R})$, Peano's expansion captures the full quadratic Taylor polynomial with $o(\|h\|_2^2)$ remainder.

>[!example]- Example: Electric Dipole Multipole Truncation Error via Mean-Value and Taylor–Lagrange Bounds (Electrostatics)
>**Premise:** In three-dimensional electrostatics with Coulomb constant $k_e = \frac{1}{4\pi\varepsilon_0} > 0$, an electric dipole of separation $d > 0$ and dipole moment $p := q d > 0$ consists of a point charge $+q$ located at $a_+ := \frac{d}{2} e_3 = (0, 0, \frac{d}{2})$ and a point charge $-q$ located at $a_- := -\frac{d}{2} e_3 = (0, 0, -\frac{d}{2})$. For any observation point $x = (x^1, x^2, x^3) \in \mathbb{R}^3$ satisfying $r := \|x\|_2 > \frac{d}{2}$, the exact electrostatic potential is:
>$$
>\begin{gather}
>\Phi(x) := k_e q\left(\frac{1}{\|x - a_+\|_2} - \frac{1}{\|x - a_-\|_2}\right). \tag{13}
>\end{gather}
>$$
>Fix $x \in \mathbb{R}^3$ with $r > \frac{d}{2}$ and polar angle $\vartheta \in [0, \pi]$ defined by $x^3 = r \cos\vartheta$, and define the source-point kernel $f : B(0; r) \to \mathbb{R}$ by $f(y) := \|x - y\|_2^{-1}$.
>1. Apply *Theorem: The Multivariate Mean-Value Theorem* to $f$ across the segment $[a_-, a_+] \subset B(0; r)$ to obtain a first-order exact representation of $\Phi(x)$ and prove the global decay bound $|\Phi(x)| \le \frac{k_e p}{(r - d/2)^2}$.
>2. Apply *Corollary: Multivariate Taylor's Formula with Lagrange Remainder* ($n = 3$) at $y = 0$ to both $f(a_+)$ and $f(a_-)$, demonstrate exact cancellation of the monopole ($0$-th order) and quadrupole ($2$-nd order) terms to isolate the pure dipole potential $\Phi_{\mathrm{dip}}(x) := \frac{k_e p \cos\vartheta}{r^2}$, and prove the certified octupole truncation bound:
>$$
>\begin{gather}
>\bigl|\Phi(x) - \Phi_{\mathrm{dip}}(x)\bigr| \le \frac{k_e p\,d^2}{4\bigl(r - d/2\bigr)^4}. \tag{14}
>\end{gather}
>$$
>3. Verify step 14 numerically when $d = 0.01\,\mathrm{m}$ and $r = 0.10\,\mathrm{m}$ along the dipole axis ($\vartheta = 0$) and at $\vartheta = \frac{\pi}{3}$.
>
>**Solution:**
>**Step 1: First-Order Mean-Value Representation and Far-Field Bound:**
>Because $r = \|x\|_2$, every $y \in B(0; r)$ satisfies $\|x - y\|_2 \ge \|x\|_2 - \|y\|_2 > 0$, so $f(y) = \bigl((x^1 - y^1)^2 + (x^2 - y^2)^2 + (x^3 - y^3)^2\bigr)^{-1/2}$ belongs to $C^\infty(B(0; r), \mathbb{R})$. Since $\|a_\pm\|_2 = \frac{d}{2} < r$, the closed segment $[a_-, a_+]$ lies in $B(0; r)$, with non-zero displacement $h := a_+ - a_- = d\,e_3 \neq 0$. Differentiating $f$ with respect to $y^3$ gives $\partial_3 f(y) = \frac{x^3 - y^3}{\|x - y\|_2^3}$. Applying *Theorem: The Multivariate Mean-Value Theorem* to $f$ on $[a_-, a_+]$ yields $\theta \in (0, 1)$ and $\xi := a_- + \theta h = \bigl(0, 0, (\theta - \frac{1}{2})d\bigr) \in B(0; r)$ such that:
>$$
>\begin{gather}
>\Phi(x) = k_e q\bigl(f(a_+) - f(a_-)\bigr) = k_e q\,df(\xi)(d e_3) = k_e q d\,\partial_3 f(\xi) = \frac{k_e p\,(x^3 - \xi^3)}{\|x - \xi\|_2^3}. \tag{15}
>\end{gather}
>$$
>Because $|x^3 - \xi^3| \le \|x - \xi\|_2$ and $\|\xi\|_2 = |\theta - \frac{1}{2}|d < \frac{d}{2}$ implies $\|x - \xi\|_2 \ge \|x\|_2 - \|\xi\|_2 > r - \frac{d}{2} > 0$, step 15 gives:
>$$
>\begin{gather}
>|\Phi(x)| \le \frac{k_e p}{\|x - \xi\|_2^2} \le \frac{k_e p}{\bigl(r - d/2\bigr)^2}. \tag{16}
>\end{gather}
>$$
>
>**Step 2: Second-Order Cancellation and Certified Lagrange Truncation Bound:**
>Compute the second and third $y^3$-derivatives of $f(y) = \|x - y\|_2^{-1}$ on $B(0; r)$:
>$$
>\begin{align}
>\partial_3 f(y) &= \frac{x^3 - y^3}{\|x - y\|_2^3}, \qquad \partial_{33} f(y) = \frac{3(x^3 - y^3)^2 - \|x - y\|_2^2}{\|x - y\|_2^5}, \nonumber \\[2mm]
>\partial_{333} f(y) &= \frac{3(x^3 - y^3)\bigl[5(x^3 - y^3)^2 - 3\|x - y\|_2^2\bigr]}{\|x - y\|_2^7}. \tag{17}
>\end{align}
>$$
>Applying *Corollary: Multivariate Taylor's Formula with Lagrange Remainder* of index $n = 3$ (degree $n - 1 = 2$) at $0 \in B(0; r)$ to $h_+ := +\frac{d}{2} e_3$ and $h_- := -\frac{d}{2} e_3$ (whose components $h_\pm^1 = h_\pm^2 = 0$ leave only $\partial_3, \partial_{33}, \partial_{333}$) yields $\theta_+, \theta_- \in (0, 1)$ with $\xi_\pm := \pm \theta_\pm \frac{d}{2} e_3$ such that:
>$$
>\begin{align}
>f(a_+) &= f(0) + \partial_3 f(0)\frac{d}{2} + \frac{1}{2}\partial_{33} f(0)\left(\frac{d}{2}\right)^2 + \frac{1}{6}\partial_{333} f(\xi_+)\left(\frac{d}{2}\right)^3, \nonumber \\[2mm]
>f(a_-) &= f(0) - \partial_3 f(0)\frac{d}{2} + \frac{1}{2}\partial_{33} f(0)\left(\frac{d}{2}\right)^2 - \frac{1}{6}\partial_{333} f(\xi_-)\left(\frac{d}{2}\right)^3. \tag{18}
>\end{align}
>$$
>Subtracting the two expansions in step 18 cancels both $f(0)$ and $\frac{1}{2}\partial_{33} f(0)(d/2)^2$ identically; substituting $\partial_3 f(0) = \frac{x^3}{r^3} = \frac{\cos\vartheta}{r^2}$ from step 17 into step 13 gives:
>$$
>\begin{gather}
>\Phi(x) = \frac{k_e p\cos\vartheta}{r^2} + \frac{k_e q d^3}{48}\bigl(\partial_{333} f(\xi_+) + \partial_{333} f(\xi_-)\bigr) = \Phi_{\mathrm{dip}}(x) + \frac{k_e p\,d^2}{48}\bigl(\partial_{333} f(\xi_+) + \partial_{333} f(\xi_-)\bigr). \tag{19}
>\end{gather}
>$$
>For any $y \in \overline{B}(0; d/2)$, setting $u := \frac{x^3 - y^3}{\|x - y\|_2} \in [-1, 1]$ expresses $|\partial_{333} f(y)| = \frac{|3u(5u^2 - 3)|}{\|x - y\|_2^4}$ in step 17. On $[-1, 1]$, the cubic $g(u) := 15u^3 - 9u$ has critical values $g(\pm 1/\sqrt{5}) = \mp \frac{6}{\sqrt{5}}$ and boundary values $g(\pm 1) = \pm 6$, forcing $|g(u)| \le 6$. Together with $\|x - \xi_\pm\|_2 \ge r - \|\xi_\pm\|_2 > r - \frac{d}{2}$, this bounds $|\partial_{333} f(\xi_\pm)| \le \frac{6}{(r - d/2)^4}$. Inserting both bounds into step 19 via the triangle inequality yields:
>$$
>\begin{gather}
>\bigl|\Phi(x) - \Phi_{\mathrm{dip}}(x)\bigr| \le \frac{k_e p\,d^2}{48}\left(\frac{6}{(r - d/2)^4} + \frac{6}{(r - d/2)^4}\right) = \frac{k_e p\,d^2}{4\bigl(r - d/2\bigr)^4}, \tag{20}
>\end{gather}
>$$
>proving step 14.
>
>**Step 3: Numerical Verification ($d = 0.01\,\mathrm{m}$, $r = 0.10\,\mathrm{m}$):**
>With $r - \frac{d}{2} = 0.095\,\mathrm{m}$, the certified upper bound in step 20 in units of $k_e q$ equals $\frac{d^3}{4(r - d/2)^4} = \frac{10^{-6}}{4(0.095)^4} \approx 3.0693 \times 10^{-3}\,\mathrm{m^{-1}}$. Evaluating step 13 and $\Phi_{\mathrm{dip}}$ directly in units of $k_e q$:
>- At $\vartheta = 0$ ($x^3 = 0.10$): $\frac{\Phi(x)}{k_e q} = \frac{1}{0.095} - \frac{1}{0.105} \approx 1.002506\,\mathrm{m^{-1}}$ versus $\frac{\Phi_{\mathrm{dip}}}{k_e q} = 1.000000\,\mathrm{m^{-1}}$, giving error $2.5063 \times 10^{-3} < 3.0693 \times 10^{-3}\,\mathrm{m^{-1}}$.
>- At $\vartheta = \frac{\pi}{3}$ ($x^3 = 0.05$): $\frac{\Phi(x)}{k_e q} = \frac{1}{\sqrt{0.0075 + 0.045^2}} - \frac{1}{\sqrt{0.0075 + 0.055^2}} \approx 0.498907\,\mathrm{m^{-1}}$ versus $\frac{\Phi_{\mathrm{dip}}}{k_e q} = 0.500000\,\mathrm{m^{-1}}$, giving error $1.0932 \times 10^{-3} < 3.0693 \times 10^{-3}\,\mathrm{m^{-1}}$.

---
# Interior Extrema, Hessian Classification, and Sylvester's Criterion
Having established first- and second-order Taylor approximations in $\mathbb{R}^m$, the calculus of real-valued functions turns to local and global extrema. In the absence of constraints, interior extrema occur at points where the first differential vanishes, and their local geometric character—minimum, maximum, or saddle—is governed by the quadratic form of the second-order Taylor term.

### Local Extrema, First-Order Conditions, and Multivariate Rolle's Theorem
Distinguishing interior extrema from boundary extrema is decisive because first-order derivative conditions apply only where displacements are unrestricted in every direction.

$$
\begin{align}
& \textbf{Definition: Local Extrema and Interior Extrema on Subsets of } \mathbb{R}^m \\[5mm]
& \quad \text{Let } m \in \mathbb{N}, \text{ let } E \subseteq \mathbb{R}^m \text{ be a non-empty subset, let } f : E \to \mathbb{R} \text{ be a real-valued function, and let } x_0 \in E. \\[3.5mm]
& \qquad \text{1. \textit{Local Maximum and Local Minimum:}} \quad f \text{ has a \textit{local maximum}} \text{ (resp. \textit{local minimum}}\text{) at } x_0 \text{ on } E \\[2mm]
& \qquad \quad \text{if there exists an open neighborhood } U(x_0) \subseteq \mathbb{R}^m \text{ of } x_0 \text{ such that } f(x) \le f(x_0) \text{ (resp. } f(x) \ge f(x_0)\text{)} \\[2mm]
& \qquad \quad \text{for all } x \in E \cap U(x_0). \text{ If } f(x) < f(x_0) \text{ (resp. } f(x) > f(x_0)\text{) for all } x \in \bigl(E \cap U(x_0)\bigr) \setminus \{x_0\}, \\[2mm]
& \qquad \quad \text{then } f \text{ has a \textit{strict local maximum} (resp. \textit{strict local minimum}) at } x_0. \\[3.5mm]
& \qquad \text{2. \textit{Local Extremum and Interior Extremum:}} \quad \text{Local maxima and local minima are collectively called} \\[2mm]
& \qquad \quad \text{\textit{local extrema} of } f. \text{ A local extremum } x_0 \in E \text{ is called an \textit{interior extremum} if } x_0 \in \operatorname{int}(E) \\[2mm]
& \qquad \quad \text{(so there exists } r > 0 \text{ with } B(x_0; r) \subseteq E \text{ on which the extremum inequality holds); otherwise,} \\[2mm]
& \qquad \quad x_0 \in E \cap \partial E \text{ is a \textit{boundary extremum}.} \\[3.5mm]
& \qquad \text{3. \textit{Global (Absolute) Extremum:}} \quad f \text{ has a \textit{global maximum} (resp. \textit{global minimum}) at } x_0 \in E \text{ if} \\[2mm]
& \qquad \quad f(x) \le f(x_0) \text{ (resp. } f(x) \ge f(x_0)\text{) for all } x \in E.
\end{align}
$$

Restricting a function with an interior extremum at $x_0 \in \operatorname{int}(E)$ to each coordinate line $t \mapsto x_0 + t e_i$ invokes the univariate Fermat lemma ([[Proof of Fermat's Interior Extremum Lemma]]), forcing every existing partial derivative—and hence the differential and gradient of [[Chapter 3 - The Basic Laws of Differentiation]]—to vanish at $x_0$.

$$
\begin{align}
& \textbf{Theorem: First-Order Necessary Condition for Interior Extrema (Multivariate Fermat's Lemma)} \\[5mm]
& \quad \text{Let } m \in \mathbb{N}, \text{ let } E \subseteq \mathbb{R}^m, \text{ let } x_0 = (x_0^1, \dots, x_0^m) \in \operatorname{int}(E) \text{ be an interior point of } E, \text{ and let } f : E \to \mathbb{R} \\[2mm]
& \quad \text{have a local extremum at } x_0. \text{ Then:} \\[3.5mm]
& \qquad \text{1. \textit{Partial-Derivative Condition:}} \quad \text{For every index } i \in \{1, \dots, m\} \text{ for which the partial derivative} \\[2mm]
& \qquad \quad \partial_i f(x_0) \text{ exists, } \frac{\partial f}{\partial x^i}(x_0) = 0. \text{ In particular, if all } m \text{ partial derivatives exist at } x_0, \text{ then} \\[3.5mm]
& \qquad \qquad \frac{\partial f}{\partial x^1}(x_0) = \cdots = \frac{\partial f}{\partial x^m}(x_0) = 0. \\[3.5mm]
& \qquad \text{2. \textit{Differential and Gradient Condition:}} \quad \text{If } f \text{ is differentiable at } x_0, \text{ then} \\[3.5mm]
& \qquad \qquad df(x_0) = 0 \in (T_{x_0}\mathbb{R}^m)' \qquad \text{and} \qquad \nabla f(x_0) = \operatorname{grad} f(x_0) = 0 \in T_{x_0}\mathbb{R}^m.
\end{align}
$$
(see [[Proof of the Multivariate First-Order Necessary Condition for Interior Extrema]])

>[!warning]+ Warning: Stationary Points Need Not Be Extrema and Boundary Extrema Escape Fermat's Condition
>Two complementary cautions govern *Theorem: First-Order Necessary Condition for Interior Extrema (Multivariate Fermat's Lemma)*:
>1. **Vanishing gradient is necessary, not sufficient:** The hyperbolic saddle $f(x^1, x^2) := (x^1)^2 - (x^2)^2$ on $\mathbb{R}^2$ satisfies $\nabla f(0, 0) = (0, 0)$, yet attains arbitrarily close positive values $f(t, 0) = t^2 > 0$ and negative values $f(0, t) = -t^2 < 0$. Similarly, $g(x^1, x^2) := (x^1)^3 + (x^2)^3$ has $\nabla g(0, 0) = (0, 0)$ without any local extremum at the origin.
>2. **Boundary and non-differentiable extrema:** On the closed unit disk $E := \overline{B}(0; 1) \subset \mathbb{R}^2$, the linear function $f(x^1, x^2) := x^1$ satisfies $\nabla f \equiv (1, 0) \neq 0$ everywhere, attaining its global maximum at $(1, 0) \in \partial E$ and global minimum at $(-1, 0) \in \partial E$. Moreover, at an interior point $x_0 \in \operatorname{int}(E)$ where $f$ is non-differentiable—such as the cone $h(x^1, x^2) := \|x\|_2$ at $(0, 0)$—an interior minimum can occur where partial derivatives fail to exist.

Combining compactness of the closure $\overline{G}$ of a bounded open set $G \subset \mathbb{R}^m$ with Weierstrass's extreme-value theorem ([[Proof of the Global Properties of Continuous Mappings on Compact Sets]]) and Multivariate Fermat's Lemma yields the multivariate generalization of Rolle's theorem.

$$
\begin{align}
& \textbf{Theorem: Multivariate Rolle's Theorem on Bounded Open Sets} \\[5mm]
& \quad \text{Let } m \in \mathbb{N}, \text{ let } G \subset \mathbb{R}^m \text{ be a non-empty bounded open set (in particular, an open ball } B(x_0; r) \\[2mm]
& \quad \text{with } r > 0\text{), and let } \overline{G} = G \cup \partial G \text{ denote its closure in } \mathbb{R}^m. \text{ Suppose } f : \overline{G} \to \mathbb{R} \text{ is continuous on } \overline{G}, \\[2mm]
& \quad \text{constant on the boundary } \partial G \text{ (in particular, } f(x) = 0 \text{ for all } x \in \partial G\text{), and differentiable at every} \\[2mm]
& \quad \text{point of } G \text{ (or possesses all } m \text{ partial derivatives at every point of } G\text{).} \\[3.5mm]
& \quad \text{Then there exists at least one interior point } \xi \in G \text{ such that } \xi \text{ is a critical point of } f\text{:} \\[3.5mm]
& \qquad \qquad \frac{\partial f}{\partial x^1}(\xi) = \cdots = \frac{\partial f}{\partial x^m}(\xi) = 0 \qquad \bigl(\text{and } df(\xi) = 0 \text{ whenever } f \text{ is differentiable on } G\bigr).
\end{align}
$$
(see [[Proof of the Multivariate Rolle Theorem on Bounded Open Sets]])

### Critical Points, Hessian Matrix, and Second-Order Conditions
At a stationary point $x_0 \in \operatorname{int}(E)$ where $f \in C^2(U(x_0), \mathbb{R})$ and $\nabla f(x_0) = 0$, the first-order term of Peano's Taylor expansion vanishes identically, leaving the local increment $f(x_0 + h) - f(x_0)$ governed to second order by the quadratic form of the *Hessian matrix* $H_f(x_0)$.

$$
\begin{align}
& \textbf{Definition: Critical Points, Stationary Points, Hessian Matrix, and Definiteness} \\[5mm]
& \quad \text{Let } m, n \in \mathbb{N}, \text{ let } E \subseteq \mathbb{R}^m, \text{ and let } x_0 \in \operatorname{int}(E) \text{ be an interior point of } E. \\[3.5mm]
& \qquad \text{1. \textit{Critical Point of a Mapping:}} \quad \text{If } f : E \to \mathbb{R}^n \text{ is differentiable at } x_0, \text{ then } x_0 \text{ is a \textit{critical point}} \\[2mm]
& \qquad \quad \text{(or \textit{singular point}) of } f \text{ if } \operatorname{rank} J_f(x_0) < \min\{m, n\} \text{ (the differential } df(x_0) \text{ fails to have maximal rank).} \\[3.5mm]
& \qquad \text{2. \textit{Stationary Point of a Scalar Function:}} \quad \text{When } n = 1 \text{ (} f : E \to \mathbb{R} \text{), } x_0 \text{ is a \textit{critical point} (equivalently,} \\[2mm]
& \qquad \quad \text{a \textit{stationary point}) of } f \text{ if and only if } \partial_1 f(x_0) = \cdots = \partial_m f(x_0) = 0 \text{ (equivalently, } df(x_0) = 0 \text{ and } \nabla f(x_0) = 0\text{).} \\[3.5mm]
& \qquad \text{3. \textit{Hessian Matrix and Second-Order Quadratic Form:}} \quad \text{Suppose } f : U(x_0) \to \mathbb{R} \text{ possesses all second-order} \\[2mm]
& \qquad \quad \text{partial derivatives } \partial_{ij} f(x_0) \text{ at } x_0 \text{ (in particular, } f \in C^2(U(x_0), \mathbb{R})\text{). The \textit{Hessian matrix} of } f \text{ at } x_0 \text{ is:} \\[3.5mm]
& \qquad \qquad H_f(x_0) := \bigl(\partial_{ij} f(x_0)\bigr)_{i,j=1}^m = \begin{pmatrix} \partial_{11} f(x_0) & \cdots & \partial_{1m} f(x_0) \\ \vdots & \ddots & \vdots \\ \partial_{m1} f(x_0) & \cdots & \partial_{mm} f(x_0) \end{pmatrix} \in \mathbb{R}^{m, m}. \\[3.5mm]
& \qquad \quad \text{Whenever } f \in C^2\bigl(U(x_0), \mathbb{R}\bigr), \text{ } H_f(x_0) \text{ is symmetric } \bigl(H_f(x_0)^{\mathrm{t}} = H_f(x_0)\bigr) \text{ by Clairaut's Theorem, and induces} \\[2mm]
& \qquad \quad \text{the \textit{Hessian quadratic form} } q_{H_f(x_0)}(h) := h^{\mathrm{t}} H_f(x_0) h = \sum_{i,j=1}^m \partial_{ij} f(x_0)\,h^i h^j = \partial_{ij} f(x_0)\,h^i h^j \text{ on } \mathbb{R}^m. \\[3.5mm]
& \qquad \text{4. \textit{Definiteness of Real Symmetric Matrices and Quadratic Forms:}} \quad \text{Let } A = (a_{ij}) \in \mathbb{R}^{m, m} \text{ satisfy } A^{\mathrm{t}} = A \\[2mm]
& \qquad \quad \text{with quadratic form } q_A(h) := h^{\mathrm{t}} A h = a_{ij} h^i h^j \text{ on } \mathbb{R}^m. \text{ Then } A \text{ (and } q_A\text{) is:} \\[2mm]
& \qquad \quad \text{(a) \textit{positive definite}} \text{ (} A \succ 0 \text{) if } q_A(h) > 0 \text{ for all } h \in \mathbb{R}^m \setminus \{0\}; \\[2mm]
& \qquad \quad \text{(b) \textit{negative definite}} \text{ (} A \prec 0 \text{) if } q_A(h) < 0 \text{ for all } h \in \mathbb{R}^m \setminus \{0\}; \\[2mm]
& \qquad \quad \text{(c) \textit{positive semidefinite}} \text{ (} A \succeq 0 \text{) if } q_A(h) \ge 0 \text{ for all } h \in \mathbb{R}^m; \\[2mm]
& \qquad \quad \text{(d) \textit{negative semidefinite}} \text{ (} A \preceq 0 \text{) if } q_A(h) \le 0 \text{ for all } h \in \mathbb{R}^m; \\[2mm]
& \qquad \quad \text{(e) \textit{indefinite}} \text{ if there exist } h_+, h_- \in \mathbb{R}^m \text{ such that } q_A(h_+) > 0 \text{ and } q_A(h_-) < 0.
\end{align}
$$

>[!danger]+ Intuition: Local Curvature via the Second-Order Quadratic Form
>At a stationary point $x_0$, the tangent plane is horizontal, so local ascent or descent is controlled by curvature: $f(x_0 + h) - f(x_0) \approx \frac{1}{2} h^{\mathrm{t}} H_f(x_0) h$. Along every unit direction $u \in S(0; 1)$, $q_{H_f(x_0)}(u)$ measures the directional second derivative. If that curvature is uniformly positive across the compact sphere $S(0; 1)$, the graph curves upward into a local bowl; if uniformly negative, into a local dome; and if positive in one direction yet negative in another, into a saddle.

>[!info]+ Remark: Alignment with Linear Analysis Operator and Bilinear-Form Definiteness
>Identifying a symmetric matrix $A \in \mathbb{R}^{m, m}$ with the self-adjoint operator $T_A(h) := A h$ under the standard Euclidean inner product $\langle u, v \rangle = u^{\mathrm{t}} v$ directly links Part 4 of *Definition: Critical Points, Stationary Points, Hessian Matrix, and Definiteness* to Linear Analysis:
>1. In [[Chapter 3 - Positive Operators|Linear Analysis, Module 7]], a self-adjoint operator $T$ satisfying $\langle T h, h \rangle \ge 0$ for all $h$ is called a *positive operator* (matching *positive semidefinite* $A \succeq 0$), while an invertible positive operator satisfies $\langle T h, h \rangle > 0$ for all $h \neq 0$ (matching *positive definite* $A \succ 0$ as defined in [[Chapter 4 - Isometries, Unitary Operators, and Matrix Factorization|Linear Analysis, Module 7]]).
>2. Under the symmetric bilinear form $\beta_A(u, v) := u^{\mathrm{t}} A v$ ([[Chapter 1 - Bilinear Forms and Quadratic Forms|Linear Analysis, Module 9]]), definiteness corresponds to the Sylvester inertia triple $(n_+, n_-, n_0)$: positive definite means $(m, 0, 0)$, negative definite means $(0, m, 0)$, positive semidefinite means $n_- = 0$, negative semidefinite means $n_+ = 0$, and indefinite means both $n_+ \ge 1$ and $n_- \ge 1$.

Just as $f'(x_0) = 0$ is necessary for a univariate interior extremum and $f''(x_0) \ge 0$ (resp. $\le 0$) is necessary at a $C^2$ minimum (resp. maximum), semidefiniteness of the Hessian matrix is a second-order necessary condition for any $C^2$ interior extremum in $\mathbb{R}^m$.

$$
\begin{align}
& \textbf{Proposition: Second-Order Necessary Condition for Interior Extrema} \\[5mm]
& \quad \text{Let } m \in \mathbb{N}, \text{ let } E \subseteq \mathbb{R}^m, \text{ let } x_0 \in \operatorname{int}(E), \text{ and suppose } f \in C^2\bigl(U(x_0), \mathbb{R}\bigr) \text{ on an open} \\[2mm]
& \quad \text{neighborhood } U(x_0) \subseteq E \text{ of } x_0. \text{ Then:} \\[3.5mm]
& \qquad \text{1. If } f \text{ has a local minimum at } x_0, \text{ then } \nabla f(x_0) = 0 \text{ and the Hessian matrix } H_f(x_0) \text{ is positive semidefinite:} \\[3.5mm]
& \qquad \qquad h^{\mathrm{t}} H_f(x_0) h = \sum_{i,j=1}^m \frac{\partial^2 f}{\partial x^i \partial x^j}(x_0)\,h^i h^j \ge 0 \qquad \text{for all } h \in \mathbb{R}^m. \\[3.5mm]
& \qquad \text{2. If } f \text{ has a local maximum at } x_0, \text{ then } \nabla f(x_0) = 0 \text{ and the Hessian matrix } H_f(x_0) \text{ is negative semidefinite:} \\[3.5mm]
& \qquad \qquad h^{\mathrm{t}} H_f(x_0) h = \sum_{i,j=1}^m \frac{\partial^2 f}{\partial x^i \partial x^j}(x_0)\,h^i h^j \le 0 \qquad \text{for all } h \in \mathbb{R}^m.
\end{align}
$$
(see [[Proof of the Multivariate Second-Order Necessary Condition for Interior Extrema]])

Strengthening semidefiniteness to strict definiteness—or diagnosing indefiniteness—produces the multivariate second-derivative test, whose proof uses compactness of the unit sphere $S(0; 1) \subset \mathbb{R}^m$ to obtain a uniform non-zero quadratic bound across all directions simultaneously.

$$
\begin{align}
& \textbf{Theorem: Second-Order Sufficient Conditions for Interior Extrema (Hessian Test)} \\[5mm]
& \quad \text{Let } m \in \mathbb{N}, \text{ let } U(x_0) \subseteq \mathbb{R}^m \text{ be an open neighborhood of } x_0 \in \mathbb{R}^m, \text{ and let } f \in C^2\bigl(U(x_0), \mathbb{R}\bigr) \\[2mm]
& \quad \text{have } x_0 \text{ as a critical (stationary) point } \bigl(\nabla f(x_0) = 0\text{, i.e., } df(x_0) = 0\bigr). \text{ Let } q_{H_f(x_0)}(h) := h^{\mathrm{t}} H_f(x_0) h \\[2mm]
& \quad = \sum_{i,j=1}^m \frac{\partial^2 f}{\partial x^i \partial x^j}(x_0)\,h^i h^j \text{ denote the Hessian quadratic form of } f \text{ at } x_0. \text{ Then:} \\[3.5mm]
& \qquad \text{1. If } H_f(x_0) \text{ is positive definite, then } x_0 \text{ is a strict local minimum of } f. \\[2mm]
& \qquad \text{2. If } H_f(x_0) \text{ is negative definite, then } x_0 \text{ is a strict local maximum of } f. \\[2mm]
& \qquad \text{3. If } H_f(x_0) \text{ is indefinite (assumes both positive and negative values on } \mathbb{R}^m\text{),} \\[2mm]
& \qquad \quad \text{then } x_0 \text{ is not a local extremum of } f \text{ (} x_0 \text{ is a \textit{saddle point}).}
\end{align}
$$
(see [[Proof of the Multivariate Second-Derivative Test for Local Extrema]])

>[!warning]+ Warning: Inconclusiveness in the Semidefinite Case
>When $H_f(x_0)$ is positive semidefinite with a non-zero kernel ($\det H_f(x_0) = 0$, $H_f(x_0) \succeq 0$ without $H_f(x_0) \succ 0$) or negative semidefinite with a non-zero kernel, *Theorem: Second-Order Sufficient Conditions for Interior Extrema (Hessian Test)* is inconclusive: higher-order terms in the Taylor expansion govern the local geometry. Specifically, on $\mathbb{R}^2$, all three smooth polynomials:
>
>$$
>\begin{gather}
>f_1(x^1, x^2) := (x^1)^4 + (x^2)^4, \qquad f_2(x^1, x^2) := -(x^1)^4 - (x^2)^4, \qquad f_3(x^1, x^2) := (x^1)^4 - (x^2)^4 \tag{21}
>\end{gather}
>$$
>
>satisfy $\nabla f_k(0, 0) = 0$ and $H_{f_k}(0, 0) = 0$ ($k \in \{1, 2, 3\}$), yet step 21 exhibits a strict local minimum for $f_1$, a strict local maximum for $f_2$, and a saddle for $f_3$.

In dimension $m = 1$, Taylor's theorem of arbitrary order determines whether a degenerate critical point is a local extremum along the real line ([[Chapter 4 - The Study of Functions Using Methods of Differential Calculus|Module 5, Chapter 4]]). In dimension $m \ge 2$, checking every straight ray $t \mapsto x_0 + t v$ one direction at a time can fail completely: Peano's quartic saddle surface achieves a strict local minimum along *every* straight line through $(0, 0)$, yet drops strictly below $0$ inside the curved parabolic wedge $(x^1)^2 < x^2 < 3(x^1)^2$.

$$
\begin{align}
& \textbf{Proposition: Failure of Linewise Directional Tests for Multivariate Extrema} \\[5mm]
& \quad \text{Possessing a strict local minimum along every straight line passing through a critical point } x_0 \in \mathbb{R}^m \\[2mm]
& \quad \text{(} m \ge 2 \text{) does not suffice for } f \text{ to have a local extremum at } x_0, \text{ even for smooth polynomials.} \\[3.5mm]
& \quad \text{Explicitly, Peano's surface } f : \mathbb{R}^2 \to \mathbb{R} \text{ defined by} \\[3.5mm]
& \qquad \qquad f(x^1, x^2) := \bigl(x^2 - (x^1)^2\bigr)\bigl(x^2 - 3(x^1)^2\bigr) \\[3.5mm]
& \quad \text{satisfies both of the following properties:} \\[3.5mm]
& \qquad \text{1. For every non-zero direction vector } v = (v^1, v^2) \in \mathbb{R}^2 \setminus \{(0, 0)\}, \text{ the straight-line restriction} \\[2mm]
& \qquad \quad \varphi_v(t) := f(t v^1, t v^2) \text{ has a strict local minimum at } t = 0. \\[3.5mm]
& \qquad \text{2. Nevertheless, } (0, 0) \text{ is not a local extremum of } f\text{: every open ball } B\bigl((0, 0); \delta\bigr) \text{ (} \delta > 0 \text{)} \\[2mm]
& \qquad \quad \text{contains points where } f > 0 \text{ and points inside the parabolic wedge } (x^1)^2 < x^2 < 3(x^1)^2 \text{ where } f < 0.
\end{align}
$$
(see [[Proof of Failure of Linewise Directional Tests for Multivariate Extrema]])

##### Peano's Saddle Wedge $(x^2 - (x^1)^2)(x^2 - 3(x^1)^2)$ Versus Straight Rays
```easy-tikz
title $\text{Peano Saddle Wedge } (x^2 - (x^1)^2)(x^2 - 3(x^1)^2) < 0 \text{ vs. Straight Lines}$
xlabel $x^1$
ylabel $x^2$
show x from -1.5 to 2.0 and y from -0.4 to 1.9
axes on the center
size 12 x 8
plot x^2 from x = -1.3 to 1.3, in teal, very thick
plot 3*x^2 from x = -0.78 to 0.78, in orange, very thick
plot 2*x^2 from x = -0.95 to 0.95, in red, dashed
plot 1.2*x from x = -0.28 to 1.25, in green, thick
plot -0.8*x from x = -1.25 to 0.42, in purple, thick
draw a point at (0.0, 0.0) with label $(0, 0)$, in purple
draw a point at (0.7, 0.98) with label $x^2 = 2(x^1)^2 \;\; (f = -(x^1)^4 < 0)$, in red
draw a point at (0.2, 0.24) with label $x^2 = m x^1 \;\; (f > 0 \text{ near } 0)$, in green
draw a point at (-0.7, 1.47) with label $x^2 = 3(x^1)^2 \;\; (f = 0)$, in orange
draw a point at (1.15, 1.3225) with label $x^2 = (x^1)^2 \;\; (f = 0)$, in teal
```

### Sylvester's Criterion and Global Extrema Under Coercivity
Testing positive or negative definiteness directly from the definition $h^{\mathrm{t}} A h > 0$ (or $< 0$) for all $h \neq 0$ requires checking infinitely many vectors. *Sylvester's Criterion* replaces that check with a finite sequence of $m$ determinant inequalities on the *leading principal minors* of the symmetric matrix $A$.

$$
\begin{align}
& \textbf{Theorem: Sylvester's Criterion for Positive and Negative Definiteness} \\[5mm]
& \quad \text{Let } m \in \mathbb{N} \text{ and let } A = (a_{ij}) \in \mathbb{R}^{m, m} \text{ be a real symmetric matrix } (A^{\mathrm{t}} = A) \text{ with associated} \\[2mm]
& \quad \text{quadratic form } q_A(h) := h^{\mathrm{t}} A h = a_{ij} h^i h^j \text{ on } \mathbb{R}^m. \text{ For each } k \in \{1, \dots, m\}, \text{ let } A_k := (a_{ij})_{i,j=1}^k \in \mathbb{R}^{k, k} \\[2mm]
& \quad \text{denote the } k\text{-th leading principal submatrix of } A \text{ and let} \\[3.5mm]
& \qquad \qquad \Delta_k := \det A_k = \det \begin{pmatrix} a_{11} & \cdots & a_{1k} \\ \vdots & \ddots & \vdots \\ a_{k1} & \cdots & a_{kk} \end{pmatrix} \qquad \bigl(k \in \{1, \dots, m\}\bigr) \\[3.5mm]
& \quad \text{denote its } k\text{-th \textit{leading principal minor}. Then:} \\[3.5mm]
& \qquad \text{1. \textit{Positive Definiteness:}} \quad A \text{ is positive definite if and only if every leading principal minor is strictly positive:} \\[3.5mm]
& \qquad \qquad \Delta_k > 0 \qquad \text{for all } k \in \{1, \dots, m\}. \\[3.5mm]
& \qquad \text{2. \textit{Negative Definiteness:}} \quad A \text{ is negative definite if and only if the leading principal minors strictly alternate} \\[2mm]
& \qquad \quad \text{in sign beginning with } \Delta_1 < 0\text{:} \\[3.5mm]
& \qquad \qquad (-1)^k \Delta_k > 0 \qquad \text{for all } k \in \{1, \dots, m\} \qquad \bigl(\Delta_1 < 0,\; \Delta_2 > 0,\; \Delta_3 < 0,\; \dots\bigr).
\end{align}
$$
(see [[Proof of Sylvester's Criterion for Positive and Negative Definiteness]])

>[!warning]+ Warning: Non-Negativity of Leading Principal Minors Does Not Characterize Semidefiniteness
>While strict positivity of the $m$ leading principal minors $\Delta_1, \dots, \Delta_m$ characterizes positive definiteness, replacing $> 0$ with $\ge 0$ does *not* characterize positive semidefiniteness. Consider the pair of diagonal matrices:
>
>$$
>\begin{gather}
>A := \begin{pmatrix} 0 & 0 \\ 0 & -1 \end{pmatrix}, \qquad -A = \begin{pmatrix} 0 & 0 \\ 0 & 1 \end{pmatrix}. \tag{22}
>\end{gather}
>$$
>
>For $A$ in step 22, the leading principal minors satisfy $\Delta_1 = 0 \ge 0$ and $\Delta_2 = 0 \ge 0$, yet $q_A(0, 1) = -1 < 0$, so $A$ is negative semidefinite rather than positive semidefinite. Symmetrically, $-A$ satisfies $(-1)^1 \Delta_1 = 0 \ge 0$ and $(-1)^2 \Delta_2 = 0 \ge 0$, yet $q_{-A}(0, 1) = +1 > 0$. Positive semidefiniteness of $A \in \mathbb{R}^{m, m}$ instead requires $\det A_{J, J} \ge 0$ for *all* $2^m - 1$ non-empty principal submatrices $J \subseteq \{1, \dots, m\}$.

In single-variable calculus, a continuous function on $\mathbb{R}$ possessing a unique local extremum must attain a global extremum there because no intermediate turning point exists to reverse monotonicity. In dimension $m \ge 2$, this principle breaks down completely unless escape to infinity—or to the boundary of an open domain $G$—is prevented by *coercivity* or by trapping sublevel sets inside a compact subset $K \subseteq G$ ([[Proof of the Sublevel, Level, and Coercive Compactness Properties of Continuous Functions]]).

$$
\begin{align}
& \textbf{Proposition: Global Extremum Characterization via Coercivity and Unique Critical Points} \\[5mm]
& \quad \text{Let } m \in \mathbb{N}. \\[3.5mm]
& \qquad \text{1. \textit{Coercive Global Minimum on } } \mathbb{R}^m\text{:} \quad \text{Let } f : \mathbb{R}^m \to \mathbb{R} \text{ be differentiable on } \mathbb{R}^m \text{ and coercive} \\[2mm]
& \qquad \quad \bigl(\lim_{x \to \infty} f(x) = +\infty\text{, i.e., } \lim_{\|x\|_2 \to +\infty} f(x) = +\infty\bigr). \text{ Then } f \text{ attains a global minimum on } \mathbb{R}^m, \\[2mm]
& \qquad \quad \text{and every global minimum is a critical point of } f. \text{ In particular, if } f \text{ is coercive and has a unique} \\[2mm]
& \qquad \quad \text{critical point } x_0 \in \mathbb{R}^m, \text{ then } x_0 \text{ is the unique global minimum of } f \text{ on } \mathbb{R}^m. \\[3.5mm]
& \qquad \text{2. \textit{Anti-Coercive Global Maximum on } } \mathbb{R}^m\text{:} \quad \text{Symmetrically, if } f : \mathbb{R}^m \to \mathbb{R} \text{ is differentiable on } \mathbb{R}^m \\[2mm]
& \qquad \quad \text{with } \lim_{x \to \infty} f(x) = -\infty \text{ and has a unique critical point } x_0 \in \mathbb{R}^m, \text{ then } x_0 \text{ is its unique global maximum.} \\[3.5mm]
& \qquad \text{3. \textit{Open-Domain Compact-Sublevel / Superlevel Reduction:}} \quad \text{Let } G \subseteq \mathbb{R}^m \text{ be open, let } f : G \to \mathbb{R} \\[2mm]
& \qquad \quad \text{be differentiable on } G, \text{ and suppose there exist a point } a \in G \text{ and a compact subset } K \subseteq G \text{ such that} \\[2mm]
& \qquad \quad f(x) > f(a) \text{ for all } x \in G \setminus K \text{ (resp. } f(x) < f(a) \text{ for all } x \in G \setminus K\text{). Then } f \text{ attains a global minimum} \\[2mm]
& \qquad \quad \text{(resp. global maximum) on } G; \text{ if } f \text{ has a unique critical point } x_0 \in G, \text{ then } x_0 \text{ is that unique global extremum.}
\end{align}
$$
(see [[Proof of Global Extremum Characterization via Coercivity and Unique Critical Points]])

>[!warning]+ Warning: Failure of Unboundedness Above Without Coercivity
>Merely assuming that $f : \mathbb{R}^m \to \mathbb{R}$ is smooth, has a unique critical point $x_0$, and is unbounded above (or attains a strict local minimum at $x_0$) does *not* ensure that $x_0$ is a global minimum when coercivity fails. Consider the smooth polynomial on $\mathbb{R}^2$:
>
>$$
>\begin{gather}
>f(x^1, x^2) := (x^1)^2 + (1 - x^1)^3 (x^2)^2. \tag{23}
>\end{gather}
>$$
>
>Its partial derivatives are $\partial_1 f(x^1, x^2) = 2x^1 - 3(1 - x^1)^2 (x^2)^2$ and $\partial_2 f(x^1, x^2) = 2(1 - x^1)^3 x^2$. Setting $\partial_2 f = 0$ forces either $x^2 = 0$ (which gives $\partial_1 f = 2x^1 = 0$, hence $x^1 = 0$) or $x^1 = 1$ (which gives $\partial_1 f = 2 \neq 0$). Thus $(0, 0)$ is the *unique* critical point of $f$ on $\mathbb{R}^2$, and $H_f(0, 0) = 2 I_2 \succ 0$ makes $(0, 0)$ a strict local minimum. Moreover, $f(x^1, 0) = (x^1)^2 \to +\infty$ as $|x^1| \to \infty$, so $f$ in step 23 is unbounded above. Yet along the vertical line $x^1 = 2$, $f(2, x^2) = 4 - (x^2)^2 \to -\infty$ as $|x^2| \to \infty$, so $f$ has no global minimum on $\mathbb{R}^2$.

>[!question]+ Application: Huygens' Elastic-Collision Velocity Maximization on an Open Simplex
>Suppose a sphere of fixed mass $m_0 > 0$ moving with initial velocity $v_0 > 0$ initiates a collinear chain of $n$ perfectly elastic binary collisions through $n - 1$ initially stationary intermediate spheres of masses $(m_1, \dots, m_{n-1}) \in G := (0, \infty)^{n-1}$ onto a final stationary sphere of fixed mass $m_n > 0$. By momentum and kinetic-energy conservation in each collision, the terminal velocity of the $n$-th sphere is:
>
>$$
>\begin{gather}
>v_n(m_1, \dots, m_{n-1}) = \frac{2^n v_0}{F(m_1, \dots, m_{n-1})}, \qquad F(m_1, \dots, m_{n-1}) := \prod_{k=1}^n \left(1 + \frac{m_k}{m_{k-1}}\right). \tag{24}
>\end{gather}
>$$
>
>Maximizing $v_n$ over $G$ is equivalent to minimizing $F$ (or $\ln F$) in step 24. Differentiating $\ln F$ with respect to each $m_j$ ($j \in \{1, \dots, n - 1\}$) yields:
>
>$$
>\frac{\partial (\ln F)}{\partial m_j}(m) = \frac{m_j^2 - m_{j-1} m_{j+1}}{m_j (m_{j-1} + m_j)(m_j + m_{j+1})}.
>$$
>
>Setting $\nabla(\ln F)(m) = 0$ forces $m_j^2 = m_{j-1} m_{j+1}$ for every $j$, uniquely identifying the geometric progression $m_j^* := m_0 (m_n / m_0)^{j/n}$ (which, whenever $m_0 < m_n$, lies strictly inside the open ordered simplex $m_0 < m_1 < \dots < m_{n-1} < m_n$). Setting $M_0 := F(m^*) = \bigl(1 + (m_n / m_0)^{1/n}\bigr)^n > 1$, every factor of $F$ exceeds $1$, so any $m \in G$ satisfying $F(m) \le M_0$ must obey $m_k / m_{k-1} \le M_0 - 1$ for all $k \in \{1, \dots, n\}$, trapping $m$ inside the compact block $K := \prod_{j=1}^{n-1} \bigl[\frac{1}{2} m_n (M_0 - 1)^{-(n-j)},\; 2 m_0 (M_0 - 1)^j\bigr] \subset G$ with $F(m) > F(m^*)$ on $G \setminus K$. Part 3 of *Proposition: Global Extremum Characterization via Coercivity and Unique Critical Points* therefore certifies $m^*$ as the unique global maximizer on $G$, achieving $v_{n,\max} = v_0 \bigl(\frac{2}{1 + (m_n/m_0)^{1/n}}\bigr)^n$.

>[!example]- Example: Three-Dimensional Crystal Lattice Potential Expansion and Sylvester Stability (Solid-State Physics)
>**Premise:** In solid-state lattice dynamics, an interstitial impurity atom undergoes small Cartesian displacements $x = (x^1, x^2, x^3) \in \mathbb{R}^3$ (dimensionless lattice units) around a non-cubic crystal equilibrium site $x_0 = (0, 0, 0)$ under a smooth potential energy field $V_\lambda : \mathbb{R}^3 \to \mathbb{R}$ parameterized by a uniaxial softening modulus $\lambda \in \mathbb{R}$ and characteristic energy scale $V_0 > 0$:
>$$
>\begin{gather}
>V_\lambda(x^1, x^2, x^3) := V_0 \left[ \frac{1}{2}\Bigl(2(x^1)^2 + (3 - 2\lambda)(x^2)^2 + 4(x^3)^2 + 2 x^1 x^2 - 2 x^1 x^3 + 2 x^2 x^3\Bigr) + \frac{1}{6}(x^1)^3 - \frac{1}{2} x^1 (x^2)^2 + \cosh(x^3) - 1 - \frac{1}{2}(x^3)^2 \right]. \tag{25}
>\end{gather}
>$$
>1. Verify that $x_0 = (0, 0, 0)$ is a critical point of $V_\lambda$ for every $\lambda \in \mathbb{R}$, construct the $3$-by-$3$ Hessian matrix $H_{V_\lambda}(0)$ and compute the Laplacian $\Delta V_0(0)$ at $\lambda = 0$, and write the explicit third-order Taylor expansion of $V_0(h)$ around $(0, 0, 0)$ with Peano remainder via *Proposition: Multinomial Expansion and Multi-Index Differential Formula* and *Corollary: Multivariate Taylor's Formula with Peano Remainder*.
>2. Apply *Theorem: Sylvester's Criterion for Positive and Negative Definiteness* and *Theorem: Second-Order Sufficient Conditions for Interior Extrema (Hessian Test)* at $\lambda = 0$ to certify that $(0, 0, 0)$ is a strict local minimum (mechanically stable lattice site).
>3. Determine the exact threshold $\lambda_{\mathrm{crit}}$ at which Sylvester's leading principal minors signal loss of stability, and classify $(0, 0, 0)$ when $\lambda > \lambda_{\mathrm{crit}}$.
>
>**Solution:**
>**Step 1: Critical-Point Check, Hessian Matrix, and Third-Order Multi-Index Taylor Expansion:**
>Because $V_\lambda$ in step 25 is a sum of polynomials and $\cosh(x^3)$, $V_\lambda \in C^\infty(\mathbb{R}^3, \mathbb{R})$. Computing first partial derivatives yields:
>$$
>\begin{align}
>\partial_1 V_\lambda(x) &= V_0\left(2x^1 + x^2 - x^3 + \frac{1}{2}(x^1)^2 - \frac{1}{2}(x^2)^2\right), \nonumber \\[2mm]
>\partial_2 V_\lambda(x) &= V_0\bigl(x^1 + (3 - 2\lambda)x^2 + x^3 - x^1 x^2\bigr), \nonumber \\[2mm]
>\partial_3 V_\lambda(x) &= V_0\bigl(-x^1 + x^2 + 3 x^3 + \sinh(x^3)\bigr). \tag{26}
>\end{align}
>$$
>Evaluating step 26 at $x_0 = (0, 0, 0)$ gives $\partial_1 V_\lambda(0) = \partial_2 V_\lambda(0) = \partial_3 V_\lambda(0) = 0$ ($\nabla V_\lambda(0) = 0$), so $0$ is a critical point for all $\lambda \in \mathbb{R}$. Differentiating step 26 again and evaluating at $0$ (noting $\cosh(0) = 1$) yields the symmetric Hessian matrix and Laplacian at $\lambda = 0$:
>$$
>\begin{gather}
>H_{V_\lambda}(0) = V_0 \begin{pmatrix} 2 & 1 & -1 \\ 1 & 3 - 2\lambda & 1 \\ -1 & 1 & 4 \end{pmatrix}, \qquad \Delta V_0(0) = \operatorname{tr} H_{V_0}(0) = V_0(2 + 3 + 4) = 9 V_0. \tag{27}
>\end{gather}
>$$
>For third-order derivatives at $0$ ($\lambda = 0$), differentiating step 26 twice (with $\cosh(0) = 1$ and $\sinh(0) = 0$) gives $D^{(3,0,0)} V_0(0) = V_0$, $D^{(1,2,0)} V_0(0) = -V_0$, and $D^{(0,0,3)} V_0(0) = V_0 \sinh(0) = 0$, with all other third partials vanishing at $0$. Because $\cosh(h^3) - 1 - \frac{1}{2}(h^3)^2 = o(\|h\|_2^3)$ as $h \to 0$ (since its Taylor derivatives up to order $3$ vanish at $0$), *Proposition: Multinomial Expansion and Multi-Index Differential Formula* and *Corollary: Multivariate Taylor's Formula with Peano Remainder* ($n = 3$) give:
>$$
>\begin{gather}
>V_0(h) = V_0\left[\frac{1}{2} h^{\mathrm{t}} \begin{pmatrix} 2 & 1 & -1 \\ 1 & 3 & 1 \\ -1 & 1 & 4 \end{pmatrix} h + \frac{1}{3!}\bigl(1\cdot (h^1)^3\bigr) + \frac{3!}{3!\,1!\,2!\,0!}\bigl(-1\cdot h^1 (h^2)^2\bigr)\right] + o(\|h\|_2^3) \nonumber \\[2mm]
>= V_0\left[\bigl(h^1\bigr)^2 + \frac{3}{2}\bigl(h^2\bigr)^2 + 2\bigl(h^3\bigr)^2 + h^1 h^2 - h^1 h^3 + h^2 h^3 + \frac{1}{6}(h^1)^3 - \frac{1}{2}h^1(h^2)^2\right] + o(\|h\|_2^3). \tag{28}
>\end{gather}
>$$
>
>**Step 2: Sylvester Stability Certification at $\lambda = 0$:**
>At $\lambda = 0$, the three leading principal minors of $H_{V_0}(0)$ in step 27 (using $V_0 > 0$) evaluate to:
>$$
>\begin{align}
>\Delta_1 &= 2 V_0 > 0, \nonumber \\[2mm]
>\Delta_2 &= V_0^2 \det \begin{pmatrix} 2 & 1 \\ 1 & 3 \end{pmatrix} = 5 V_0^2 > 0, \nonumber \\[2mm]
>\Delta_3 &= V_0^3 \det \begin{pmatrix} 2 & 1 & -1 \\ 1 & 3 & 1 \\ -1 & 1 & 4 \end{pmatrix} = V_0^3\bigl[2(12 - 1) - 1(4 + 1) - 1(1 + 3)\bigr] = 13 V_0^3 > 0. \tag{29}
>\end{align}
>$$
>Because $\Delta_1, \Delta_2, \Delta_3 > 0$ in step 29, *Theorem: Sylvester's Criterion for Positive and Negative Definiteness* certifies that $H_{V_0}(0)$ is positive definite. By *Theorem: Second-Order Sufficient Conditions for Interior Extrema (Hessian Test)*, $x_0 = (0, 0, 0)$ is a strict local minimum of $V_0$.
>
>**Step 3: Softening Instability Threshold:**
>For general $\lambda \in \mathbb{R}$, the leading principal minors of step 27 are $\Delta_1(\lambda) = 2 V_0 > 0$, $\Delta_2(\lambda) = (5 - 4\lambda)V_0^2$, and:
>$$
>\begin{gather}
>\Delta_3(\lambda) = V_0^3\bigl[2(12 - 8\lambda - 1) - 1(4 + 1) - 1(1 + 3 - 2\lambda)\bigr] = (13 - 14\lambda) V_0^3. \tag{30}
>\end{gather}
>$$
>Positivity of all three minors in step 30 requires $\lambda < \min\bigl(\frac{5}{4}, \frac{13}{14}\bigr) = \frac{13}{14} \approx 0.9286 =: \lambda_{\mathrm{crit}}$. When $\lambda > \frac{13}{14}$, $\Delta_3(\lambda) < 0$ violates Sylvester's Criterion for positive definiteness, while $\frac{1}{V_0} q_{H_{V_\lambda}(0)}(1, 0, 0) = 2 > 0$ rules out negative definiteness (which requires $\Delta_1 < 0$). Explicitly evaluating the quadratic form along the single test direction $u := (5, -7, 3)^{\mathrm{t}}$ yields $q_{H_{V_\lambda}(0)}(5, -7, 3) = V_0\bigl[2(25) + (3 - 2\lambda)(49) + 4(9) - 70 - 30 - 42\bigr] = 7(13 - 14\lambda)V_0 < 0$ for every $\lambda > \frac{13}{14}$, whereas $q_{H_{V_\lambda}(0)}(1, 0, 0) = 2V_0 > 0$. Thus $H_{V_\lambda}(0)$ is indefinite for every $\lambda > \frac{13}{14}$, turning $(0, 0, 0)$ into an unstable saddle by *Theorem: Second-Order Sufficient Conditions for Interior Extrema (Hessian Test)* Part 3.

>[!example]- Example: Two-Degree-of-Freedom Articulated Column Buckling and Semidefinite Stability Threshold (Structural Mechanics)
>**Premise:** Consider a planar two-bar rigid articulated column consisting of two weightless rigid links of equal length $L > 0$, supported by linear rotational elastic springs of equal stiffness $k > 0$ at both the base hinge and the inter-link hinge, carrying a vertical downward dead load $P > 0$ at the top node. Parameterizing the link inclinations from the upward vertical by $\theta = (\theta^1, \theta^2) \in U := (-\frac{\pi}{2}, \frac{\pi}{2})^2 \subset \mathbb{R}^2$, the total potential energy $\Pi : U \to \mathbb{R}$ is:
>$$
>\begin{gather}
>\Pi(\theta^1, \theta^2) := \frac{1}{2} k (\theta^1)^2 + \frac{1}{2} k (\theta^2 - \theta^1)^2 - P L \bigl[(1 - \cos\theta^1) + (1 - \cos\theta^2)\bigr]. \tag{31}
>\end{gather}
>$$
>Define the dimensionless load parameter $\lambda := \frac{P L}{k} > 0$.
>1. Verify via *Theorem: First-Order Necessary Condition for Interior Extrema (Multivariate Fermat's Lemma)* that the undeformed straight configuration $\theta_0 = (0, 0)$ is a critical point for all $\lambda > 0$, and compute the Hessian matrix $H_\Pi(0, 0)$.
>2. Apply *Theorem: Sylvester's Criterion for Positive and Negative Definiteness* and *Theorem: Second-Order Sufficient Conditions for Interior Extrema (Hessian Test)* across all $\lambda > 0$ to determine the exact critical buckling load $\lambda_{\mathrm{cr},1}$ and second instability load $\lambda_{\mathrm{cr},2}$, explicitly showing why checking $\Delta_1$ alongside $\Delta_2$ prevents misclassifying the negative-definite regime $\lambda > \lambda_{\mathrm{cr},2}$.
>3. At the exact semidefinite buckling threshold $\lambda = \lambda_{\mathrm{cr},1}$ (where the Hessian Test is inconclusive), compute the null buckling eigenvector $v_{\mathrm{cr}}$ and prove via fourth-order Taylor remainder analysis ([[Proof of Lagrange's Form of the Taylor Remainder]]) that $\theta_0 = (0, 0)$ remains a strict local (indeed strict global on $U$) minimum of $\Pi$ (supercritical pitchfork stability).
>
>**Solution:**
>**Step 1: Equilibrium Equations and Hessian Matrix at $(0, 0)$:**
>On the open square $U = (-\frac{\pi}{2}, \frac{\pi}{2})^2$, $\Pi \in C^\infty(U, \mathbb{R})$. Differentiating step 31 gives:
>$$
>\begin{gather}
>\partial_1 \Pi(\theta^1, \theta^2) = k(2\theta^1 - \theta^2) - P L \sin\theta^1, \qquad \partial_2 \Pi(\theta^1, \theta^2) = k(\theta^2 - \theta^1) - P L \sin\theta^2. \tag{32}
>\end{gather}
>$$
>At $(0, 0) \in U$, $\partial_1 \Pi(0, 0) = \partial_2 \Pi(0, 0) = 0$, confirming $\nabla\Pi(0, 0) = 0$. Differentiating step 32 a second time and setting $\theta = (0, 0)$ (with $\lambda = P L / k$) yields:
>$$
>\begin{gather}
>H_\Pi(0, 0) = \begin{pmatrix} 2k - P L & -k \\ -k & k - P L \end{pmatrix} = k \begin{pmatrix} 2 - \lambda & -1 \\ -1 & 1 - \lambda \end{pmatrix}. \tag{33}
>\end{gather}
>$$
>
>**Step 2: Sylvester Buckling Regime Classification:**
>The two leading principal minors of $H_\Pi(0, 0)$ in step 33 are:
>$$
>\begin{gather}
>\Delta_1(\lambda) = k(2 - \lambda), \qquad \Delta_2(\lambda) = k^2\bigl[(2 - \lambda)(1 - \lambda) - 1\bigr] = k^2(\lambda^2 - 3\lambda + 1). \tag{34}
>\end{gather}
>$$
>Solving $\lambda^2 - 3\lambda + 1 = 0$ yields the two critical load thresholds:
>$$
>\begin{gather}
>\lambda_{\mathrm{cr}, 1} = \frac{3 - \sqrt{5}}{2} \approx 0.381966, \qquad \lambda_{\mathrm{cr}, 2} = \frac{3 + \sqrt{5}}{2} \approx 2.618034. \tag{35}
>\end{gather}
>$$
>Applying *Theorem: Sylvester's Criterion for Positive and Negative Definiteness* and *Theorem: Second-Order Sufficient Conditions for Interior Extrema (Hessian Test)* to steps 34 and 35 across $\lambda > 0$:
>- For $0 < \lambda < \lambda_{\mathrm{cr}, 1}$: $\Delta_1(\lambda) > 0$ and $\Delta_2(\lambda) > 0$, so $H_\Pi(0, 0) \succ 0$ and $(0, 0)$ is a strict local minimum (stable).
>- For $\lambda_{\mathrm{cr}, 1} < \lambda < \lambda_{\mathrm{cr}, 2}$: $\Delta_2(\lambda) = k^2(\lambda^2 - 3\lambda + 1) < 0$. When $\lambda < 2$, $\Delta_1(\lambda) = k(2 - \lambda) > 0$ gives $q_{H_\Pi(0, 0)}(1, 0) = k(2 - \lambda) > 0$ while $q_{H_\Pi(0, 0)}(1, 2 - \lambda) = k(2 - \lambda)(\lambda^2 - 3\lambda + 1) < 0$; when $2 \le \lambda < \lambda_{\mathrm{cr}, 2}$, $q_{H_\Pi(0, 0)}(0, 1) = k(1 - \lambda) < 0$ while $q_{H_\Pi(0, 0)}(1 - \lambda, 1) = k(1 - \lambda)(\lambda^2 - 3\lambda + 1) > 0$. Thus $H_\Pi(0, 0)$ is indefinite throughout $(\lambda_{\mathrm{cr}, 1}, \lambda_{\mathrm{cr}, 2})$ and $(0, 0)$ is an unstable saddle.
>- For $\lambda > \lambda_{\mathrm{cr}, 2}$: Notice $\Delta_2(\lambda) > 0$ returns to positivity, yet $\lambda > \frac{3+\sqrt{5}}{2} > 2$ forces $\Delta_1(\lambda) = k(2 - \lambda) < 0$. By Part 2 of *Theorem: Sylvester's Criterion*, $\Delta_1 < 0$ and $\Delta_2 > 0$ certifies $H_\Pi(0, 0) \prec 0$ (negative definite), so $(0, 0)$ is a strict local maximum (doubly unstable)—omitting the check on $\Delta_1$ would erroneously misclassify this regime as stable.
>
>**Step 3: Semidefinite Threshold Analysis at $\lambda = \lambda_{\mathrm{cr}, 1}$:**
>At $\lambda = \lambda_{\mathrm{cr}, 1} = \frac{3 - \sqrt{5}}{2}$, $\Delta_1 = k\frac{1 + \sqrt{5}}{2} > 0$ and $\Delta_2 = 0$, so $H_\Pi(0, 0)$ is positive semidefinite with null vector $v_{\mathrm{cr}} := \bigl(1,\, \frac{1 + \sqrt{5}}{2}\bigr)^{\mathrm{t}}$ satisfying $H_\Pi(0, 0)v_{\mathrm{cr}} = 0$ (explicitly $(2 - \lambda_{\mathrm{cr}, 1}) - \frac{1+\sqrt{5}}{2} = \frac{1+\sqrt{5}}{2} - \frac{1+\sqrt{5}}{2} = 0$). Because *Theorem: Second-Order Sufficient Conditions* is inconclusive here, decompose $\Pi$ on $U = (-\frac{\pi}{2}, \frac{\pi}{2})^2$ by writing $1 - \cos u = \frac{1}{2}u^2 - \frac{\cos\xi}{24} u^4$ (via [[Proof of Lagrange's Form of the Taylor Remainder]] of order $3$ at $0$ for $\cos u$, taking $\xi := 0$ when $u = 0$ and otherwise noting $\xi$ lies strictly between $0$ and $u \in (-\frac{\pi}{2}, \frac{\pi}{2})$ so $\cos\xi > 0$ in both cases):
>$$
>\begin{gather}
>\Pi(\theta^1, \theta^2) = \frac{1}{2}\theta^{\mathrm{t}} H_\Pi(0, 0)\theta + \frac{P L}{24}\Bigl(\cos(\xi_1)(\theta^1)^4 + \cos(\xi_2)(\theta^2)^4\Bigr). \tag{36}
>\end{gather}
>$$
>Because $H_\Pi(0, 0)$ is positive semidefinite ($\theta^{\mathrm{t}} H_\Pi(0, 0)\theta \ge 0$ for all $\theta \in \mathbb{R}^2$), $\cos(\xi_j) > 0$ on $(-\frac{\pi}{2}, \frac{\pi}{2})$, and at least one of $(\theta^1)^4, (\theta^2)^4$ is strictly positive whenever $\theta \neq (0, 0)$, step 36 guarantees $\Pi(\theta) > 0 = \Pi(0, 0)$ for every $\theta \in U \setminus \{(0, 0)\}$. Thus, at the critical load $\lambda = \lambda_{\mathrm{cr}, 1}$ (where along $v_{\mathrm{cr}}$, $\Pi(t v_{\mathrm{cr}}) = \frac{P L}{24}(1 + (\frac{1+\sqrt{5}}{2})^4)t^4 + o(t^4)$), the straight configuration remains a strict minimum on $U$.

>[!example]- Example: Collinear Lagrange Point Saddle Classification in the Circular Restricted Three-Body Problem (Astrophysics)
>**Premise:** In celestial mechanics, consider the planar circular restricted three-body problem in the co-rotating synodic coordinate frame $G := \mathbb{R}^2 \setminus \{(-\mu, 0),\, (1 - \mu, 0)\} \subset \mathbb{R}^2$, where two massive primaries with normalized mass ratio $\mu \in (0, \frac{1}{2})$ (primary mass $1 - \mu$ at $(-\mu, 0)$, secondary mass $\mu$ at $(1 - \mu, 0)$) govern the effective potential energy $\Omega : G \to \mathbb{R}$:
>$$
>\begin{gather}
>\Omega(x, y) := -\frac{1}{2}(x^2 + y^2) - \frac{1 - \mu}{r_1(x, y)} - \frac{\mu}{r_2(x, y)}, \qquad r_1 := \sqrt{(x + \mu)^2 + y^2}, \qquad r_2 := \sqrt{(x - 1 + \mu)^2 + y^2}. \tag{37}
>\end{gather}
>$$
>Equilibrium configurations (Lagrange points) in the rotating frame satisfy $\nabla\Omega(x, y) = 0$ by *Theorem: First-Order Necessary Condition for Interior Extrema (Multivariate Fermat's Lemma)*.
>1. Prove that on the $x$-axis ($y = 0$), $\partial_y \Omega(x, 0) = 0$ identically, and prove via the Intermediate Value Theorem and strict monotonicity on each of the three open intervals $I_3 := (-\infty, -\mu)$, $I_1 := (-\mu, 1 - \mu)$, and $I_2 := (1 - \mu, \infty)$ that $\Omega$ possesses exactly three collinear Lagrange points $L_k = (x_k, 0)$ ($k \in \{1, 2, 3\}$), with $x_1 \in (\frac{1}{2} - \mu, 1 - \mu)$.
>2. Compute the Hessian matrix $H_\Omega(x_*, 0)$ at any collinear equilibrium $(x_*, 0) \in \{L_1, L_2, L_3\}$ in terms of $K_* := \frac{1 - \mu}{r_{1*}^3} + \frac{\mu}{r_{2*}^3}$, prove the universal identity $(K_* - 1) x_* = \mu(1 - \mu)\bigl(r_{2*}^{-3} - r_{1*}^{-3}\bigr)$, and deduce $K_* > 1$ for all $\mu \in (0, \frac{1}{2})$ and all $k \in \{1, 2, 3\}$.
>3. Apply *Theorem: Sylvester's Criterion for Positive and Negative Definiteness* and *Theorem: Second-Order Sufficient Conditions for Interior Extrema (Hessian Test)* to prove that every collinear Lagrange point $L_1, L_2, L_3$ is a non-degenerate saddle point of $\Omega$ (with numerical values for $\mu = \frac{1}{9}$).
>
>**Solution:**
>**Step 1: Existence and Uniqueness of $L_1, L_2, L_3$ on the Collinear Intervals:**
>Because $r_1, r_2 > 0$ on the open set $G$, $\Omega \in C^\infty(G, \mathbb{R})$. Differentiating step 37 partially yields:
>$$
>\begin{gather}
>\partial_x \Omega(x, y) = -x + \frac{(1 - \mu)(x + \mu)}{r_1^3} + \frac{\mu(x - 1 + \mu)}{r_2^3}, \qquad \partial_y \Omega(x, y) = y\left(-1 + \frac{1 - \mu}{r_1^3} + \frac{\mu}{r_2^3}\right). \tag{38}
>\end{gather}
>$$
>Along $y = 0$, step 38 gives $\partial_y \Omega(x, 0) = 0$ identically, reducing equilibrium to $g(x) := \partial_x \Omega(x, 0) = 0$ on $I_1 \cup I_2 \cup I_3$. Using $\frac{d}{dx}\bigl((x - c)|x - c|^{-3}\bigr) = -2|x - c|^{-3}$ for $x \neq c$:
>$$
>\begin{gather}
>g'(x) = \partial_{xx} \Omega(x, 0) = -1 - \frac{2(1 - \mu)}{r_1^3} - \frac{2\mu}{r_2^3} < -1 < 0, \tag{39}
>\end{gather}
>$$
>so $g$ is strictly decreasing on each open interval $I_1, I_2, I_3$ ([[Chapter 4 - The Study of Functions Using Methods of Differential Calculus|Module 5, Chapter 4]]). Inspecting boundary limits on each interval:
>- On $I_1 = (-\mu, 1 - \mu)$: $\lim_{x \to -\mu^+} g(x) = +\infty$ and $\lim_{x \to (1-\mu)^-} g(x) = -\infty$; moreover, at the midpoint $x_{\mathrm{mid}} := \frac{1}{2} - \mu$ where $r_1 = r_2 = \frac{1}{2}$, $g(x_{\mathrm{mid}}) = -(\frac{1}{2} - \mu) + 8(1 - \mu)\frac{1}{2} - 8\mu\frac{1}{2} = \frac{7}{2} - 7\mu > 0$ because $\mu < \frac{1}{2}$. By the Intermediate Value Theorem and strict monotonicity (step 39), $g$ has a unique zero $x_1 \in (\frac{1}{2} - \mu, 1 - \mu)$.
>- On $I_2 = (1 - \mu, \infty)$: $\lim_{x \to (1-\mu)^+} g(x) = +\infty$ and $\lim_{x \to +\infty} g(x) = -\infty$, yielding a unique zero $x_2 \in (1 - \mu, \infty)$.
>- On $I_3 = (-\infty, -\mu)$: $\lim_{x \to -\infty} g(x) = +\infty$ and $\lim_{x \to -\mu^-} g(x) = -\infty$, yielding a unique zero $x_3 \in (-\infty, -\mu)$.
>
>**Step 2: Hessian Matrix at $(x_*, 0)$ and Universal Proof of $K_* > 1$:**
>Differentiating step 38 a second time and setting $y = 0$ (noting $\partial_{xy} \Omega(x_*, 0) = 0$ because $\partial_y \Omega$ has an explicit factor $y$) gives the diagonal Hessian matrix with $K_* := \frac{1 - \mu}{r_{1*}^3} + \frac{\mu}{r_{2*}^3} > 0$:
>$$
>\begin{gather}
>H_\Omega(x_*, 0) = \begin{pmatrix} -(1 + 2 K_*) & 0 \\ 0 & K_* - 1 \end{pmatrix}. \tag{40}
>\end{gather}
>$$
>At any collinear equilibrium $g(x_*) = 0$ in step 38, rearranging $-x_* + \frac{(1-\mu)(x_* + \mu)}{r_{1*}^3} + \frac{\mu(x_* - 1 + \mu)}{r_{2*}^3} = 0$ collects the $x_*$ terms into $K_* x_*$:
>$$
>\begin{gather}
>(K_* - 1)x_* = \mu(1 - \mu)\left(\frac{1}{r_{2*}^3} - \frac{1}{r_{1*}^3}\right). \tag{41}
>\end{gather}
>$$
>Inspecting all three collinear points in step 41:
>- At $L_1$ ($x_1 \in (\frac{1}{2} - \mu, 1 - \mu)$): since $\mu \in (0, \frac{1}{2})$, $x_1 > \frac{1}{2} - \mu > 0$ and $r_{1*} = x_1 + \mu > \frac{1}{2} > (1 - \mu) - x_1 = r_{2*} > 0$, so both $x_1 > 0$ and $r_{2*}^{-3} - r_{1*}^{-3} > 0$.
>- At $L_2$ ($x_2 > 1 - \mu > 0$): $r_{1*} = x_2 + \mu > x_2 - (1 - \mu) = r_{2*} > 0$, so both $x_2 > 0$ and $r_{2*}^{-3} - r_{1*}^{-3} > 0$.
>- At $L_3$ ($x_3 < -\mu < 0$): $r_{1*} = -(x_3 + \mu) < -(x_3 - 1 + \mu) = r_{2*}$, so both $x_3 < 0$ and $r_{2*}^{-3} - r_{1*}^{-3} < 0$.
>
>In all three cases, both sides of step 41 share the same sign (with $x_* \neq 0$), forcing $K_* - 1 > 0$ universally for all $\mu \in (0, \frac{1}{2})$.
>
>**Step 3: Saddle Classification and Numerical Instantiation ($\mu = \frac{1}{9}$):**
>From step 40 and $K_* > 1$, the leading principal minors of $H_\Omega(x_*, 0)$ satisfy:
>$$
>\begin{gather}
>\Delta_1 = -(1 + 2 K_*) < 0, \qquad \Delta_2 = -(1 + 2 K_*)(K_* - 1) < 0. \tag{42}
>\end{gather}
>$$
>By *Theorem: Sylvester's Criterion for Positive and Negative Definiteness*, $H_\Omega(x_*, 0)$ in step 42 is neither positive definite ($\Delta_1 < 0$) nor negative definite ($\Delta_2 < 0$); explicitly, $q_{H_\Omega(x_*, 0)}(1, 0) = -(1 + 2K_*) < 0$ while $q_{H_\Omega(x_*, 0)}(0, 1) = K_* - 1 > 0$. By *Theorem: Second-Order Sufficient Conditions for Interior Extrema (Hessian Test)* Part 3, every collinear point $L_1, L_2, L_3$ is a saddle point of $\Omega$ (consistent with their dynamical instability unless stabilized in restricted regimes by Coriolis coupling). Specializing to $\mu = \frac{1}{9}$ gives numerical coordinates and Hessian entries:
>$$
>\begin{align}
>L_1 &\approx (0.588236,\, 0), & K_1 &\approx 6.68725, & H_\Omega(L_1) &\approx \operatorname{diag}(-14.3745,\; +5.6873), & \Delta_2 &\approx -81.7514 < 0, \nonumber \\[2mm]
>L_2 &\approx (1.263278,\, 0), & K_2 &\approx 2.45971, & H_\Omega(L_2) &\approx \operatorname{diag}(-5.9194,\; +1.4597), & \Delta_2 &\approx -8.6407 < 0, \nonumber \\[2mm]
>L_3 &\approx (-1.046217,\, 0), & K_3 &\approx 1.10242, & H_\Omega(L_3) &\approx \operatorname{diag}(-3.2048,\; +0.1024), & \Delta_2 &\approx -0.3283 < 0. \tag{43}
>\end{align}
>$$

---
# Graphs, Tangent Hyperplanes, Normal Vectors, and the Laplacian
Multivariate differentiability carries an immediate geometric realization: the linear approximation $f(x_0) + df(x_0)(x - x_0)$ cuts out an $m$-dimensional affine hyperplane in $\mathbb{R}^{m+1}$ tangent to the graph $\Gamma_f$ at $(x_0, f(x_0))$. Alongside this first-order tangent hyperplane and its orthogonal normal vector, the trace of the Hessian matrix defines the coordinate-invariant *Laplacian operator*.

### Graphs, Tangent Hyperplanes, Normal Vectors, and Harmonic Functions
A real-valued function $f : G \to \mathbb{R}$ defines a hypersurface $\Gamma_f \subset \mathbb{R}^{m+1}$ parameterized globally by $(x^1, \dots, x^m) \mapsto (x^1, \dots, x^m, f(x))$. Its first-order linearization generates the tangent hyperplane and normal vector, while the sum of its unmixed second partial derivatives yields the Laplacian.

$$
\begin{align}
& \textbf{Definition: Graph, Tangent Hyperplane, Normal Vector, and Laplacian Operator} \\[5mm]
& \quad \text{Let } m \in \mathbb{N}, \text{ let } G \subseteq \mathbb{R}^m \text{ be an open set (in particular, a domain in } \mathbb{R}^m\text{), and let } f : G \to \mathbb{R}. \\[3.5mm]
& \qquad \text{1. \textit{Graph and Curvilinear Coordinates:}} \quad \text{The \textit{graph}} \text{ of } f \text{ is the subset} \\[3.5mm]
& \qquad \qquad \Gamma_f := \bigl\{(x^1, \dots, x^m, y) \in \mathbb{R}^{m+1} \;\big|\; x = (x^1, \dots, x^m) \in G,\; y = f(x)\bigr\} \subset \mathbb{R}^{m+1}, \\[3.5mm]
& \qquad \quad \text{parameterized bijectively by } F : G \to \Gamma_f, \text{ } F(x) := \bigl(x, f(x)\bigr) \text{ (called \textit{curvilinear coordinates} on } \Gamma_f \text{).} \\[3.5mm]
& \qquad \text{2. \textit{Tangent Hyperplane to a Graph:}} \quad \text{If } f \text{ is differentiable at } x_0 = (x_0^1, \dots, x_0^m) \in G, \text{ the \textit{tangent hyperplane}} \\[2mm]
& \qquad \quad \text{(for } m = 2, \text{ the \textit{tangent plane}) to } \Gamma_f \text{ at } \bigl(x_0, f(x_0)\bigr) \text{ is the } m\text{-dimensional affine hyperplane in } \mathbb{R}^{m+1}\text{:} \\[3.5mm]
& \qquad \qquad y = f(x_0) + \sum_{i=1}^m \frac{\partial f}{\partial x^i}(x_0)\,(x^i - x_0^i) = f(x_0) + df(x_0)(x - x_0). \\[3.5mm]
& \qquad \text{3. \textit{Normal Vector to a Graph:}} \quad \text{A canonical \textit{normal vector} to } \Gamma_f \text{ at } \bigl(x_0, f(x_0)\bigr) \text{ is:} \\[3.5mm]
& \qquad \qquad \mathbf{n}(x_0) := \left(\frac{\partial f}{\partial x^1}(x_0), \dots, \frac{\partial f}{\partial x^m}(x_0),\, -1\right) \in T_{(x_0, f(x_0))}\mathbb{R}^{m+1}, \\[3.5mm]
& \qquad \quad \text{with unit upward normal } \hat{\mathbf{n}}(x_0) := \frac{\bigl(-\nabla f(x_0),\, 1\bigr)}{\sqrt{1 + \|\nabla f(x_0)\|_2^2}}. \\[3.5mm]
& \qquad \text{4. \textit{Laplacian Operator and Harmonic Functions:}} \quad \text{In Cartesian coordinates } (x^1, \dots, x^m) \text{ on } G, \\[2mm]
& \qquad \quad \text{the \textit{Laplacian}} \text{ (or \textit{Laplace operator}) acting on } f \in C^2(G, \mathbb{R}) \text{ is:} \\[3.5mm]
& \qquad \qquad \Delta f(x) := \sum_{i=1}^m \frac{\partial^2 f}{(\partial x^i)^2}(x) = \sum_{i=1}^m \partial_{ii} f(x) = \operatorname{tr} H_f(x). \\[3.5mm]
& \qquad \quad \text{The equation } \Delta f = 0 \text{ on } G \text{ is \textit{Laplace's equation}, and its solutions } f \in C^2(G, \mathbb{R}) \text{ are \textit{harmonic functions}.}
\end{align}
$$

>[!danger]+ Intuition: First-Order Planar Contact and Orthogonal Ascent Normal
>Just as a differentiable single-variable function has a non-vertical tangent line touching its curve to order $o(|x - x_0|)$, a differentiable function on $G \subseteq \mathbb{R}^m$ has a non-vertical hyperplane hugging its graph $\Gamma_f \subset \mathbb{R}^{m+1}$ to order $o(\|x - x_0\|_2)$. Writing the hyperplane equation as $\sum_{i=1}^m \partial_i f(x_0)(x^i - x_0^i) - (y - f(x_0)) = 0$ displays it as the orthogonal complement of $\mathbf{n}(x_0) = (\nabla f(x_0), -1)$: moving horizontally along $\nabla f(x_0)$ lifts the tangent plane vertically by $\|\nabla f(x_0)\|_2^2$, exactly canceling the $-1$ vertical component against $\nabla f(x_0)$.

Differentiability at $x_0 \in G$ is in fact *equivalent* to the existence of a non-vertical affine hyperplane approximating the graph $\Gamma_f$ with error $o(\|x - x_0\|_2)$, and that hyperplane is necessarily unique.

$$
\begin{align}
& \textbf{Proposition: Equivalence of Differentiability and Tangent Hyperplane Existence} \\[5mm]
& \quad \text{Let } m \in \mathbb{N}, \text{ let } G \subseteq \mathbb{R}^m \text{ be an open set, let } x_0 = (x_0^1, \dots, x_0^m) \in G, \text{ and let } f : G \to \mathbb{R}. \\[2mm]
& \quad \text{Call an } m\text{-dimensional affine hyperplane } \Pi \subset \mathbb{R}^{m+1} \text{ given by } y = f(x_0) + \sum_{i=1}^m A_i(x^i - x_0^i) \text{ (} A_i \in \mathbb{R} \text{)} \\[2mm]
& \quad \text{a \textit{first-order approximating hyperplane} to } \Gamma_f \text{ at } \bigl(x_0, f(x_0)\bigr) \text{ if:} \\[3.5mm]
& \qquad \qquad f(x) - \left(f(x_0) + \sum_{i=1}^m A_i(x^i - x_0^i)\right) = o\bigl(\|x - x_0\|_2\bigr) \qquad \text{as } x \to x_0. \\[3.5mm]
& \quad \text{Then:} \\[3.5mm]
& \qquad \text{1. } f \text{ is differentiable at } x_0 \text{ if and only if there exists a first-order approximating hyperplane } \Pi \text{ at } \bigl(x_0, f(x_0)\bigr). \\[2mm]
& \qquad \text{2. Whenever such a hyperplane exists, it is unique, satisfies } A_i = \partial_i f(x_0) \text{ for all } i \in \{1, \dots, m\} \\[2mm]
& \qquad \quad \text{(coinciding with the tangent hyperplane), and its normal vector } \mathbf{n}(x_0) = \bigl(\partial_1 f(x_0), \dots, \partial_m f(x_0), -1\bigr) \\[2mm]
& \qquad \quad \text{is orthogonal to every displacement vector } (x - x_0, y - f(x_0)) \text{ lying in } \Pi - \bigl(x_0, f(x_0)\bigr).
\end{align}
$$
(see [[Proof of Equivalence of Differentiability and Tangent Hyperplane Existence]])

Beyond first-order planar contact, the tangent space $T_{(x_0, z_0)}\Gamma_f$ parallel to the tangent hyperplane $\Pi$ admits an intrinsic kinematic characterization: a vector $v = (\xi, \zeta) \in \mathbb{R}^{m+1}$ lies in $T_{(x_0, z_0)}\Gamma_f$ if and only if it is orthogonal to $\mathbf{n}(x_0)$, and if and only if it is the velocity vector $\tilde{\gamma}'(0)$ of a curve $\tilde{\gamma}$ lying on the graph $\Gamma_f$ through $(x_0, z_0)$.

$$
\begin{align}
& \textbf{Theorem: Kinematic Characterization of the Tangent Hyperplane to a Graph} \\[5mm]
& \quad \text{Let } m \in \mathbb{N}, \text{ let } G \subseteq \mathbb{R}^m \text{ be an open set, let } x_0 \in G, \text{ and let } f : G \to \mathbb{R} \text{ be differentiable at } x_0. \\[2mm]
& \quad \text{Set } z_0 := f(x_0), \text{ let } \Gamma_f \subset \mathbb{R}^{m+1} \text{ be the graph of } f, \text{ let } \mathbf{n}(x_0) := \bigl(\partial_1 f(x_0), \dots, \partial_m f(x_0), -1\bigr), \text{ and let} \\[3.5mm]
& \qquad \qquad T_{(x_0, z_0)}\Gamma_f := \left\{(\xi, \zeta) \in \mathbb{R}^m \times \mathbb{R} \;\middle|\; \zeta = \sum_{i=1}^m \frac{\partial f}{\partial x^i}(x_0)\,\xi^i = df(x_0)\xi\right\} = \mathbf{n}(x_0)^\perp \\[3.5mm]
& \quad \text{denote the linear subspace parallel to the tangent hyperplane } \Pi := (x_0, z_0) + T_{(x_0, z_0)}\Gamma_f. \\[3.5mm]
& \quad \text{Then for any vector } v = (\xi, \zeta) \in T_{(x_0, z_0)}\mathbb{R}^{m+1} \cong \mathbb{R}^m \times \mathbb{R}, \text{ the following three conditions are equivalent:} \\[3.5mm]
& \qquad \text{1. } v = (\xi, \zeta) \in T_{(x_0, z_0)}\Gamma_f \text{ (equivalently, the affine line } t \mapsto (x_0 + t\xi,\, z_0 + t\zeta) \text{ lies entirely in } \Pi\text{).} \\[2mm]
& \qquad \text{2. } \bigl\langle (\xi, \zeta),\, \mathbf{n}(x_0) \bigr\rangle = 0. \\[2mm]
& \qquad \text{3. There exists a path } \tilde{\gamma} : (-\delta, \delta) \to \Gamma_f \text{ (} \delta > 0 \text{) lying on the graph } \Gamma_f, \text{ differentiable at } t = 0, \\[2mm]
& \qquad \quad \text{such that } \tilde{\gamma}(0) = (x_0, z_0) \text{ and } \tilde{\gamma}'(0) = (\xi, \zeta).
\end{align}
$$
(see [[Proof of Kinematic Characterization of the Tangent Hyperplane to a Graph]])

>[!example]- Example: Off-Axis Parabolic Telescope Mirror Tangent Plane, Normal Vector, and Specular Focusing (Optics)
>**Premise:** In astronomical reflector optics, an axially symmetric parabolic primary mirror of focal length $F > 0$ with focal point $\mathbf{p}_F := (0, 0, F) \in \mathbb{R}^3$ is modeled as the graph $\Gamma_f \subset \mathbb{R}^3$ of $f : \mathbb{R}^2 \to \mathbb{R}$:
>$$
>\begin{gather}
>z = f(x^1, x^2) := \frac{(x^1)^2 + (x^2)^2}{4 F}. \tag{44}
>\end{gather}
>$$
>1. For an arbitrary mirror surface point $(x_0, z_0) \in \Gamma_f$ ($z_0 = f(x_0)$), compute the tangent plane $\Pi$, normal vector $\mathbf{n}(x_0)$, unit upward normal $\hat{\mathbf{n}}(x_0)$, and Laplacian $\Delta f(x_0)$ via *Definition: Graph, Tangent Hyperplane, Normal Vector, and Laplacian Operator* and *Proposition: Equivalence of Differentiability and Tangent Hyperplane Existence*.
>2. Specialize to $F = 5\,\mathrm{m}$ and the off-axis mirror point $x_0 = (3, 4)\,\mathrm{m}$, construct two concrete smooth curves on $\Gamma_f$ through $(x_0, z_0)$—a radial parabolic meridian $\tilde{\gamma}_1(t)$ and a circular iso-elevation rim curve $\tilde{\gamma}_2(t)$—and verify *Theorem: Kinematic Characterization of the Tangent Hyperplane to a Graph* in both directions by checking velocity orthogonality to $\mathbf{n}(x_0)$ and exhibiting a graph curve realizing the tangent vector $v := (1, 2, 1.1) \in T_{(x_0, z_0)}\Gamma_f$.
>3. Prove that for every $(x_0^1, x_0^2) \in \mathbb{R}^2$, an incoming collimated ray parallel to the optical axis with unit direction $\mathbf{u}_{\mathrm{in}} := (0, 0, -1)$ reflects off the tangent plane $\Pi$ via the specular reflection law $\mathbf{u}_{\mathrm{out}} := \mathbf{u}_{\mathrm{in}} - 2\langle \mathbf{u}_{\mathrm{in}}, \hat{\mathbf{n}}(x_0) \rangle \hat{\mathbf{n}}(x_0)$ directly toward the focus $\mathbf{p}_F$, and compute $\mathbf{u}_{\mathrm{out}}$ numerically at $x_0 = (3, 4)\,\mathrm{m}$.
>
>**Solution:**
>**Step 1: Tangent Plane, Normal Vector, and Constant Laplacian:**
>Because $f$ in step 44 is a polynomial on $\mathbb{R}^2$, $f \in C^\infty(\mathbb{R}^2, \mathbb{R})$ with partial derivatives:
>$$
>\begin{gather}
>\frac{\partial f}{\partial x^1}(x_0) = \frac{x_0^1}{2 F}, \qquad \frac{\partial f}{\partial x^2}(x_0) = \frac{x_0^2}{2 F}, \qquad \Delta f(x_0) = \partial_{11} f(x_0) + \partial_{22} f(x_0) = \frac{1}{2 F} + \frac{1}{2 F} = \frac{1}{F}. \tag{45}
>\end{gather}
>$$
>By *Definition: Graph, Tangent Hyperplane, Normal Vector, and Laplacian Operator* and *Proposition: Equivalence of Differentiability and Tangent Hyperplane Existence*, the tangent plane $\Pi$, canonical normal $\mathbf{n}(x_0)$, and unit upward normal $\hat{\mathbf{n}}(x_0)$ at $(x_0, z_0)$ (using step 45) are:
>$$
>\begin{gather}
>z = z_0 + \frac{x_0^1}{2 F}(x^1 - x_0^1) + \frac{x_0^2}{2 F}(x^2 - x_0^2), \qquad \mathbf{n}(x_0) = \left(\frac{x_0^1}{2 F},\; \frac{x_0^2}{2 F},\; -1\right), \qquad \hat{\mathbf{n}}(x_0) = \frac{\bigl(-\frac{x_0^1}{2 F},\; -\frac{x_0^2}{2 F},\; 1\bigr)}{\sqrt{1 + \frac{z_0}{F}}}, \tag{46}
>\end{gather}
>$$
>since $\frac{(x_0^1)^2 + (x_0^2)^2}{4 F^2} = \frac{z_0}{F}$.
>
>**Step 2: Kinematic Tangent Verification at $F = 5\,\mathrm{m}$, $x_0 = (3, 4)\,\mathrm{m}$:**
>Substituting $F = 5$ and $x_0 = (3, 4)$ into steps 44 and 46 gives $z_0 = \frac{9 + 16}{20} = 1.25\,\mathrm{m}$, $\nabla f(3, 4) = (0.3, 0.4)$, tangent plane $z = 1.25 + 0.3(x^1 - 3) + 0.4(x^2 - 4)$, and normal $\mathbf{n}(3, 4) = (0.3, 0.4, -1)$ with $\|\mathbf{n}(3, 4)\|_2 = \sqrt{1 + 0.25} = \frac{\sqrt{5}}{2}$.
>- *Curve 1 (Radial meridian):* $\tilde{\gamma}_1(t) := \bigl((1 + t)3,\; (1 + t)4,\; 1.25(1 + t)^2\bigr) \in \Gamma_f$ has velocity $\tilde{\gamma}_1'(0) = (3, 4, 2.5)$, satisfying $\langle \tilde{\gamma}_1'(0), \mathbf{n}(3, 4) \rangle = 3(0.3) + 4(0.4) - 2.5 = 0$.
>- *Curve 2 (Iso-elevation rim):* $\tilde{\gamma}_2(t) := \bigl(3\cos t - 4\sin t,\; 3\sin t + 4\cos t,\; 1.25\bigr) \in \Gamma_f$ has velocity $\tilde{\gamma}_2'(0) = (-4, 3, 0)$, satisfying $\langle \tilde{\gamma}_2'(0), \mathbf{n}(3, 4) \rangle = -4(0.3) + 3(0.4) - 0 = 0$.
>- *Converse realization:* For $v = (\xi^1, \xi^2, \zeta) = (1, 2, 1.1)$, $\langle v, \mathbf{n}(3, 4) \rangle = 1(0.3) + 2(0.4) - 1.1 = 0$, so $v \in T_{(3, 4, 1.25)}\Gamma_f$. By *Theorem: Kinematic Characterization of the Tangent Hyperplane to a Graph*, the curve $\tilde{\gamma}(t) := \bigl(3 + t,\; 4 + 2t,\; \frac{(3+t)^2 + (4+2t)^2}{20}\bigr) = \bigl(3 + t,\, 4 + 2t,\, 1.25 + 1.1t + 0.25t^2\bigr) \in \Gamma_f$ satisfies $\tilde{\gamma}(0) = (3, 4, 1.25)$ and $\tilde{\gamma}'(0) = (1, 2, 1.1) = v$.
>
>**Step 3: Specular Reflection Toward the Focus $\mathbf{p}_F = (0, 0, F)$:**
>Because $\|\hat{\mathbf{n}}(x_0)\|_2 = 1$, using $\mathbf{n}(x_0)$ from step 46 with $\|\mathbf{n}(x_0)\|_2^2 = \frac{F + z_0}{F}$ and $\langle \mathbf{u}_{\mathrm{in}}, \mathbf{n}(x_0) \rangle = -(-1) = 1$, the specular reflection formula evaluates to:
>$$
>\begin{gather}
>\mathbf{u}_{\mathrm{out}} = \mathbf{u}_{\mathrm{in}} - \frac{2\langle \mathbf{u}_{\mathrm{in}}, \mathbf{n}(x_0) \rangle}{\|\mathbf{n}(x_0)\|_2^2}\mathbf{n}(x_0) = (0, 0, -1) - \frac{2 F}{F + z_0}\left(\frac{x_0^1}{2 F},\; \frac{x_0^2}{2 F},\; -1\right) = \frac{1}{F + z_0}\bigl(-x_0^1,\; -x_0^2,\; F - z_0\bigr). \tag{47}
>\end{gather}
>$$
>Notice that the displacement vector from the reflection point to the focus is $\mathbf{p}_F - (x_0, z_0) = (-x_0^1, -x_0^2, F - z_0)$, whose Euclidean norm satisfies $(x_0^1)^2 + (x_0^2)^2 + (F - z_0)^2 = 4 F z_0 + (F - z_0)^2 = (F + z_0)^2$. Hence $\mathbf{u}_{\mathrm{out}} = \frac{\mathbf{p}_F - (x_0, z_0)}{\|\mathbf{p}_F - (x_0, z_0)\|_2}$ for every $x_0 \in \mathbb{R}^2$, proving exact paraxial-free focusing at $\mathbf{p}_F$. At $F = 5$, $x_0 = (3, 4)$, $z_0 = 1.25$, step 47 gives $\mathbf{u}_{\mathrm{out}} = \frac{1}{6.25}(-3, -4, 3.75) = (-0.48, -0.64, 0.60)$ ($\|\mathbf{u}_{\mathrm{out}}\|_2 = 1$).

---
# References and Further Reading
##### [[Chapter 4 - The Basic Facts of Differential Calculus of Real-Valued Functions of Several Variables|Chapter 4: The Basic Facts of Differential Calculus of Real-Valued Functions of Several Variables]]
- **Symmetry of Mixed Partials (Clairaut–Schwarz)** · [Symmetry of Second Derivatives](https://en.wikipedia.org/wiki/Symmetry_of_second_derivatives) (*Wikipedia*) — `[Deeper Rigor]` Presents Schwarz's asymmetric theorem alongside Peano's counterexample when second partials lack continuity.
- **Sylvester's Leading Principal Minor Criterion** · [Sylvester's Criterion](https://mathworld.wolfram.com/SylvestersCriterion.html) (*Eric W. Weisstein, Wolfram MathWorld*) — `[Deeper Rigor]` Reference for positive-definiteness characterization via leading principal minors of symmetric matrices.
- **Hessian Matrix & Quadratic Form** · [Hessian](https://mathworld.wolfram.com/Hessian.html) (*Eric W. Weisstein, Wolfram MathWorld*) — `[Context]` Standard reference for the second-derivative Hessian matrix and its role in local curvature classification.
- **Multivariate Local Extrema** · [4.7: Maxima/Minima Problems (Calculus Volume 3)](https://openstax.org/books/calculus-volume-3/pages/4-7-maxima-minima-problems) (*OpenStax*) — `[Intuition]` Introduces critical points, second-derivative saddle geometry, and boundary vs. interior extrema.
