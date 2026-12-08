---
dg-publish: true
---
Let $m \in \mathbb{N}$, let $G \subset \mathbb{R}^m$ be a non-empty bounded open subset of $\mathbb{R}^m$, and let $\overline{G}$ and $\partial G$ denote its [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|closure and boundary]] in $\mathbb{R}^m$, respectively. Let $f : \overline{G} \to \mathbb{R}$ be continuous on $\overline{G}$, constant on $\partial G$, and assume either that $f$ is differentiable at every point of $G$ or, more generally, that $f$ possesses all $m$ partial derivatives $\partial_1 f, \dots, \partial_m f$ at every point of $G$.

First establish the topological decomposition of $\overline{G}$, the non-emptiness of $\partial G$, and the compactness of $\overline{G}$:
- **Disjoint decomposition $\overline{G} = G \sqcup \partial G$:** By the [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|definition of neighborhood, interior, exterior, and boundary points]], $\mathbb{R}^m$ partitions into the pairwise disjoint union $\operatorname{int}(G) \sqcup \partial G \sqcup \operatorname{ext}(G)$, where $\operatorname{ext}(G) = \operatorname{int}(\mathbb{R}^m \setminus G)$. As shown in [[Proof of the Closedness of Closure and Boundary and Relative Openness|Part 2 of the proof of closedness of closure and boundary]], $x \in \overline{G}$ holds if and only if $B(x; r) \cap G \neq \emptyset$ for every $r > 0$, which is the exact negation of $x \in \operatorname{ext}(G)$. Hence $\overline{G} = \operatorname{int}(G) \sqcup \partial G$. Because $G$ is open in $\mathbb{R}^m$, $G = \operatorname{int}(G)$, yielding
  $$
  \begin{gather}
  \overline{G} = G \sqcup \partial G, \qquad \text{so that} \qquad G \cap \partial G = \emptyset \quad \text{and} \quad \overline{G} \setminus \partial G = G. \tag{1}
  \end{gather}
  $$
- **Non-emptiness of $\partial G$ and boundary constant:** Because $G$ is non-empty and bounded in $\mathbb{R}^m$, the [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|definition of diameter and boundedness]] yields $a = (a^1, \dots, a^m) \in \mathbb{R}^m$ and $R > 0$ such that $G \subseteq B(a; R)$. Set $x_1 := (a^1 + 2R, a^2, \dots, a^m) \in \mathbb{R}^m$, so that $d(a, x_1) = 2R$. By the [[Proof of the Metric Axioms and Coordinate Equivalence of the Euclidean Distance|triangle inequality]], every $y \in B(x_1; R)$ satisfies $d(a, y) \ge d(a, x_1) - d(x_1, y) > 2R - R = R$, whence $B(x_1; R) \subseteq \mathbb{R}^m \setminus B(a; R) \subseteq \mathbb{R}^m \setminus G$ and $x_1 \in \operatorname{ext}(G)$. Selecting any $x_0 \in G = \operatorname{int}(G)$ (using $G \neq \emptyset$), the affine path $\Gamma : [0, 1] \to \mathbb{R}^m$ given by $\Gamma(t) := (1 - t)x_0 + t x_1$ is continuous in each coordinate and hence continuous on $[0, 1]$ by the [[Proof of the Coordinatewise Characterization of Continuity in R^n|coordinatewise characterization of continuity]] and the [[Proof of the Local Properties of Continuous Mappings in R^m|local properties of continuous mappings]]. Since $\Gamma(0) = x_0 \in \operatorname{int}(G)$ and $\Gamma(1) = x_1 \in \operatorname{ext}(G)$, the [[Proof of the Boundary-Crossing Theorem for Paths in R^m|Boundary-Crossing Theorem for Paths]] guarantees $\Gamma([0, 1]) \cap \partial G \neq \emptyset$, so $\partial G \neq \emptyset$. Consequently, the constant value $c \in \mathbb{R}$ satisfying
  $$
  \begin{gather}
  f(x) = c \qquad \text{for all } x \in \partial G \tag{2}
  \end{gather}
  $$
  is uniquely defined.
- **Compactness of $\overline{G}$:** Because $G \neq \emptyset$, $\overline{G} \supseteq G$ is non-empty. By [[Proof of the Closedness of Closure and Boundary and Relative Openness|the closedness of the closure]], $\overline{G}$ is closed in $\mathbb{R}^m$. Furthermore, $G \subseteq B(a; R) \subseteq \overline{B}(a; R)$, and $\overline{B}(a; R)$ is closed in $\mathbb{R}^m$ by the [[Proof of the Topological Classification of Euclidean Balls, Exteriors, and Spheres|topological classification of Euclidean balls]]; because any limit point of $G$ is a limit point of $\overline{B}(a; R)$ and [[Proof of the Characterization of Closed Sets via Limit Points and Closure|closed sets contain their limit points]], one obtains $\overline{G} \subseteq \overline{B}(a; R) \subset B(a; R + 1)$, showing that $\overline{G}$ is bounded. By the [[Proof of the Heine-Borel Characterization of Compactness in R^m|Heine–Borel characterization of compactness]], $\overline{G}$ is compact in $\mathbb{R}^m$.

Because $\overline{G}$ is non-empty and compact and $f : \overline{G} \to \mathbb{R}$ is continuous on $\overline{G}$, the [[Proof of the Global Properties of Continuous Mappings on Compact Sets|extreme value theorem on compact sets]] ensures the existence of points $x_{\min}, x_{\max} \in \overline{G}$ at which $f$ attains its global minimum $m_0$ and global maximum $M$ on $\overline{G}$:
$$
\begin{gather}
m_0 := f(x_{\min}) \le f(x) \le f(x_{\max}) =: M \qquad \text{for all } x \in \overline{G}. \tag{3}
\end{gather}
Since $\partial G \neq \emptyset$ and $\partial G \subseteq \overline{G}$, evaluating steps 2 and 3 at any point of $\partial G$ yields $m_0 \le c \le M$.

Proceed by two exhaustive cases:
- **Case 1 ($M = m_0 = c$):** By step 3, $f(x) = c$ identically for all $x \in \overline{G}$. Since $G$ is non-empty, choose any point $\xi \in G$. Because $G$ is open, $\xi \in G = \operatorname{int}(G) \subseteq \operatorname{int}(\overline{G})$, and $f(x) \le c = f(\xi)$ for all $x \in \overline{G}$, so $\xi$ is an interior local maximum of $f$ on $\overline{G}$.
- **Case 2 ($M > c$ or $m_0 < c$):** If $M > c$, then $f(x_{\max}) = M > c$ together with step 2 forces $x_{\max} \notin \partial G$. By step 1, $x_{\max} \in \overline{G} \setminus \partial G = G = \operatorname{int}(G) \subseteq \operatorname{int}(\overline{G})$, and step 3 shows that $\xi := x_{\max}$ is an interior local maximum of $f$ on $\overline{G}$. Symmetrically, if $m_0 < c$, then $f(x_{\min}) = m_0 < c$ forces $x_{\min} \notin \partial G$, so $x_{\min} \in G = \operatorname{int}(G) \subseteq \operatorname{int}(\overline{G})$ by step 1, and $\xi := x_{\min}$ is an interior local minimum of $f$ on $\overline{G}$.

In both cases, there exists an interior point $\xi \in G \subseteq \operatorname{int}(\overline{G})$ at which $f$ has a local extremum on $\overline{G}$. Whenever $f$ is differentiable at $\xi$, the [[Proof of Partial Derivative Representation of the Differential of a Real-Valued Function|partial derivative representation of the differential]] guarantees that all $m$ partial derivatives exist at $\xi$; otherwise, their existence at $\xi \in G$ holds directly by hypothesis. Applying the [[Proof of the Multivariate First-Order Necessary Condition for Interior Extrema|multivariate first-order necessary condition for interior extrema]] (Part 1, and Part 2 whenever $f$ is differentiable on $G$) at $\xi \in \operatorname{int}(\overline{G})$ yields:
$$
$$
\begin{gather}
\frac{\partial f}{\partial x^1}(\xi) = \cdots = \frac{\partial f}{\partial x^m}(\xi) = 0 \qquad \bigl(\text{and } df(\xi) = 0 \text{ whenever } f \text{ is differentiable on } G\bigr). \tag{4}
\end{gather}
$$
Step 4 confirms that $\xi \in G$ is an interior critical point of $f$.
$$\textbf{Q.E.D.}$$