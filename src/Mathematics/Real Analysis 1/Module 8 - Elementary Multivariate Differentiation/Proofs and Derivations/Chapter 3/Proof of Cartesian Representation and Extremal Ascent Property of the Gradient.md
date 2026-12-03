---
dg-publish: true
---
Let $m \in \mathbb{N}$, let $E \subseteq \mathbb{R}^m$, let $x_0 \in \operatorname{int}(E)$ be an interior point of $E$, and let $f : E \to \mathbb{R}$ be differentiable at $x_0$. Equip $T_{x_0}\mathbb{R}^m \cong \mathbb{R}^m$ with its standard Euclidean inner product $\langle \cdot, \cdot \rangle$ and induced norm $\|\cdot\|_2$ ([[Chapter 1 - Inner Products and Norms]], [[Chapter 1 - The Linear Structure on R^m]]). Because $x_0 \in \operatorname{int}(E)$, the differential $df(x_0) \in (T_{x_0}\mathbb{R}^m)'$ is uniquely determined ([[Proof of Partial Derivative Representation of the Differential of a Real-Valued Function]]). By [[Proof of the Riesz Representation Theorem via Orthogonal Complements]] ([[Chapter 3 - Orthogonal Complements and Minimization Problems]]), the gradient $\nabla f(x_0) = \operatorname{grad} f(x_0) \in T_{x_0}\mathbb{R}^m$ is the unique tangent vector representing $df(x_0)$ via:
$$
\begin{gather}
df(x_0)v = \langle \nabla f(x_0), v \rangle \qquad \text{for all } v \in T_{x_0}\mathbb{R}^m. \tag{1}
\end{gather}
$$

---
# Part 1: Cartesian Coordinate Formula
Let $\{e_1, \dots, e_m\}$ be an orthonormal basis defining a Cartesian coordinate system $(x^1, \dots, x^m)$ on $T_{x_0}\mathbb{R}^m \cong \mathbb{R}^m$ ([[Chapter 1 - The Linear Structure on R^m]], [[Chapter 2 - Orthonormal Bases]]). Applying Part (a) (Fourier expansion) of [[Proof of Fourier Expansion, Parseval's Identity, and Inner-Product Coordinates]] to $\nabla f(x_0) \in T_{x_0}\mathbb{R}^m$ yields:
$$
\begin{gather}
\nabla f(x_0) = \sum_{i=1}^m \langle \nabla f(x_0), e_i \rangle\,e_i. \tag{2}
\end{gather}
$$
In the Cartesian coordinates $(x^1, \dots, x^m)$ associated with $\{e_1, \dots, e_m\}$, incrementing the $i$-th coordinate $x^i$ by $t$ while holding the remaining coordinates fixed translates $x_0$ to $x_0 + t e_i$, so the $i$-th partial derivative $\frac{\partial f}{\partial x^i}(x_0)$ coincides with the vector derivative $D_{e_i} f(x_0) = \lim_{t \to 0} \frac{f(x_0 + t e_i) - f(x_0)}{t}$ (matching $\partial_i f(x_0)$ directly in the standard basis). Combining step 1 with Part 2 of [[Proof of Differential Representation, Trajectory Invariance, and Directional Linearity of the Vector Derivative]] gives, for each $i \in \{1, \dots, m\}$:
$$
\begin{gather}
\langle \nabla f(x_0), e_i \rangle = df(x_0)e_i = D_{e_i} f(x_0) = \frac{\partial f}{\partial x^i}(x_0). \tag{3}
\end{gather}
$$
Substituting step 3 into step 2 yields the Cartesian coordinate expansion:
$$
\begin{gather}
\nabla f(x_0) = \operatorname{grad} f(x_0) = \sum_{i=1}^m \frac{\partial f}{\partial x^i}(x_0)\,e_i = \left(\frac{\partial f}{\partial x^1}(x_0), \dots, \frac{\partial f}{\partial x^m}(x_0)\right). \tag{4}
\end{gather}
$$

Now let $e \in S(0; 1) \subset T_{x_0}\mathbb{R}^m$ be an arbitrary unit vector ($\|e\|_2 = 1$). For each $i \in \{1, \dots, m\}$, $\|e_i\|_2 = 1$ and [[Proof of the Cauchy-Schwarz Inequality]] give $|\langle e, e_i \rangle| \le \|e\|_2 \|e_i\|_2 = 1$, so the direction cosines $\cos\alpha_i := \langle e, e_i \rangle \in [-1, 1]$ are well-defined. By Part (a) of [[Proof of Fourier Expansion, Parseval's Identity, and Inner-Product Coordinates]], $e = \sum_{i=1}^m (\cos\alpha_i)\,e_i = (\cos\alpha_1, \dots, \cos\alpha_m)$ in the Cartesian frame $\{e_1, \dots, e_m\}$. Combining Part 2 of [[Proof of Differential Representation, Trajectory Invariance, and Directional Linearity of the Vector Derivative]], step 1, Part (c) (inner-product coordinates over $\mathbb{R}$) of [[Proof of Fourier Expansion, Parseval's Identity, and Inner-Product Coordinates]], and step 3 yields:
$$
\begin{gather}
D_e f(x_0) = df(x_0)e = \langle \nabla f(x_0), e \rangle = \sum_{i=1}^m \langle \nabla f(x_0), e_i \rangle \langle e, e_i \rangle = \sum_{i=1}^m \frac{\partial f}{\partial x^i}(x_0)\cos\alpha_i. \tag{5}
\end{gather}
$$

---
# Part 2: Direction-Cosine Formula and Norm Bound
Let $e \in S(0; 1) \subset T_{x_0}\mathbb{R}^m$ be any unit vector, so $\|e\|_2 = 1$. Combining Part 2 of [[Proof of Differential Representation, Trajectory Invariance, and Directional Linearity of the Vector Derivative]] with step 1 produces $D_e f(x_0) = \langle \nabla f(x_0), e \rangle$. Applying [[Proof of the Cauchy-Schwarz Inequality]] yields:
$$
\begin{gather}
\bigl|D_e f(x_0)\bigr| = \bigl|\langle \nabla f(x_0), e \rangle\bigr| \le \|\nabla f(x_0)\|_2\,\|e\|_2 = \|\nabla f(x_0)\|_2. \tag{6}
\end{gather}
$$
Suppose now that $\nabla f(x_0) \neq 0$, so $\|\nabla f(x_0)\|_2 > 0$ by definiteness of the Euclidean norm ([[Chapter 1 - Inner Products and Norms]]). Dividing step 6 by $\|\nabla f(x_0)\|_2 > 0$ confirms that
$$
\begin{gather}
-1 \le \frac{\langle \nabla f(x_0), e \rangle}{\|\nabla f(x_0)\|_2} \le 1, \tag{7}
\end{gather}
$$
so there exists a unique angle $\phi \in [0, \pi]$ satisfying $\cos\phi := \frac{\langle \nabla f(x_0), e \rangle}{\|\nabla f(x_0)\|_2}$. Multiplying by $\|\nabla f(x_0)\|_2$ gives the direction-cosine formula:
$$
\begin{gather}
D_e f(x_0) = \langle \nabla f(x_0), e \rangle = \|\nabla f(x_0)\|_2 \cos\phi. \tag{8}
\end{gather}
$$

---
# Part 3: Extremal Ascent, Steepest Descent, and Zero-Rate Orthogonality
If $\nabla f(x_0) = 0$, then $\|\nabla f(x_0)\|_2 = 0$, and step 6 forces $|D_e f(x_0)| \le 0$, whence $D_e f(x_0) = 0$ for every $e \in S(0; 1)$.

Assume henceforth that $\nabla f(x_0) \neq 0$, so $\|\nabla f(x_0)\|_2 > 0$. By step 6, every unit vector $e \in S(0; 1)$ satisfies:
$$
\begin{gather}
-\|\nabla f(x_0)\|_2 \le D_e f(x_0) \le \|\nabla f(x_0)\|_2. \tag{9}
\end{gather}
$$

- **Unique Global Maximum (Steepest Ascent):** Define $e_+ := \frac{\nabla f(x_0)}{\|\nabla f(x_0)\|_2} \in T_{x_0}\mathbb{R}^m$. By absolute homogeneity of $\|\cdot\|_2$, $\|e_+\|_2 = 1$, so $e_+ \in S(0; 1)$. By step 1, Part 2 of [[Proof of Differential Representation, Trajectory Invariance, and Directional Linearity of the Vector Derivative]], and homogeneity of the real inner product in the second slot:
  $$
  \begin{gather}
  D_{e_+} f(x_0) = \left\langle \nabla f(x_0),\, \frac{\nabla f(x_0)}{\|\nabla f(x_0)\|_2} \right\rangle = \frac{\|\nabla f(x_0)\|_2^2}{\|\nabla f(x_0)\|_2} = \|\nabla f(x_0)\|_2. \tag{10}
  \end{gather}
  $$
  By step 9 and step 10, $D_e f(x_0)$ attains its global maximum $+\|\nabla f(x_0)\|_2$ at $e_+$. Conversely, if any $e \in S(0; 1)$ satisfies $D_e f(x_0) = \|\nabla f(x_0)\|_2$, then $|\langle \nabla f(x_0), e \rangle| = \|\nabla f(x_0)\|_2\,\|e\|_2$. By the equality characterization of [[Proof of the Cauchy-Schwarz Inequality]], one of $e, \nabla f(x_0)$ is a scalar multiple of the other; because $\nabla f(x_0) \neq 0$, $e$ is a scalar multiple of $\nabla f(x_0)$, so $e = c\,\nabla f(x_0)$ for some $c \in \mathbb{R}$. Substituting $e = c\,\nabla f(x_0)$ into $D_e f(x_0) = \langle \nabla f(x_0), e \rangle = \|\nabla f(x_0)\|_2$ gives $c\,\|\nabla f(x_0)\|_2^2 = \|\nabla f(x_0)\|_2$, forcing $c = \|\nabla f(x_0)\|_2^{-1}$ and thus $e = e_+$. Therefore $e_+$ is the unique maximizer on $S(0; 1)$.

- **Unique Global Minimum (Steepest Descent):** Define $e_- := -\frac{\nabla f(x_0)}{\|\nabla f(x_0)\|_2} = -e_+ \in S(0; 1)$. By step 10 and inner-product homogeneity, $D_{e_-} f(x_0) = -D_{e_+} f(x_0) = -\|\nabla f(x_0)\|_2$, which by step 9 is the global minimum over $S(0; 1)$. If any $e \in S(0; 1)$ satisfies $D_e f(x_0) = -\|\nabla f(x_0)\|_2$, then $|\langle \nabla f(x_0), e \rangle| = \|\nabla f(x_0)\|_2\,\|e\|_2$, so the equality characterization of [[Proof of the Cauchy-Schwarz Inequality]] again forces $e = c\,\nabla f(x_0)$ for some $c \in \mathbb{R}$; substituting into $\langle \nabla f(x_0), e \rangle = -\|\nabla f(x_0)\|_2$ yields $c\,\|\nabla f(x_0)\|_2^2 = -\|\nabla f(x_0)\|_2$, forcing $c = -\|\nabla f(x_0)\|_2^{-1}$ and hence $e = e_-$. Therefore $e_-$ is the unique minimizer on $S(0; 1)$.

- **Zero-Rate Orthogonality:** For any $e \in S(0; 1)$, combining Part 2 of [[Proof of Differential Representation, Trajectory Invariance, and Directional Linearity of the Vector Derivative]] with step 1 and symmetry of the real inner product ([[Chapter 1 - Inner Products and Norms]]) yields:
  $$
  \begin{gather}
  D_e f(x_0) = 0 \iff \langle \nabla f(x_0), e \rangle = 0 \iff \langle e, \nabla f(x_0) \rangle = 0 \iff e \perp \nabla f(x_0). \tag{11}
  \end{gather}
  $$

$$\textbf{Q.E.D.}$$