---
dg-publish: true
---
# Linearity, Product, and Quotient Laws of Differentiation
Having established the multivariate differential as a local linear approximation $df(x) \in \mathcal{L}(T_x\mathbb{R}^m, T_{f(x)}\mathbb{R}^n)$ in [[Chapter 2 - The Differential of a Function of Several Variables]], the next stage of multivariate calculus develops the algebraic rules governing how differentiation interacts with linear combinations, pointwise products, quotients, compositions, and local inverses. Just as in single-variable calculus ([[Chapter 2 - The Basic Rules of Differentiation|Module 5, Chapter 2]]), these structural laws permit complex mappings to be differentiated systematically without returning to little-$o$ asymptotic expansions for every new formula.

### Linearity of Differentiation for Multivariate Mappings
Because the space $\mathcal{L}(\mathbb{R}^m, \mathbb{R}^n)$ of linear transformations is itself a real vector space under pointwise addition and scalar multiplication ([[Chapter 1 - Vector Space of Linear Maps|Linear Analysis, Module 3]], [[Proof of Vector Space Structure of the Space of Linear Maps]]), differentiating a linear combination of two differentiable mappings produces the corresponding linear combination of their differentials.

$$
\begin{align}
& \textbf{Theorem: Linearity of Differentiation for Multivariate Mappings} \\[5mm]
& \quad \text{Let } m, n \in \mathbb{N}, \text{ let } E \subseteq \mathbb{R}^m \text{ be a non-empty subset, and let } x \in E \cap E' \text{ be a limit point of } E. \\[2mm]
& \quad \text{Let } f_1, f_2 : E \to \mathbb{R}^n \text{ be mappings differentiable at } x \text{ with differentials } L_1(x), L_2(x) \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}^n), \\[2mm]
& \quad \text{and let } \lambda_1, \lambda_2 \in \mathbb{R} \text{ be arbitrary real scalars. Then:} \\[3.5mm]
& \qquad \text{1. The linear combination } (\lambda_1 f_1 + \lambda_2 f_2) : E \to \mathbb{R}^n \text{ is differentiable at } x, \text{ and} \\[2mm]
& \qquad \quad \lambda_1 L_1(x) + \lambda_2 L_2(x) \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}^n) \text{ is a differential of } (\lambda_1 f_1 + \lambda_2 f_2) \text{ at } x. \\[3.5mm]
& \qquad \text{2. In particular, whenever } x \in \operatorname{int}(E) \text{ (so all differentials are uniquely determined),} \\[2mm]
& \qquad \quad \text{the unique differential satisfies the exact operator and tangent-map equalities:} \\[3.5mm]
& \qquad \qquad d(\lambda_1 f_1 + \lambda_2 f_2)(x) = \lambda_1 df_1(x) + \lambda_2 df_2(x), \qquad (\lambda_1 f_1 + \lambda_2 f_2)'(x) = (\lambda_1 f_1' + \lambda_2 f_2')(x).
\end{align}
$$
(see [[Proof of Linearity of Differentiation for Multivariate Mappings]])

>[!danger]+ Intuition: Superposition of Tangent Linearizations
>If $f_1$ behaves locally near $x$ like its affine tangent $f_1(x) + L_1(x)h$ up to an error $o(\|h\|_2)$ and $f_2$ behaves locally like $f_2(x) + L_2(x)h$ up to $o(\|h\|_2)$, then multiplying by fixed scalars $\lambda_1, \lambda_2$ and adding cannot amplify higher-order remainders beyond $o(\|h\|_2)$ (by the triangle inequality of [[Chapter 1 - The Linear Structure on R^m]]). Thus the best linear approximation to $\lambda_1 f_1 + \lambda_2 f_2$ is simply the same linear combination of the individual tangent maps.

### Product and Quotient Rules for Scalar-Valued Functions
Pointwise multiplication and division are defined when the codomain is $\mathbb{R}$ ($n = 1$). Whereas linearity requires only the vector-space structure of $\mathbb{R}^n$, differentiating a product $f \cdot g$ or a quotient $f / g$ mixes function values with linear differentials and requires continuity at $x$ (guaranteed by [[Proof that Differentiability Implies Continuity of a Multivariate Mapping]]) to keep $g$ bounded away from zero on a local neighborhood in the quotient case.

$$
\begin{align}
& \textbf{Theorem: Product and Quotient Rules of Differentiation for Multivariate Scalar Functions} \\[5mm]
& \quad \text{Let } m \in \mathbb{N}, \text{ let } E \subseteq \mathbb{R}^m \text{ be a non-empty subset, and let } x \in E \cap E' \text{ be a limit point of } E. \\[2mm]
& \quad \text{Let } f, g : E \to \mathbb{R} \text{ be real-valued functions differentiable at } x \text{ with differentials } L_f(x), L_g(x) \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}). \\[2mm]
& \quad \text{Then:} \\[3.5mm]
& \qquad \text{1. \textit{Product Rule:}} \quad \text{The pointwise product } (f \cdot g) : E \to \mathbb{R} \text{ is differentiable at } x, \text{ with a differential} \\[2mm]
& \qquad \quad g(x)L_f(x) + f(x)L_g(x) \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}). \text{ Whenever } x \in \operatorname{int}(E), \text{ the unique differential satisfies:} \\[3.5mm]
& \qquad \qquad d(f \cdot g)(x) = g(x)\,df(x) + f(x)\,dg(x), \qquad (f \cdot g)'(x) = g(x)f'(x) + f(x)g'(x). \\[3.5mm]
& \qquad \text{2. \textit{Quotient Rule:}} \quad \text{If additionally } g(x) \neq 0, \text{ let } E_0 := \{y \in E \mid g(y) \neq 0\} = E \setminus g^{-1}(\{0\}). \\[2mm]
& \qquad \quad \text{Then } x \in E_0 \cap E_0' \text{ is a limit point of } E_0, \text{ the quotient } \frac{f}{g} : E_0 \to \mathbb{R} \text{ is differentiable at } x, \\[2mm]
& \qquad \quad \text{and } \frac{1}{g^2(x)}\bigl(g(x)L_f(x) - f(x)L_g(x)\bigr) \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}) \text{ is a differential of } \frac{f}{g} \text{ at } x. \\[2mm]
& \qquad \quad \text{Whenever } x \in \operatorname{int}(E), \text{ one has } x \in \operatorname{int}(E_0) \text{ and the unique differential satisfies:} \\[3.5mm]
& \qquad \qquad d\!\left(\frac{f}{g}\right)(x) = \frac{g(x)\,df(x) - f(x)\,dg(x)}{g^2(x)}, \qquad \left(\frac{f}{g}\right)'(x) = \frac{1}{g^2(x)}\bigl(g(x)f'(x) - f(x)g'(x)\bigr).
\end{align}
$$
(see [[Proof of Product and Quotient Rules of Differentiation for Multivariate Scalar Functions]])

>[!danger]+ Intuition: First-Order Bilinear Increments and Linearization of Reciprocals
>When both $f$ and $g$ shift by small increments $\Delta f$ and $\Delta g$, the product increment expands into three pieces: $g(x)\,\Delta f + f(x)\,\Delta g + \Delta f\,\Delta g$. Because boundedness of linear functionals ([[Proof of Boundedness and Uniform Continuity of Linear Maps on R^m]]) forces $|\Delta f|$ and $|\Delta g|$ to be at most $O(\|h\|_2)$, their cross term $\Delta f\,\Delta g$ decays as $O(\|h\|_2^2) = o(\|h\|_2)$ and disappears into the remainder, leaving only the two linear first-order terms. Similarly, for $g(x) \neq 0$, continuity preserves $|g(x+h)| > \frac{1}{2}|g(x)|$ nearby ([[Proof of the Local Properties of Continuous Mappings in R^m]]), so the reciprocal increment $\frac{1}{g(x+h)} - \frac{1}{g(x)}$ isolates $-\frac{L_g(x)h}{g^2(x)}$ plus a quadratic error $O(\|h\|_2^2) = o(\|h\|_2)$.

At any interior point $x \in \operatorname{int}(E)$, the unique differential fixes all coordinate partial derivatives and the Jacobi matrix ([[Proof of Uniqueness and Jacobian Matrix Representation of the Multivariate Differential]]). Translating *Theorem: Linearity of Differentiation for Multivariate Mappings* and *Theorem: Product and Quotient Rules of Differentiation for Multivariate Scalar Functions* through matrix linearity ([[Chapter 3 - Matrices|Linear Analysis, Module 3]], [[Proof of Linearity of Matrix Representation]]) yields the coordinatewise differentiation rules.

$$
\begin{align}
& \textbf{Corollary: Coordinate Partial-Derivative Rules for Linear Combinations, Products, and Quotients} \\[5mm]
& \quad \text{Let } m, n \in \mathbb{N}, \text{ let } E \subseteq \mathbb{R}^m, \text{ and let } x \in \operatorname{int}(E) \text{ be an interior point of } E. \text{ Then:} \\[3.5mm]
& \qquad \text{1. \textit{Linear Combinations:}} \quad \text{If } f_1, f_2 : E \to \mathbb{R}^n \text{ are differentiable at } x \text{ and } \lambda_1, \lambda_2 \in \mathbb{R}, \\[2mm]
& \qquad \quad \text{then all partial derivatives of } \lambda_1 f_1 + \lambda_2 f_2 \text{ exist at } x \text{ and satisfy } J_{\lambda_1 f_1 + \lambda_2 f_2}(x) = \lambda_1 J_{f_1}(x) + \lambda_2 J_{f_2}(x), \\[2mm]
& \qquad \quad \text{or componentwise for every } i \in \{1, \dots, m\} \text{ and } j \in \{1, \dots, n\}: \\[3.5mm]
& \qquad \qquad \partial_i\bigl(\lambda_1 f_1^j + \lambda_2 f_2^j\bigr)(x) = \lambda_1\,\partial_i f_1^j(x) + \lambda_2\,\partial_i f_2^j(x). \\[3.5mm]
& \qquad \text{2. \textit{Products:}} \quad \text{If } f, g : E \to \mathbb{R} \text{ are differentiable at } x, \text{ then all partial derivatives of } f \cdot g \text{ exist at } x \\[2mm]
& \qquad \quad \text{and satisfy } J_{f \cdot g}(x) = g(x) J_f(x) + f(x) J_g(x), \text{ or for every } i \in \{1, \dots, m\}: \\[3.5mm]
& \qquad \qquad \partial_i(f \cdot g)(x) = g(x)\,\partial_i f(x) + f(x)\,\partial_i g(x). \\[3.5mm]
& \qquad \text{3. \textit{Quotients:}} \quad \text{If } f, g : E \to \mathbb{R} \text{ are differentiable at } x \text{ and } g(x) \neq 0, \text{ then } x \in \operatorname{int}(E_0) \\[2mm]
& \qquad \quad \text{for } E_0 := \{y \in E \mid g(y) \neq 0\}, \text{ all partial derivatives of } f/g \text{ exist at } x \text{ and satisfy} \\[2mm]
& \qquad \quad J_{f/g}(x) = \frac{1}{g^2(x)}\bigl(g(x)J_f(x) - f(x)J_g(x)\bigr), \text{ or for every } i \in \{1, \dots, m\}: \\[3.5mm]
& \qquad \qquad \partial_i\!\left(\frac{f}{g}\right)(x) = \frac{g(x)\,\partial_i f(x) - f(x)\,\partial_i g(x)}{g^2(x)}.
\end{align}
$$
(see [[Proof of Coordinate Partial-Derivative Rules for Linear Combinations, Products, and Quotients]])

Extending the binary product rule inductively over any finite number of factors yields the multivariate Leibniz rule for products of $k$ scalar functions, a direct precursor to logarithmic differentiation later in this chapter.

$$
\begin{align}
& \textbf{Corollary: Finite-Product Differential Rule for Multivariate Scalar Functions} \\[5mm]
& \quad \text{Let } m, k \in \mathbb{N}, \text{ let } E \subseteq \mathbb{R}^m \text{ be a non-empty subset, and let } x \in E \cap E' \text{ be a limit point of } E. \\[2mm]
& \quad \text{Let } f_1, \dots, f_k : E \to \mathbb{R} \text{ be real-valued functions differentiable at } x \text{ with differentials } L_1(x), \dots, L_k(x) \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}). \\[2mm]
& \quad \text{Then:} \\[3.5mm]
& \qquad \text{1. The finite product } \prod_{r=1}^k f_r : E \to \mathbb{R} \text{ is differentiable at } x, \text{ with a differential given by:} \\[3.5mm]
& \qquad \qquad L_{\prod f_r}(x) = \sum_{r=1}^k \left(\prod_{\substack{s=1 \\ s \neq r}}^k f_s(x)\right) L_r(x). \\[3.5mm]
& \qquad \text{2. Whenever } x \in \operatorname{int}(E), \text{ the unique differential and its coordinate partial derivatives satisfy:} \\[3.5mm]
& \qquad \qquad d(f_1 \cdots f_k)(x) = \sum_{r=1}^k \left(\prod_{\substack{s=1 \\ s \neq r}}^k f_s(x)\right) df_r(x), \qquad \partial_i(f_1 \cdots f_k)(x) = \sum_{r=1}^k \left(\prod_{\substack{s=1 \\ s \neq r}}^k f_s(x)\right) \partial_i f_r(x) \quad (i \in \{1, \dots, m\}).
\end{align}
$$
(see [[Proof of Finite-Product Differential Rule for Multivariate Scalar Functions]])

>[!warning]+ Warning: Interior-Point Uniqueness and Non-Sufficiency of Coordinate Partial Rules
>Two distinct hypotheses in *Corollary: Coordinate Partial-Derivative Rules for Linear Combinations, Products, and Quotients* demand careful attention:
>1. **Interiority is essential for Jacobi equalities:** At a non-interior limit point $x \in (E \cap E') \setminus \operatorname{int}(E)$, the coordinate partial derivatives $\partial_i f^j(x)$ need not even be defined (if coordinate slices fail to accumulate at $x$), and the differential itself need not be unique ([[Chapter 2 - The Differential of a Function of Several Variables]]). Statements involving $df(x)$ or $J_f(x)$ therefore require $x \in \operatorname{int}(E)$.
>2. **Coordinate partial rules do not certify differentiability of a combination from non-differentiable parts:** Although the one-dimensional coordinate rules hold whenever each $\partial_i f_1^j(x)$ and $\partial_i f_2^j(x)$ exists, the mere existence of all partial derivatives of $\lambda_1 f_1 + \lambda_2 f_2$ or $f \cdot g$ at $x$ does not make the resulting mapping differentiable unless $f_1, f_2$ (or $f, g$) are themselves differentiable at $x$, as established by [[Proof of Non-Sufficiency of Continuity and Partial Derivatives for Multivariate Differentiability]].

---
# Differentiation of Composite Mappings (The Chain Rule)
Among all rules of differential calculus, the Chain Rule holds central conceptual status: it states that the operation of taking the tangent differential is functorial, converting composition of differentiable mappings between Euclidean spaces into composition of linear maps between their corresponding tangent spaces.

### The Chain Rule Between Euclidean Spaces
Consider a mapping $f : X \to Y$ followed by $g : Y \to \mathbb{R}^k$, where $X \subseteq \mathbb{R}^m$ and $Y \subseteq \mathbb{R}^n$. If $f$ is approximated near $x$ by $L_f(x) : T_x\mathbb{R}^m \to T_{f(x)}\mathbb{R}^n$ and $g$ is approximated near $y = f(x)$ by $L_g(y) : T_y\mathbb{R}^n \to T_{g(y)}\mathbb{R}^k$, then chaining both local approximations produces the composite linear operator $L_g(y) \circ L_f(x)$.

$$
\begin{align}
& \textbf{Theorem: Chain Rule for Mappings Between Euclidean Spaces} \\[5mm]
& \quad \text{Let } m, n, k \in \mathbb{N}, \text{ let } X \subseteq \mathbb{R}^m \text{ and } Y \subseteq \mathbb{R}^n \text{ be non-empty subsets, let } f : X \to Y \text{ and } g : Y \to \mathbb{R}^k \text{ be mappings,} \\[2mm]
& \quad \text{let } x \in X \cap X' \text{ be a limit point of } X, \text{ and assume that } y := f(x) \in Y \cap Y' \text{ is a limit point of } Y. \\[2mm]
& \quad \text{Suppose that } f \text{ is differentiable at } x \text{ with differential } L_f(x) \in \mathcal{L}(T_x\mathbb{R}^m, T_y\mathbb{R}^n) \text{ and } g \text{ is differentiable at } y \\[2mm]
& \quad \text{with differential } L_g(y) \in \mathcal{L}(T_y\mathbb{R}^n, T_{g(y)}\mathbb{R}^k). \text{ Then:} \\[3.5mm]
& \qquad \text{1. The composite mapping } g \circ f : X \to \mathbb{R}^k \text{ is differentiable at } x, \text{ and the linear composition} \\[2mm]
& \qquad \quad L_g(y) \circ L_f(x) \in \mathcal{L}(T_x\mathbb{R}^m, T_{g(y)}\mathbb{R}^k) \text{ is a differential of } g \circ f \text{ at } x. \\[3.5mm]
& \qquad \text{2. In particular, whenever } x \in \operatorname{int}(X) \text{ and } y = f(x) \in \operatorname{int}(Y), \text{ all differentials are uniquely determined} \\[2mm]
& \qquad \quad \text{and satisfy the tangent-space composition law:} \\[3.5mm]
& \qquad \qquad d(g \circ f)(x) = dg\bigl(f(x)\bigr) \circ df(x) : T_x\mathbb{R}^m \longrightarrow T_{g(f(x))}\mathbb{R}^k, \qquad (g \circ f)'(x) = g'\bigl(f(x)\bigr) \circ f'(x).
\end{align}
$$
(see [[Proof of the Chain Rule for Mappings Between Euclidean Spaces]])

>[!danger]+ Intuition: Linearized Tangents Chained Across Intermediate Spaces
>Under the multivariate microscope around $x$, a small tangent displacement $h \in T_x\mathbb{R}^m$ is mapped by $f$ to an intermediate displacement $t(h) = f(x + h) - f(x) \approx df(x)h$ anchored at $y = f(x)$ in $T_y\mathbb{R}^n$. Applying the microscope of $g$ at $y$ sends this intermediate vector to $g(y + t(h)) - g(y) \approx dg(y)t(h) \approx dg(y)(df(x)h)$. Both nonlinear errors—the distortion $\alpha(x; h)$ of $f$ pushed through the bounded linear operator $dg(y)$, and the distortion $\beta(y; t(h))$ of $g$ evaluated at a displacement of size $O(\|h\|_2)$—vanish faster than $\|h\|_2$.

>[!warning]+ Warning: Zero-Stagnation Guard and Interior-Point Hypotheses in the Chain Rule
>Two technical subtleties separate a rigorous multivariate Chain Rule from heuristic derivations:
>1. **Zero-stagnation guard ($t(h) = 0$):** Just as in one dimension ([[Chapter 2 - The Basic Rules of Differentiation|Module 5, Chapter 2]]), a naive proof that divides $\beta(y; t(h))$ by $\|t(h)\|_2 = \|f(x+h) - f(x)\|_2$ breaks down whenever $f(x+h) = f(x)$ occurs along displacements arbitrarily close to $h = 0$ (for example, when $f$ is locally constant or vanishes along a sequence $h_j \to 0$). Norm factorization from [[Chapter 1 - The Linear Structure on R^m]] writes $\|\beta(y; t)\|_2 = \eta(t)\|t\|_2$ on a punctured ball around $0$ with $\lim \eta(t) = 0$; extending $\eta(0) := 0$ makes $\eta$ continuous at $0$ and holds identically even when $t(h) = 0$, allowing composition of limits ([[Proof of the Local Properties of Continuous Mappings in R^m]]) without division by zero.
>2. **Interiority in both domain and intermediate image:** Uniqueness of $df(x)$ requires $x \in \operatorname{int}(X)$, while uniqueness of $dg(y)$ requires $y = f(x) \in \operatorname{int}(Y)$. Note that $x \in \operatorname{int}(X)$ alone does not force $f(x) \in \operatorname{int}(Y)$ (for instance, when $m < n$ and $Y = f(X)$ is a lower-dimensional curve or surface in $\mathbb{R}^n$). Thus Part 2 explicitly demands both $x \in \operatorname{int}(X)$ and $f(x) \in \operatorname{int}(Y)$.

##### Chain-Rule Composition of Tangent Differentials
```easy-tikz
title $\text{Chain Rule: } d(g \circ f)(x) = dg(f(x)) \circ df(x)$
xlabel $x^1 / y^1 / z^1$
ylabel $x^2 / y^2 / z^2$
show x from 0.0 to 12.0 and y from 0.0 to 8.0
axes on the edges
size 12 x 8
draw a circle at (1.9, 4.0) with radius 1.45, in teal, thick
draw an arrow from (1.4, 3.6) to (2.6, 4.5), in teal, very thick
draw a point at (1.4, 3.6) with label $x \in \operatorname{int}(X)$, in teal
draw a point at (2.0, 4.25) with label $h \in T_x\mathbb{R}^m$, in teal
draw a circle at (6.0, 4.0) with radius 1.55, in orange, thick
draw an arrow from (5.4, 3.4) to (6.7, 4.4), in orange, very thick
draw an arrow from (5.4, 3.4) to (6.45, 4.9), in green, dashed
draw a point at (5.4, 3.4) with label $y = f(x)$, in orange
draw a point at (6.5, 4.05) with label $df(x)h$, in orange
draw a point at (6.3, 5.2) with label $f(x + h)$, in green
draw a circle at (10.1, 4.0) with radius 1.6, in purple, thick
draw an arrow from (9.4, 3.2) to (10.8, 4.5), in purple, very thick
draw an arrow from (9.4, 3.2) to (10.4, 5.0), in brown, dashed
draw an arrow from (10.8, 4.5) to (10.4, 5.0), in red, very thick
draw a point at (9.4, 3.2) with label $z = g(y)$, in purple
draw a point at (10.65, 3.85) with label $dg(y)df(x)h$, in purple
draw a point at (10.3, 5.3) with label $g(f(x + h))$, in brown
draw a point at (11.15, 4.95) with label $o(\|h\|_2)$, in red
draw an arrow from (3.2, 5.9) to (4.7, 5.9), in green, thick
draw a point at (3.95, 6.3) with label $f : X \to Y$, in green
draw an arrow from (7.3, 5.9) to (8.8, 5.9), in brown, thick
draw a point at (8.05, 6.3) with label $g : Y \to \mathbb{R}^k$, in brown
draw an arrow from (3.2, 2.2) to (4.7, 2.2), in teal, thick
draw a point at (3.95, 1.8) with label $df(x)$, in teal
draw an arrow from (7.3, 2.2) to (8.8, 2.2), in orange, thick
draw a point at (8.05, 1.8) with label $dg(y)$, in orange
draw an arrow from (2.1, 1.0) to (9.9, 1.0), in purple, very thick
draw a point at (6.0, 0.55) with label $d(g \circ f)(x) = dg(f(x)) \circ df(x)$, in purple
```

### Jacobi Matrices, Componentwise Partials, and Differential Invariance
When $x \in \operatorname{int}(X)$ and $y = f(x) \in \operatorname{int}(Y)$, representing $df(x)$, $dg(y)$, and $d(g \circ f)(x)$ in standard bases converts linear operator composition into matrix multiplication via [[Proof of Matrix of a Product of Linear Maps]] and [[Proof of Entry of a Matrix Product as Row-Times-Column]] ([[Chapter 3 - Matrices|Linear Analysis, Module 3]]), while expanding scalar differentials via [[Proof of Coordinate Projection Differentials and 1-Form Expansion]] yields the classical invariance of the first differential.

$$
\begin{align}
& \textbf{Corollary: Jacobi Matrix, Componentwise, and Differential-Invariance Chain Rule} \\[5mm]
& \quad \text{Let } m, n, k \in \mathbb{N}, \text{ let } X \subseteq \mathbb{R}^m \text{ and } Y \subseteq \mathbb{R}^n, \text{ and let } f = (f^1, \dots, f^n) : X \to Y \text{ and } g = (g^1, \dots, g^k) : Y \to \mathbb{R}^k. \\[2mm]
& \quad \text{Assume that } x \in \operatorname{int}(X) \text{ and } y := f(x) \in \operatorname{int}(Y) \text{ are interior points, that } f \text{ is differentiable at } x, \\[2mm]
& \quad \text{and that } g \text{ is differentiable at } y. \text{ Then:} \\[3.5mm]
& \qquad \text{1. \textit{Jacobi Matrix Product:}} \quad \text{All partial derivatives } \partial_i(g^\ell \circ f)(x) \text{ (} \ell \in \{1, \dots, k\},\; i \in \{1, \dots, m\} \text{) exist,} \\[2mm]
& \qquad \quad \text{and the Jacobi matrix of } g \circ f \text{ at } x \text{ satisfies } J_{g \circ f}(x) = J_g\bigl(f(x)\bigr) J_f(x) \in \mathbb{R}^{k, m}, \text{ i.e., under Einstein summation over } j \in \{1, \dots, n\}: \\[3.5mm]
& \qquad \qquad \frac{\partial (g^\ell \circ f)}{\partial x^i}(x) = \partial_j g^\ell\bigl(f(x)\bigr)\,\partial_i f^j(x) = \sum_{j=1}^n \frac{\partial g^\ell}{\partial y^j}\bigl(f(x)\bigr)\,\frac{\partial f^j}{\partial x^i}(x) \qquad (\ell \in \{1, \dots, k\},\; i \in \{1, \dots, m\}). \\[3.5mm]
& \qquad \text{2. \textit{Scalar Composite Rule:}} \quad \text{When } k = 1 \text{ (so } z = g(y^1, \dots, y^n) : Y \to \mathbb{R}\text{), for each } i \in \{1, \dots, m\}: \\[3.5mm]
& \qquad \qquad \frac{\partial (g \circ f)}{\partial x^i}(x) = \sum_{j=1}^n \frac{\partial g}{\partial y^j}\bigl(f(x)\bigr)\,\frac{\partial f^j}{\partial x^i}(x) = \partial_j g\bigl(f(x)\bigr)\,\partial_i f^j(x). \\[3.5mm]
& \qquad \text{3. \textit{Invariance of the Form of the First Differential:}} \quad \text{Writing } y^j = f^j(x) \text{ with coordinate differentials } df^j(x) = \partial_i f^j(x)\,dx^i \in (T_x\mathbb{R}^m)' \\[2mm]
& \qquad \quad \text{and } dy^j \in (T_y\mathbb{R}^n)', \text{ every scalar component } z^\ell := g^\ell \circ f \text{ satisfies in } (T_x\mathbb{R}^m)': \\[3.5mm]
& \qquad \qquad d(g^\ell \circ f)(x) = \sum_{i=1}^m \frac{\partial (g^\ell \circ f)}{\partial x^i}(x)\,dx^i = \sum_{j=1}^n \frac{\partial g^\ell}{\partial y^j}(y)\,df^j(x) = \sum_{j=1}^n \frac{\partial g^\ell}{\partial y^j}(y)\bigl(dy^j \circ df(x)\bigr), \\[2mm]
& \qquad \quad \text{preserving the identical formal 1-form structure } dz^\ell = \partial_j g^\ell(y)\,dy^j \text{ whether } y^1, \dots, y^n \text{ are independent} \\[2mm]
& \qquad \quad \text{coordinates or differentiable intermediate functions of } x.
\end{align}
$$
(see [[Proof of the Jacobi Matrix, Componentwise, and Differential-Invariance Chain Rule]])

>[!info]+ Remark: First-Order Differential Invariance Versus Higher-Order Failure
>Part 3 of *Corollary: Jacobi Matrix, Componentwise, and Differential-Invariance Chain Rule* explains why symbolic 1-form algebra works identically in independent and dependent variables: whether $dy^j$ is an independent dual-basis functional in $(T_y\mathbb{R}^n)'$ or denotes the pullback $df^j(x) = dy^j \circ df(x) \in (T_x\mathbb{R}^m)'$, the expression $dz^\ell = \partial_j g^\ell(y)\,dy^j$ holds without modification. This invariance is strictly a first-order phenomenon. For twice-differentiable maps ($m = n = k = 1$, $z(x) = g(f(x))$), differentiating $z'(x) = g'(f(x))f'(x)$ once more produces:
>$$
>\begin{gather}
>z''(x) = g''\bigl(f(x)\bigr)\bigl(f'(x)\bigr)^2 + g'\bigl(f(x)\bigr)f''(x), \tag{1}
>\end{gather}
>$$
>so $d^2 z = g''(y)\,(dy)^2 + g'(y)\,d^2 y$ retains the second-order curvature term $g'(y)\,d^2 y$ whenever $y = f(x)$ is nonlinear (whereas $d^2 y = 0$ for an independent coordinate).

>[!example]- Example: Non-Isothermal Langmuir–Hinshelwood Catalytic Oxidation Rate Along Reactor Trajectories (Chemical Kinetics)
>**Premise:** In heterogeneous catalysis inside a non-isothermal plug-flow reactor, the surface oxidation rate $r : G \to \mathbb{R}$ (in $\mathrm{mol\cdot m^{-3}\cdot s^{-1}}$) of carbon monoxide on a platinum catalyst over the open positive state domain $G := \{(C, T) \in \mathbb{R}^2 \mid C > 0,\; T > 0\} \subset \mathbb{R}^2$ depends on reactant concentration $C$ ($\mathrm{mol\cdot m^{-3}}$) and absolute temperature $T$ ($\mathrm{K}$) via the Langmuir–Hinshelwood kinetic law:
>$$
>\begin{gather}
>r(C, T) := \frac{k(T)\,C}{\bigl(1 + K(T)\,C\bigr)^2}, \qquad k(T) := k_0 \exp\!\left(-\frac{T_a}{T}\right), \qquad K(T) := K_0 \exp\!\left(\frac{T_b}{T}\right), \tag{2}
>\end{gather}
>$$
>where $T_a = 1200\,\mathrm{K}$ is the activation temperature, $T_b = 400\,\mathrm{K}$ is the exothermic adsorption temperature scale, $k_0 = e^3\,\mathrm{s^{-1}}$, and $K_0 = e^{-1}\,\mathrm{m^3\cdot mol^{-1}}$. Factor $r$ through the intermediate kinetic-coverage map $\Phi : G \to Y := (0, \infty)^2$ and rational surface-rate map $g : Y \to \mathbb{R}$ defined by:
>$$
>\begin{gather}
>\Phi(C, T) := \bigl(u(C, T),\, w(C, T)\bigr) := \bigl(k(T)C,\; K(T)C\bigr), \qquad g(u, w) := \frac{u}{(1 + w)^2}. \tag{3}
>\end{gather}
>$$
>Consider a catalyst-bed state trajectory $\gamma : (-1, \infty) \to G$ parameterized by dimensionless axial residence time $\tau$:
>$$
>\begin{gather}
>\gamma(\tau) := \bigl(C(\tau),\, T(\tau)\bigr) := \Bigl(2 e^{-\tau/2},\;\; 400 + 80\bigl(1 - e^{-\tau/2}\bigr)\Bigr). \tag{4}
>\end{gather}
>$$
>1. Evaluate the reactor state $(C_0, T_0) := \gamma(0)$ and the intermediate kinetic state $(u_0, w_0) := \Phi(C_0, T_0)$, verify the interior-point hypotheses of *Theorem: Chain Rule for Mappings Between Euclidean Spaces* and *Corollary: Jacobi Matrix, Componentwise, and Differential-Invariance Chain Rule*, and compute the Jacobi matrices $J_\Phi(C_0, T_0) \in \mathbb{R}^{2, 2}$ and $J_g(u_0, w_0) \in \mathbb{R}^{1, 2}$.
>2. Compute $J_r(C_0, T_0) = J_g(u_0, w_0) J_\Phi(C_0, T_0)$ and interpret the opposite signs of $\partial_C r(C_0, T_0)$ and $\partial_T r(C_0, T_0)$ physically.
>3. Determine the total axial reaction-rate derivative $\frac{d(r \circ \gamma)}{d\tau}(0)$ both via the matrix Chain Rule $J_r(C_0, T_0) J_\gamma(0)$ and via first-differential invariance $dr(C_0, T_0) = \partial_u g(u_0, w_0)\,du + \partial_w g(u_0, w_0)\,dw$ evaluated on $h = \gamma'(0)$.
>
>**Solution:**
>**Step 1: Anchor Evaluation, Interiority, and Factor Jacobi Matrices:**
>Evaluating step 4 at $\tau_0 = 0 \in \operatorname{int}((-1, \infty))$ gives $C_0 = 2\,\mathrm{mol\cdot m^{-3}}$ and $T_0 = 400\,\mathrm{K}$. Because $G = (0, \infty)^2$ and $Y = (0, \infty)^2$ are open in $\mathbb{R}^2$, both $(C_0, T_0) \in \operatorname{int}(G)$ and $(u_0, w_0) \in \operatorname{int}(Y)$. At $T_0 = 400\,\mathrm{K}$, step 2 evaluates to:
>$$
>\begin{gather}
>k(400) = e^3 \exp\!\left(-\frac{1200}{400}\right) = 1\,\mathrm{s^{-1}}, \qquad K(400) = e^{-1} \exp\!\left(\frac{400}{400}\right) = 1\,\mathrm{m^3\cdot mol^{-1}}, \tag{5}
>\end{gather}
>$$
>so step 3 yields $(u_0, w_0) = (2, 2)$ and $r(2, 400) = g(2, 2) = \frac{2}{(1 + 2)^2} = \frac{2}{9}\,\mathrm{mol\cdot m^{-3}\cdot s^{-1}}$. Applying the one-dimensional Chain Rule ([[Chapter 2 - The Basic Rules of Differentiation|Module 5, Chapter 2]]) and [[Proof of the Master Catalog of Elementary Derivatives]] ([[Chapter 1 - Differentiable Functions|Module 5, Chapter 1]]) to $k(T)$ and $K(T)$ gives:
>$$
>\begin{gather}
>k'(T) = k(T)\frac{T_a}{T^2} \implies k'(400) = 1 \cdot \frac{1200}{400^2} = \frac{3}{400}, \qquad K'(T) = -K(T)\frac{T_b}{T^2} \implies K'(400) = -1 \cdot \frac{400}{400^2} = -\frac{1}{400}. \tag{6}
>\end{gather}
>$$
>On the open set $G$, the functions $(C, T) \mapsto C$, $(C, T) \mapsto k(T)$, and $(C, T) \mapsto K(T)$ are differentiable by composition of coordinate projections ([[Chapter 2 - The Differential of a Function of Several Variables]]) and differentiable univariate maps (*Theorem: Chain Rule for Mappings Between Euclidean Spaces*). By *Theorem: Product and Quotient Rules of Differentiation for Multivariate Scalar Functions* and [[Proof of the Coordinatewise Characterization of Differentiability in R^n]] ([[Chapter 2 - The Differential of a Function of Several Variables]]), $\Phi$ is differentiable on $G$. Using step 5 and step 6 at $(C_0, T_0) = (2, 400)$ yields:
>$$
>\begin{gather}
>J_\Phi(2, 400) = \begin{pmatrix} k(400) & C_0 k'(400) \\ K(400) & C_0 K'(400) \end{pmatrix} = \begin{pmatrix} 1 & \dfrac{3}{200} \\[2mm] 1 & -\dfrac{1}{200} \end{pmatrix} \in \mathbb{R}^{2, 2}. \tag{7}
>\end{gather}
>$$
>Similarly, on $Y = (0, \infty)^2$, $1 + w > 1 > 0$, so by *Theorem: Product and Quotient Rules of Differentiation for Multivariate Scalar Functions*, $g(u, w) = u/(1 + w)^2$ is differentiable on $Y$ with partial derivatives $\partial_u g(u, w) = (1 + w)^{-2}$ and $\partial_w g(u, w) = -2u(1 + w)^{-3}$, giving at $(u_0, w_0) = (2, 2)$:
>$$
>\begin{gather}
>J_g(2, 2) = \begin{pmatrix} \dfrac{1}{(1+2)^2} & -\dfrac{2(2)}{(1+2)^3} \end{pmatrix} = \begin{pmatrix} \dfrac{1}{9} & -\dfrac{4}{27} \end{pmatrix} \in \mathbb{R}^{1, 2}. \tag{8}
>\end{gather}
>$$
>
>**Step 2: Composite Jacobi Matrix and Kinetic Interpretation:**
>By *Corollary: Jacobi Matrix, Componentwise, and Differential-Invariance Chain Rule*, $r = g \circ \Phi$ is differentiable at $(2, 400)$ with Jacobi matrix formed by multiplying step 8 and step 7:
>$$
>\begin{gather}
>J_r(2, 400) = J_g(2, 2)\,J_\Phi(2, 400) = \begin{pmatrix} \dfrac{1}{9} & -\dfrac{4}{27} \end{pmatrix}\begin{pmatrix} 1 & \dfrac{3}{200} \\[2mm] 1 & -\dfrac{1}{200} \end{pmatrix} = \begin{pmatrix} \dfrac{1}{9} - \dfrac{4}{27} & \dfrac{3}{1800} + \dfrac{4}{5400} \end{pmatrix} = \begin{pmatrix} -\dfrac{1}{27} & \dfrac{13}{5400} \end{pmatrix}. \tag{9}
>\end{gather}
>$$
>In step 9, $\partial_C r(2, 400) = -\frac{1}{27}\,\mathrm{s^{-1}} < 0$ reflects carbon monoxide self-inhibition: at high coverage $w_0 = K C_0 = 2$, adding reactant crowds available platinum sites faster than it raises surface collision frequency. Conversely, $\partial_T r(2, 400) = \frac{13}{5400}\,\mathrm{mol\cdot m^{-3}\cdot s^{-1}\cdot K^{-1}} > 0$ combines two reinforcing positive channels: Arrhenius rate acceleration ($\frac{3}{1800} = \frac{9}{5400}$) and thermal desorption of inhibiting adsorbates ($\frac{4}{5400}$).
>
>**Step 3: Total Trajectory Derivative and First-Differential Invariance:**
>Differentiating step 4 at $\tau = 0$ gives the tangent velocity column $J_\gamma(0) = \begin{pmatrix} C'(0) \\ T'(0) \end{pmatrix} = \begin{pmatrix} -1 \\ 40 \end{pmatrix} \in \mathbb{R}^{2, 1}$. Multiplying step 9 by $J_\gamma(0)$ via *Corollary: Jacobi Matrix, Componentwise, and Differential-Invariance Chain Rule* yields:
>$$
>\begin{gather}
>\frac{d(r \circ \gamma)}{d\tau}(0) = J_r(2, 400) J_\gamma(0) = \left(-\frac{1}{27}\right)(-1) + \left(\frac{13}{5400}\right)(40) = \frac{1}{27} + \frac{13}{135} = \frac{18}{135} = \frac{2}{15}\,\mathrm{mol\cdot m^{-3}\cdot s^{-1}}. \tag{10}
>\end{gather}
>$$
>To verify first-differential invariance directly, evaluate the intermediate 1-forms $du = d\Phi^1(2, 400)$ and $dw = d\Phi^2(2, 400)$ from step 7 on the displacement $h = (-1, 40)$:
>$$
>\begin{gather}
>du(h) = 1(-1) + \frac{3}{200}(40) = -\frac{2}{5}, \qquad dw(h) = 1(-1) - \frac{1}{200}(40) = -\frac{6}{5}. \tag{11}
>\end{gather}
>$$
>Substituting step 11 into $dg(2, 2) = \frac{1}{9}\,du - \frac{4}{27}\,dw$ from step 8 yields $\frac{1}{9}(-\frac{2}{5}) - \frac{4}{27}(-\frac{6}{5}) = -\frac{2}{45} + \frac{8}{45} = \frac{2}{15}$, matching step 10 identically.

---
# Directional Derivatives and the Gradient
Partial derivatives measure rates of change strictly along the $m$ coordinate axes $e_1, \dots, e_m$. Extending this measurement to arbitrary displacement directions and smooth paths through an interior point $x_0 \in \operatorname{int}(E)$ reveals the geometric content of the differential covector $df(x_0)$ and motivates its Riesz dual vector, the gradient.

### Derivative Along a Vector and Trajectory Invariance
Probing a real-valued function $f : E \to \mathbb{R}$ along the straight line $t \mapsto x_0 + tv$ produces a one-dimensional difference quotient whose limit defines the derivative along $v$.

$$
\begin{align}
& \textbf{Definition: Derivative Along a Vector and Directional Derivative} \\[5mm]
& \quad \text{Let } m \in \mathbb{N}, \text{ let } E \subseteq \mathbb{R}^m, \text{ let } x_0 \in \operatorname{int}(E) \text{ be an interior point of } E, \text{ and let } f : E \to \mathbb{R} \\[2mm]
& \quad \text{be a real-valued function.} \\[3.5mm]
& \qquad \text{1. \textit{Derivative Along a Vector:}} \quad \text{For any tangent vector } v \in T_{x_0}\mathbb{R}^m, \text{ the \textit{derivative of } } f \\[2mm]
& \qquad \quad \text{\textit{at } } x_0 \text{ \textit{with respect to} (or \textit{along}) \textit{the vector} } v \text{ is the finite limit (whenever it exists in } \mathbb{R}\text{):} \\[3.5mm]
& \qquad \qquad D_v f(x_0) := \lim_{t \to 0} \frac{f(x_0 + t v) - f(x_0)}{t}. \\[3.5mm]
& \qquad \text{2. \textit{Directional Derivative:}} \quad \text{When } e \in S(0; 1) \subset T_{x_0}\mathbb{R}^m \text{ is a unit vector (} \|e\|_2 = 1\text{),} \\[2mm]
& \qquad \quad \text{the limit } D_e f(x_0) \text{ (also denoted } \frac{\partial f}{\partial e}(x_0)\text{) is called the \textit{directional derivative} of } f \text{ at } x_0 \\[2mm]
& \qquad \quad \text{in the direction } e. \text{ (For } v = 0, \text{ } D_0 f(x_0) = 0; \text{ for } v \neq 0 \text{ with } e := v / \|v\|_2, \\[2mm]
& \qquad \quad \text{the scaling relation } D_v f(x_0) = \|v\|_2\,D_e f(x_0) \text{ holds whenever either side exists.)}
\end{align}
$$

>[!danger]+ Intuition: Probing a Surface Along an Arbitrary Ray
>Just as partial derivatives slice the graph of $f$ with vertical planes parallel to the coordinate axes ([[Chapter 2 - The Differential of a Function of Several Variables]]), $D_e f(x_0)$ slices the graph along the vertical plane spanned by the horizontal unit ray $e$ and the vertical value axis, measuring the instantaneous slope of that cross-section curve at $x_0$. Scaling the velocity vector from $e$ to $v = \|v\|_2 e$ scales the traversal speed proportionally, multiplying the temporal rate of change by $\|v\|_2$.

>[!warning]+ Warning: Existence of All Directional Derivatives Does Not Imply Continuity or Differentiability
>Possessing a finite derivative $D_v f(x_0)$ along *every* vector $v \in T_{x_0}\mathbb{R}^m$—and even satisfying linearity $D_{\lambda_1 v_1 + \lambda_2 v_2} f(x_0) = \lambda_1 D_{v_1} f(x_0) + \lambda_2 D_{v_2} f(x_0)$—still probes only straight rays and therefore implies neither continuity nor multivariate differentiability at $x_0$.
>
>1. **Discontinuous function with linear directional derivatives:** Define $g : \mathbb{R}^2 \to \mathbb{R}$ as the indicator of the punctured parabola $x^2 = (x^1)^2$:
>   $$
>   \begin{gather}
>   g(x^1, x^2) := \begin{cases} 1, & x^2 = (x^1)^2 \text{ and } x^1 \neq 0, \\ 0, & \text{otherwise.} \end{cases} \tag{12}
>   \end{gather}
>   $$
>   Every straight line $t \mapsto t v = (t v^1, t v^2)$ intersects the punctured parabola $x^2 = (x^1)^2 \neq 0$ at most at $t = v^2 / (v^1)^2$ (when $v^1, v^2 \neq 0$) and never for sufficiently small $t \neq 0$. Thus $g(t v) = 0$ near $t = 0$ and $D_v g(0, 0) = 0$ for every $v \in \mathbb{R}^2$, yet $g(1/k, 1/k^2) = 1 \not\to 0 = g(0, 0)$, so $g$ is discontinuous and non-differentiable at $(0, 0)$.
>2. **Continuous counterexamples:** Even when $f$ is globally continuous on $\mathbb{R}^2$ and possesses all directional derivatives $D_v f(0, 0)$ (as in $\Phi$ and $\Psi$ of [[Proof of Non-Sufficiency of Continuity and Partial Derivatives for Multivariate Differentiability]]), nonlinear curvature along curved paths destroys $o(\|h\|_2)$ control.

When $f$ *is* differentiable at $x_0 \in \operatorname{int}(E)$, the Chain Rule immediately upgrades straight-line directional derivatives to arbitrary differentiable curves $\gamma$ passing through $x_0$ with velocity $v$, showing that $(f \circ \gamma)'(0)$ depends only on the tangent vector $v = \gamma'(0)$ and is linear in $v$.

$$
\begin{align}
& \textbf{Proposition: Differential Representation, Trajectory Invariance, and Directional Linearity of the Vector Derivative} \\[5mm]
& \quad \text{Let } m \in \mathbb{N}, \text{ let } E \subseteq \mathbb{R}^m, \text{ let } x_0 \in \operatorname{int}(E), \text{ and let } f : E \to \mathbb{R} \text{ be differentiable at } x_0. \text{ Then:} \\[3.5mm]
& \qquad \text{1. \textit{Differential and Coordinate Representation:}} \quad \text{For every vector } v = (v^1, \dots, v^m) = v^i e_i \in T_{x_0}\mathbb{R}^m, \\[2mm]
& \qquad \quad \text{the derivative } D_v f(x_0) \text{ exists and satisfies:} \\[3.5mm]
& \qquad \qquad D_v f(x_0) = df(x_0)v = \sum_{i=1}^m \frac{\partial f}{\partial x^i}(x_0)\,v^i = \partial_i f(x_0)\,v^i. \\[3.5mm]
& \qquad \quad \text{In particular, for the standard basis vectors } e_1, \dots, e_m \text{ of } \mathbb{R}^m, \text{ } D_{e_i} f(x_0) = \partial_i f(x_0) \text{ (} i \in \{1, \dots, m\}\text{).} \\[3.5mm]
& \qquad \text{2. \textit{Trajectory Invariance:}} \quad \text{For any open interval } I \subseteq \mathbb{R} \text{ containing } 0 \text{ and any curve } \gamma : I \to E \\[2mm]
& \qquad \quad \text{differentiable at } 0 \text{ with } \gamma(0) = x_0 \text{ and } \gamma'(0) = v \text{ (equivalently, } \gamma(t) = x_0 + t v + \alpha(t) \text{ with } \alpha(t) = o(t) \text{ as } t \to 0\text{),} \\[2mm]
& \qquad \quad \text{the composite function } f \circ \gamma : I \to \mathbb{R} \text{ is differentiable at } 0 \text{ and satisfies:} \\[3.5mm]
& \qquad \qquad (f \circ \gamma)'(0) = \left.\frac{d}{dt}\bigl(f(\gamma(t))\bigr)\right|_{t=0} = df(x_0)v = D_v f(x_0). \\[3.5mm]
& \qquad \text{3. \textit{Directional Linearity:}} \quad \text{For all } v_1, v_2 \in T_{x_0}\mathbb{R}^m \text{ and all } \lambda_1, \lambda_2 \in \mathbb{R}: \\[3.5mm]
& \qquad \qquad D_{\lambda_1 v_1 + \lambda_2 v_2} f(x_0) = \lambda_1 D_{v_1} f(x_0) + \lambda_2 D_{v_2} f(x_0).
\end{align}
$$
(see [[Proof of Differential Representation, Trajectory Invariance, and Directional Linearity of the Vector Derivative]])

### The Gradient Vector and Extremal Ascent
The differential $df(x_0)$ is a linear functional in the dual space $(T_{x_0}\mathbb{R}^m)'$ ([[Chapter 6 - Duality|Linear Analysis, Module 3]]). Equipping the tangent space $T_{x_0}\mathbb{R}^m$ with an inner product $\langle \cdot, \cdot \rangle$ invokes [[Proof of the Riesz Representation Theorem via Orthogonal Complements]] ([[Chapter 3 - Orthogonal Complements and Minimization Problems|Linear Analysis, Module 6]]) to convert this covector canonically into an anchored tangent vector.

$$
\begin{align}
& \textbf{Definition: Gradient of a Differentiable Function at a Point} \\[5mm]
& \quad \text{Let } m \in \mathbb{N}, \text{ let } \mathbb{R}^m \text{ be endowed with a real inner product } \langle \cdot, \cdot \rangle \text{ (in particular, the standard Euclidean} \\[2mm]
& \quad \text{inner product } \langle u, v \rangle = \delta_{ij} u^i v^j\text{), let } E \subseteq \mathbb{R}^m, \text{ let } x_0 \in \operatorname{int}(E), \text{ and let } f : E \to \mathbb{R} \text{ be differentiable at } x_0. \\[3.5mm]
& \quad \text{By the Riesz Representation Theorem on the finite-dimensional inner product space } (T_{x_0}\mathbb{R}^m, \langle \cdot, \cdot \rangle), \\[2mm]
& \quad \text{there exists a unique tangent vector } \xi \in T_{x_0}\mathbb{R}^m \text{ representing the differential } df(x_0) \in (T_{x_0}\mathbb{R}^m)' \text{ via:} \\[3.5mm]
& \qquad \qquad df(x_0)v = \langle \xi, v \rangle \qquad \text{for all } v \in T_{x_0}\mathbb{R}^m. \\[3.5mm]
& \quad \text{This unique representing vector } \xi \in T_{x_0}\mathbb{R}^m \text{ is called the \textit{gradient} of } f \text{ at } x_0 \text{ and is denoted } \operatorname{grad} f(x_0) \\[2mm]
& \quad \text{or } \nabla f(x_0), \text{ yielding:} \\[3.5mm]
& \qquad \qquad D_v f(x_0) = df(x_0)v = \langle \nabla f(x_0), v \rangle = \langle \operatorname{grad} f(x_0), v \rangle \qquad \text{for all } v \in T_{x_0}\mathbb{R}^m.
\end{align}
$$

>[!danger]+ Intuition: Dualizing the Differential Covector into a Tangent Arrow
>A differential $df(x_0)$ acts on a displacement $v$ to return a scalar rate of change; by itself, $df(x_0)$ is an element of the dual space $(T_{x_0}\mathbb{R}^m)'$ rather than a direction arrow in $T_{x_0}\mathbb{R}^m$. Introducing an inner product pairs each covector uniquely with an anchored arrow $\nabla f(x_0) \in T_{x_0}\mathbb{R}^m$ whose inner product with any velocity $v$ reproduces the directional derivative $D_v f(x_0)$.

>[!info]+ Remark: Gradient Vectors Versus Differential 1-Forms Under Non-Cartesian Metrics
>Whereas the differential 1-form $df(x_0) = \partial_i f(x_0)\,dx^i$ depends only on the linear coordinate structure of $\mathbb{R}^m$, the gradient vector $\nabla f(x_0)$ depends on the chosen inner product $\langle \cdot, \cdot \rangle$. In an arbitrary basis $\{e_1, \dots, e_m\}$ with metric tensor $g_{ij} := \langle e_i, e_j \rangle$ ([[Chapter 1 - The Linear Structure on R^m]]) and inverse matrix $(g^{ij}) := (g_{ij})^{-1}$, requiring $df(x_0)v = \langle \nabla_g f(x_0), v \rangle$ for all $v = v^j e_j$ yields:
>$$
>\begin{gather}
>g_{ij}\,(\nabla_g f(x_0))^i v^j = \partial_j f(x_0) v^j \implies \bigl(\nabla_g f(x_0)\bigr)^i = g^{ij}\,\partial_j f(x_0). \tag{13}
>\end{gather}
>$$
>Thus $\partial_1 f(x_0), \dots, \partial_m f(x_0)$ are the components of the *covector* $df(x_0)$, and they coincide numerically with the components of the *vector* $\nabla f(x_0)$ in step 13 precisely when $g_{ij} = \delta_{ij}$ (orthonormal Cartesian coordinates).

In Cartesian coordinates with the standard Euclidean inner product, Fourier expansion in an orthonormal basis ([[Chapter 2 - Orthonormal Bases|Linear Analysis, Module 6]]) and [[Proof of the Cauchy-Schwarz Inequality]] ([[Chapter 1 - Inner Products and Norms|Linear Analysis, Module 6]]) identify both the explicit components of $\nabla f(x_0)$ and its extremal directional property.

$$
\begin{align}
& \textbf{Proposition: Cartesian Representation and Extremal Ascent Property of the Gradient} \\[5mm]
& \quad \text{Let } m \in \mathbb{N}, \text{ let } E \subseteq \mathbb{R}^m, \text{ let } x_0 \in \operatorname{int}(E), \text{ and let } f : E \to \mathbb{R} \text{ be differentiable at } x_0. \text{ Equip } T_{x_0}\mathbb{R}^m \cong \mathbb{R}^m \\[2mm]
& \quad \text{with its standard Euclidean inner product } \langle \cdot, \cdot \rangle \text{ and norm } \|\cdot\|_2. \text{ Then:} \\[3.5mm]
& \qquad \text{1. \textit{Cartesian Coordinate Formula:}} \quad \text{In any Cartesian coordinate system on } \mathbb{R}^m \text{ with orthonormal basis } \{e_1, \dots, e_m\}, \\[2mm]
& \qquad \quad \text{the gradient vector has components:} \\[3.5mm]
& \qquad \qquad \nabla f(x_0) = \operatorname{grad} f(x_0) = \sum_{i=1}^m \frac{\partial f}{\partial x^i}(x_0)\,e_i = \left(\frac{\partial f}{\partial x^1}(x_0), \dots, \frac{\partial f}{\partial x^m}(x_0)\right), \\[3.5mm]
& \qquad \quad \text{and for any unit vector } e = (\cos\alpha_1, \dots, \cos\alpha_m) \in S(0; 1) \subset T_{x_0}\mathbb{R}^m \text{ (where } \cos\alpha_i := \langle e, e_i \rangle\text{):} \\[3.5mm]
& \qquad \qquad D_e f(x_0) = \langle \nabla f(x_0), e \rangle = \sum_{i=1}^m \frac{\partial f}{\partial x^i}(x_0)\cos\alpha_i. \\[3.5mm]
& \qquad \text{2. \textit{Direction-Cosine Formula and Norm Bound:}} \quad \text{For every unit vector } e \in S(0; 1) \subset T_{x_0}\mathbb{R}^m, \text{ } |D_e f(x_0)| \le \|\nabla f(x_0)\|_2; \\[2mm]
& \qquad \quad \text{moreover, if } \nabla f(x_0) \neq 0 \text{ and } \phi \in [0, \pi] \text{ denotes the angle between } e \text{ and } \nabla f(x_0) \text{ (}\cos\phi := \frac{\langle \nabla f(x_0), e \rangle}{\|\nabla f(x_0)\|_2}\text{),} \\[2mm]
& \qquad \quad \text{then } D_e f(x_0) = \|\nabla f(x_0)\|_2 \cos\phi. \\[3.5mm]
& \qquad \text{3. \textit{Extremal Ascent and Descent:}} \quad \text{If } \nabla f(x_0) = 0, \text{ then } D_e f(x_0) = 0 \text{ for every } e \in S(0; 1). \text{ If } \nabla f(x_0) \neq 0, \\[2mm]
& \qquad \quad \text{then over all unit vectors } e \in S(0; 1) \subset T_{x_0}\mathbb{R}^m: \\[2mm]
& \qquad \quad \text{(a) } D_e f(x_0) \text{ attains its unique global maximum } +\|\nabla f(x_0)\|_2 \text{ exclusively at } e_+ := \frac{\nabla f(x_0)}{\|\nabla f(x_0)\|_2}; \\[2mm]
& \qquad \quad \text{(b) } D_e f(x_0) \text{ attains its unique global minimum } -\|\nabla f(x_0)\|_2 \text{ exclusively at } e_- := -\frac{\nabla f(x_0)}{\|\nabla f(x_0)\|_2}; \\[2mm]
& \qquad \quad \text{(c) } D_e f(x_0) = 0 \text{ if and only if } e \perp \nabla f(x_0).
\end{align}
$$
(see [[Proof of Cartesian Representation and Extremal Ascent Property of the Gradient]])

##### Gradient Orthogonality, Level Curves, and Directional Cosine Projection
```easy-tikz
title $\text{Gradient } \nabla f(x_0) \text{, Level Curves } f = c\text{, and Directional Rate } D_e f(x_0) = \|\nabla f(x_0)\|_2 \cos\phi$
xlabel $x^1$
ylabel $x^2$
show x from -1.0 to 7.0 and y from -1.0 to 5.5
axes on the edges
size 12 x 8
draw a circle at (1.5, 1.8) with radius 1.1, in teal, thick
draw a circle at (1.5, 1.8) with radius 2.0, in orange, thick
draw a circle at (1.5, 1.8) with radius 2.9, in brown, dashed
draw a point at (0.35, 2.6) with label $f = c_0$, in teal
draw a point at (0.15, 3.6) with label $f = c_1 \; (c_1 > c_0)$, in orange
draw a point at (0.2, 4.55) with label $f = c_2 \; (c_2 > c_1)$, in brown
draw a line from (1.92, 4.71) to (4.28, 1.56), in green, dashed
draw an arrow from (3.1, 3.0) to (4.0, 1.8), in green, very thick
draw an arrow from (3.1, 3.0) to (5.1, 4.5), in red, very thick
draw an arrow from (3.1, 3.0) to (2.1, 2.25), in pink, very thick
draw an arrow from (3.1, 3.0) to (5.3, 3.2), in purple, very thick
draw a line from (5.1, 4.5) to (5.3, 3.2), in brown, dashed
draw a point at (3.1, 3.0) with label $x_0$, in teal
draw a point at (5.3, 4.85) with label $\nabla f(x_0) \propto e_+ \; (\text{max ascent})$, in red
draw a point at (1.6, 1.95) with label $e_- \; (\text{steepest descent})$, in pink
draw a point at (4.4, 1.45) with label $e_\perp \; (D_{e_\perp} f(x_0) = 0)$, in green
draw a point at (5.95, 3.2) with label $e \; (\text{angle } \phi)$, in purple
draw a point at (5.65, 3.85) with label $\text{proj} = \|\nabla f(x_0)\|_2 \cos\phi$, in brown
```

>[!example]- Example: Directional Derivative of Potential Temperature Along a Helical Radiosonde Ascent (Atmospheric Physics)
>**Premise:** In mesoscale atmospheric thermodynamics, the dry potential temperature $\theta : G \to \mathbb{R}$ (in $\mathrm{K}$) across an open tropospheric air column $G := \mathbb{R}^2 \times (0, 20) \subset \mathbb{R}^3$—with Cartesian coordinates $x = (x^1, x^2, z)$ representing eastward displacement, northward displacement, and altitude in kilometers ($\mathrm{km}$)—exhibits a frontal horizontal thermal anomaly superimposed on a logarithmic stratification profile:
>$$
>\begin{gather}
>\theta(x^1, x^2, z) := 290 + 4z + 4\ln\!\left(\frac{z}{2}\right) + \frac{12 x^1 - 3 x^2}{1 + (x^1)^2 + (x^2)^2}. \tag{14}
>\end{gather}
>$$
>A weather balloon carrying a radiosonde ascends along the helical trajectory $\gamma : (-2, 10) \to G$ parameterized by flight time $t$ (in $\mathrm{min}$):
>$$
>\begin{gather}
>\gamma(t) := \Bigl(\cos(0.2\,t) + \sin(0.2\,t),\;\; \cos(0.2\,t) - \sin(0.2\,t),\;\; 2 + 0.1\,t\Bigr). \tag{15}
>\end{gather}
>$$
>1. Verify that $\theta$ is differentiable at the anchor state $p_0 := \gamma(0) = (1, 1, 2) \in \operatorname{int}(G)$, and determine the Cartesian gradient vector $\nabla \theta(p_0)$ together with its Euclidean norm $\|\nabla \theta(p_0)\|_2$.
>2. Compute the instantaneous potential-temperature rate $\left.\frac{d}{dt}\theta(\gamma(t))\right|_{t=0}$ recorded by the radiosonde via *Proposition: Differential Representation, Trajectory Invariance, and Directional Linearity of the Vector Derivative*, and verify that an alternative curved ascent $\tilde{\gamma}(t) := \bigl(1 + 0.2t + t^2,\; 1 - 0.2t,\; 2 + 0.1 t\cos t\bigr)$ yields the exact same instantaneous rate at $t = 0$.
>3. Determine the unit flight direction $e$, the spatial directional derivative $D_e \theta(p_0)$, the cosine $\cos\phi$ of the alignment angle between $e$ and $\nabla \theta(p_0)$, the steepest-ascent direction $e_+$, and a horizontal isentropic unit direction $u \in S(0; 1)$ along which $D_u \theta(p_0) = 0$.
>
>**Solution:**
>**Step 1: Differentiability and Gradient Vector at $p_0 = (1, 1, 2)$:**
>On the open set $G = \mathbb{R}^2 \times (0, 20)$, $z \in (0, 20)$ ensures $z/2 > 0$ and $1 + (x^1)^2 + (x^2)^2 \ge 1 > 0$. Because coordinate projections, linear functions, polynomials, $\ln$ on $(0, \infty)$ ([[Proof of the Structural and Analytic Properties of the Natural Logarithm]]), and non-vanishing quotients are differentiable, *Theorem: Linearity of Differentiation for Multivariate Mappings*, *Theorem: Product and Quotient Rules of Differentiation for Multivariate Scalar Functions*, and *Theorem: Chain Rule for Mappings Between Euclidean Spaces* establish that $\theta$ is differentiable everywhere on $G$. Because $G$ is open, $p_0 = (1, 1, 2) \in \operatorname{int}(G)$. Differentiating step 14 partially at $(x^1, x^2, z)$ gives:
>$$
>\begin{align}
>\frac{\partial \theta}{\partial x^1}(x^1, x^2, z) &= \frac{12\bigl(1 + (x^1)^2 + (x^2)^2\bigr) - (12 x^1 - 3 x^2)(2 x^1)}{\bigl(1 + (x^1)^2 + (x^2)^2\bigr)^2}, \nonumber \\[2mm]
>\frac{\partial \theta}{\partial x^2}(x^1, x^2, z) &= \frac{-3\bigl(1 + (x^1)^2 + (x^2)^2\bigr) - (12 x^1 - 3 x^2)(2 x^2)}{\bigl(1 + (x^1)^2 + (x^2)^2\bigr)^2}, \qquad \frac{\partial \theta}{\partial z}(x^1, x^2, z) = 4 + \frac{4}{z}. \tag{16}
>\end{align}
>$$
>Evaluating step 16 at $p_0 = (1, 1, 2)$—where $1 + 1^2 + 1^2 = 3$ and $12(1) - 3(1) = 9$—produces:
>$$
>\begin{gather}
>\partial_1 \theta(p_0) = \frac{12(3) - 9(2)}{9} = 2, \qquad \partial_2 \theta(p_0) = \frac{-3(3) - 9(2)}{9} = -3, \qquad \partial_3 \theta(p_0) = 4 + \frac{4}{2} = 6. \tag{17}
>\end{gather}
>$$
>By *Proposition: Cartesian Representation and Extremal Ascent Property of the Gradient*, step 17 yields the gradient vector and its magnitude:
>$$
>\begin{gather}
>\nabla \theta(p_0) = (2,\, -3,\, 6)\,\mathrm{K\cdot km^{-1}}, \qquad \|\nabla \theta(p_0)\|_2 = \sqrt{2^2 + (-3)^2 + 6^2} = \sqrt{49} = 7\,\mathrm{K\cdot km^{-1}}. \tag{18}
>\end{gather}
>$$
>
>**Step 2: Radiosonde Rate Along $\gamma$ and Trajectory Invariance:**
>For $t \in (-2, 10)$, $2 + 0.1t \in (1.8, 3.0) \subset (0, 20)$, so $\gamma((-2, 10)) \subset G$. Differentiating step 15 componentwise gives $\gamma(0) = (1, 1, 2) = p_0$ and velocity vector:
>$$
>\begin{gather}
>v := \gamma'(0) = (0.2,\, -0.2,\, 0.1)\,\mathrm{km\cdot min^{-1}}, \qquad \|v\|_2 = \sqrt{0.2^2 + (-0.2)^2 + 0.1^2} = \sqrt{0.09} = 0.3\,\mathrm{km\cdot min^{-1}}. \tag{19}
>\end{gather}
>$$
>By *Proposition: Differential Representation, Trajectory Invariance, and Directional Linearity of the Vector Derivative* and *Definition: Gradient of a Differentiable Function at a Point*, combining step 18 and step 19 yields:
>$$
>\begin{gather}
>\left.\frac{d}{dt}\theta\bigl(\gamma(t)\bigr)\right|_{t=0} = D_v \theta(p_0) = \langle \nabla \theta(p_0), v \rangle = 2(0.2) + (-3)(-0.2) + 6(0.1) = 0.4 + 0.6 + 0.6 = 1.6\,\mathrm{K\cdot min^{-1}}. \tag{20}
>\end{gather}
>$$
>For the alternative curved ascent $\tilde{\gamma}(t) = (1 + 0.2t + t^2,\, 1 - 0.2t,\, 2 + 0.1t\cos t)$, evaluating at $t = 0$ gives $\tilde{\gamma}(0) = (1, 1, 2) = p_0$ and $\tilde{\gamma}'(0) = (0.2, -0.2, 0.1) = v$ (so $\tilde{\gamma}(t) = p_0 + t v + \alpha(t)$ with $\alpha(t) = (t^2, 0, 0.1t(\cos t - 1)) = o(t)$). By trajectory invariance in *Proposition: Differential Representation, Trajectory Invariance, and Directional Linearity of the Vector Derivative*, $\left.\frac{d}{dt}\theta(\tilde{\gamma}(t))\right|_{t=0} = D_v \theta(p_0) = 1.6\,\mathrm{K\cdot min^{-1}}$ identically, regardless of horizontal acceleration.
>
>**Step 3: Directional Cosine, Extremal Ascent, and Isentropic Direction:**
>Normalizing $v$ in step 19 produces the unit flight direction $e := \frac{v}{\|v\|_2} = \bigl(\frac{2}{3}, -\frac{2}{3}, \frac{1}{3}\bigr)$. By step 18 and step 20, the spatial directional derivative and alignment cosine are:
>$$
>\begin{gather}
>D_e \theta(p_0) = \frac{D_v \theta(p_0)}{\|v\|_2} = \frac{1.6}{0.3} = \frac{16}{3} \approx 5.3333\,\mathrm{K\cdot km^{-1}}, \qquad \cos\phi = \frac{D_e \theta(p_0)}{\|\nabla \theta(p_0)\|_2} = \frac{16/3}{7} = \frac{16}{21} \approx 0.7619 \quad (\phi \approx 40.37^\circ). \tag{21}
>\end{gather}
>$$
>By *Proposition: Cartesian Representation and Extremal Ascent Property of the Gradient*, the maximum spatial rate of increase at $p_0$ is $\|\nabla \theta(p_0)\|_2 = 7\,\mathrm{K\cdot km^{-1}}$ along $e_+ := \frac{1}{7}(2, -3, 6)$ (corresponding to $7 \times 0.3 = 2.1\,\mathrm{K\cdot min^{-1}}$ at airspeed $0.3\,\mathrm{km\cdot min^{-1}}$). Finally, setting $e^3 = 0$ in $\langle \nabla \theta(p_0), u \rangle = 2 u^1 - 3 u^2 + 6 u^3 = 0$ isolates the horizontal isentropic direction $u := \frac{1}{\sqrt{13}}(3, 2, 0) \in S(0; 1)$, satisfying $D_u \theta(p_0) = \frac{2(3) - 3(2)}{\sqrt{13}} = 0\,\mathrm{K\cdot km^{-1}}$.

---
# Differentiation of an Inverse Mapping
In single-variable calculus ([[Chapter 2 - The Basic Rules of Differentiation|Module 5, Chapter 2]], [[Proof of The Derivative of an Inverse Function]]), if a bijection $f$ has a continuous inverse at $y = f(x)$ and a non-zero derivative $f'(x) \neq 0$, then $f^{-1}$ is differentiable at $y$ with derivative $1/f'(x)$. In higher dimensions, non-vanishing of a scalar derivative is replaced by invertibility of the tangent differential $df(x) : T_x\mathbb{R}^m \to T_y\mathbb{R}^m$ (equivalently, $\det J_f(x) \neq 0$).

### Inverse Tangent Mappings and Jacobian Inversion
When a local bijection $f : U(x) \to V(y)$ between open neighborhoods in $\mathbb{R}^m$ is differentiable at $x$ with an invertible differential $df(x)$, continuity of $f^{-1}$ at $y$ ensures that the inverse mapping $f^{-1}$ inherits differentiability at $y$ and that its differential equals the operator inverse $[df(x)]^{-1}$.

$$
\begin{align}
& \textbf{Theorem: Derivative of an Inverse Mapping Between Euclidean Spaces} \\[5mm]
& \quad \text{Let } m \in \mathbb{N}, \text{ let } U(x) \subseteq \mathbb{R}^m \text{ be an open neighborhood of } x \in \mathbb{R}^m, \text{ and let } V(y) \subseteq \mathbb{R}^m \text{ be an open} \\[2mm]
& \quad \text{neighborhood of } y = f(x) \in \mathbb{R}^m. \text{ Assume that } f : U(x) \to V(y) \text{ is a bijection whose inverse mapping} \\[2mm]
& \quad f^{-1} : V(y) \to U(x) \text{ is continuous at } y \text{ (continuity of } f \text{ at } x \text{ being implied by differentiability below).} \\[3.5mm]
& \quad \text{If } f \text{ is differentiable at } x \text{ and its tangent differential } df(x) : T_x\mathbb{R}^m \to T_y\mathbb{R}^m \text{ is invertible} \\[2mm]
& \quad \text{(with inverse } [df(x)]^{-1} : T_y\mathbb{R}^m \to T_x\mathbb{R}^m \text{ and finite operator norm } \bigl\|[df(x)]^{-1}\bigr\|_{\mathrm{op}} > 0\text{), then:} \\[3.5mm]
& \qquad \text{1. The inverse mapping } f^{-1} : V(y) \to U(x) \text{ is differentiable at } y = f(x), \text{ and} \\[3.5mm]
& \qquad \qquad d(f^{-1})(y) = [df(x)]^{-1} : T_y\mathbb{R}^m \longrightarrow T_x\mathbb{R}^m, \qquad (f^{-1})'(y) = [f'(x)]^{-1}. \\[3.5mm]
& \qquad \text{2. In standard coordinates, the Jacobi matrices satisfy } \det J_f(x) \neq 0 \text{ and } J_{f^{-1}}(y) = \bigl(J_f(x)\bigr)^{-1} \in \mathbb{R}^{m, m}.
\end{align}
$$
(see [[Proof of the Derivative of an Inverse Mapping Between Euclidean Spaces]])

>[!danger]+ Intuition: Inverting the Local Affine Microscope
>If the Chain Rule holds for both $f$ and $f^{-1}$, differentiating the identity $f^{-1}(f(u)) = u$ forces $d(f^{-1})(y) \circ df(x) = \mathrm{id}_{T_x\mathbb{R}^m}$, leaving $[df(x)]^{-1}$ as the only candidate differential for $f^{-1}$ at $y$. Establishing that $f^{-1}$ actually *is* differentiable—rather than assuming it in advance—requires showing that the inverse increment $h(t) = f^{-1}(y + t) - x$ shrinks at worst proportionally to $\|t\|_2$, which is controlled quantitatively by the operator norm $M := \bigl\|[df(x)]^{-1}\bigr\|_{\mathrm{op}}$ together with continuity of $f^{-1}$ at $y$.

>[!warning]+ Warning: Necessity of Local Bijectivity, Continuity of the Inverse, and Operator-Norm Control
>Three hypotheses in *Theorem: Derivative of an Inverse Mapping Between Euclidean Spaces* serve distinct logical roles:
>1. **Differentiability and invertibility at a single point do not establish local bijectivity:** Unlike the full Inverse Function Theorem for $C^1$ mappings (proved in Chapter 6 via the Contraction Mapping Principle), pointwise differentiability at $x$ with $\det J_f(x) \neq 0$ does not guarantee that $f$ is injective or has an open image around $x$; hence bijectivity onto an open set $V(y)$ and continuity of $f^{-1}$ at $y$ must be assumed explicitly here.
>2. **Continuity of $f^{-1}$ at $y$ is essential:** Continuity guarantees that small target shifts $t \in B(0; \delta_1)$ produce inverse displacements $h(t)$ inside the small ball $B(0; \delta_0)$ where the remainder $\alpha(x; h)$ of $f$ is strictly dominated by $\frac{1}{2M}\|h\|_2$.
>3. **Role of the operator norm $M = \bigl\|[df(x)]^{-1}\bigr\|_{\mathrm{op}}$:** Applying $[df(x)]^{-1}$ to $t(h) = df(x)h + \alpha(x; h)$ and bounding via [[Proof of Boundedness and Uniform Continuity of Linear Maps on R^m]] yields $\|h\|_2 \le 2M\|t(h)\|_2$ locally, converting $h(t) = O(\|t\|_2)$ into $\alpha(x; h(t)) = o(\|t\|_2)$ without circularity.

>[!example]- Example: Planar Two-Link Robotic Manipulator Inverse Jacobian and Joint-Velocity Bounds (Robotics)
>**Premise:** Consider a planar two-link revolute robotic manipulator with rigid link lengths $L_1 = 2\,\mathrm{m}$ and $L_2 = 1\,\mathrm{m}$, whose forward kinematics mapping $f : U \to V$ converts joint-angle configurations $q = (\theta_1, \theta_2) \in U$ (in $\mathrm{rad}$) into end-effector Cartesian coordinates $x = (x^1, x^2) \in V$ (in $\mathrm{m}$) via:
>$$
>\begin{gather}
>f(\theta_1, \theta_2) := \bigl(2\cos\theta_1 + \cos(\theta_1 + \theta_2),\;\; 2\sin\theta_1 + \sin(\theta_1 + \theta_2)\bigr), \tag{22}
>\end{gather}
>$$
>restricted to the open elbow-up joint domain $U := \bigl(-\frac{\pi}{2}, \frac{\pi}{2}\bigr) \times (0, \pi) \subset \mathbb{R}^2$ and its image $V := f(U) \subset \mathbb{R}^2$.
>1. Verify explicitly that $V$ is open in $\mathbb{R}^2$, that $f : U \to V$ is a bijection, and that its inverse kinematics mapping $f^{-1} : V \to U$ is continuous everywhere on $V$ (by exhibiting closed-form formulas for $\theta_2(x)$ and $\theta_1(x)$).
>2. Fix the right-angle elbow configuration $q_0 := \bigl(0, \frac{\pi}{2}\bigr) \in U$ with end-effector target $x_0 := f(q_0) = (2, 1) \in V$. Apply *Theorem: Derivative of an Inverse Mapping Between Euclidean Spaces* to verify differentiability of $f^{-1}$ at $x_0$, compute the inverse Jacobi matrix $J_{f^{-1}}(2, 1)$, and compute the exact operator norm $\bigl\|[df(q_0)]^{-1}\bigr\|_{\mathrm{op}}$.
>3. Compute the linearized joint correction $df^{-1}(2, 1)t$ for an end-effector step $t = (0.02, -0.04)\,\mathrm{m}$, compare it against the exact inverse $f^{-1}(2.02, 0.96)$, and explain why the theorem fails along the workspace boundary $\theta_2 \in \{0, \pi\}$.
>
>**Solution:**
>**Step 1: Bijectivity, Openness of $V$, and Continuity of $f^{-1}$:**
>For any $q = (\theta_1, \theta_2) \in U = (-\frac{\pi}{2}, \frac{\pi}{2}) \times (0, \pi)$ and $x = f(q)$ in step 22, applying the cosine addition identity yields $\|x\|_2^2 = 4 + 1 + 4\cos\theta_2 = 5 + 4\cos\theta_2$. Because $\cos : (0, \pi) \to (-1, 1)$ is strictly decreasing and bijective, $\|x\|_2 \in (1, 3)$ and $\theta_2$ is uniquely recovered by:
>$$
>\begin{gather}
>\theta_2(x) = \arccos\!\left(\frac{\|x\|_2^2 - 5}{4}\right) \in (0, \pi). \tag{23}
>\end{gather}
>$$
>Rewriting step 22 as a rotation of $\bigl(2 + \cos\theta_2, \sin\theta_2\bigr)$ by $\theta_1$ gives $x^1 + i x^2 = e^{i\theta_1}\bigl(2 + \cos\theta_2 + i\sin\theta_2\bigr)$. Since $2 + \cos\theta_2 > 1$ and $\sin\theta_2 \in (0, 1]$ on $(0, \pi)$, the elbow offset angle $\alpha(\theta_2) := \arctan\!\left(\frac{\sin\theta_2}{2 + \cos\theta_2}\right)$ attains its maximum when $\frac{d}{d\theta_2}\frac{\sin\theta_2}{2+\cos\theta_2} = \frac{2\cos\theta_2 + 1}{(2+\cos\theta_2)^2} = 0$, i.e., $\cos\theta_2 = -\frac{1}{2}$, giving $0 < \alpha(\theta_2) \le \arctan(1/\sqrt{3}) = \frac{\pi}{6}$. Consequently, the polar angle $\phi$ of $x$ satisfies $\phi = \theta_1 + \alpha(\theta_2) \in (-\frac{\pi}{2}, \frac{2\pi}{3}) \subset (-\pi, \pi)$, so $x$ lies in the open slit annulus $W := \{x \in \mathbb{R}^2 \mid 1 < \|x\|_2 < 3\} \setminus \{(x^1, 0) \mid x^1 \le 0\}$. On $W$, $\|x\|_2 + x^1 > 0$ everywhere and $\phi(x) = 2\arctan\!\left(\frac{x^2}{\|x\|_2 + x^1}\right)$ is continuous ([[Proof of the Local Properties of Continuous Mappings in R^m]], [[Chapter 2 - Limits and Continuity of Functions of Several Variables|Module 7, Chapter 2]]), so:
>$$
>\begin{gather}
>\theta_1(x) = 2\arctan\!\left(\frac{x^2}{\|x\|_2 + x^1}\right) - \arctan\!\left(\frac{\sin\theta_2(x)}{2 + \cos\theta_2(x)}\right) \tag{24}
>\end{gather}
>$$
>is continuous on $W$, and $V = f(U) = \{x \in W \mid -\frac{\pi}{2} < \theta_1(x) < \frac{\pi}{2}\}$ is open in $\mathbb{R}^2$ as the preimage of $(-\frac{\pi}{2}, \frac{\pi}{2})$ under the continuous map $\theta_1 : W \to \mathbb{R}$ ([[Proof of the Topological Open-Preimage Characterization of Continuity]]). Steps 23 and 24 exhibit the explicit continuous inverse $f^{-1} : V \to U$.
>
>**Step 2: Inverse Jacobi Matrix and Operator Norm at $q_0 = (0, \frac{\pi}{2})$:**
>Because $f$ is composed of smooth trigonometric functions on the open set $U$, $f$ is differentiable at $q_0 = (0, \frac{\pi}{2}) \in U$ with $x_0 = f(0, \frac{\pi}{2}) = (2, 1) \in V$ and Jacobi matrix:
>$$
>\begin{gather}
>J_f(\theta_1, \theta_2) = \begin{pmatrix} -2\sin\theta_1 - \sin(\theta_1 + \theta_2) & -\sin(\theta_1 + \theta_2) \\ 2\cos\theta_1 + \cos(\theta_1 + \theta_2) & \cos(\theta_1 + \theta_2) \end{pmatrix}, \qquad J_f\!\left(0, \frac{\pi}{2}\right) = \begin{pmatrix} -1 & -1 \\ 2 & 0 \end{pmatrix}. \tag{25}
>\end{gather}
>$$
>From step 25, $\det J_f(0, \frac{\pi}{2}) = (-1)(0) - (-1)(2) = 2 \neq 0$, so $df(q_0)$ is invertible. By *Theorem: Derivative of an Inverse Mapping Between Euclidean Spaces*, $f^{-1}$ is differentiable at $x_0 = (2, 1)$ with inverse Jacobi matrix:
>$$
>\begin{gather}
>J_{f^{-1}}(2, 1) = \left[J_f\!\left(0, \frac{\pi}{2}\right)\right]^{-1} = \frac{1}{2}\begin{pmatrix} 0 & 1 \\ -2 & -1 \end{pmatrix} = \begin{pmatrix} 0 & \frac{1}{2} \\[1.5mm] -1 & -\frac{1}{2} \end{pmatrix} \in \mathbb{R}^{2, 2}. \tag{26}
>\end{gather}
>$$
>To compute the exact operator norm $\bigl\|[df(q_0)]^{-1}\bigr\|_{\mathrm{op}}$ of $A := J_{f^{-1}}(2, 1)$ in step 26, take any unit vector $u = (\cos\psi, \sin\psi) \in S(0; 1) \subset \mathbb{R}^2$ and expand $\|A u\|_2^2$:
>$$
>\begin{align}
>\|A u\|_2^2 &= \left(\frac{1}{2}\sin\psi\right)^2 + \left(-\cos\psi - \frac{1}{2}\sin\psi\right)^2 = \cos^2\psi + \cos\psi\sin\psi + \frac{1}{2}\sin^2\psi \nonumber \\[2mm]
>&= \frac{3}{4} + \frac{1}{4}\cos(2\psi) + \frac{1}{2}\sin(2\psi) \le \frac{3}{4} + \sqrt{\left(\frac{1}{4}\right)^2 + \left(\frac{1}{2}\right)^2} = \frac{3 + \sqrt{5}}{4}, \tag{27}
>\end{align}
>$$
>using Cauchy–Schwarz ([[Proof of the Cauchy-Schwarz Inequality]]) on $(\frac{1}{4}, \frac{1}{2})$ and $(\cos 2\psi, \sin 2\psi)$, with equality attained when $(\cos 2\psi, \sin 2\psi) = \frac{1}{\sqrt{5}}(1, 2)$. Taking the square root in step 27 yields:
>$$
>\begin{gather}
>\bigl\|[df(q_0)]^{-1}\bigr\|_{\mathrm{op}} = \frac{\sqrt{3 + \sqrt{5}}}{2} = \frac{1 + \sqrt{5}}{2\sqrt{2}} \approx 1.1441\,\mathrm{rad\cdot m^{-1}}. \tag{28}
>\end{gather}
>$$
>In step 28, $\bigl\|[df(q_0)]^{-1}\bigr\|_{\mathrm{op}}$ bounds the worst-case local amplification from Cartesian end-effector perturbation $\|t\|_2$ to joint-angle deviation $\|h\|_2$.
>
>**Step 3: Linearized Step, Exact Comparison, and Boundary Singularities:**
>For the target displacement $t = (0.02, -0.04)\,\mathrm{m}$ ($\|t\|_2 = \sqrt{0.0020} \approx 0.0447\,\mathrm{m}$), step 26 predicts the first-order joint increment:
>$$
>\begin{gather}
>df^{-1}(2, 1)t = \begin{pmatrix} 0 & \frac{1}{2} \\ -1 & -\frac{1}{2} \end{pmatrix}\begin{pmatrix} 0.02 \\ -0.04 \end{pmatrix} = \begin{pmatrix} -0.0200 \\ 0.0000 \end{pmatrix}\,\mathrm{rad}. \tag{29}
>\end{gather}
>$$
>At $x_0 + t = (2.02, 0.96)$, evaluating steps 23 and 24 exactly gives $\|x_0 + t\|_2^2 = 2.02^2 + 0.96^2 = 5.0020$, whence $\theta_2 = \arccos(0.0005) \approx \frac{\pi}{2} - 0.00050000002$ and $\theta_1 = \arctan(0.96/2.02) - \arctan(\sin\theta_2/(2 + \cos\theta_2)) \approx -0.0198973\,\mathrm{rad}$. Thus the exact joint increment is $h = f^{-1}(2.02, 0.96) - (0, \frac{\pi}{2}) \approx (-0.0198973, -0.0005000)\,\mathrm{rad}$ with $\|h\|_2 \approx 0.019904\,\mathrm{rad} \le 1.1441(0.04472) \approx 0.05117\,\mathrm{rad}$, differing from step 29 by $\|\beta(x_0; t)\|_2 \approx 0.000510\,\mathrm{rad} = o(\|t\|_2)$. Finally, along $\theta_2 \in \{0, \pi\}$, $\det J_f(\theta_1, \theta_2) = 2\sin\theta_2 = 0$: at full extension ($\theta_2 = 0$, $\|x\|_2 = 3$) or full retraction ($\theta_2 = \pi$, $\|x\|_2 = 1$), $df(q)$ drops rank to $1$, violating invertibility of $df(q)$ and causing inverse joint velocities to blow up for radial motions across the workspace boundary.

---
# Contact Tangent Vectors, Level Sets, Potential Fields, and Logarithmic Error Analysis
The basic laws of differentiation immediately yield four foundational constructions used throughout geometry, mathematical physics, and numerical error analysis: the coordinate-invariant definition of tangent vectors as first-order contact classes of paths, level sets, potential vector fields, and logarithmic differentials.

### First-Order Contact Equivalence of Paths and Tangent Vectors
In [[Chapter 2 - The Differential of a Function of Several Variables]], the tangent space $T_{x_0}\mathbb{R}^m$ was defined algebraically as the space of anchored displacement pairs $(x_0, h)$. Passing to equivalence classes of differentiable paths under first-order contact ([[Chapter 3 - Cartesian Products and Relations|Module 1, Chapter 3]], [[Proof of the Fundamental Theorem of Equivalence Relations]]) reproduces $T_{x_0}\mathbb{R}^m$ canonically as a coordinate-invariant geometric object that transforms functorially under invertible differentiable coordinate changes.

$$
\begin{align}
& \textbf{Proposition: First-Order Contact Equivalence Characterization of Tangent Vectors} \\[5mm]
& \quad \text{Let } m \in \mathbb{N} \text{ and fix a basepoint } x_0 \in \mathbb{R}^m. \text{ Denote by } \mathcal{P}(x_0) \text{ the set of all paths } \gamma : (-\delta_\gamma, \delta_\gamma) \to \mathbb{R}^m \\[2mm]
& \quad \text{(}\delta_\gamma > 0\text{) satisfying } \gamma(0) = x_0, \text{ and by } \mathcal{P}_1(x_0) \subseteq \mathcal{P}(x_0) \text{ the subset of paths differentiable at } t = 0. \\[2mm]
& \quad \text{Define the binary relation } \sim \text{ on } \mathcal{P}(x_0) \text{ by:} \\[3.5mm]
& \qquad \qquad \gamma_1 \sim \gamma_2 \iff d\bigl(\gamma_1(t), \gamma_2(t)\bigr) = o(t) \quad \text{as } t \to 0. \\[3.5mm]
& \quad \text{Then:} \\[3.5mm]
& \qquad \text{1. \textit{Equivalence Relation:}} \quad \sim \text{ is an equivalence relation (reflexive, symmetric, and transitive) on } \mathcal{P}(x_0) \\[2mm]
& \qquad \quad \text{(and hence on } \mathcal{P}_1(x_0)\text{).} \\[3.5mm]
& \qquad \text{2. \textit{Tangent-Space Bijection:}} \quad \text{For } \gamma_1, \gamma_2 \in \mathcal{P}_1(x_0), \text{ } \gamma_1 \sim \gamma_2 \iff \gamma_1'(0) = \gamma_2'(0), \text{ and the map} \\[2mm]
& \qquad \quad \Phi : \mathcal{P}_1(x_0) / {\sim} \longrightarrow T_{x_0}\mathbb{R}^m, \qquad \Phi([\gamma]) := \gamma'(0) \\[2mm]
& \qquad \quad \text{is a well-defined bijection (each tangent vector } v \in T_{x_0}\mathbb{R}^m \text{ being represented by } \gamma_v(t) := x_0 + t v\text{).} \\[3.5mm]
& \qquad \text{3. \textit{Vector-Space Operations on Contact Classes:}} \quad \text{The operations} \\[3.5mm]
& \qquad \qquad [\gamma_1] + [\gamma_2] := \bigl[t \mapsto \gamma_1(t) + \gamma_2(t) - x_0\bigr], \qquad \lambda \cdot [\gamma_1] := \bigl[t \mapsto \gamma_1(\lambda t)\bigr] = \bigl[t \mapsto x_0 + \lambda(\gamma_1(t) - x_0)\bigr] \\[3.5mm]
& \qquad \quad \text{are well-defined on } \mathcal{P}_1(x_0) / {\sim} \text{ (independent of class representatives) and turn } \Phi : \mathcal{P}_1(x_0) / {\sim} \to T_{x_0}\mathbb{R}^m \\[2mm]
& \qquad \quad \text{into a real vector-space isomorphism.} \\[3.5mm]
& \qquad \text{4. \textit{Coordinate and Diffeomorphic Invariance:}} \quad \text{Both the relation } \sim \text{ and the induced vector-space operations} \\[2mm]
& \qquad \quad \text{on } \mathcal{P}_1(x_0) / {\sim} \text{ are invariant under every linear or affine change of coordinates on } \mathbb{R}^m, \text{ and under any} \\[2mm]
& \qquad \quad \text{local mapping } \varphi : U(x_0) \to V(y_0) \text{ differentiable at } x_0 \text{ with invertible } d\varphi(x_0) \text{ and continuous inverse } \varphi^{-1} \text{ at } y_0, \\[2mm]
& \qquad \quad \text{the pushforward } \varphi_*([\gamma]) := [\varphi \circ \gamma] \text{ is a well-defined linear isomorphism satisfying } \Phi\bigl(\varphi_*([\gamma])\bigr) = d\varphi(x_0)\Phi([\gamma]).
\end{align}
$$
(see [[Proof of First-Order Contact Equivalence Characterization of Tangent Vectors]])

>[!danger]+ Intuition: Velocities as Intrinsic Curve Equivalence Classes
>Two trajectories passing through $x_0$ at $t = 0$ have first-order contact when their separation shrinks faster than the elapsed parameter $|t|$, meaning that a first-order microscope cannot distinguish them near $t = 0$. Each tangent vector $v \in T_{x_0}\mathbb{R}^m$ corresponds precisely to one such equivalence class of mutually tangent paths, and pushing paths forward by $\varphi \circ \gamma$ transfers tangent classes cleanly across nonlinear coordinate charts (preparing directly for tangent spaces on embedded surfaces in Chapter 7).

##### First-Order Contact Equivalence Classes of Paths at a Point
```easy-tikz
title $\text{First-Order Contact Equivalence } \gamma_1 \sim \gamma_2 \iff d(\gamma_1(t), \gamma_2(t)) = o(t)$
xlabel $x^1$
ylabel $x^2$
show x from -0.5 to 8.5 and y from -0.5 to 6.5
axes on the edges
size 12 x 8
plot 2.0 + 0.5*(x - 2.0) from x = 0.4 to 7.2, in teal, very thick
plot 2.0 + 0.5*(x - 2.0) + 0.14*(x - 2.0)^2 from x = 0.4 to 6.2, in orange, thick
plot 2.0 + 0.5*(x - 2.0) - 0.10*(x - 2.0)^2 from x = 0.4 to 7.2, in green, thick
plot 2.0 + 1.35*(x - 2.0) - 0.05*(x - 2.0)^2 from x = 0.9 to 5.1, in brown, thick
draw an arrow from (2.0, 2.0) to (4.2, 3.1), in purple, very thick
draw an arrow from (2.0, 2.0) to (3.5, 4.025), in pink, very thick
draw a line from (4.2, 2.616) to (4.2, 3.7776), in red, dashed
draw a line from (5.6, 2.504) to (5.6, 5.6144), in red, dashed
draw a point at (2.0, 2.0) with label $x_0$, in purple
draw a point at (4.45, 2.85) with label $v = \gamma'(0) \in T_{x_0}\mathbb{R}^m$, in purple
draw a point at (3.2, 4.35) with label $\tilde{v} = \tilde{\gamma}'(0) \neq v$, in pink
draw a point at (6.5, 4.3) with label $\gamma_v(t) = x_0 + tv$, in teal
draw a point at (6.0, 5.9) with label $\gamma_1 \sim \gamma_v$, in orange
draw a point at (6.7, 2.15) with label $\gamma_2 \sim \gamma_v$, in green
draw a point at (5.05, 5.45) with label $\tilde{\gamma} \nsim \gamma_v$, in brown
draw a point at (4.9, 3.25) with label $d(\gamma_1(t), \gamma_2(t)) = o(t)$, in red
```

### Level Sets and Potential Vector Fields
The geometric relation between a scalar function and its gradient vector connects two fundamental objects: the preimage sets on which the function takes constant values ([[Chapter 4 - Functions and Cardinality|Module 1, Chapter 4]], [[Chapter 2 - Limits and Continuity of Functions of Several Variables|Module 7, Chapter 2]]) and vector fields generated by differentiation.

$$
\begin{align}
& \textbf{Definition: Level Set of a Multivariate Scalar Function} \\[5mm]
& \quad \text{Let } m \in \mathbb{N}, \text{ let } E \subseteq \mathbb{R}^m \text{ be a non-empty subset (in particular, a domain } G \subseteq \mathbb{R}^m\text{),} \\[2mm]
& \quad \text{let } f : E \to \mathbb{R} \text{ be a real-valued function, and let } c \in \mathbb{R} \text{ be a real constant.} \\[3.5mm]
& \quad \text{The \textit{level set} (or } c\text{-\textit{level set}}) \text{ of } f \text{ at level } c \text{ is the preimage of } \{c\} \text{ under } f: \\[3.5mm]
& \qquad \qquad L_c(f) := f^{-1}(\{c\}) = \{x \in E \mid f(x) = c\}. \\[3.5mm]
& \quad \text{(When } m = 2, \text{ a non-empty level set is also called a \textit{level curve} or \textit{contour line}; when } m = 3, \\[2mm]
& \quad \text{it is called a \textit{level surface} or \textit{isosurface}.)}
\end{align}
$$

>[!danger]+ Intuition: Horizontal Slices of a Graph
>For $m = 2$, slicing the graph surface $z = f(x^1, x^2)$ with the horizontal plane $z = c$ and projecting the intersection down onto the domain $\mathbb{R}^2$ traces out the contour line $L_c(f)$. Along any differentiable curve $\gamma$ lying inside $L_c(f)$, $f(\gamma(t)) \equiv c$ forces $\langle \nabla f(x_0), \gamma'(0) \rangle = 0$, geometrically accounting for the perpendicularity of $\nabla f(x_0)$ to level curves and surfaces (analyzed further in Chapters 5 and 7).

Assigning a tangent vector to every point of an open region produces a vector field; whenever that field arises globally as the gradient of a single scalar function, it forms a potential field.

$$
\begin{align}
& \textbf{Definition: Vector Field and Potential Field} \\[5mm]
& \quad \text{Let } m \in \mathbb{N} \text{ and let } G \subseteq \mathbb{R}^m \text{ be an open subset (in particular, a domain in } \mathbb{R}^m\text{).} \\[3.5mm]
& \qquad \text{1. \textit{Vector Field:}} \quad \text{A \textit{vector field} on } G \text{ is a mapping } V \text{ assigning to every point } x \in G \\[2mm]
& \qquad \quad \text{a tangent vector } V(x) \in T_x\mathbb{R}^m \text{ (under } T_x\mathbb{R}^m \cong \mathbb{R}^m, \text{ equivalently a mapping } V = (V^1, \dots, V^m) : G \to \mathbb{R}^m\text{).} \\[3.5mm]
& \qquad \text{2. \textit{Potential Field and Potential:}} \quad \text{A vector field } V \text{ on } G \text{ is called a \textit{potential field}} \\[2mm]
& \qquad \quad \text{on } G \text{ if there exists a differentiable real-valued function } U : G \to \mathbb{R} \text{ such that:} \\[3.5mm]
& \qquad \qquad V(x) = \operatorname{grad} U(x) = \nabla U(x) \qquad \text{for all } x \in G. \\[3.5mm]
& \qquad \quad \text{Any such function } U : G \to \mathbb{R} \text{ is called a \textit{potential} (or \textit{scalar potential}) of the field } V \text{ on } G.
\end{align}
$$

>[!danger]+ Intuition: Recovering a Field from Its Scalar Topography
>Rather than specifying $m$ separate component functions $(V^1, \dots, V^m)$ independently at every point of $G$, a potential field compresses the entire vector field into a single scalar topography $U : G \to \mathbb{R}$. By *Proposition: Cartesian Representation and Extremal Ascent Property of the Gradient*, the field arrows $V(x) = \nabla U(x)$ always point orthogonally across the level sets of $U$ toward increasing values of $U$.

>[!info]+ Remark: Force Function Versus Potential Energy Convention
>In classical mechanics and mathematical physics, a conservative force field $F$ is conventionally written with a negative sign relative to the *potential energy* $\Phi := -U$, whereas $U$ is termed the *force function*:
>$$
>\begin{gather}
>F(x) = \nabla U(x) = -\nabla \Phi(x) \qquad (x \in G). \tag{30}
>\end{gather}
>$$
>Under step 30, forces push particles down the gradient of potential energy $\Phi$ (toward lower $\Phi$) and up the gradient of $U$.

### Logarithmic Differentials and First-Order Relative-Error Bounds
Combining the Chain Rule with the natural logarithm ([[Proof of the Structural and Analytic Properties of the Natural Logarithm]]) converts multiplicative products and quotients into additive sums and differences of relative differentials. Using $\ln|f|$ rather than $\ln f$ ensures the formula remains valid regardless of the sign of $f(x_0) \neq 0$.

$$
\begin{align}
& \textbf{Proposition: Logarithmic Differential Identity and First-Order Relative-Error Bound for Products and Quotients} \\[5mm]
& \quad \text{Let } m \in \mathbb{N}, \text{ let } E \subseteq \mathbb{R}^m, \text{ and let } x_0 \in \operatorname{int}(E). \text{ Then:} \\[3.5mm]
& \qquad \text{1. \textit{Logarithmic Differential of a Non-Zero Function:}} \quad \text{If } f : E \to \mathbb{R} \text{ is differentiable at } x_0 \text{ with } f(x_0) \neq 0, \\[2mm]
& \qquad \quad \text{then there exists } r > 0 \text{ with } B(x_0; r) \subseteq E \text{ such that } f(x) \neq 0 \text{ on } B(x_0; r), \text{ the function } \ln|f| : B(x_0; r) \to \mathbb{R} \\[2mm]
& \qquad \quad \text{is differentiable at } x_0, \text{ and its differential satisfies:} \\[3.5mm]
& \qquad \qquad d\bigl(\ln|f|\bigr)(x_0) = \frac{1}{f(x_0)}\,df(x_0). \\[3.5mm]
& \qquad \text{2. \textit{Product–Quotient Logarithmic Differential:}} \quad \text{Let } p, q \in \mathbb{N}_0 \text{ with } p + q \ge 1, \text{ and let } f_1, \dots, f_p, g_1, \dots, g_q : E \to \mathbb{R} \\[2mm]
& \qquad \quad \text{be differentiable at } x_0 \text{ with } f_r(x_0) \neq 0 \text{ (} 1 \le r \le p \text{) and } g_s(x_0) \neq 0 \text{ (} 1 \le s \le q \text{). Then on a sufficiently small} \\[2mm]
& \qquad \quad \text{ball } B(x_0; r_0) \subseteq E \text{ where all factors remain non-zero, the rational combination } F(x) := \frac{\prod_{r=1}^p f_r(x)}{\prod_{s=1}^q g_s(x)} \\[2mm]
& \qquad \quad \text{is differentiable at } x_0 \text{ with } F(x_0) \neq 0 \text{ and satisfies:} \\[3.5mm]
& \qquad \qquad \frac{dF(x_0)}{F(x_0)} = d\bigl(\ln|F|\bigr)(x_0) = \sum_{r=1}^p \frac{df_r(x_0)}{f_r(x_0)} - \sum_{s=1}^q \frac{dg_s(x_0)}{g_s(x_0)}. \\[3.5mm]
& \qquad \text{3. \textit{First-Order Relative-Error Expansion and Bound:}} \quad \text{For } h \in B(0; r_0) \subset T_{x_0}\mathbb{R}^m, \text{ define the exact relative} \\[2mm]
& \qquad \quad \text{increments } \delta_F(x_0; h) := \frac{F(x_0+h)-F(x_0)}{F(x_0)}, \text{ } \delta_{f_r}(x_0; h) := \frac{f_r(x_0+h)-f_r(x_0)}{f_r(x_0)}, \text{ and } \delta_{g_s}(x_0; h) := \frac{g_s(x_0+h)-g_s(x_0)}{g_s(x_0)}. \text{ Then:} \\[3.5mm]
& \qquad \qquad \delta_F(x_0; h) = \sum_{r=1}^p \frac{df_r(x_0)h}{f_r(x_0)} - \sum_{s=1}^q \frac{dg_s(x_0)h}{g_s(x_0)} + o(\|h\|_2) = \sum_{r=1}^p \delta_{f_r}(x_0; h) - \sum_{s=1}^q \delta_{g_s}(x_0; h) + o(\|h\|_2) \quad (h \to 0), \\[2mm]
& \qquad \quad \text{and consequently the magnitude of the relative error obeys the first-order sum bound:} \\[3.5mm]
& \qquad \qquad \bigl|\delta_F(x_0; h)\bigr| \le \sum_{r=1}^p \left|\frac{df_r(x_0)h}{f_r(x_0)}\right| + \sum_{s=1}^q \left|\frac{dg_s(x_0)h}{g_s(x_0)}\right| + o(\|h\|_2) = \sum_{r=1}^p \bigl|\delta_{f_r}(x_0; h)\bigr| + \sum_{s=1}^q \bigl|\delta_{g_s}(x_0; h)\bigr| + o(\|h\|_2) \quad (h \to 0).
\end{align}
$$
(see [[Proof of Logarithmic Differential Identity and First-Order Relative-Error Bound for Products and Quotients]])

>[!danger]+ Intuition: Turning Multiplicative Sensitivity into Additive Relative Weights
>Taking $\ln|F|$ maps multiplication to addition and division to subtraction. Differentiating this logarithm replaces absolute increments $dF$ by dimensionless fractional changes $dF / F$, revealing how each numerator factor contributes positively and each denominator factor contributes negatively to a directional drift, whereas unknown-sign measurement tolerances combine additively in absolute value through the triangle inequality.

>[!example]- Example: Fabry–Pérot Interferometer Logarithmic Differential Uncertainty Budget (Optical Metrology)
>**Premise:** In precision optical metrology, a planar Fabry–Pérot etalon of plate spacing $L > 0$ ($\mathrm{m}$), intracavity refractive index $n > 0$ (dimensionless), incidence angle $\theta \in (0, \frac{\pi}{2})$ ($\mathrm{rad}$), and laser vacuum wavelength $\lambda > 0$ ($\mathrm{m}$) operates on the open parameter domain $E := (0, \infty)^2 \times (0, \frac{\pi}{2}) \times (0, \infty) \subset \mathbb{R}^4$ at interference fringe order:
>$$
>\begin{gather}
>F(n, L, \theta, \lambda) := \frac{2\,n\,L\,\cos\theta}{\lambda}, \tag{31}
>\end{gather}
>$$
>with companion free spectral range $\Delta\nu(n, L, \theta) = \frac{c}{2 n L \cos\theta}$ ($c$ fixed). Consider the nominal fused-silica operating state $x_0 := (n_0, L_0, \theta_0, \lambda_0) = \bigl(1.50,\; 0.010\,\mathrm{m},\; \frac{\pi}{6}\,\mathrm{rad},\; 6.0 \times 10^{-7}\,\mathrm{m}\bigr) \in \operatorname{int}(E)$, subject to a joint calibration perturbation:
>$$
>\begin{gather}
>h := (\Delta n, \Delta L, \Delta\theta, \Delta\lambda) = \bigl(0.0015,\;\; 2.0 \times 10^{-5}\,\mathrm{m},\;\; 0.002\sqrt{3}\,\mathrm{rad},\;\; -3.0 \times 10^{-10}\,\mathrm{m}\bigr). \tag{32}
>\end{gather}
>$$
>1. Apply *Proposition: Logarithmic Differential Identity and First-Order Relative-Error Bound for Products and Quotients* to derive the logarithmic differential $d(\ln|F|)(x_0) = \frac{dF(x_0)}{F(x_0)}$ in terms of $(dn, dL, d\theta, d\lambda)$ and explicitly separate the signed first-order relative error from the worst-case absolute uncertainty budget.
>2. Evaluate both the signed first-order relative change and the worst-case relative uncertainty bound for the perturbation in step 32, explaining the cancellation observed in the signed sum.
>3. Compute the exact perturbed fringe order $F(x_0 + h)$ and exact relative error $\delta_F(x_0; h)$, verifying agreement up to an $o(\|h\|_2)$ remainder.
>
>**Solution:**
>**Step 1: Logarithmic Differential Derivation:**
>Write step 31 as $F(x) = \frac{f_1(x) f_2(x) f_3(x)}{g_1(x)}$ with $f_1(x) := 2n$, $f_2(x) := L$, $f_3(x) := \cos\theta$, and $g_1(x) := \lambda$. On the open set $E = (0, \infty)^2 \times (0, \frac{\pi}{2}) \times (0, \infty)$, every factor is differentiable and strictly positive (in particular, $\cos\theta > 0$ on $(0, \frac{\pi}{2})$). By *Proposition: Logarithmic Differential Identity and First-Order Relative-Error Bound for Products and Quotients*:
>$$
>\begin{gather}
>\frac{dF(x_0)}{F(x_0)} = d\bigl(\ln|F|\bigr)(x_0) = \frac{df_1(x_0)}{f_1(x_0)} + \frac{df_2(x_0)}{f_2(x_0)} + \frac{df_3(x_0)}{f_3(x_0)} - \frac{dg_1(x_0)}{g_1(x_0)} = \frac{dn}{n_0} + \frac{dL}{L_0} - (\tan\theta_0)\,d\theta - \frac{d\lambda}{\lambda_0}, \tag{33}
>\end{gather}
>$$
>since $df_1(x_0)/f_1(x_0) = (2\,dn)/(2n_0) = dn/n_0$ and $df_3(x_0)/f_3(x_0) = (-\sin\theta_0\,d\theta)/\cos\theta_0 = -(\tan\theta_0)\,d\theta$. Consequently, the signed first-order relative error satisfies $\delta_F(x_0; h) = \frac{\Delta n}{n_0} + \frac{\Delta L}{L_0} - (\tan\theta_0)\,\Delta\theta - \frac{\Delta\lambda}{\lambda_0} + o(\|h\|_2)$, whereas by the triangle inequality (Part 3 of the same proposition), the worst-case absolute relative uncertainty obeys:
>$$
>\begin{gather}
>\bigl|\delta_F(x_0; h)\bigr| \le \left|\frac{\Delta n}{n_0}\right| + \left|\frac{\Delta L}{L_0}\right| + \bigl|\tan\theta_0\bigr|\,\bigl|\Delta\theta\bigr| + \left|\frac{\Delta\lambda}{\lambda_0}\right| + o(\|h\|_2). \tag{34}
>\end{gather}
>$$
>
>**Step 2: Evaluation of Signed Drift Versus Worst-Case Tolerance Budget:**
>At $\theta_0 = \frac{\pi}{6}$, $\cos\theta_0 = \frac{\sqrt{3}}{2}$ and $\tan\theta_0 = \frac{1}{\sqrt{3}}$, so step 31 gives $F(x_0) = \frac{2(1.50)(0.010)(\sqrt{3}/2)}{6.0 \times 10^{-7}} = 25000\sqrt{3} \approx 43301.2702$. Evaluating each relative component of step 32 in step 33 yields:
>$$
>\begin{gather}
>\frac{\Delta n}{n_0} = \frac{0.0015}{1.50} = +0.0010, \qquad \frac{\Delta L}{L_0} = \frac{2.0 \times 10^{-5}}{0.010} = +0.0020, \nonumber \\[2mm]
>-(\tan\theta_0)\,\Delta\theta = -\frac{1}{\sqrt{3}}\bigl(0.002\sqrt{3}\bigr) = -0.0020, \qquad -\frac{\Delta\lambda}{\lambda_0} = -\frac{-3.0 \times 10^{-10}}{6.0 \times 10^{-7}} = +0.0005. \tag{35}
>\end{gather}
>$$
>Summing step 35 according to step 33 and step 34 yields:
>$$
>\begin{gather}
>\frac{dF(x_0)h}{F(x_0)} = +0.0010 + 0.0020 - 0.0020 + 0.0005 = +0.0015 \;(+0.15\%), \nonumber \\[2mm]
>\text{worst-case bound } \approx 0.0010 + 0.0020 + 0.0020 + 0.0005 = 0.0055 \;(0.55\%). \tag{36}
>\end{gather}
>$$
>Step 36 demonstrates why signed differentials must be distinguished from absolute tolerance sums: for the specific directional perturbation $h$, cavity thermal expansion ($+0.20\%$) is exactly canceled to first order by angular tilt increase ($-0.20\%$), leaving a net $+0.15\%$ shift, whereas unknown-sign instrument tolerances sum constructively to $0.55\%$. (If a signed optical detuning factor such as $n - n_{\mathrm{ref}}$ appears in place of $n$, replacing $\ln F$ by $\ln|F|$ handles both positive and negative detunings identically.)
>
>**Step 3: Exact Perturbed Evaluation and Remainder Check:**
>Evaluating step 31 directly at $x_0 + h = (1.5015,\; 0.01002,\; \frac{\pi}{6} + 0.002\sqrt{3},\; 5.997 \times 10^{-7})$ gives:
>$$
>\begin{gather}
>F(x_0 + h) = \frac{2(1.5015)(0.01002)\cos\bigl(\frac{\pi}{6} + 0.002\sqrt{3}\bigr)}{5.997 \times 10^{-7}} \approx 43365.8206, \qquad \delta_F(x_0; h) = \frac{F(x_0 + h) - F(x_0)}{F(x_0)} \approx +0.00149073. \tag{37}
>\end{gather}
>$$
>Comparing step 37 against step 36 yields a nonlinear discrepancy of $\delta_F(x_0; h) - \frac{dF(x_0)h}{F(x_0)} \approx -9.27 \times 10^{-6}$, strictly dominated by second-order terms $O(\|h\|_2^2) = o(\|h\|_2)$ (primarily $-\frac{1}{2}(\Delta\theta)^2 = -6.0 \times 10^{-6}$ from $\cos(\theta_0 + \Delta\theta)$).

---
# Homogeneous Functions, Euler's Theorem, and Dimensional Scaling
When a multivariate function transforms predictably under uniform dilation $x \mapsto \lambda x$ or independent coordinate rescaling $(x^1, \dots, x^n) \mapsto (\alpha_1 x^1, \dots, \alpha_n x^n)$, the differential calculus rules constrain its functional structure tightly. This principle governs homogeneous functions in geometry, extensive state functions in thermodynamics, and dimensional analysis across physics.

### Homogeneity Classes and Globalization on Convex Domains
Distinguishing signed integer scaling, absolute scaling, positive-ray scaling, and local neighborhood scaling prevents subtle domain and sign errors when passing from algebraic scaling laws to differential equations.

$$
\begin{align}
& \textbf{Definition: Homogeneous, Absolutely Homogeneous, Positively Homogeneous, and Locally Homogeneous Functions} \\[5mm]
& \quad \text{Let } m \in \mathbb{N}, \text{ let } G \subseteq \mathbb{R}^m \text{ be an open subset (in particular, a domain in } \mathbb{R}^m\text{), and let } f : G \to \mathbb{R}. \\[3.5mm]
& \qquad \text{1. \textit{Homogeneous of Integer Degree } } k \in \mathbb{Z}\text{:} \quad f \text{ is \textit{homogeneous of degree} } k \text{ on } G \text{ if} \\[3.5mm]
& \qquad \qquad f(\lambda x) = \lambda^k f(x) \\[3.5mm]
& \qquad \quad \text{for all } x \in G \text{ and all } \lambda \in \mathbb{R} \setminus \{0\} \text{ (and } \lambda = 0 \text{ when } k \in \mathbb{N}\text{) such that } \lambda x \in G. \\[3.5mm]
& \qquad \text{2. \textit{Absolutely Homogeneous of Real Degree } } p \in \mathbb{R}\text{:} \quad f \text{ is \textit{absolutely homogeneous of degree} } p \text{ on } G \text{ if} \\[3.5mm]
& \qquad \qquad f(\lambda x) = |\lambda|^p f(x) \\[3.5mm]
& \qquad \quad \text{for all } x \in G \text{ and all } \lambda \in \mathbb{R} \setminus \{0\} \text{ (and } \lambda = 0 \text{ when } p > 0\text{) such that } \lambda x \in G. \\[3.5mm]
& \qquad \text{3. \textit{Positively Homogeneous of Real Degree } } p \in \mathbb{R}\text{:} \quad f \text{ is \textit{positively homogeneous of degree} } p \text{ on } G \text{ if} \\[3.5mm]
& \qquad \qquad f(\lambda x) = \lambda^p f(x) \\[3.5mm]
& \qquad \quad \text{for all } x \in G \text{ and all } \lambda > 0 \text{ such that } \lambda x \in G. \\[3.5mm]
& \qquad \text{4. \textit{Local Homogeneity:}} \quad f \text{ is \textit{locally homogeneous}} \text{ (resp. \textit{locally absolutely homogeneous},} \\[2mm]
& \qquad \quad \text{\textit{locally positively homogeneous}}\text{) \textit{of degree} } p \text{ on } G \text{ if every point } x_0 \in G \text{ admits an open} \\[2mm]
& \qquad \quad \text{neighborhood } U(x_0) \subseteq G \text{ on which the restriction } f|_{U(x_0)} \text{ is homogeneous (resp. absolutely homogeneous,} \\[2mm]
& \qquad \quad \text{positively homogeneous) of degree } p.
\end{align}
$$

>[!danger]+ Intuition: Radial Scaling Symmetry and Local Ray Invariance
>A function is positively homogeneous of degree $p$ if multiplying all coordinates by a positive factor $\lambda > 0$ multiplies the output by $\lambda^p$, ensuring that its restriction along any ray $\{t u \mid t > 0\}$ is proportional to $t^p$. Local homogeneity asserts this scaling identity only inside small neighborhoods around each point, raising the natural topological question of when local behavior propagates across the entire domain $G$.

>[!info]+ Remark: Terminology Bridge Across Classical and Convex Analysis
>Some classical Russian analysis texts refer to the identity $f(\lambda x) = |\lambda|^p f(x)$ as "positive-homogeneous" because $|\lambda| > 0$. By contrast, standard modern analysis, convex optimization, and functional analysis reserve *positively homogeneous* strictly for scaling by $\lambda > 0$ ($f(\lambda x) = \lambda^p f(x)$) and designate $f(\lambda x) = |\lambda|^p f(x)$ as *absolutely homogeneous* (matching the norm axiom $\|\lambda x\| = |\lambda|\|x\|$ in [[Chapter 1 - Inner Products and Norms|Linear Analysis, Module 6]]).

On a convex open domain $G$, any two collinear points $x$ and $\lambda x$ remain connected inside $G$ by a straight segment, enabling local homogeneity—even without assuming continuity or differentiability of $f$—to propagate globally via completeness of $\mathbb{R}$ ([[Chapter 3 - Basic Lemmas Connected with the Completeness of the Real Numbers|Module 2, Chapter 3]]).

$$
\begin{align}
& \textbf{Proposition: Global Homogeneity from Local Homogeneity on Convex Domains} \\[5mm]
& \quad \text{Let } m \in \mathbb{N} \text{ and let } G \subseteq \mathbb{R}^m \text{ be a non-empty convex open set (in particular, a convex domain,} \\[2mm]
& \quad \text{meaning } (1 - t)u + t v \in G \text{ for all } u, v \in G \text{ and } t \in [0, 1]\text{). Let } f : G \to \mathbb{R} \text{ be a function.} \\[3.5mm]
& \qquad \text{1. If } f \text{ is locally positively homogeneous of degree } p \in \mathbb{R} \text{ on } G, \text{ then } f \text{ is globally positively homogeneous} \\[2mm]
& \qquad \quad \text{of degree } p \text{ on } G. \\[3.5mm]
& \qquad \text{2. If } f \text{ is locally homogeneous of integer degree } k \in \mathbb{Z} \text{ (resp. locally absolutely homogeneous of degree } p \in \mathbb{R}\text{)} \\[2mm]
& \qquad \quad \text{on } G, \text{ then } f \text{ is globally homogeneous of degree } k \text{ (resp. globally absolutely homogeneous of degree } p\text{) on } G.
\end{align}
$$
(see [[Proof of Global Homogeneity from Local Homogeneity on Convex Domains]])

>[!warning]+ Warning: Slit-Domain Breakdown of Local-to-Global Homogeneity
>Convexity of $G$ in *Proposition: Global Homogeneity from Local Homogeneity on Convex Domains* cannot be relaxed merely to connectedness. When $G$ is non-convex (such as a slit or spiral domain), a single ray $\{\lambda x \mid \lambda > 0\}$ can exit $G$ and re-enter on a separate branch, allowing local scaling behavior to decouple globally. Explicitly, consider the connected open spiral strip in $\mathbb{R}^2 \setminus \{0\}$ defined in polar coordinates by:
>$$
>\begin{gather}
>G := \left\{(r\cos\theta, r\sin\theta) \;\middle|\; \theta \in \left(-\frac{\pi}{4},\, 2\pi + \frac{\pi}{4}\right),\;\; 1 + \frac{\theta}{\pi} - 0.3 < r < 1 + \frac{\theta}{\pi} + 0.3\right\}, \qquad f(r\cos\theta, r\sin\theta) := (1 + \theta)\,r^p. \tag{38}
>\end{gather}
>$$
>Because consecutive turns satisfy $(1 + (\theta + 2\pi)/\pi) - (1 + \theta/\pi) = 2 > 0.6$, every point of $G$ admits a small open ball $U(x_0) \subseteq G$ confined to a single branch of $\theta$, on which scaling by $\lambda > 0$ leaves $\theta$ unchanged and gives $f(\lambda x) = \lambda^p f(x)$. Thus $f$ in step 38 is $C^\infty$ and locally positively homogeneous of degree $p$ everywhere on $G$, yet at $x = (1, 0) \in G$ ($\theta = 0$) and $\lambda = 3 > 0$ ($\lambda x = (3, 0) \in G$, $\theta = 2\pi$), $f(3, 0) = (1 + 2\pi)3^p \neq 3^p = 3^p f(1, 0)$.

### Euler's Homogeneous Function Theorem
Differentiating the radial scaling law $f(tx) = t^p f(x)$ at $t = 1$ via Trajectory Invariance (*Proposition: Differential Representation, Trajectory Invariance, and Directional Linearity of the Vector Derivative*) translates multiplicative scaling symmetry into a linear partial differential identity. Conversely, integrating that differential identity along radial segments recovers local positive homogeneity.

$$
\begin{align}
& \textbf{Theorem: Euler's Homogeneous Function Theorem and Local Positive-Homogeneity Converse} \\[5mm]
& \quad \text{Let } m \in \mathbb{N}, \text{ let } G \subseteq \mathbb{R}^m \text{ be an open subset (in particular, a domain in } \mathbb{R}^m\text{), let } p \in \mathbb{R}, \\[2mm]
& \quad \text{and let } f : G \to \mathbb{R} \text{ be differentiable on } G. \text{ Then the following two statements are equivalent:} \\[3.5mm]
& \qquad \text{1. The function } f \text{ is locally positively homogeneous of degree } p \text{ on } G \text{ (in particular, this holds if } f \text{ is} \\[2mm]
& \qquad \quad \text{globally positively homogeneous, locally homogeneous of integer degree } p \in \mathbb{Z}\text{, or locally absolutely} \\[2mm]
& \qquad \quad \text{homogeneous of degree } p \text{ on } G\text{).} \\[3.5mm]
& \qquad \text{2. The function } f \text{ satisfies \textit{Euler's homogeneous function identity} at every point } x = (x^1, \dots, x^m) \in G: \\[3.5mm]
& \qquad \qquad \sum_{i=1}^m x^i \frac{\partial f}{\partial x^i}(x) = x^i \partial_i f(x) = p\,f(x). \\[3.5mm]
& \quad \text{Moreover, if } G \text{ is convex and Euler's identity holds on } G, \text{ then } f \text{ is globally positively homogeneous of degree } p \text{ on } G.
\end{align}
$$
(see [[Proof of Euler's Homogeneous Function Theorem and Local Positive-Homogeneity Converse]])

>[!danger]+ Intuition: Radial Directional Derivative Equals Scaled Value
>Euler's identity $x^i \partial_i f(x) = p f(x)$ states simply that the derivative $D_x f(x) = \langle \nabla f(x), x \rangle$ along the position vector $x$ equals $p f(x)$: moving outward along the ray through $x$ changes $f$ at a relative rate $p$ per unit fractional radius, mirroring the power-law derivative $\frac{d}{dt}(t^p)\big|_{t=1} = p$.

>[!warning]+ Warning: Breakdown of Full Homogeneity Converse at the Origin
>Euler's identity characterizes *local positive homogeneity* ($\lambda > 0$), not full signed homogeneity ($\lambda \in \mathbb{R} \setminus \{0\}$) when $0 \in G$. Consider $f : \mathbb{R} \to \mathbb{R}$ defined by:
>$$
>\begin{gather}
>f(x) := x\,|x| = \begin{cases} x^2, & x \ge 0, \\ -x^2, & x < 0. \end{cases} \tag{39}
>\end{gather}
>$$
>The function in step 39 is differentiable everywhere on $\mathbb{R}$ with $f'(x) = 2|x|$ (including $f'(0) = 0$) and satisfies Euler's identity $x f'(x) = 2 x|x| = 2 f(x)$ at every $x \in \mathbb{R}$. It is globally positively homogeneous of degree $2$ ($f(\lambda x) = \lambda^2 f(x)$ for $\lambda > 0$), yet on every neighborhood $U(0) = (-r, r)$ of $0$, choosing $\lambda = -1$ and $x = r/2 \in U(0)$ gives $f(-x) = -x|x| \neq (-1)^2 x|x| = f(x)$, violating local integer homogeneity of degree $2$ at $0$. Away from the origin ($x_0 \in G \setminus \{0\}$), choosing $B(x_0; \|x_0\|_2/2)$ restricts admissible $\lambda$ with $\lambda x \in B(x_0; \|x_0\|_2/2)$ to $\lambda > 0$, so local positive homogeneity and local integer homogeneity of degree $p \in \mathbb{Z}$ coincide on $G \setminus \{0\}$.

>[!example]- Example: Gibbs Fundamental Relation and Gibbs–Duhem Identity via Euler's Theorem (Chemical Thermodynamics)
>**Premise:** In equilibrium chemical thermodynamics, consider a single-phase binary monatomic ideal gas mixture occupying the *convex open positive orthant* $G := \mathbb{R}_+^4 = (0, \infty)^4$, parameterized by the extensive state vector $x := (S, V, N^1, N^2) \in \mathbb{R}_+^4$ consisting of total entropy $S$ ($\mathrm{J\cdot K^{-1}}$), volume $V$ ($\mathrm{m^3}$), and species mole numbers $N^1, N^2$ ($\mathrm{mol}$). Let $N := N^1 + N^2 > 0$ denote total moles, let $R = 8.314\,\mathrm{J\cdot mol^{-1}\cdot K^{-1}}$ be the universal gas constant, and let $\varepsilon_0 = 1000\,\mathrm{J\cdot m^{2}\cdot mol^{-5/3}}$ be a reference energy constant. Define the explicit Sackur–Tetrode internal energy function $U : \mathbb{R}_+^4 \to \mathbb{R}$ by:
>$$
>\begin{gather}
>U(S, V, N^1, N^2) := \varepsilon_0\,\frac{N^{5/3}}{V^{2/3}}\,\exp\!\bigl(\sigma(S, N^1, N^2)\bigr), \qquad \sigma(S, N^1, N^2) := \frac{2}{3 R N}\left[S + R\left(N^1 \ln\frac{N^1}{N} + N^2 \ln\frac{N^2}{N}\right)\right]. \tag{40}
>\end{gather}
>$$
>1. Prove that $U$ is differentiable and globally positively homogeneous of degree $p = 1$ on the convex domain $\mathbb{R}_+^4$.
>2. Compute the intensive conjugate variables—absolute temperature $T := \partial_S U$, hydrostatic pressure $P := -\partial_V U$, and chemical potentials $\mu_j := \partial_{N^j} U$ ($j \in \{1, 2\}$)—verify *Theorem: Euler's Homogeneous Function Theorem and Local Positive-Homogeneity Converse* explicitly to recover the Gibbs–Euler fundamental relation $U = T S - P V + \mu_1 N^1 + \mu_2 N^2$, and differentiate this relation to derive the Gibbs–Duhem 1-form identity $S\,dT - V\,dP + N^1\,d\mu_1 + N^2\,d\mu_2 = 0$.
>3. Verify the converse globalization principle (*Proposition: Global Homogeneity from Local Homogeneity on Convex Domains* + *Theorem: Euler's Homogeneous Function Theorem and Local Positive-Homogeneity Converse*) on $\mathbb{R}_+^4$, and evaluate all thermodynamic variables numerically at $(V_0, N_0^1, N_0^2) = (0.10\,\mathrm{m^3},\; 1.0\,\mathrm{mol},\; 3.0\,\mathrm{mol})$ and $S_0 := -R(\ln\frac{1}{4} + 3\ln\frac{3}{4}) \approx 18.7010\,\mathrm{J\cdot K^{-1}}$.
>
>**Solution:**
>**Step 1: Differentiability and Global Positive Homogeneity of Degree $1$:**
>On the open convex set $\mathbb{R}_+^4$, every argument inside $N^{5/3}$, $V^{-2/3}$, $\ln(N^j/N)$, and $\exp(\sigma)$ is strictly positive and smooth, so $U$ is differentiable on $\mathbb{R}_+^4$ by *Theorem: Product and Quotient Rules of Differentiation for Multivariate Scalar Functions* and *Theorem: Chain Rule for Mappings Between Euclidean Spaces*. For any $(S, V, N^1, N^2) \in \mathbb{R}_+^4$ and any $\lambda > 0$, substituting $(\lambda S, \lambda V, \lambda N^1, \lambda N^2)$ into step 40 yields $\lambda N$ for total moles, leaves the mole fractions $\frac{\lambda N^j}{\lambda N} = \frac{N^j}{N}$ invariant, and cancels $\lambda$ in $\sigma(\lambda S, \lambda N^1, \lambda N^2) = \sigma(S, N^1, N^2)$. Consequently:
>$$
>\begin{gather}
>U(\lambda S, \lambda V, \lambda N^1, \lambda N^2) = \varepsilon_0\,\frac{(\lambda N)^{5/3}}{(\lambda V)^{2/3}}\,\exp(\sigma) = \lambda^{5/3 - 2/3}\,U(S, V, N^1, N^2) = \lambda^1\,U(S, V, N^1, N^2), \tag{41}
>\end{gather}
>$$
>establishing global positive homogeneity of degree $p = 1$ (thermodynamic extensivity).
>
>**Step 2: Conjugate Variables, Euler's Fundamental Relation, and Gibbs–Duhem Identity:**
>Differentiating step 40 partially with respect to $S$ and $V$ produces:
>$$
>\begin{gather}
>T = \frac{\partial U}{\partial S} = U \cdot \frac{2}{3 R N} \implies U = \frac{3}{2} N R T, \qquad -P = \frac{\partial U}{\partial V} = -\frac{2}{3}\frac{U}{V} \implies P V = \frac{2}{3} U = N R T. \tag{42}
>\end{gather}
>$$
>For $j \in \{1, 2\}$, differentiating the mixing sum $M(N^1, N^2) := N^1 \ln\frac{N^1}{N} + N^2 \ln\frac{N^2}{N}$ using $\partial_{N^j} N = 1$ yields:
>$$
>\begin{gather}
>\frac{\partial M}{\partial N^j} = \ln\frac{N^j}{N} + N^j\left(\frac{1}{N^j} - \frac{1}{N}\right) - \frac{N^{3-j}}{N} = \ln\frac{N^j}{N} + 1 - \frac{N^1 + N^2}{N} = \ln\frac{N^j}{N}. \tag{43}
>\end{gather}
>$$
>Applying the product and chain rules to step 40 with $\partial_{N^j}\sigma = -\frac{\sigma}{N} + \frac{2}{3 N}\ln\frac{N^j}{N}$ and step 43 gives:
>$$
>\begin{gather}
>\mu_j = \frac{\partial U}{\partial N^j} = U\left[\frac{5}{3N} - \frac{\sigma}{N} + \frac{2}{3N}\ln\frac{N^j}{N}\right] = \frac{3}{2} R T \left[\frac{5}{3} - \sigma + \frac{2}{3}\ln\frac{N^j}{N}\right] = R T \left(\frac{5}{2} - \frac{3}{2}\sigma + \ln\frac{N^j}{N}\right). \tag{44}
>\end{gather}
>$$
>By *Theorem: Euler's Homogeneous Function Theorem and Local Positive-Homogeneity Converse* ($p = 1$), step 41 forces $S\partial_S U + V\partial_V U + N^1\partial_{N^1} U + N^2\partial_{N^2} U = U$. Verifying directly from steps 40, 42, and 44—noting $\frac{3}{2} N R T \sigma = T(S + R M)$—yields:
>$$
>\begin{align}
>T S - P V + \mu_1 N^1 + \mu_2 N^2 &= T S - N R T + \frac{5}{2} N R T - \frac{3}{2} N R T \sigma + R T\left(N^1\ln\frac{N^1}{N} + N^2\ln\frac{N^2}{N}\right) \nonumber \\[2mm]
>&= T S + \frac{3}{2} N R T - \bigl(T S + R T M\bigr) + R T M = \frac{3}{2} N R T = U. \tag{45}
>\end{align}
>$$
>Because $T, P, \mu_1, \mu_2$ in steps 42 and 44 are differentiable on $\mathbb{R}_+^4$, applying *Theorem: Linearity of Differentiation for Multivariate Mappings* and *Theorem: Product and Quotient Rules of Differentiation for Multivariate Scalar Functions* to step 45 produces:
>$$
>\begin{gather}
>dU = (T\,dS + S\,dT) - (P\,dV + V\,dP) + \sum_{j=1}^2 (\mu_j\,dN^j + N^j\,d\mu_j). \tag{46}
>\end{gather}
>$$
>Comparing step 46 against the 1-form expansion $dU = T\,dS - P\,dV + \mu_1\,dN^1 + \mu_2\,dN^2$ ([[Chapter 2 - The Differential of a Function of Several Variables]]) cancels $dU$ and yields the exact *Gibbs–Duhem differential identity*:
>$$
>\begin{gather}
>S\,dT - V\,dP + N^1\,d\mu_1 + N^2\,d\mu_2 = 0. \tag{47}
>\end{gather}
>$$
>
>**Step 3: Convex Globalization and Numerical Verification:**
>Conversely, if any differentiable energy law $U$ on the convex open set $\mathbb{R}_+^4$ satisfies the empirical Euler relation $S\partial_S U + V\partial_V U + N^1\partial_{N^1} U + N^2\partial_{N^2} U = U$, *Theorem: Euler's Homogeneous Function Theorem and Local Positive-Homogeneity Converse* guarantees local positive homogeneity of degree $1$, and *Proposition: Global Homogeneity from Local Homogeneity on Convex Domains* upgrades it to global extensivity (step 41) across all of $\mathbb{R}_+^4$. At $V_0 = 0.10\,\mathrm{m^3}$, $N_0^1 = 1.0\,\mathrm{mol}$, $N_0^2 = 3.0\,\mathrm{mol}$ ($N_0 = 4.0\,\mathrm{mol}$), and $S_0 = -R(\ln\frac{1}{4} + 3\ln\frac{3}{4}) = R(4\ln 4 - 3\ln 3) \approx 18.7010\,\mathrm{J\cdot K^{-1}}$, step 40 gives $\sigma = 0$ and:
>$$
>\begin{gather}
>U_0 = 1000 \cdot \frac{4^{5/3}}{0.10^{2/3}} \approx 46784.28\,\mathrm{J}, \qquad T_0 = \frac{2 U_0}{3 R N_0} \approx 937.86\,\mathrm{K}, \qquad P_0 = \frac{2 U_0}{3 V_0} \approx 311895.23\,\mathrm{Pa}, \nonumber \\[2mm]
>\mu_{1,0} = R T_0\left(\frac{5}{2} + \ln\frac{1}{4}\right) \approx 8683.99\,\mathrm{J\cdot mol^{-1}}, \qquad \mu_{2,0} = R T_0\left(\frac{5}{2} + \ln\frac{3}{4}\right) \approx 17250.28\,\mathrm{J\cdot mol^{-1}}, \tag{48}
>\end{gather}
>$$
>satisfying $T_0 S_0 - P_0 V_0 + 1.0\,\mu_{1,0} + 3.0\,\mu_{2,0} = 17538.96 - 31189.52 + 8683.99 + 51750.85 = 46784.28\,\mathrm{J} = U_0$ in step 45.

### Scaling Covariance and Buckingham's Pi Theorem
Homogeneity scales all arguments by a single factor $\lambda$. When different physical variables carry independent fundamental units—such as mass, length, and time—they rescale by independent positive multipliers $\alpha_1, \dots, \alpha_k \in \mathbb{R}_+ := (0, \infty)$. Differentiable, non-identically-zero functions satisfying such multi-parameter covariance laws must take exact power-law form, which directly underpins Buckingham's $\Pi$-theorem of dimensional analysis.

$$
\begin{align}
& \textbf{Proposition: Power-Law Characterization of Differentiable Scaling-Covariant Functions} \\[5mm]
& \quad \text{Let } \mathbb{R}_+ := (0, \infty) \text{ and } \mathbb{R}_+^k := (0, \infty)^k \text{ (} k \in \mathbb{N} \text{).} \\[3.5mm]
& \qquad \text{1. \textit{Univariate Scaling Covariance:}} \quad \text{Let } f : \mathbb{R}_+ \to \mathbb{R} \text{ be a differentiable function such that } f \not\equiv 0, \\[2mm]
& \qquad \quad \text{and suppose there exists a function } \phi : \mathbb{R}_+ \to \mathbb{R} \text{ (automatically differentiable) satisfying:} \\[3.5mm]
& \qquad \qquad f(\alpha x) = \phi(\alpha) f(x) \qquad \text{for all } \alpha, x \in \mathbb{R}_+. \\[3.5mm]
& \qquad \quad \text{Then there exist a unique real exponent } d := \phi'(1) \in \mathbb{R} \text{ and a non-zero constant } c := f(1) \neq 0 \text{ such that:} \\[3.5mm]
& \qquad \qquad \phi(\alpha) = \alpha^d \quad \text{and} \quad f(x) = c\,x^d \qquad \text{for all } \alpha, x \in \mathbb{R}_+. \\[3.5mm]
& \qquad \text{2. \textit{Multivariate Scaling Covariance:}} \quad \text{Let } f : \mathbb{R}_+^k \to \mathbb{R} \text{ be differentiable on } \mathbb{R}_+^k \text{ with } f \not\equiv 0, \\[2mm]
& \qquad \quad \text{and suppose there exists a function } \phi : \mathbb{R}_+^k \to \mathbb{R} \text{ satisfying:} \\[3.5mm]
& \qquad \qquad f(\alpha_1 x^1, \dots, \alpha_k x^k) = \phi(\alpha_1, \dots, \alpha_k)\,f(x^1, \dots, x^k) \qquad \text{for all } \alpha = (\alpha_1, \dots, \alpha_k) \in \mathbb{R}_+^k,\; x = (x^1, \dots, x^k) \in \mathbb{R}_+^k. \\[3.5mm]
& \qquad \quad \text{Then there exist unique real exponents } d_1, \dots, d_k \in \mathbb{R} \text{ (namely } d_i = \partial_i \phi(1, \dots, 1)\text{) and a non-zero} \\[2mm]
& \qquad \quad \text{constant } c := f(1, \dots, 1) \neq 0 \text{ such that for all } \alpha, x \in \mathbb{R}_+^k: \\[3.5mm]
& \qquad \qquad \phi(\alpha_1, \dots, \alpha_k) = \alpha_1^{d_1} \cdots \alpha_k^{d_k}, \qquad f(x^1, \dots, x^k) = c\,(x^1)^{d_1} \cdots (x^k)^{d_k}.
\end{align}
$$
(see [[Proof of Power-Law Characterization of Differentiable Scaling-Covariant Functions]])

Applying *Proposition: Power-Law Characterization of Differentiable Scaling-Covariant Functions* to a physical law $y = f(x^1, \dots, x^n)$ invariant under changes of $k \le n$ independent measurement units reduces the $n$-variable law to an equivalent relation among $n - k + 1$ dimensionless $\Pi$-groups.

$$
\begin{align}
& \textbf{Theorem: Buckingham's Pi Theorem via Scaling Covariance} \\[5mm]
& \quad \text{Let } k, n \in \mathbb{N} \text{ with } k \le n, \text{ and let } y = f(x^1, \dots, x^k, x^{k+1}, \dots, x^n) \text{ be a physical law defined by a} \\[2mm]
& \quad \text{differentiable, non-identically-zero function } f : \mathbb{R}_+^n \to \mathbb{R} \text{ on } \mathbb{R}_+^n := (0, \infty)^n. \text{ Suppose that } x^1, \dots, x^k \\[2mm]
& \quad \text{possess independent dimensions with positive scaling parameters } \alpha = (\alpha_1, \dots, \alpha_k) \in \mathbb{R}_+^k, \text{ that each} \\[2mm]
& \quad \text{secondary variable } x^{k+i} \text{ (} i \in \{1, \dots, n - k\} \text{) scales under } \alpha \text{ by fixed real exponents } p_{i,1}, \dots, p_{i,k} \in \mathbb{R} \\[2mm]
& \quad \text{via } \phi_i(\alpha) := \prod_{r=1}^k \alpha_r^{p_{i,r}}, \text{ and that the law } f \text{ is scaling-covariant (unit-invariant): there exists a scaling} \\[2mm]
& \quad \text{function } \phi_0 : \mathbb{R}_+^k \to \mathbb{R} \text{ such that for all } x = (x^1, \dots, x^n) \in \mathbb{R}_+^n \text{ and all } \alpha = (\alpha_1, \dots, \alpha_k) \in \mathbb{R}_+^k: \\[3.5mm]
& \qquad \qquad f\!\left(\alpha_1 x^1, \dots, \alpha_k x^k,\; \phi_1(\alpha)x^{k+1}, \dots, \phi_{n-k}(\alpha)x^n\right) = \phi_0(\alpha_1, \dots, \alpha_k)\,f(x^1, \dots, x^n). \\[3.5mm]
& \quad \text{Then:} \\[3.5mm]
& \qquad \text{1. \textit{Power-Law Output Dimension:}} \quad \text{There exist unique real exponents } p_{0,1}, \dots, p_{0,k} \in \mathbb{R} \text{ such that} \\[2mm]
& \qquad \quad \phi_0(\alpha_1, \dots, \alpha_k) = \prod_{r=1}^k \alpha_r^{p_{0,r}} \text{ for all } \alpha \in \mathbb{R}_+^k, \text{ and hence:} \\[3.5mm]
& \qquad \qquad \left(\prod_{r=1}^k \alpha_r^{p_{0,r}}\right) f(x^1, \dots, x^n) = f\!\left(\alpha_1 x^1, \dots, \alpha_k x^k,\; \left(\prod_{r=1}^k \alpha_r^{p_{1,r}}\right)x^{k+1}, \dots, \left(\prod_{r=1}^k \alpha_r^{p_{n-k,r}}\right)x^n\right). \\[3.5mm]
& \qquad \text{2. \textit{Dimensionless } } \Pi\text{-\textit{Reduction:}} \quad \text{Defining the dimensionless invariants on } \mathbb{R}_+^n: \\[3.5mm]
& \qquad \qquad \Pi := \frac{f(x^1, \dots, x^n)}{(x^1)^{p_{0,1}} \cdots (x^k)^{p_{0,k}}}, \qquad \Pi_i := \frac{x^{k+i}}{(x^1)^{p_{i,1}} \cdots (x^k)^{p_{i,k}}} \qquad \bigl(i \in \{1, \dots, n - k\}\bigr), \\[3.5mm]
& \qquad \quad \text{the scaling-covariant law reduces identically for all } x \in \mathbb{R}_+^n \text{ to a relation among dimensionless groups:} \\[3.5mm]
& \qquad \qquad \Pi = \Phi(\Pi_1, \dots, \Pi_{n-k}) := f(1, \dots, 1,\; \Pi_1, \dots, \Pi_{n-k}), \\[3.5mm]
& \qquad \quad \text{(and when } n = k, \text{ } \Pi \equiv f(1, \dots, 1) \text{ is a constant, so } f(x^1, \dots, x^k) = f(1, \dots, 1)\prod_{r=1}^k (x^r)^{p_{0,r}}\text{).} \\[3.5mm]
& \qquad \quad \text{Moreover, } \Pi \text{ and each } \Pi_i \text{ are scaling-invariant (dimensionless of degree } 0 \text{ under every } \alpha_r > 0\text{).}
\end{align}
$$
(see [[Proof of Buckingham's Pi Theorem via Scaling Covariance]])

>[!danger]+ Intuition: Unit Rescaling as a Change of Coordinates to Dimensionless Groups
>Because physical laws cannot depend on arbitrary choices of meters, kilograms, or seconds, any valid relation $y = f(x^1, \dots, x^n)$ must commute with unit rescalings. Choosing the scale factors $\alpha_r := (x^r)^{-1}$ dynamically normalizes the $k$ independent repeating variables $(x^1, \dots, x^k)$ to $(1, \dots, 1)$, absorbing all dimensional dependence into the monomial factors $(x^1)^{p_{i,1}} \cdots (x^k)^{p_{i,k}}$ and leaving a universal function of the $n - k$ remaining dimensionless ratios.

>[!example]- Example: Buckingham Pi Reduction of Compressible Airfoil Drag and Cryogenic Tunnel Similarity (Aerospace Fluid Mechanics)
>**Premise:** In compressible aerodynamics, the aerodynamic drag force $D > 0$ ($\mathrm{N}$, dimension $[D] = M L T^{-2}$) acting on a geometrically similar finite wing of chord length $c > 0$ ($\mathrm{m}$, $[c] = L$) moving at freestream speed $U_\infty > 0$ ($\mathrm{m\cdot s^{-1}}$, $[U_\infty] = L T^{-1}$) in a compressible viscous gas of freestream density $\rho_\infty > 0$ ($\mathrm{kg\cdot m^{-3}}$, $[\rho_\infty] = M L^{-3}$), dynamic viscosity $\mu > 0$ ($\mathrm{kg\cdot m^{-1}\cdot s^{-1}}$, $[\mu] = M L^{-1} T^{-1}$), and speed of sound $a_\infty > 0$ ($\mathrm{m\cdot s^{-1}}$, $[a_\infty] = L T^{-1}$) is governed by a differentiable, unit-invariant physical relation $D = f(\rho_\infty, U_\infty, c, \mu, a_\infty)$ with $f : \mathbb{R}_+^5 \to (0, \infty)$ ($f \not\equiv 0$).
>1. Using the fundamental mechanical basis $(M, L, T)$ ($k = 3$), prove that the repeating basis $(x^1, x^2, x^3) := (\rho_\infty, U_\infty, c)$ is dimensionally independent, and compute the exact scaling exponents $(p_{0,1}, p_{0,2}, p_{0,3})$, $(p_{1,1}, p_{1,2}, p_{1,3})$, and $(p_{2,1}, p_{2,2}, p_{2,3})$ for $D$, $x^4 = \mu$, and $x^5 = a_\infty$ relative to $(\alpha_1, \alpha_2, \alpha_3) \in \mathbb{R}_+^3$.
>2. Apply *Proposition: Power-Law Characterization of Differentiable Scaling-Covariant Functions* and *Theorem: Buckingham's Pi Theorem via Scaling Covariance* to reduce the five-variable drag law to the classical dimensionless relation $\Pi = \frac{D}{\rho_\infty U_\infty^2 c^2} = \frac{1}{2} C_D(\mathrm{Re}, \mathrm{Ma})$ involving the Reynolds number $\mathrm{Re} := \frac{\rho_\infty U_\infty c}{\mu}$ and Mach number $\mathrm{Ma} := \frac{U_\infty}{a_\infty}$.
>3. Apply the dimensionless similarity law to a $1:5$ scale model ($c_m = 0.40\,\mathrm{m}$ versus full-scale $c_f = 2.00\,\mathrm{m}$) tested in a pressurized wind tunnel ($\rho_m = 5\rho_f$, $U_m = U_f = 200\,\mathrm{m\cdot s^{-1}}$, $\mu_m = \mu_f$, $a_m = a_f$) measuring $D_m = 320\,\mathrm{N}$, and derive the logarithmic drag sensitivity $\frac{dD}{D}$ via *Proposition: Logarithmic Differential Identity and First-Order Relative-Error Bound for Products and Quotients* and *Corollary: Jacobi Matrix, Componentwise, and Differential-Invariance Chain Rule*.
>
>**Solution:**
>**Step 1: Dimensional Independence and Scaling Exponents:**
>In the ordered dimensional basis $(M, L, T)$, the repeating variables $(\rho_\infty, U_\infty, c)$ carry dimension vectors $(1, -3, 0)^{\mathrm{t}}$, $(0, 1, -1)^{\mathrm{t}}$, and $(0, 1, 0)^{\mathrm{t}}$, forming the exponent matrix:
>$$
>\begin{gather}
>B := \begin{pmatrix} 1 & 0 & 0 \\ -3 & 1 & 1 \\ 0 & -1 & 0 \end{pmatrix} \in \mathbb{R}^{3, 3}, \qquad \det B = 1\bigl(1\cdot 0 - 1\cdot (-1)\bigr) = 1 \neq 0. \tag{49}
>\end{gather}
>$$
>Because $\det B \neq 0$ in step 49 ([[Chapter 3 - Determinants|Linear Analysis, Module 9]]), $B$ is invertible ([[Chapter 4 - Invertibility and Isomorphisms|Linear Analysis, Module 3]]), establishing dimensional independence. If the fundamental units $(M, L, T)$ rescale by $(\beta_M, \beta_L, \beta_T) \in \mathbb{R}_+^3$, the repeating numerical values rescale by $\alpha_1 = \beta_M \beta_L^{-3}$, $\alpha_2 = \beta_L \beta_T^{-1}$, and $\alpha_3 = \beta_L$. Inverting this relation gives:
>$$
>\begin{gather}
>\beta_L = \alpha_3, \qquad \beta_T = \alpha_3 \alpha_2^{-1}, \qquad \beta_M = \alpha_1 \alpha_3^3. \tag{50}
>\end{gather}
>$$
>Substituting step 50 into the scaling factors of $D$ ($\beta_M^1 \beta_L^1 \beta_T^{-2}$), $\mu$ ($\beta_M^1 \beta_L^{-1} \beta_T^{-1}$), and $a_\infty$ ($\beta_L^1 \beta_T^{-1}$) yields:
>$$
>\begin{gather}
>\phi_0(\alpha) = (\alpha_1 \alpha_3^3)(\alpha_3)(\alpha_3 \alpha_2^{-1})^{-2} = \alpha_1^1 \alpha_2^2 \alpha_3^2, \qquad \phi_1(\alpha) = \alpha_1^1 \alpha_2^1 \alpha_3^1, \qquad \phi_2(\alpha) = \alpha_1^0 \alpha_2^1 \alpha_3^0, \tag{51}
>\end{gather}
>$$
>identifying $(p_{0,1}, p_{0,2}, p_{0,3}) = (1, 2, 2)$, $(p_{1,1}, p_{1,2}, p_{1,3}) = (1, 1, 1)$, and $(p_{2,1}, p_{2,2}, p_{2,3}) = (0, 1, 0)$.
>
>**Step 2: Dimensionless $\Pi$-Reduction:**
>Unit invariance of $D = f(\rho_\infty, U_\infty, c, \mu, a_\infty)$ on $\mathbb{R}_+^5$ requires $f(\alpha_1\rho_\infty, \alpha_2 U_\infty, \alpha_3 c, \alpha_1\alpha_2\alpha_3\mu, \alpha_2 a_\infty) = \tilde{\phi}_0(\alpha) f(\rho_\infty, U_\infty, c, \mu, a_\infty)$. Because $f \not\equiv 0$ and $f$ is differentiable on $\mathbb{R}_+^5$, *Proposition: Power-Law Characterization of Differentiable Scaling-Covariant Functions* and *Theorem: Buckingham's Pi Theorem via Scaling Covariance* force $\tilde{\phi}_0(\alpha) = \phi_0(\alpha) = \alpha_1^1 \alpha_2^2 \alpha_3^2$ from step 51. Choosing $\alpha_1 := \rho_\infty^{-1} > 0$, $\alpha_2 := U_\infty^{-1} > 0$, and $\alpha_3 := c^{-1} > 0$ produces the $(5 - 3 + 1) = 3$ dimensionless groups and reduced law:
>$$
>\begin{gather}
>\Pi := \frac{D}{\rho_\infty U_\infty^2 c^2} = f\!\left(1, 1, 1,\; \Pi_1, \Pi_2\right), \qquad \Pi_1 := \frac{\mu}{\rho_\infty U_\infty c} = \mathrm{Re}^{-1}, \qquad \Pi_2 := \frac{a_\infty}{U_\infty} = \mathrm{Ma}^{-1}. \tag{52}
>\end{gather}
>$$
>Setting $C_D(\mathrm{Re}, \mathrm{Ma}) := 2\,f(1, 1, 1, \mathrm{Re}^{-1}, \mathrm{Ma}^{-1})$ recovers the aerodynamic drag law $D = \frac{1}{2}\rho_\infty U_\infty^2 c^2 C_D(\mathrm{Re}, \mathrm{Ma})$.
>
>**Step 3: Cryogenic Tunnel Similarity and Differential Sensitivity:**
>Comparing the pressurized $1:5$ scale test ($\rho_m = 5\rho_f$, $c_m = \frac{1}{5} c_f$, $U_m = U_f$, $\mu_m = \mu_f$, $a_m = a_f$) against full-scale flight in step 52 confirms exact similarity of both governing invariants:
>$$
>\begin{gather}
>\mathrm{Re}_m = \frac{(5\rho_f) U_f (c_f/5)}{\mu_f} = \mathrm{Re}_f, \qquad \mathrm{Ma}_m = \frac{U_f}{a_f} = \mathrm{Ma}_f \implies \Pi_m = \Pi_f. \tag{53}
>\end{gather}
>$$
>From step 53, $\frac{D_f}{D_m} = \frac{\rho_f U_f^2 c_f^2}{\rho_m U_m^2 c_m^2} = \frac{1}{5} \cdot 1^2 \cdot 5^2 = 5$, predicting full-scale drag $D_f = 5(320) = 1600\,\mathrm{N}$ without prior knowledge of $C_D$. Furthermore, if $C_D$ is differentiable at $(\mathrm{Re}, \mathrm{Ma}) \in \mathbb{R}_+^2$ with $C_D > 0$, applying *Proposition: Logarithmic Differential Identity and First-Order Relative-Error Bound for Products and Quotients* and *Corollary: Jacobi Matrix, Componentwise, and Differential-Invariance Chain Rule* to step 52 gives:
>$$
>\begin{gather}
>\frac{dD}{D} = \frac{d\rho_\infty}{\rho_\infty} + 2\frac{dU_\infty}{U_\infty} + 2\frac{dc}{c} + \frac{\partial_{\mathrm{Re}} C_D}{C_D}\,\mathrm{Re}\left(\frac{d\rho_\infty}{\rho_\infty} + \frac{dU_\infty}{U_\infty} + \frac{dc}{c} - \frac{d\mu}{\mu}\right) + \frac{\partial_{\mathrm{Ma}} C_D}{C_D}\,\mathrm{Ma}\left(\frac{dU_\infty}{U_\infty} - \frac{da_\infty}{a_\infty}\right), \tag{54}
>\end{gather}
>$$
>explicitly separating inviscid-incompressible quadratic pressure scaling from viscous and compressibility corrections.

---
# References and Further Reading
##### [[Chapter 3 - The Basic Laws of Differentiation|Chapter 3: The Basic Laws of Differentiation]]
- **Multivariate Chain Rule** · [4.5: The Chain Rule (Calculus Volume 3)](https://openstax.org/books/calculus-volume-3/pages/4-5-the-chain-rule) (*OpenStax*) — `[Intuition]` Visualizes dependency trees and variable-composition rules for multivariable scalar and composite mappings.
- **Directional Derivatives & Gradient** · [4.6: Directional Derivatives and the Gradient (Calculus Volume 3)](https://openstax.org/books/calculus-volume-3/pages/4-6-directional-derivatives-and-the-gradient) (*OpenStax*) — `[Intuition]` Illustrates directional rates of change, steepest-ascent alignment, and level-set orthogonality of the gradient.
- **Homogeneous Functions & Euler's Theorem** · [Homogeneous Function](https://en.wikipedia.org/wiki/Homogeneous_function) (*Wikipedia*) — `[Further Reading]` Covers positive versus absolute homogeneity, Euler's differential identity, and scaling-domain subtleties.
- **Dimensional Analysis & Scaling Covariance** · [Buckingham π Theorem](https://en.wikipedia.org/wiki/Buckingham_%CF%80_theorem) (*Wikipedia*) — `[Context]` Formalizes dimensional reduction of scaling-covariant physical laws into dimensionless $\Pi$-groups.
