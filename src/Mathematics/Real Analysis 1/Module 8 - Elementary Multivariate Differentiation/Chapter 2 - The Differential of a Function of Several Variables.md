---
dg-publish: true
---
# Differentiability and the Differential of a Multivariate Mapping
In single-variable calculus, a real-valued function $f : E \to \mathbb{R}$ is differentiable at a limit point $x \in E \cap E'$ precisely when its increment $f(x + h) - f(x)$ admits a local linear approximation $a h$ with an error term of higher order than $|h|$ as $h \to 0$. In one dimension, every linear map from $\mathbb{R}$ to $\mathbb{R}$ reduces to multiplication by a single real scalar $a = f'(x)$. Passing to a mapping $f : E \to \mathbb{R}^n$ on a subset $E \subseteq \mathbb{R}^m$ replaces scalar multiplication by a general linear transformation $L(x) \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}^n)$ and measures higher-order smallness using the Euclidean norms and vector Landau asymptotics. 

### Increments, Local Linear Approximation, and the Differential
Rather than dividing a vector increment $\Delta f(x; h) = f(x + h) - f(x) \in \mathbb{R}^n$ by a vector displacement $h \in \mathbb{R}^m$—an operation that is algebraically undefined when $m \ge 2$—multivariate differentiability isolates the linear principal part of $\Delta f(x; h)$ directly through a little-$o$ asymptotic expansion over the punctured displacement filter base $\mathcal{B}_{E-x}(0)$:
$$
\begin{align}
& \textbf{Definition: Pointwise Differentiability, Increments, and the Differential} \\[5mm]
& \quad \text{Let } m, n \in \mathbb{N}, \text{ let } E \subseteq \mathbb{R}^m \text{ be a non-empty subset, let } f : E \to \mathbb{R}^n \text{ be a mapping,} \\[2mm]
& \quad \text{and let } x \in E \cap E' \text{ be a limit point of } E \text{ (so } 0 \text{ is a limit point of the displacement set} \\[2mm]
& \quad E - x := \{h \in \mathbb{R}^m \mid x + h \in E\}\text{). Equip } \mathbb{R}^m \text{ and } \mathbb{R}^n \text{ with their standard Euclidean norms } \|\cdot\|_2 \\[2mm]
& \quad \text{and punctured displacement base } \mathcal{B}_{E - x}(0) := \bigl\{(E - x) \cap \mathring{B}(0; \delta) \;\big|\; \delta > 0\bigr\}. \\[3.5mm]
& \qquad \text{1. \textit{Increments:}} \quad \text{For each } h \in E - x, \text{ the \textit{increment of the argument} and the \textit{increment}} \\[2mm]
& \qquad \quad \text{\textit{of the function} at } x \text{ are defined respectively by:} \\[3.5mm]
& \qquad \qquad \Delta x(h) := (x + h) - x = h \in \mathbb{R}^m, \qquad \Delta f(x; h) := f(x + h) - f(x) \in \mathbb{R}^n. \\[3.5mm]
& \qquad \text{2. \textit{Differentiability and Differential:}} \quad \text{The mapping } f \text{ is \textit{differentiable at the point} } x \\[2mm]
& \qquad \quad \text{if there exists a linear transformation } L(x) \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}^n) \text{ such that for all } h \in E - x: \\[3.5mm]
& \qquad \qquad f(x + h) - f(x) = L(x)h + \alpha(x; h), \\[3.5mm]
& \qquad \quad \text{where } L(x)h := L(x)(h) \text{ and the remainder } \alpha(x; \cdot) : E - x \to \mathbb{R}^n \text{ satisfies} \\[2mm]
& \qquad \quad \alpha(x; h) = o(h) \text{ over } \mathcal{B}_{E - x}(0)\text{; explicitly, } \alpha(x; h) = o(\|h\|_2) \text{ as } h \to 0,\; x + h \in E, \text{ meaning} \\[3.5mm]
& \qquad \qquad \lim_{\substack{h \to 0 \\ x + h \in E}} \frac{\|\alpha(x; h)\|_2}{\|h\|_2} = 0 \\[3.5mm]
& \qquad \quad \text{(equivalently, } \|\alpha(x; h)\|_2 = \eta(x; h)\|h\|_2 \text{ on some } B_0 \in \mathcal{B}_{E-x}(0) \\[2mm]
& \qquad \quad \text{with } \lim_{\mathcal{B}_{E-x}(0)} \eta(x; h) = 0\text{).} \\[3.5mm]
& \qquad \text{3. \textit{Notation:}} \quad \text{Any such linear map } L(x) \text{ is called a \textit{differential} (or \textit{tangent mapping} /} \\[2mm]
& \qquad \quad \text{\textit{derivative mapping}) of } f \text{ at } x. \text{ Whenever } L(x) \text{ is uniquely determined (in particular,} \\[2mm]
& \qquad \quad \text{whenever } x \in \operatorname{int}(E)\text{), it is called \textit{the differential} of } f \text{ at } x \text{ and denoted by} \\[2mm]
& \qquad \quad df(x), \text{ } Df(x), \text{ or } f'(x), \text{ giving:} \\[3.5mm]
& \qquad \qquad \Delta f(x; h) = df(x)h + \alpha(x; h) \qquad \bigl(\alpha(x; h) = o(\|h\|_2) \text{ as } h \to 0,\; x + h \in E\bigr).
\end{align}
$$

>[!danger]+ Intuition: The Multivariate Microscope Principle and Local Planar Flatness
>Analogous to zooming into a smooth univariate curve until it becomes indistinguishable from a straight line, zooming into a differentiable mapping $f : E \to \mathbb{R}^n$ around $x$ compresses the nonlinear distortion $\alpha(x; h) = o(\|h\|_2)$ far faster than the displacement radius $\|h\|_2$. For $n = 1$ and $m = 2$, the graph surface flattens asymptotically into a tilted tangent plane; for general $m$ and $n$, the mapping acts locally like an affine translation to $f(x)$ followed by the linear distortion $L(x)$.

>[!info]+ Remark: Best Affine Approximation and First-Order Contact Equivalence
>Setting $y := x + h \in E$ rewrites definition of a multivariate differential in terms of the affine approximation $A_x : \mathbb{R}^m \to \mathbb{R}^n$ defined by $A_x(y) := f(x) + L(x)(y - x)$:
>$$
>\begin{gather}
>f(y) - A_x(y) = o(\|y - x\|_2) \quad \text{as } E \ni y \to x. \tag{1}
>\end{gather}
>$$
>When $x \in \operatorname{int}(E)$, $A_x$ in step 1 is the *unique* affine mapping $B(y) := c + M(y - x)$ ($c \in \mathbb{R}^n$, $M \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}^n)$) achieving $f(y) - B(y) = o(\|y - x\|_2)$ as $y \to x$: letting $y \to x$ forces $c = f(x)$ by continuity of $f$ at $x$, and if $M \neq L(x)$ there exists a unit vector $u \in \mathbb{R}^m$ with $\|(L(x) - M)u\|_2 > 0$, so probing along $y_t := x + t u$ ($t \to 0^+$) gives $\frac{\|f(y_t) - B(y_t)\|_2}{\|y_t - x\|_2} \to \|(L(x) - M)u\|_2 > 0$, destroying first-order contact.

>[!warning]+ Warning: Non-Uniqueness of the Differential at Non-Interior Limit Points
>The differential of a multivariate function, which accommodates boundary points and lower-dimensional subsets, yet uniqueness of $L(x) \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}^n)$ fails when $x \notin \operatorname{int}(E)$ does not probe all $m$ independent directions locally.
>
>For an explicit counterexample, let $E := \{(x^1, 0) \in \mathbb{R}^2 \mid x^1 \in \mathbb{R}\}$ be the horizontal axis in $\mathbb{R}^2$, and define $f : E \to \mathbb{R}$ by $f(x^1, 0) := 0$. The origin $x = (0, 0) \in E \cap E'$ is a limit point of $E$ with $(0, 0) \notin \operatorname{int}(E) = \emptyset$. For every constant $c \in \mathbb{R}$, the linear functional $L_c(h^1, h^2) := c h^2 \in \mathcal{L}(\mathbb{R}^2, \mathbb{R})$ satisfies $f(0 + h) - f(0) - L_c(h) = 0 - c \cdot 0 = 0 = o(\|h\|_2)$ for all $h = (h^1, 0) \in E - (0, 0)$. Hence infinitely many distinct linear functionals $L_c$ satisfy the definition at $(0, 0)$. Requiring $x \in \operatorname{int}(E)$ eliminates this ambiguity by guaranteeing that a full Euclidean ball $B(0; r) \subseteq E - x$ of displacements in all directions is admissible.

### Tangent Spaces Attached to Points of Euclidean Space
In multivariate calculus and differential geometry, displacements $h$ away from $x$ live conceptually in the domain around $x$, whereas linearized changes $df(x)h$ originate at the image point $f(x)$. Attaching a dedicated copy of the ambient vector space to each basepoint encodes this geometric distinction rigorously: 
$$
\begin{align}
& \textbf{Definition: Tangent Space to Euclidean Space at a Point} \\[5mm]
& \quad \text{Let } m \in \mathbb{N} \text{ and fix an anchor point } x \in \mathbb{R}^m. \text{ The \textit{tangent space to } } \mathbb{R}^m \text{ at } x, \text{ denoted} \\[2mm]
& \quad T_x\mathbb{R}^m \text{ (also written } T\mathbb{R}^m(x) \text{ or } T\mathbb{R}^m_x\text{), is the real vector space of displacement vectors } \\[2mm] & \quad \text{anchored at } x: \\[3.5mm]
& \qquad \qquad T_x\mathbb{R}^m := \bigl\{(x, h) \;\big|\; h \in \mathbb{R}^m\bigr\}, \\[3.5mm]
& \quad \text{equipped with anchored vector addition } (x, h_1) + (x, h_2) := (x, h_1 + h_2), \\[2mm]  & \ \ \ \text{ scalar multiplication } 
 \lambda (x, h) := (x, \lambda h) \text{ (}\lambda \in \mathbb{R}\text{), and inner product } \\[3.5mm] & \qquad \qquad \qquad \qquad \qquad \qquad \langle (x, h_1), (x, h_2) \rangle := \langle h_1, h_2 \rangle. \\[3.5mm]
& \quad \text{Under the canonical identification } (x, h) \leftrightarrow h, \text{ the differential of a mapping } f : E \to \mathbb{R}^n \\[2mm]
& \quad \text{differentiable at } x \in E \cap E' \text{ acts as a linear transformation between tangent spaces:} \\[3.5mm]
& \qquad \qquad df(x) : T_x\mathbb{R}^m \longrightarrow T_{f(x)}\mathbb{R}^n, \qquad h \in T_x\mathbb{R}^m \longmapsto df(x)h \in T_{f(x)}\mathbb{R}^n.
\end{align}
$$

>[!info]+ Remark: Basepoint Anchoring Versus Canonical Vector-Space Identification
>Although the correspondence $(x, h) \leftrightarrow h$ identifies $T_x\mathbb{R}^m$ isometrically with $\mathbb{R}^m$ as an abstract inner product space, retaining the basepoint label $x$ separates displacements $h \in T_x\mathbb{R}^m$ originating at $x$ from linearized responses $df(x)h \in T_{f(x)}\mathbb{R}^n$ originating at $f(x)$. This anchoring prevents ill-typed addition of tangent vectors attached to distinct points and directly anticipates the tangent spaces $T_x S \subseteq T_x\mathbb{R}^n$ of embedded smooth surfaces developed in Chapter 7.

##### Tangent-Space Pushforward and Error Triangle
```easy-tikz
title $\text{Tangent-Space Pushforward and Error Triangle}$
xlabel $x^1 / y^1$
ylabel $x^2 / y^2$
show x from 0.0 to 14.0 and y from 0.0 to 8.0
equal scale
axes on the edges
size 14 x 8
shade where (x - 2.4)^2 + (y - 4.0)^2 <= 2.89, in teal, opacity 0.12
draw (x - 2.4)^2 + (y - 4.0)^2 = 2.89, in teal, thick
draw an arrow from (2.0, 3.6) to (3.4, 4.7), in teal, very thick
mark (2.0, 3.6) in teal
mark (3.4, 4.7) in orange
write "$x \\in \\operatorname{int}(E)$" at (2.0, 3.45) in teal, below
write "$x + h \in E$" at (3.6, 5.1) in orange, left
write "$h \in T_x\mathbb{R}^m$" at (2.9, 4.4) in teal, left
draw an arrow from (4.3, 5.2) to (6.6, 5.2), in orange, thick
write "$f : E \\to \\mathbb{R}^n$" at (5.45, 5.35) in orange, above
draw an arrow from (4.3, 2.6) to (6.6, 2.6), in purple, thick
write "$df(x) : T_x\mathbb{R}^m \to T_{f(x)}\mathbb{R}^n$" at (4.9, 2.4) in purple, below, small
shade where (x - 9.2)^2 + (y - 4.0)^2 <= 4.41, in orange, opacity 0.10
draw (x - 9.2)^2 + (y - 4.0)^2 = 4.41, in orange, dashed
draw an arrow from (7.6, 2.5) to (10.4, 4.0), in green, very thick
draw an arrow from (7.6, 2.5) to (9.6, 5.6), in orange, very thick
draw an arrow from (10.4, 4.0) to (9.6, 5.6), in red, very thick
mark (7.6, 2.5) in teal
mark (10.4, 4.0) in green
mark (9.6, 5.6) in orange
write "$f(x)$" at (7.7, 2.35) in teal, below
write "$f(x) + df(x)h$" at (10.6, 3.95) in green, right
write "$f(x + h)$" at (10.5, 6.55) in orange, left
write "$df(x)h$" at (9.3, 3.2) in green, below
write "$\Delta f(x; h)$" at (8.75, 4.5) in orange, left
write "$\\alpha(x; h) = o(\\|h\\|_2)$" at (10.2, 4.95) in red, right
```

>[!example]- Example: Radar Polar-to-Cartesian Covariance Map via Direct Asymptotic Linearization (Astrodynamics)
>**Premise:** In orbital debris tracking and astrodynamics, a ground-based phased-array radar measures the slant range $r \in (0, \infty)$ (in $\mathrm{km}$) and in-plane bearing angle $\theta \in (-\pi, \pi)$ (in $\mathrm{rad}$) of a low-Earth-orbit spacecraft, transforming polar coordinates $(r, \theta)$ on the open set $E := (0, \infty) \times (-\pi, \pi) \subset \mathbb{R}^2$ into downrange–crossrange Cartesian coordinates $F : E \to \mathbb{R}^2$ via:
>$$
>\begin{gather}
>F(r, \theta) := \bigl(r \cos\theta,\; r \sin\theta\bigr). \tag{2}
>\end{gather}
>$$
>Fix an arbitrary tracking state $x_0 := (r_0, \theta_0) \in E$, and let $h = (\Delta r, \Delta\theta) \in \mathbb{R}^2$ be a small measurement perturbation satisfying $(r_0 + \Delta r, \theta_0 + \Delta\theta) \in E$.
>1. Using only [[Chapter 3 - The Basic Theorems of Differential Calculus|one-dimensional Maclaurin expansions with Lagrange remainder]]) for $\cos(\Delta\theta)$ and $\sin(\Delta\theta)$ together with [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|norm inequalities]], prove directly from the definition of a multivariate differential that $F$ is differentiable at $x_0 = (r_0, \theta_0)$, without invoking any multivariate chain rule or continuous-partial-derivative criterion.
>2. Determine the differential $dF(r_0, \theta_0)$ and Jacobi matrix $J_F(r_0, \theta_0) \in \mathbb{R}^{2, 2}$ (developed formally in the next sections), verify orthogonality of the columns of $J_F(r_0, \theta_0)$, and evaluate $dF(800, \tfrac{\pi}{6})h$ together with a certified upper bound on $\|\alpha((800, \tfrac{\pi}{6}); h)\|_2$ for the perturbation $h = (0.012, 0.016)$ ($\|h\|_2 = 0.02$).
>
>**Solution:**
>**Step 1: Direct Increment Decomposition via Univariate Maclaurin Expansions:**
>Because $E = (0, \infty) \times (-\pi, \pi)$ is open in $\mathbb{R}^2$, every $x_0 = (r_0, \theta_0) \in E$ satisfies $x_0 \in \operatorname{int}(E)$, with $B(x_0; \rho) \subseteq E$ for $\rho := \min(r_0, \pi - |\theta_0|) > 0$. Applying the [[Chapter 5 - Complex Numbers and Elementary Functions|circular addition identities]] to the increments $\Delta F^j(x_0; h) := F^j(r_0 + \Delta r, \theta_0 + \Delta\theta) - F^j(r_0, \theta_0)$ ($j \in \{1, 2\}$) of step 2 yields:
>$$
>\begin{align}
>\Delta F^1(x_0; h) &= (r_0 + \Delta r)(\cos\theta_0 \cos\Delta\theta - \sin\theta_0 \sin\Delta\theta) - r_0\cos\theta_0, \nonumber \\[2mm]
>\Delta F^2(x_0; h) &= (r_0 + \Delta r)(\sin\theta_0 \cos\Delta\theta + \cos\theta_0 \sin\Delta\theta) - r_0\sin\theta_0. \tag{3}
>\end{align}
>$$
>By the definition of Lagrange's form with remainder  of order $n = 1$ at $0$ applied to $\cos u$ and $\sin u$, for every $\Delta\theta \in \mathbb{R}$ there exist intermediate numbers $\xi_1, \xi_2$ between $0$ and $\Delta\theta$ such that:
>$$
>\begin{gather}
>\cos(\Delta\theta) = 1 + R_c(\Delta\theta), \qquad \sin(\Delta\theta) = \Delta\theta + R_s(\Delta\theta), \qquad R_c(\Delta\theta) := -\frac{\cos\xi_1}{2}(\Delta\theta)^2, \qquad R_s(\Delta\theta) := -\frac{\sin\xi_2}{2}(\Delta\theta)^2. \tag{4}
>\end{gather}
>$$
>Because $|\cos\xi_1| \le 1$ and $|\sin\xi_2| \le 1$, step 4 gives $|R_c(\Delta\theta)| \le \frac{1}{2}(\Delta\theta)^2$ and $|R_s(\Delta\theta)| \le \frac{1}{2}(\Delta\theta)^2$. Substituting step 4 into step 3 and separating terms linear in $h = (\Delta r, \Delta\theta)$ produces:
>$$
>\begin{gather}
>\Delta F(x_0; h) = L(x_0)h + \alpha(x_0; h), \qquad L(x_0)h := \begin{pmatrix} (\cos\theta_0)\,\Delta r - (r_0\sin\theta_0)\,\Delta\theta \\ (\sin\theta_0)\,\Delta r + (r_0\cos\theta_0)\,\Delta\theta \end{pmatrix}, \tag{5}
>\end{gather}
>$$
>where the remainder vector $\alpha(x_0; h) = (\alpha^1(x_0; h), \alpha^2(x_0; h))$ factors via the orthogonal rotation matrix $Q(\theta_0) := \begin{pmatrix} \cos\theta_0 & -\sin\theta_0 \\ \sin\theta_0 & \cos\theta_0 \end{pmatrix}$ as:
>$$
>\begin{gather}
>\alpha(x_0; h) = Q(\theta_0) \begin{pmatrix} (r_0 + \Delta r)\,R_c(\Delta\theta) \\ \Delta r\,\Delta\theta + (r_0 + \Delta r)\,R_s(\Delta\theta) \end{pmatrix}. \tag{6}
>\end{gather}
>$$
>By the Coordinatewise Characterization of Linearity in Arbitrary Bases, $L(x_0) \in \mathcal{L}(\mathbb{R}^2, \mathbb{R}^2)$.
>
>**Step 2: Verification of $\alpha(x_0; h) = o(\|h\|_2)$ Directly from the Definition:**
>Because $Q(\theta_0)$ has orthonormal columns, $\|Q(\theta_0)v\|_2 = \|v\|_2$ for all $v \in \mathbb{R}^2$. Applying the triangle inequality in $\mathbb{R}^2$ to step 6 together with $|\Delta r| \le \|h\|_2$ and $|\Delta\theta| \le \|h\|_2$ gives:
>$$
>\begin{align}
>\|\alpha(x_0; h)\|_2 &= \left\| \begin{pmatrix} 0 \\ \Delta r\,\Delta\theta \end{pmatrix} + (r_0 + \Delta r)\begin{pmatrix} R_c(\Delta\theta) \\ R_s(\Delta\theta) \end{pmatrix} \right\|_2 \nonumber \\[2mm]
>&\le |\Delta r|\,|\Delta\theta| + (r_0 + |\Delta r|)\sqrt{R_c(\Delta\theta)^2 + R_s(\Delta\theta)^2} \nonumber \\[2mm]
>&\le \|h\|_2^2 + (r_0 + \|h\|_2)\frac{(\Delta\theta)^2}{\sqrt{2}} \le \left(1 + \frac{r_0 + \|h\|_2}{\sqrt{2}}\right)\|h\|_2^2. \tag{7}
>\end{align}
>$$
>Setting $\eta(h) := \left(1 + \frac{r_0 + \|h\|_2}{\sqrt{2}}\right)\|h\|_2$, step 7 yields $\frac{\|\alpha(x_0; h)\|_2}{\|h\|_2} \le \eta(h) \to 0$ as $h \to 0$, so $\alpha(x_0; h) = o(\|h\|_2)$ over $\mathcal{B}_{E-x_0}(0)$. By definition of the multivariate differential, $F$ is differentiable at $x_0 = (r_0, \theta_0)$ with $dF(r_0, \theta_0) = L(x_0)$.
>
>**Step 3: Matrix Representation, Column Orthogonality, and Numerical Error Bound:**
>Because $x_0 \in \operatorname{int}(E)$, reading the standard-basis matrix of $L(x_0)$ from step 5 yields the matrix:
>$$
>\begin{gather}
>J_F(r_0, \theta_0) = \begin{pmatrix} \cos\theta_0 & -r_0\sin\theta_0 \\ \sin\theta_0 & r_0\cos\theta_0 \end{pmatrix} \in \mathbb{R}^{2, 2}. \tag{8}
>\end{gather}
>$$
>The inner product of the two columns of step 8 is $(\cos\theta_0)(-r_0\sin\theta_0) + (\sin\theta_0)(r_0\cos\theta_0) = 0$, confirming local orthogonality of radial and azimuthal coordinate directions, with $\det J_F(r_0, \theta_0) = r_0 > 0$. Evaluating step 8 at $(r_0, \theta_0) = (800, \tfrac{\pi}{6})$ and $h = (0.012, 0.016)$ ($\|h\|_2 = 0.02$) produces:
>$$
>\begin{gather}
>J_F\!\left(800, \frac{\pi}{6}\right) = \begin{pmatrix} \frac{\sqrt{3}}{2} & -400 \\[1.5mm] \frac{1}{2} & 400\sqrt{3} \end{pmatrix}, \qquad dF\!\left(800, \frac{\pi}{6}\right)\!\begin{pmatrix} 0.012 \\ 0.016 \end{pmatrix} = \begin{pmatrix} 0.006\sqrt{3} - 6.4 \\ 0.006 + 6.4\sqrt{3} \end{pmatrix} \approx \begin{pmatrix} -6.3896 \\ 11.0911 \end{pmatrix}\,\mathrm{km}. \tag{9}
>\end{gather}
>$$
>By step 7, the certified linearization error bound at $\|h\|_2 = 0.02$ is $\|\alpha(x_0; h)\|_2 \le \left(1 + \frac{800.02}{\sqrt{2}}\right)(0.02)^2 \approx 0.2267\,\mathrm{km}$ (whereas the exact remainder is $\|(F(x_0+h) - F(x_0)) - dF(x_0)h\|_2 \approx 0.1024\,\mathrm{km}$, strictly satisfying the bound).

---
# The Differential and Partial Derivatives of a Real-Valued Function

### Coordinatewise Reduction of Multivariate Differentiability
Just as vector-valued limits, continuity ([[Chapter 2 - Limits and Continuity of Functions of Several Variables|Module 7, Chapter 2]]), linearity, and vector Landau asymptotics ([[Chapter 1 - The Linear Structure on R^m]]) decouple along the standard basis of the codomain $\mathbb{R}^n$, differentiability of $f = (f^1, \dots, f^n) : E \to \mathbb{R}^n$ reduces completely to the differentiability of its $n$ scalar coordinate functions $f^j : E \to \mathbb{R}$.

$$
\begin{align}
& \textbf{Proposition: Coordinatewise Characterization of Differentiability in } \mathbb{R}^n \\[5mm]
& \quad \text{Let } m, n \in \mathbb{N}, \text{ let } E \subseteq \mathbb{R}^m, \text{ let } x \in E \cap E' \text{ be a limit point of } E, \text{ and let } f = (f^1, \dots, f^n) : E \to \mathbb{R}^n \\[2mm]
& \quad \text{be a mapping with scalar coordinate functions } f^j : E \to \mathbb{R} \text{ (} j \in \{1, \dots, n\} \text{) relative to the standard basis} \\[2mm]
& \quad \{\tilde{e}_1, \dots, \tilde{e}_n\} \text{ of } \mathbb{R}^n. \text{ Then:} \\[3.5mm]
& \qquad \text{1. The mapping } f \text{ is differentiable at } x \text{ if and only if every coordinate function } f^j : E \to \mathbb{R} \\[2mm]
& \qquad \quad (j \in \{1, \dots, n\}) \text{ is differentiable at } x. \\[3.5mm]
& \qquad \text{2. Specifically, a linear transformation } L(x) \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}^n) \text{ satisfies } f(x + h) - f(x) = L(x)h + \alpha(x; h) \\[2mm]
& \qquad \quad \text{with } \alpha(x; h) = o(\|h\|_2) \text{ over } \mathcal{B}_{E - x}(0) \text{ if and only if for each } j \in \{1, \dots, n\}, \text{ its } j\text{-th coordinate} \\[2mm]
& \qquad \quad \text{functional } L^j(x) \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}) \text{ satisfies } f^j(x + h) - f^j(x) = L^j(x)h + \alpha^j(x; h) \text{ with} \\[2mm]
& \qquad \quad \alpha^j(x; h) = o(\|h\|_2) \text{ over } \mathcal{B}_{E - x}(0), \text{ where } L(x)h = \sum_{j=1}^n \bigl(L^j(x)h\bigr)\tilde{e}_j \text{ and } \alpha(x; h) = \sum_{j=1}^n \alpha^j(x; h)\tilde{e}_j.
\end{align}
$$
(see [[Proof of the Coordinatewise Characterization of Differentiability in R^n]])

>[!example]- Example: Planar Finite-Strain Quadratic Deformation Mapping (Continuum Mechanics)
>**Premise:** In planar finite-strain continuum mechanics, consider a smooth nonlinear quadratic deformation mapping $\varphi : \mathbb{R}^2 \to \mathbb{R}^2$ taking material coordinates $X = (X^1, X^2) \in \mathbb{R}^2$ to spatial coordinates $x = \varphi(X)$ via:
>$$
>\begin{gather}
>\varphi(X^1, X^2) := \left( X^1 + \frac{1}{2}\bigl((X^1)^2 - (X^2)^2\bigr),\;\; X^2 + X^1 X^2 + \frac{1}{4}(X^1)^2 \right). \tag{10}
>\end{gather}
>$$
>Fix an arbitrary material point $X_0 = (X_0^1, X_0^2) \in \mathbb{R}^2$ and consider a material displacement $H = (H^1, H^2) \in T_{X_0}\mathbb{R}^2$.
>1. Expand each component increment $\Delta\varphi^j(X_0; H) := \varphi^j(X_0 + H) - \varphi^j(X_0)$ ($j \in \{1, 2\}$) explicitly into linear and quadratic parts in $H$, and prove *directly from Definition: Pointwise Differentiability, Increments, and the Differential of a Multivariate Mapping* and *Proposition: Coordinatewise Characterization of Differentiability in $\mathbb{R}^n$* that $\varphi$ is differentiable at every $X_0 \in \mathbb{R}^2$.
>2. Identify the deformation gradient matrix $F(X_0)$ representing $d\varphi(X_0)$ in the standard basis, verify local orientation preservation ($\det F(1, -2) > 0$) at $X_0 = (1, -2)$, and compute both the linearized spatial displacement $d\varphi(1, -2)H$ and the exact Euclidean remainder norm $\|\alpha((1, -2); H)\|_2$ for $H = (0.03, -0.04)$ ($\|H\|_2 = 0.05$).
>
>**Solution:**
>**Step 1: Exact Component Increment Decomposition:**
>Substituting $X_0 + H = (X_0^1 + H^1, X_0^2 + H^2)$ into step 10 and expanding the binomial products produces:
>$$
>\begin{align}
>\Delta \varphi^1(X_0; H) &= H^1 + \frac{1}{2}\bigl((X_0^1 + H^1)^2 - (X_0^1)^2 - (X_0^2 + H^2)^2 + (X_0^2)^2\bigr) \nonumber \\[2mm]
>&= (1 + X_0^1)H^1 - X_0^2 H^2 + \alpha^1(X_0; H), \qquad \alpha^1(X_0; H) := \frac{1}{2}\bigl((H^1)^2 - (H^2)^2\bigr), \tag{11} \\[3mm]
>\Delta \varphi^2(X_0; H) &= H^2 + (X_0^1 + H^1)(X_0^2 + H^2) - X_0^1 X_0^2 + \frac{1}{4}\bigl((X_0^1 + H^1)^2 - (X_0^1)^2\bigr) \nonumber \\[2mm]
>&= \left(X_0^2 + \frac{1}{2}X_0^1\right)H^1 + (1 + X_0^1)H^2 + \alpha^2(X_0; H), \qquad \alpha^2(X_0; H) := H^1 H^2 + \frac{1}{4}(H^1)^2. \tag{12}
>\end{align}
>$$
>Define the linear functionals $L^1(X_0)(H) := (1 + X_0^1)H^1 - X_0^2 H^2$ and $L^2(X_0)(H) := \bigl(X_0^2 + \tfrac{1}{2}X_0^1\bigr)H^1 + (1 + X_0^1)H^2$. Both belong to $\mathcal{L}(\mathbb{R}^2, \mathbb{R})$ by *Proposition: Coordinatewise Characterization of Linearity in Arbitrary Bases* ([[Chapter 1 - The Linear Structure on R^m]]).
>
>**Step 2: Direct Verification of Componentwise $o(\|H\|_2)$ Bounds:**
>Using $(H^1)^2 \le \|H\|_2^2$, $(H^2)^2 \le \|H\|_2^2$, and the inequality $|H^1 H^2| \le \frac{1}{2}\bigl((H^1)^2 + (H^2)^2\bigr) = \frac{1}{2}\|H\|_2^2$, steps 11 and 12 satisfy for every $H \in \mathbb{R}^2 \setminus \{0\}$:
>$$
>\begin{gather}
>\frac{|\alpha^1(X_0; H)|}{\|H\|_2} \le \frac{\frac{1}{2}\bigl((H^1)^2 + (H^2)^2\bigr)}{\|H\|_2} = \frac{1}{2}\|H\|_2 \to 0, \qquad \frac{|\alpha^2(X_0; H)|}{\|H\|_2} \le \frac{\frac{1}{2}\|H\|_2^2 + \frac{1}{4}\|H\|_2^2}{\|H\|_2} = \frac{3}{4}\|H\|_2 \to 0 \quad (H \to 0). \tag{13}
>\end{gather}
>$$
>Thus $\alpha^1(X_0; H) = o(\|H\|_2)$ and $\alpha^2(X_0; H) = o(\|H\|_2)$ as $H \to 0$. By *Definition: Pointwise Differentiability, Increments, and the Differential of a Multivariate Mapping*, both $\varphi^1$ and $\varphi^2$ are differentiable at $X_0$; hence by *Proposition: Coordinatewise Characterization of Differentiability in $\mathbb{R}^n$*, $\varphi$ is differentiable at every $X_0 \in \mathbb{R}^2$ with $d\varphi(X_0)H = \bigl(L^1(X_0)H, L^2(X_0)H\bigr)$. (In aggregate norm, step 13 yields $\|\alpha(X_0; H)\|_2 \le \sqrt{\tfrac{1}{4} + \tfrac{9}{16}}\|H\|_2^2 = \tfrac{\sqrt{13}}{4}\|H\|_2^2$.)
>
>**Step 3: Deformation Gradient and Evaluation at $X_0 = (1, -2)$:**
>Because $\mathbb{R}^2$ is open ($X_0 \in \operatorname{int}(\mathbb{R}^2)$), reading the coefficients of $L^1(X_0)$ and $L^2(X_0)$ from steps 11 and 12 yields the deformation gradient matrix:
>$$
>\begin{gather}
>F(X_0) = \begin{pmatrix} 1 + X_0^1 & -X_0^2 \\ X_0^2 + \frac{1}{2}X_0^1 & 1 + X_0^1 \end{pmatrix}, \qquad F(1, -2) = \begin{pmatrix} 2 & 2 \\ -\frac{3}{2} & 2 \end{pmatrix}. \tag{14}
>\end{gather}
>$$
>Computing the determinant from step 14 gives $\det F(1, -2) = 2(2) - 2(-\tfrac{3}{2}) = 7 > 0$, confirming local orientation preservation. For $H = (0.03, -0.04)$ ($\|H\|_2 = 0.05$):
>$$
>\begin{gather}
>d\varphi(1, -2)H = \begin{pmatrix} 2 & 2 \\ -\frac{3}{2} & 2 \end{pmatrix}\begin{pmatrix} 0.03 \\ -0.04 \end{pmatrix} = \begin{pmatrix} -0.020 \\ -0.125 \end{pmatrix}, \qquad \alpha\bigl((1, -2); H\bigr) = \begin{pmatrix} -0.000350 \\ -0.000975 \end{pmatrix}, \tag{15}
>\end{gather}
>$$
>with exact remainder norm $\|\alpha((1, -2); H)\|_2 = \sqrt{0.00035^2 + 0.000975^2} \approx 0.001036$, strictly below the bound $\frac{\sqrt{13}}{4}(0.05)^2 \approx 0.002253$ of step 13.

### Partial Derivatives and Representation of Scalar Differentials
Because *Proposition: Coordinatewise Characterization of Differentiability in $\mathbb{R}^n$* reduces vector-valued differentiability to scalar functions $f : E \to \mathbb{R}$, determining the explicit formula for a differential $df(x) \in \mathcal{L}(\mathbb{R}^m, \mathbb{R})$ at an interior point $x \in \operatorname{int}(E)$ begins by holding all but one coordinate fixed and differentiating along each coordinate axis: 
$$
\begin{align}
& \textbf{Definition: Partial Derivative of a Real-Valued Function} \\[5mm]
& \quad \text{Let } m \in \mathbb{N}, \text{ let } E \subseteq \mathbb{R}^m, \text{ let } f : E \to \mathbb{R} \text{ be a real-valued function, and let } \{e_1, \dots, e_m\} \text{ denote} \\[2mm]
& \quad \text{the standard basis of } \mathbb{R}^m. \text{ Fix a point } x = (x^1, \dots, x^m) \in E \text{ and a coordinate index } \\[2mm] & \quad  i \in \{1, \dots, m\} \ 
\text{such that } 0 \text{ is a limit point of the } \\[2mm] & \quad i\text{-th coordinate slice } S_i(x) := \{t \in \mathbb{R} \mid x + t e_i \in E\} \\[2mm]
& \quad \text{(in particular, this holds for every } i \in \{1, \dots, m\} \text{ whenever } x \in \operatorname{int}(E)\text{).} \\[3.5mm]
& \quad \text{The \textit{partial derivative} of } f \text{ at } x \text{ with respect to the } i\text{-th variable } x^i \text{ is the finite limit} \\[2mm]
& \quad \text{(whenever it exists in } \mathbb{R}\text{):} \\[3.5mm]
& \qquad \frac{\partial f}{\partial x^i}(x) := \lim_{\substack{h^i \to 0 \\ x + h^i e_i \in E}} \frac{f(x^1, \dots, x^{i-1}, x^i + h^i, x^{i+1}, \dots, x^m) - f(x^1, \dots, x^i, \dots, x^m)}{h^i} = \\[2mm] & \qquad \qquad \qquad \quad \lim_{\substack{t \to 0 \\ x + t e_i \in E}} \frac{f(x + t e_i) - f(x)}{t}, \\[3.5mm]
& \quad \text{and is denoted interchangeably by:} \\[3.5mm]
& \qquad \qquad \qquad \qquad \qquad \qquad \frac{\partial f}{\partial x^i}(x), \qquad \partial_i f(x), \qquad D_i f(x), \qquad f'_{x^i}(x).
\end{align}
$$

>[!danger]+ Intuition: Freezing Coordinates and Slicing the Graph
>Fixing $x^1, \dots, x^{i-1}, x^{i+1}, \dots, x^m$ restricts $f$ to a single one-dimensional line parallel to the $x^i$-axis passing through $x$. The partial derivative $\partial_i f(x)$ is precisely the ordinary single-variable derivativeof the slice function $\varphi_i(t) := f(x + t e_i)$ at $t = 0$: geometrically, for $m = 2$, it is the slope of the tangent line to the vertical cross-section curve cut out of the surface $y = f(x^1, x^2)$ by the plane $x^j = \text{const}$ ($j \neq i$).

Whenever a real-valued function is differentiable at an interior point $x \in \operatorname{int}(E)$, probing along every coordinate ray $h = t e_i$ forces all $m$ partial derivatives to exist and uniquely fixes the action of $df(x)$ on arbitrary tangent displacements: 
$$
\begin{align}
& \textbf{Proposition: Partial Derivative Representation } \\[2mm] & \textbf{ of the Differential of a Real-Valued Function} \\[5mm]
& \quad \text{Let } m \in \mathbb{N}, \text{ let } E \subseteq \mathbb{R}^m, \text{ let } f : E \to \mathbb{R} \text{ be a real-valued function, and let } x \in \operatorname{int}(E) \\[2mm]
& \quad \text{be an interior point of } E. \text{ If } f \text{ is differentiable at } x, \text{ then:} \\[3.5mm]
& \qquad \text{1. Every partial derivative } \partial_i f(x) = \frac{\partial f}{\partial x^i}(x) \text{ (} i \in \{1, \dots, m\} \text{) exists as a finite real number.} \\[3.5mm]
& \qquad \text{2. The differential } df(x) \in (T_x\mathbb{R}^m)' = \mathcal{L}(T_x\mathbb{R}^m, \mathbb{R}) \text{ is uniquely determined and acts on } \\[2mm]
& \qquad \quad \text{every displacement } h = (h^1, \dots, h^m) = h^i e_i \in T_x\mathbb{R}^m \text{ (in standard coordinates) by:} \\[3.5mm]
& \qquad \qquad df(x)h = \frac{\partial f}{\partial x^1}(x) h^1 + \cdots + \frac{\partial f}{\partial x^m}(x) h^m = \partial_i f(x) h^i.
\end{align}
$$
(see [[Proof of Partial Derivative Representation of the Differential of a Real-Valued Function]])

##### Coordinate-Axis Specialization Along Standard Basis Increments
```easy-tikz
title $\text{Interior Ball and Standard-Basis Increments}$
xlabel $x^1$
ylabel $x^2$
show x from -0.5 to 8.5 and y from -0.5 to 6.5
axes on the edges
equal scale
size 12 x 8
draw (x - 3.8)^2 + (y - 3.1)^2 = 8.7025, in brown, dashed
draw (x - 3.5)^2 + (y - 3.0)^2 = 5.29, in teal, thick
draw a line from (1.2, 3.0) to (5.8, 3.0), in orange, dashed
draw a line from (3.5, 0.7) to (3.5, 5.3), in green, dashed
draw a line from (5.1, 3.0) to (5.1, 4.3), in brown, dashed
draw a line from (3.5, 4.3) to (5.1, 4.3), in brown, dashed
draw an arrow from (3.5, 3.0) to (5.1, 3.0), in orange, very thick
draw an arrow from (3.5, 3.0) to (3.5, 4.3), in green, very thick
draw an arrow from (3.5, 3.0) to (5.1, 4.3), in purple, very thick
mark (3.5, 3.0) in teal
mark (5.1, 3.0) in orange
mark (3.5, 4.3) in green
mark (5.1, 4.3) in purple
write "$x \\in \\operatorname{int}(E)$" at (3.35, 2.65) in teal, left
write "$x + h^1 e_1 \\; (\\partial_1 f(x))$" at (5.1, 2.75) in orange, below
write "$x + h^2 e_2 \\; (\\partial_2 f(x))$" at (3.35, 4.3) in green, left
write "$x + h \; (df(x)h = \partial_i f(x) h^i)$" at (5.95, 4.4) in purple
write "$B(x; r) \subseteq E$" at (4.95, 5.65) in teal, left
write "$\text{Domain } E \subseteq \mathbb{R}^m$" at (1.15, 6.35) in brown, center
```

>[!info]+ Remark: Riesz Representation Preview and the Gradient Vector
>Endowing $T_x\mathbb{R}^m \cong \mathbb{R}^m$ with the standard Euclidean inner product $\langle u, v \rangle = \delta_{ij} u^i v^j$ asserts that the pairing $\xi \mapsto \langle \cdot, \xi \rangle$ is a linear bijection from $T_x\mathbb{R}^m$ onto its dual space $(T_x\mathbb{R}^m)'$. Consequently, the differential covector $df(x) \in (T_x\mathbb{R}^m)'$ is represented uniquely as an inner product:
>$$
>\begin{gather}
>df(x)h = \langle \nabla f(x), h \rangle = \delta_{ij} \partial_i f(x) h^j, \qquad \nabla f(x) := \bigl(\partial_1 f(x), \dots, \partial_m f(x)\bigr) \in T_x\mathbb{R}^m. \tag{16}
>\end{gather}
>$$
>Step 16 shows that the differential $df(x)$ is the linear functional (1-form) dual under the Euclidean metric to the *gradient vector* $\nabla f(x)$.

### Coordinate Projections and Differential 1-Form Expansion
Applying the immediately preceding proposition to the coordinate projections themselves elevates the classical notation $dx^1, \dots, dx^m$ from informal symbols to the exact dual basis of $(T_x\mathbb{R}^m)'$: 
$$
\begin{align}
& \textbf{Corollary: Differential of Coordinate Projections and 1-Form Expansion} \\[5mm]
& \quad \text{Let } m \in \mathbb{N}, \text{ let } \{e_1, \dots, e_m\} \text{ be the standard basis of } \mathbb{R}^m, \text{ and for each } i \in \{1, \dots, m\} \text{ let} \\[2mm]
& \quad \pi^i : \mathbb{R}^m \to \mathbb{R} \text{ (also denoted } x^i : \mathbb{R}^m \to \mathbb{R}\text{, or } \pi_i \text{ in Module 7, Chapter 2) be the } i\text{-th coordinate} \\[2mm]
& \quad \text{projection } \pi^i(x^1, \dots, x^m) := x^i. \text{ Then:} \\[3.5mm]
& \qquad \text{1. Every coordinate projection } \pi^i \text{ is differentiable at every } x \in \mathbb{R}^m, \text{ and its differential} \\[2mm]
& \qquad \quad d\pi^i(x) = dx^i(x) \in (T_x\mathbb{R}^m)' \text{ is independent of } x \text{ under } T_x\mathbb{R}^m \cong \mathbb{R}^m, \text{ acting on} \\[2mm]
& \qquad \quad h = (h^1, \dots, h^m) \in T_x\mathbb{R}^m \text{ by:} \\[3.5mm]
& \qquad \qquad dx^i(x)h = dx^i(h) = h^i. \\[3.5mm]
& \qquad \text{2. The list } (dx^1, \dots, dx^m) \text{ is the dual basis of } (e_1, \dots, e_m) \text{ in } (T_x\mathbb{R}^m)'  \\[2mm]
& \qquad \quad \text{satisfying } dx^i(e_k) = \delta^i_k \text{ for all } i, k \in \{1, \dots, m\}. \\[3.5mm]
& \qquad \text{3. For every subset } E \subseteq \mathbb{R}^m \text{ and every real-valued function } f : E \to \mathbb{R} \text{ differentiable at an} \\[2mm]
& \qquad \quad \text{interior point } x \in \operatorname{int}(E), \text{ the differential } df(x) \in (T_x\mathbb{R}^m)' \\[2mm] & \qquad \ \ \  \text{ admits the unique 1-form expansion:} \\[3.5mm]
& \qquad \qquad df(x) = \frac{\partial f}{\partial x^1}(x)\,dx^1 + \cdots + \frac{\partial f}{\partial x^m}(x)\,dx^m = \partial_i f(x)\,dx^i.
\end{align}
$$
(see [[Proof of Coordinate Projection Differentials and 1-Form Expansion]])

>[!info]+ Remark: Dual-Basis Interpretation of Coordinate Differentials
>Each symbol $dx^i$ denotes a fixed linear functional in the dual space $(T_x\mathbb{R}^m)'$ that extracts the $i$-th coordinate of a tangent displacement $h \in T_x\mathbb{R}^m$, rather than an "infinitesimal scalar." Consequently, $df(x) = \partial_i f(x)\,dx^i$ is a literal vector-space basis expansion in $(T_x\mathbb{R}^m)'$, generalizing the [[Chapter 1 - Differentiable Functions|single-variable dual-functional interpretation]].

>[!example]- Example: Van der Waals Equation of State and Total Pressure 1-Form (Chemical Thermodynamics)
>**Premise:** For one mole of a real gas with van der Waals attraction parameter $a > 0$, excluded molar covolume $b > 0$, and universal gas constant $R > 0$, the equilibrium pressure $P : D \to \mathbb{R}$ on the open physical state domain $D := \{(V, T) \in \mathbb{R}^2 \mid V > b,\; T > 0\} \subset \mathbb{R}^2$ is governed by:
>$$
>\begin{gather}
>P(V, T) := \frac{RT}{V - b} - \frac{a}{V^2}. \tag{17}
>\end{gather}
>$$
>Fix an equilibrium state $(V_0, T_0) \in D$ and restrict perturbations $h = (\Delta V, \Delta T) \in T_{(V_0, T_0)}\mathbb{R}^2$ to the open ball $B((0, 0); \rho)$ of radius $\rho := \frac{1}{2}\min(V_0 - b, T_0) > 0$, ensuring $(V_0 + \Delta V, T_0 + \Delta T) \in D$.
>1. Prove directly from the definition of Pointwise Differentiability, Increments, and the Differential of a Multivariate Mapping—by decomposing $\Delta P((V_0, T_0); h)$ via elementary rational algebra without invoking any multivariate chain rule, product/quotient rule, or $C^1$ theorem—that $P$ is differentiable at $(V_0, T_0)$.
>2. Apply the Partial Derivative Representation of the Differential of a Real-Valued Function and the Corollary: Differential of Coordinate Projections and 1-Form Expansion to express $dP(V_0, T_0)$ in the dual basis $(dV, dT)$, identify its Riesz representing vector $\nabla P(V_0, T_0)$, and compare $dP(V_0, T_0)h$ with the exact pressure change $\Delta P$ for carbon dioxide ($a = 0.3640\,\mathrm{Pa\cdot m^6\cdot mol^{-2}}$, $b = 4.267 \times 10^{-5}\,\mathrm{m^3\cdot mol^{-1}}$, $R = 8.314\,\mathrm{J\cdot mol^{-1}\cdot K^{-1}}$) at $(V_0, T_0) = (5.0 \times 10^{-4}\,\mathrm{m^3\cdot mol^{-1}},\, 300\,\mathrm{K})$ under $h = (5.0 \times 10^{-6}\,\mathrm{m^3\cdot mol^{-1}},\, 3.0\,\mathrm{K})$.
>
>**Solution:**
>**Step 1: Exact Algebraic Decomposition of $\Delta P((V_0, T_0); h)$:**
>Split the total increment $\Delta P((V_0, T_0); \Delta V, \Delta T) := P(V_0 + \Delta V, T_0 + \Delta T) - P(V_0, T_0)$ from step 17 into its repulsive thermal part and attractive cohesive part. For the first term:
>$$
>\begin{align}
>\frac{R(T_0 + \Delta T)}{V_0 - b + \Delta V} - \frac{R T_0}{V_0 - b} &= \frac{R(V_0 - b)\Delta T - R T_0 \Delta V}{(V_0 - b)(V_0 - b + \Delta V)} \nonumber \\[2mm]
>&= \left(-\frac{R T_0}{(V_0 - b)^2}\Delta V + \frac{R}{V_0 - b}\Delta T\right) + \frac{-R(V_0 - b)\Delta V \Delta T + R T_0 (\Delta V)^2}{(V_0 - b)^2(V_0 - b + \Delta V)}. \tag{18}
>\end{align}
>$$
>For the attractive correction term:
>$$
>\begin{align}
>-\frac{a}{(V_0 + \Delta V)^2} + \frac{a}{V_0^2} &= \frac{a\bigl(2 V_0 \Delta V + (\Delta V)^2\bigr)}{V_0^2(V_0 + \Delta V)^2} \nonumber \\[2mm]
>&= \frac{2a}{V_0^3}\Delta V - \frac{a(3V_0 + 2\Delta V)(\Delta V)^2}{V_0^3(V_0 + \Delta V)^2}. \tag{19}
>\end{align}
>$$
>Combining steps 18 and 19 gives $\Delta P((V_0, T_0); h) = L(V_0, T_0)h + \alpha((V_0, T_0); h)$, where the linear functional $L(V_0, T_0) \in \mathcal{L}(\mathbb{R}^2, \mathbb{R})$ and remainder $\alpha((V_0, T_0); h)$ are:
>$$
>\begin{align}
>L(V_0, T_0)(\Delta V, \Delta T) &:= \left(-\frac{R T_0}{(V_0 - b)^2} + \frac{2a}{V_0^3}\right)\Delta V + \left(\frac{R}{V_0 - b}\right)\Delta T, \nonumber \\[2mm]
>\alpha\bigl((V_0, T_0); h\bigr) &:= \frac{-R(V_0 - b)\Delta V \Delta T + R T_0 (\Delta V)^2}{(V_0 - b)^2(V_0 - b + \Delta V)} - \frac{a(3V_0 + 2\Delta V)(\Delta V)^2}{V_0^3(V_0 + \Delta V)^2}. \tag{20}
>\end{align}
>$$
>
>**Step 2: Direct Verification of $\alpha((V_0, T_0); h) = o(\|h\|_2)$:**
>For every $h \in B((0, 0); \rho)$, the norm inequalities of [[Chapter 1 - The Linear Structure on R^m|The Linear Structure on the real space of multiple dimensions]] give $|\Delta V| \le \|h\|_2 < \rho \le \frac{1}{2}(V_0 - b)$, so $V_0 - b + \Delta V > \frac{1}{2}(V_0 - b) > 0$; since $b > 0$ implies $V_0 > V_0 - b$, one likewise has $V_0 + \Delta V > \frac{1}{2}V_0 > 0$ and $3V_0 + 2|\Delta V| < 4V_0$. Using $|\Delta V| \le \|h\|_2$, $|\Delta T| \le \|h\|_2$, and the triangle inequality in step 20 yields:
>$$
>\begin{gather}
>\bigl|\alpha\bigl((V_0, T_0); h\bigr)\bigr| \le \left(\frac{2R(V_0 - b) + 2R T_0}{(V_0 - b)^3} + \frac{16a}{V_0^4}\right)\|h\|_2^2 =: C_0 \|h\|_2^2, \tag{21}
>\end{gather}
>$$
>where $C_0 > 0$ depends only on $(V_0, T_0, a, b, R)$. Dividing step 21 by $\|h\|_2 > 0$ gives $\frac{|\alpha((V_0, T_0); h)|}{\|h\|_2} \le C_0 \|h\|_2 \to 0$ as $h \to 0$, proving $\alpha((V_0, T_0); h) = o(\|h\|_2)$. Hence $P$ is differentiable at $(V_0, T_0)$ directly by definition of Pointwise Differentiability, Increments, and the Differential of a Multivariate Mapping.
>
>**Step 3: Differential 1-Form, Riesz Gradient, and Carbon Dioxide Evaluation:**
>Because $D$ is open, $(V_0, T_0) \in \operatorname{int}(D)$. By the Partial Derivative Representation of the Differential of a Real-Valued Function and the Differential of Coordinate Projections and 1-Form Expansion, the uniqueness of $dP(V_0, T_0)$ identifies the coefficients of $L(V_0, T_0)$ in step 20 with the partial derivatives, yielding the total pressure 1-form and its Euclidean Riesz representing vector (via step 16):
>$$
>\begin{gather}
>dP(V_0, T_0) = \left(-\frac{R T_0}{(V_0 - b)^2} + \frac{2a}{V_0^3}\right) dV + \left(\frac{R}{V_0 - b}\right) dT, \qquad \nabla P(V_0, T_0) = \left(-\frac{R T_0}{(V_0 - b)^2} + \frac{2a}{V_0^3},\;\; \frac{R}{V_0 - b}\right). \tag{22}
>\end{gather}
>$$
>Evaluating step 17 and step 22 at $V_0 = 5.0 \times 10^{-4}\,\mathrm{m^3\cdot mol^{-1}}$, $T_0 = 300\,\mathrm{K}$ with $a = 0.3640$, $b = 4.267 \times 10^{-5}$, and $R = 8.314$ gives $P(V_0, T_0) \approx 3.9978 \times 10^6\,\mathrm{Pa}$ ($\approx 39.98\,\mathrm{bar}$), $\partial_V P(V_0, T_0) \approx -6.1014 \times 10^9\,\mathrm{Pa\cdot mol\cdot m^{-3}}$, and $\partial_T P(V_0, T_0) \approx 18179.43\,\mathrm{Pa\cdot K^{-1}}$. For $h = (5.0 \times 10^{-6}, 3.0)$:
>$$
>\begin{gather}
>dP(V_0, T_0)h \approx -30506.854 + 54538.298 \approx 24031.44\,\mathrm{Pa}, \qquad \Delta P\bigl((V_0, T_0); h\bigr) \approx 23655.43\,\mathrm{Pa}, \tag{23}
>\end{gather}
>$$
>matching the exact remainder formula of step 20 to $\alpha((V_0, T_0); h) \approx -376.02\,\mathrm{Pa}$ (a $1.56\%$ deviation relative to $dP(V_0, T_0)h$).

---
# Coordinate Representation of the Differential and the Jacobi Matrix

### The Jacobi Matrix and Matrix Action of the Differential
Combining the coordinatewise decomposition of Proposition: Coordinatewise Characterization of Differentiability in $\mathbb{R}^n$ with the scalar partial-derivative formula of Partial Derivative Representation of the Differential of a Real-Valued Function yields the canonical matrix representation of a multivariate differential $df(x) \in \mathcal{L}(T_x\mathbb{R}^m, T_{f(x)}\mathbb{R}^n)$ in standard bases: 
$$
\begin{align}
& \textbf{Definition: The Jacobi Matrix (Jacobian Matrix) of a Mapping} \\[5mm]
& \quad \text{Let } m, n \in \mathbb{N}, \text{ let } E \subseteq \mathbb{R}^m, \text{ let } f = (f^1, \dots, f^n) : E \to \mathbb{R}^n \text{ be a mapping, and let } x \in E \\[2mm]
& \quad \text{be a point at which all partial derivatives } \partial_i f^j(x) = \frac{\partial f^j}{\partial x^i}(x) \text{ (} j \in \{1, \dots, n\},\; i \in \{1, \dots, m\} \text{) exist.} \\[3.5mm]
& \quad \text{The \textit{Jacobi matrix} (or \textit{Jacobian matrix}) of } f \text{ at } x, \text{ denoted } J_f(x) \in \mathbb{R}^{n, m} \text{ or } \frac{\partial(f^1, \dots, f^n)}{\partial(x^1, \dots, x^m)}(x), \\[2mm]
& \quad \text{is the } n\text{-by-}m \text{ real matrix whose } (j, i)\text{-entry (row } j, \text{ column } i\text{) equals } \partial_i f^j(x): \\[3.5mm]
& \qquad \qquad J_f(x) := \bigl(\partial_i f^j(x)\bigr)_{\substack{1 \le j \le n \\ 1 \le i \le m}} = \begin{pmatrix} \dfrac{\partial f^1}{\partial x^1}(x) & \dfrac{\partial f^1}{\partial x^2}(x) & \cdots & \dfrac{\partial f^1}{\partial x^m}(x) \\[3mm] \dfrac{\partial f^2}{\partial x^1}(x) & \dfrac{\partial f^2}{\partial x^2}(x) & \cdots & \dfrac{\partial f^2}{\partial x^m}(x) \\[2mm] \vdots & \vdots & \ddots & \vdots \\[2mm] \dfrac{\partial f^n}{\partial x^1}(x) & \dfrac{\partial f^n}{\partial x^2}(x) & \cdots & \dfrac{\partial f^n}{\partial x^m}(x) \end{pmatrix} \in \mathbb{R}^{n, m}. \\[3.5mm]
& \quad \text{When } m = n, \text{ the determinant } \det J_f(x) \text{ of this square matrix is called the \textit{Jacobian} (or \textit{Jacobian determinant}) of } f \text{ at } x.
\end{align}
$$

>[!warning]+ Warning: Matrix Shape $n$-by-$m$ Versus Classical Ordering and Jacobian Determinant
>Consistent with the [[Chapter 1 - The Linear Structure on R^m|remark on Dimension Ordering Bridge Between Classical Analysis and Linear Analysis]],  a mapping $f : E \subseteq \mathbb{R}^m \to \mathbb{R}^n$ has Jacobi matrix $J_f(x) \in \mathbb{R}^{n, m}$ with $n$ rows indexed by $j$ and $m$ columns indexed by $i$, ensuring compatibility with left matrix multiplication $J_f(x)\mathcal{M}(h) \in \mathbb{R}^{n, 1}$). Some classical multivariable analysis treatises refer to this exact same $n$-row, $m$-column array as an "$m \times n$" matrix. Furthermore, modern usage most frequently reserves the single noun "Jacobian" specifically for the scalar determinant $\det J_f(x)$ when $m = n$. 

Whenever $f : E \to \mathbb{R}^n$ is differentiable at an interior point $x \in \operatorname{int}(E)$, the linear transformation $df(x)$ is uniquely determined and its standard-basis matrix is precisely $J_f(x)$: 
$$
\begin{align}
& \textbf{Proposition: Uniqueness and Jacobian Matrix Representation of the Multivariate Differential} \\[5mm]
& \quad \text{Let } m, n \in \mathbb{N}, \text{ let } E \subseteq \mathbb{R}^m, \text{ let } f = (f^1, \dots, f^n) : E \to \mathbb{R}^n \text{ be a mapping, and let } x \in \operatorname{int}(E) \\[2mm]
& \quad \text{be an interior point of } E. \text{ If } f \text{ is differentiable at } x, \text{ then:} \\[3.5mm]
& \qquad \text{1. Every partial derivative } \partial_i f^j(x) \text{ (} j \in \{1, \dots, n\},\; i \in \{1, \dots, m\} \text{) exists as a finite real number,} \\[2mm]
& \qquad \quad \text{so the Jacobi matrix } J_f(x) \in \mathbb{R}^{n, m} \text{ is well-defined.} \\[3.5mm]
& \qquad \text{2. The differential } df(x) \in \mathcal{L}(T_x\mathbb{R}^m, T_{f(x)}\mathbb{R}^n) \text{ is uniquely determined.} \\[3.5mm]
& \qquad \text{3. Relative to the standard bases } \{e_1, \dots, e_m\} \text{ of } T_x\mathbb{R}^m \text{ and } \{\tilde{e}_1, \dots, \tilde{e}_n\} \text{ of } T_{f(x)}\mathbb{R}^n, \text{ the matrix} \\[2mm]
& \qquad \quad \text{of } df(x) \text{ equals the Jacobi matrix } J_f(x)\text{:} \\[3.5mm]
& \qquad \qquad \mathcal{M}\bigl(df(x), (e_1, \dots, e_m), (\tilde{e}_1, \dots, \tilde{e}_n)\bigr) = J_f(x) \in \mathbb{R}^{n, m}. \\[3.5mm]
& \qquad \quad \text{Equivalently, for every } h = h^i e_i \in T_x\mathbb{R}^m \text{ with coordinate column } \mathcal{M}(h) = (h^1, \dots, h^m)^{\mathrm{t}} \in \mathbb{R}^{m, 1}: \\[3.5mm]
& \qquad \qquad df(x)h = \bigl(\partial_i f^j(x) h^i\bigr)\tilde{e}_j, \qquad \mathcal{M}\bigl(df(x)h\bigr) = J_f(x)\mathcal{M}(h) = \begin{pmatrix} \dfrac{\partial f^1}{\partial x^1}(x) & \cdots & \dfrac{\partial f^1}{\partial x^m}(x) \\[2.5mm] \vdots & \ddots & \vdots \\[2mm] \dfrac{\partial f^n}{\partial x^1}(x) & \cdots & \dfrac{\partial f^n}{\partial x^m}(x) \end{pmatrix} \begin{pmatrix} h^1 \\ \vdots \\ h^m \end{pmatrix}.
\end{align}
$$
(see [[Proof of Uniqueness and Jacobian Matrix Representation of the Multivariate Differential]])

>[!example]- Example: Bilinear Continuous-Stirred-Tank-Reactor Network and Jacobi Matrix Linearization (Chemical Engineering)
>**Premise:** In an isothermal continuous stirred-tank reactor (CSTR) operating at unit residence time $\tau = 1\,\mathrm{s}$, two dissolved chemical species $A$ and $B$ with molar concentrations $c = (c^1, c^2) \in \mathbb{R}^2$ undergo bimolecular cross-reaction and quadratic self-dimerization, governed by the production-rate vector field $R : \mathbb{R}^2 \to \mathbb{R}^2$:
>$$
>\begin{gather}
>R(c^1, c^2) := \Bigl( c_{\mathrm{in}}^1 - c^1 - k_1 c^1 c^2,\;\; c_{\mathrm{in}}^2 - c^2 + k_1 c^1 c^2 - k_2 (c^2)^2 \Bigr), \tag{24}
>\end{gather}
>$$
>where $c_{\mathrm{in}}^1, c_{\mathrm{in}}^2 > 0$ are fixed feed concentrations and $k_1, k_2 > 0$ are positive reaction rate constants.
>1. Prove *directly from Definition: Pointwise Differentiability, Increments, and the Differential of a Multivariate Mapping* and *Proposition: Coordinatewise Characterization of Differentiability in $\mathbb{R}^n$* that $R$ is differentiable at every state $c_0 = (c_0^1, c_0^2) \in \mathbb{R}^2$.
>2. Construct the Jacobi matrix $J_R(c_0) \in \mathbb{R}^{2, 2}$ via *Proposition: Uniqueness and Jacobian Matrix Representation of the Multivariate Differential*, specialize to $k_1 = k_2 = 1$, $c_{\mathrm{in}}^1 = 2$, $c_{\mathrm{in}}^2 = 1$ at the steady state $c_0 = (1, 1)$ (where $R(1, 1) = (0, 0)$), and compute $dR(1, 1)h$ together with the exact nonlinear residual $\alpha((1, 1); h)$ for a perturbation $h = (0.04, -0.03)$ ($\|h\|_2 = 0.05$).
>
>**Solution:**
>**Step 1: Algebraic Isolation of Linear and Higher-Order Increments:**
>Let $c_0 = (c_0^1, c_0^2) \in \mathbb{R}^2$ and $h = (h^1, h^2) \in \mathbb{R}^2$. Expanding $\Delta R^j(c_0; h) := R^j(c_0 + h) - R^j(c_0)$ ($j \in \{1, 2\}$) in step 24 gives:
>$$
>\begin{align}
>\Delta R^1(c_0; h) &= -h^1 - k_1\bigl((c_0^1 + h^1)(c_0^2 + h^2) - c_0^1 c_0^2\bigr) \nonumber \\[2mm]
>&= (-1 - k_1 c_0^2)h^1 + (-k_1 c_0^1)h^2 + \alpha^1(c_0; h), \qquad \alpha^1(c_0; h) := -k_1 h^1 h^2, \tag{25} \\[3mm]
>\Delta R^2(c_0; h) &= -h^2 + k_1\bigl((c_0^1 + h^1)(c_0^2 + h^2) - c_0^1 c_0^2\bigr) - k_2\bigl((c_0^2 + h^2)^2 - (c_0^2)^2\bigr) \nonumber \\[2mm]
>&= (k_1 c_0^2)h^1 + (-1 + k_1 c_0^1 - 2k_2 c_0^2)h^2 + \alpha^2(c_0; h), \qquad \alpha^2(c_0; h) := k_1 h^1 h^2 - k_2 (h^2)^2. \tag{26}
>\end{align}
>$$
>Define the linear map $L(c_0) \in \mathcal{L}(\mathbb{R}^2, \mathbb{R}^2)$ componentwise by the linear terms of steps 25 and 26 (*Proposition: Coordinatewise Characterization of Linearity in Arbitrary Bases* in [[Chapter 1 - The Linear Structure on R^m]]).
>
>**Step 2: Direct Verification of $\alpha(c_0; h) = o(\|h\|_2)$:**
>Using $|h^1| \le \|h\|_2$, $|h^2| \le \|h\|_2$, and $|h^1 h^2| \le \frac{1}{2}\|h\|_2^2$, steps 25 and 26 satisfy for every $h \in \mathbb{R}^2 \setminus \{0\}$:
>$$
>\begin{gather}
>\frac{|\alpha^1(c_0; h)|}{\|h\|_2} \le \frac{k_1}{2}\|h\|_2 \to 0, \qquad \frac{|\alpha^2(c_0; h)|}{\|h\|_2} \le \left(\frac{k_1}{2} + k_2\right)\|h\|_2 \to 0 \qquad (h \to 0). \tag{27}
>\end{gather}
>$$
>Hence $\alpha^1(c_0; h) = o(\|h\|_2)$ and $\alpha^2(c_0; h) = o(\|h\|_2)$, proving directly from *Definition: Pointwise Differentiability, Increments, and the Differential of a Multivariate Mapping* and *Proposition: Coordinatewise Characterization of Differentiability in $\mathbb{R}^n$* that $R$ is differentiable at every $c_0 \in \mathbb{R}^2$ with $dR(c_0) = L(c_0)$.
>
>**Step 3: Jacobi Matrix and Steady-State Perturbation at $c_0 = (1, 1)$:**
>Because $\mathbb{R}^2$ is open, $c_0 \in \operatorname{int}(\mathbb{R}^2)$. By *Proposition: Uniqueness and Jacobian Matrix Representation of the Multivariate Differential*, the matrix of $dR(c_0)$ in the standard basis is the Jacobi matrix read directly from steps 25 and 26:
>$$
>\begin{gather}
>J_R(c_0) = \begin{pmatrix} -1 - k_1 c_0^2 & -k_1 c_0^1 \\ k_1 c_0^2 & -1 + k_1 c_0^1 - 2 k_2 c_0^2 \end{pmatrix} \in \mathbb{R}^{2, 2}. \tag{28}
>\end{gather}
>$$
>Setting $k_1 = k_2 = 1$, $c_{\mathrm{in}}^1 = 2$, $c_{\mathrm{in}}^2 = 1$, and $c_0 = (1, 1)$ verifies equilibrium $R(1, 1) = (2 - 1 - 1,\, 1 - 1 + 1 - 1) = (0, 0)$ and specializes step 28 to:
>$$
>\begin{gather}
>J_R(1, 1) = \begin{pmatrix} -2 & -1 \\ 1 & -2 \end{pmatrix}, \qquad \det J_R(1, 1) = 5 \neq 0. \tag{29}
>\end{gather}
>$$
>For $h = (0.04, -0.03)$ ($\|h\|_2 = 0.05$), multiplying step 29 by $\mathcal{M}(h)$ and evaluating steps 25 and 26 gives:
>$$
>\begin{gather}
>dR(1, 1)h = \begin{pmatrix} -2 & -1 \\ 1 & -2 \end{pmatrix}\begin{pmatrix} 0.04 \\ -0.03 \end{pmatrix} = \begin{pmatrix} -0.05 \\ 0.10 \end{pmatrix}, \qquad \alpha\bigl((1, 1); h\bigr) = \begin{pmatrix} -(-0.0012) \\ -0.0012 - 0.0009 \end{pmatrix} = \begin{pmatrix} 0.0012 \\ -0.0021 \end{pmatrix}, \tag{30}
>\end{gather}
>$$
>matching the exact reaction rate $R(1.04, 0.97) = (-0.0488, 0.0979)$ and yielding remainder norm $\|\alpha((1, 1); h)\|_2 = \sqrt{0.0012^2 + 0.0021^2} \approx 0.002419$, strictly within the asymptotic quadratic envelope of step 27.

---
# Continuity, Partial Derivatives, and Differentiability at a Point

### Differentiability Implies Continuity
Because finite-dimensional linear maps are globally Lipschitz continuous with respect to the operator norm and the remainder vanishes faster than $\|h\|_2$, differentiability at a point necessarily forces continuity at that point: 
$$
\begin{align}
& \textbf{Theorem: Preservation of Continuity Under Differentiability of a Multivariate Mapping} \\[5mm]
& \quad \text{Let } m, n \in \mathbb{N}, \text{ let } E \subseteq \mathbb{R}^m, \text{ let } f : E \to \mathbb{R}^n \text{ be a mapping, and let } x \in E \cap E' \text{ be a limit point of } E. \\[2mm]
& \quad \text{If } f \text{ is differentiable at } x, \text{ then } f \text{ is continuous at } x \text{ (equivalently, } \lim_{E \ni y \to x} f(y) = f(x)\text{).}
\end{align}
$$
(see [[Proof that Differentiability Implies Continuity of a Multivariate Mapping]])

### Breakdown of the Converse: Continuity and Partial Derivatives Without Differentiability
In dimension $m = 1$, differentiability at an interior point is equivalent to the existence of a single finite derivative limit, which immediately implies continuity. For $m \ge 2$, however, the coordinate partial derivatives probe only $m$ isolated axial directions and therefore fail—even when paired with joint continuity or with all directional limits—to control the remainder $\alpha(x; h)$ over a full $m$-dimensional neighborhood of $x$: 
$$
\begin{align}
& \textbf{Proposition: Non-Sufficiency of Continuity and Partial Derivatives for Multivariate Differentiability} \\[5mm]
& \quad \text{On } \mathbb{R}^m \text{ with } m \ge 2, \text{ neither pointwise continuity, nor the existence of all partial derivatives, nor both} \\[2mm]
& \quad \text{properties simultaneously suffice to guarantee differentiability at a point. Specifically, on } \mathbb{R}^2: \\[3.5mm]
& \qquad \text{1. \textit{Continuity Without Partial Derivatives or Differentiability:}} \quad \text{The Euclidean norm } f_1 : \mathbb{R}^2 \to \mathbb{R} \\[2mm]
& \qquad \quad \text{defined by } f_1(x^1, x^2) := \sqrt{(x^1)^2 + (x^2)^2} \text{ is continuous everywhere on } \mathbb{R}^2, \text{ yet neither } \partial_1 f_1(0, 0) \\[2mm]
& \qquad \quad \text{nor } \partial_2 f_1(0, 0) \text{ exists, and } f_1 \text{ is not differentiable at } (0, 0). \\[3.5mm]
& \qquad \text{2. \textit{Existence of Partial Derivatives Without Continuity or Differentiability:}} \quad \text{The function } f_2 : \mathbb{R}^2 \to \mathbb{R} \text{ defined by} \\[3.5mm]
& \qquad \qquad f_2(x^1, x^2) := \begin{cases} \dfrac{x^1 x^2}{(x^1)^2 + (x^2)^2}, & (x^1, x^2) \neq (0, 0), \\[3mm] 0, & (x^1, x^2) = (0, 0) \end{cases} \\[3.5mm]
& \qquad \quad \text{possesses both partial derivatives everywhere on } \mathbb{R}^2 \text{ (with } \partial_1 f_2(0, 0) = \partial_2 f_2(0, 0) = 0\text{),} \\[2mm]
& \qquad \quad \text{yet } f_2 \text{ is discontinuous at } (0, 0) \text{ and therefore not differentiable at } (0, 0). \\[3.5mm]
& \qquad \text{3. \textit{Joint Continuity and Partial Derivatives Without Differentiability:}} \quad \text{The function } f_3 : \mathbb{R}^2 \to \mathbb{R} \text{ defined by} \\[3.5mm]
& \qquad \qquad f_3(x^1, x^2) := \begin{cases} \dfrac{(x^1)^2 x^2}{(x^1)^2 + (x^2)^2}, & (x^1, x^2) \neq (0, 0), \\[3mm] 0, & (x^1, x^2) = (0, 0) \end{cases} \\[3.5mm]
& \qquad \quad \text{is continuous everywhere on } \mathbb{R}^2, \text{ possesses both partial derivatives everywhere on } \mathbb{R}^2 \\[2mm]
& \qquad \quad \text{(with } \partial_1 f_3(0, 0) = \partial_2 f_3(0, 0) = 0\text{), and possesses finite straight-line limits } \lim_{t \to 0} \frac{f_3(tv^1, tv^2)}{t} = \frac{(v^1)^2 v^2}{(v^1)^2 + (v^2)^2} \\[2mm]
& \qquad \quad \text{along every } v = (v^1, v^2) \neq (0, 0), \text{ yet } f_3 \text{ is not differentiable at } (0, 0).
\end{align}
$$
(see [[Proof of Non-Sufficiency of Continuity and Partial Derivatives for Multivariate Differentiability]])

>[!warning]+ Warning: Three Pathologies Separating Partial Derivatives from Multivariate Differentiability
>*Proposition: Non-Sufficiency of Continuity and Partial Derivatives for Multivariate Differentiability* isolates three distinct obstructions separating single-variable intuition from multivariate regularity:
>1. **Continuity alone fails:** A continuous surface can form a sharp conical vertex at a point, destroying even axial differentiability ($f_1$).
>2. **Partial derivatives alone fail even to enforce continuity:** Cross-sectional slices along the coordinate axes can remain completely flat while the surface oscillates along diagonal rays ($f_2$), violating *Theorem: Preservation of Continuity Under Differentiability of a Multivariate Mapping*.
>3. **Joint continuity and all straight-line limits still fail:** Even when a function is everywhere continuous and possesses finite difference-quotient limits along *every* straight ray through $(0, 0)$—and indeed even when every ray quotient agrees with a single linear functional, as demonstrated in the electrostatic parabolic-channel potential $\Psi$ of the final example below—nonlinear curvature along non-linear paths can still break $\alpha(x; h) = o(\|h\|_2)$.
>
>Obtaining a sufficient partial-derivative criterion for differentiability requires *continuity of the partial derivatives* themselves in a neighborhood of $x$, a cornerstone $C^1$ theorem proved in Chapter 4.

##### Regularity Implication Map and Counterexample Hierarchy
```easy-tikz
title $\text{Hierarchy: Differentiability, Continuity, and Partial Derivatives}$
xlabel $x$
ylabel $y$
show x from 0.0 to 12.0 and y from 0.0 to 8.0
axes on the edges
size 12 x 8
shade where x >= 3.3 and x <= 8.7 and y >= 6.2 and y <= 7.5, in teal, opacity 0.10
shade where x >= 0.4 and x <= 4.6 and y >= 2.4 and y <= 3.7, in orange, opacity 0.10
shade where x >= 7.4 and x <= 11.6 and y >= 2.4 and y <= 3.7, in green, opacity 0.10
shade where x >= 3.2 and x <= 8.8 and y >= 0.3 and y <= 1.6, in purple, opacity 0.10
draw a polygon through (3.3, 6.2), (8.7, 6.2), (8.7, 7.5) and (3.3, 7.5), in teal, very thick
draw a polygon through (0.4, 2.4), (4.6, 2.4), (4.6, 3.7) and (0.4, 3.7), in orange, very thick
draw a polygon through (7.4, 2.4), (11.6, 2.4), (11.6, 3.7) and (7.4, 3.7), in green, very thick
draw a polygon through (3.2, 0.3), (8.8, 0.3), (8.8, 1.6) and (3.2, 1.6), in purple, very thick
draw an arrow from (4.5, 6.2) to (2.8, 3.7), in teal, very thick
draw an arrow from (7.5, 6.2) to (9.2, 3.7), in teal, very thick
draw an arrow from (2.1, 3.7) to (3.8, 6.2), in red, dashed
draw an arrow from (9.9, 3.7) to (8.2, 6.2), in red, dashed
draw an arrow from (6.0, 1.6) to (6.0, 6.2), in red, dashed
draw a line from (2.5, 2.4) to (4.2, 1.6), in orange, thick
draw a line from (9.5, 2.4) to (7.8, 1.6), in green, thick
write "$\\text{Differentiable at } x$" at (6.0, 6.85) in teal, center
write "$\\text{Continuous at } x$" at (2.5, 3.05) in orange, center
write "$\\text{All } \\partial_i f(x) \\text{ Exist}$" at (9.5, 3.05) in green, center
write "$\\text{Continuous + } \\partial_i f(x)$" at (6.0, 0.95) in purple, center
write "$\text{Implies (Thm. 9)}$" at (5.1, 5.5) in teal, right
write "$\text{Implies if } x \in \operatorname{int}(E)$" at (7.9, 5.15) in teal, left
write "$\text{Fails: } f_1(x) = \|x\|_2$" at (2.9, 5.6) in red, left
write "$\\text{Fails: } f_2 = \\frac{x^1 x^2}{\\|x\\|_2^2}$" at (9.1, 5.4) in red, right
write "$\text{Fails: } f_3 = \frac{(x^1)^2 x^2}{\|x\|_2^2}$" at (7.35, 4.2) in red, left
```

>[!example]- Example: Phase-Vortex Singularity with Existing Partial Derivatives Yet Discontinuity at the Origin (Optics)
>**Premise:** In singular optics, the normalized intensity profile near an anisotropic optical phase-vortex core centered at the transverse beam origin $(0, 0) \in \mathbb{R}^2$ is modeled by $I : \mathbb{R}^2 \to \mathbb{R}$ with peak scale $I_0 > 0$:
>$$
>\begin{gather}
>I(x^1, x^2) := \begin{cases} I_0 \dfrac{(x^1)^2 (x^2)^2}{(x^1)^4 + (x^2)^4}, & (x^1, x^2) \neq (0, 0), \\[3mm] 0, & (x^1, x^2) = (0, 0). \end{cases} \tag{31}
>\end{gather}
>$$
>1. Compute $\partial_1 I(0, 0)$ and $\partial_2 I(0, 0)$ directly from *Definition: Partial Derivative of a Real-Valued Function*, and compute $\partial_1 I(x^1, x^2)$ and $\partial_2 I(x^1, x^2)$ at every $(x^1, x^2) \neq (0, 0)$ via one-dimensional differentiation, proving that both partial derivatives exist everywhere on $\mathbb{R}^2$.
>2. Prove that $\partial_1 I$ and $\partial_2 I$ are unbounded and discontinuous at $(0, 0)$ by exhibiting sequences converging to $(0, 0)$ along which $|\partial_i I| \to +\infty$.
>3. Prove that $I$ is discontinuous and not differentiable at $(0, 0)$. 
>
>**Solution:**
>**Step 1: Existence of Both Partial Derivatives Everywhere on $\mathbb{R}^2$:**
>Along the two coordinate axes ($x^2 = 0$ and $x^1 = 0$), step 31 evaluates identically to $I(t, 0) = 0$ and $I(0, t) = 0$ for all $t \in \mathbb{R}$. By definition of the partial derivative of a real-valued function*:
>$$
>\begin{gather}
>\partial_1 I(0, 0) = \lim_{t \to 0} \frac{I(t, 0) - I(0, 0)}{t} = \lim_{t \to 0} 0 = 0, \qquad \partial_2 I(0, 0) = \lim_{t \to 0} \frac{I(0, t) - I(0, 0)}{t} = \lim_{t \to 0} 0 = 0. \tag{32}
>\end{gather}
>$$
>For any $(x^1, x^2) \in \mathbb{R}^2 \setminus \{(0, 0)\}$, the denominator $(x^1)^4 + (x^2)^4$ is strictly positive on the open punctured plane, so each single-variable slice $t \mapsto I(t, x^2)$ and $t \mapsto I(x^1, t)$ is a rational function with non-vanishing denominator near $t = x^1$ and $t = x^2$, respectively.Applying the [[Chapter 2 - The Basic Rules of Differentiation|quotient rule]] gives for all $(x^1, x^2) \neq (0, 0)$:
>$$
>\begin{align}
>\partial_1 I(x^1, x^2) &= I_0 \frac{2x^1 (x^2)^2 \bigl((x^1)^4 + (x^2)^4\bigr) - (x^1)^2 (x^2)^2 \bigl(4(x^1)^3\bigr)}{\bigl((x^1)^4 + (x^2)^4\bigr)^2} = I_0 \frac{2 x^1 (x^2)^2 \bigl((x^2)^4 - (x^1)^4\bigr)}{\bigl((x^1)^4 + (x^2)^4\bigr)^2}, \nonumber \\[2mm]
>\partial_2 I(x^1, x^2) &= I_0 \frac{2 (x^1)^2 x^2 \bigl((x^1)^4 - (x^2)^4\bigr)}{\bigl((x^1)^4 + (x^2)^4\bigr)^2}. \tag{33}
>\end{align}
>$$
>Steps 32 and 33 confirm that both $\partial_1 I$ and $\partial_2 I$ exist as finite real numbers at every point of $\mathbb{R}^2$.
>
>**Step 2: Unboundedness and Discontinuity of $\partial_1 I$ and $\partial_2 I$ at $(0, 0)$:**
>Consider the sequence $u_k := (\tfrac{1}{k}, \tfrac{2}{k}) \in \mathbb{R}^2 \setminus \{(0, 0)\}$ ($k \in \mathbb{N}$), which converges to $(0, 0)$ since $d(u_k, (0, 0)) = \frac{\sqrt{5}}{k} \to 0$. Substituting $u_k$ into step 33 yields:
>$$
>\begin{gather}
>\partial_1 I(u_k) = I_0 \frac{2(\tfrac{1}{k})(\tfrac{4}{k^2})(\tfrac{16}{k^4} - \tfrac{1}{k^4})}{(\tfrac{1}{k^4} + \tfrac{16}{k^4})^2} = I_0 \frac{120 k^{-7}}{289 k^{-8}} = \frac{120 I_0}{289}\,k \xrightarrow{k \to \infty} +\infty. \tag{34}
>\end{gather}
>$$
>By symmetry, along $v_k := (\tfrac{2}{k}, \tfrac{1}{k}) \to (0, 0)$, $\partial_2 I(v_k) = \frac{120 I_0}{289}\,k \to +\infty$. Because neither $\partial_1 I$ nor $\partial_2 I$ is ultimately bounded near $(0, 0)$ (step 34), neither has a finite limit at $(0, 0)$, proving discontinuity of both partial derivatives at $(0, 0)$.
>
>**Step 3: Discontinuity and Non-Differentiability of $I$ at $(0, 0)$:**
>Along the diagonal sequence $z_k := (\tfrac{1}{k}, \tfrac{1}{k}) \in \mathbb{R}^2 \setminus \{(0, 0)\}$, one has $\lim_{k \to \infty} z_k = (0, 0)$, yet step 31 produces:
>$$
>\begin{gather}
>I(z_k) = I_0 \frac{k^{-4}}{k^{-4} + k^{-4}} = \frac{I_0}{2} \xrightarrow{k \to \infty} \frac{I_0}{2} \neq 0 = I(0, 0). \tag{35}
>\end{gather}
>$$
>Step 35 proves that $I$ is discontinuous at $(0, 0)$. Applying the contrapositive of the preservation of continuity under differentiability of a multivariate mapping establishes that $I$ is not differentiable at $(0, 0)$, notwithstanding the existence of both partial derivatives everywhere on $\mathbb{R}^2$.
