---
dg-publish: true
---
# The Inverse Function Theorem and Local Coordinate Systems
In [[Chapter 5 - The Implicit Function Theorem]], a nonlinear system $F(x, y) = 0$ is resolved locally for the dependent variables $y$ as a smooth function of $x$ whenever the partial Jacobi matrix $F'_y(x_0, y_0)$ is invertible. Specializing this principle to the explicit equation $f(x) - y = 0$ turns local implicit solvability into local invertibility of a mapping $f : G \subseteq \mathbb{R}^m \to \mathbb{R}^m$, revealing when nonlinear transformations act locally as genuine smooth changes of coordinates and when an incomplete list of scalar functions can be completed into a curvilinear coordinate system.

### $C^p$-Diffeomorphisms and Homeomorphisms
Before establishing sufficient conditions for local invertibility, it is essential to distinguish mappings whose inverse is merely continuous from mappings whose inverse preserves the full $C^p$ differential structure of [[Chapter 4 - The Basic Facts of Differential Calculus of Real-Valued Functions of Several Variables]].

$$
\begin{align}
& \textbf{Definition: } C^p\textbf{-Diffeomorphism and Homeomorphism} \\[5mm]
& \quad \text{Let } m \in \mathbb{N}, \text{ let } U, V \subseteq \mathbb{R}^m \text{ be open subsets of } \mathbb{R}^m, \text{ and let } p \in \mathbb{N}_0 \cup \{\infty\} \text{ be a smoothness order} \\[2mm]
& \quad \text{(} p = 0, 1, 2, \dots \text{ or } p = \infty\text{, where } C^0 \text{ denotes continuous mappings).} \\[3.5mm]
& \qquad \text{1. } C^p\text{-\textit{Diffeomorphism:}} \quad \text{A mapping } f : U \to V \text{ is called a } C^p\text{-\textit{diffeomorphism}} \text{ (or a \textit{diffeomorphism}} \\[2mm]
& \qquad \quad \text{\textit{of smoothness order} } p\text{) if it satisfies all three of the following conditions:} \\[3.5mm]
& \qquad \qquad \text{(a) } f \in C^p(U, \mathbb{R}^m) \text{ with } f(U) \subseteq V; \\[2mm]
& \qquad \qquad \text{(b) } f : U \to V \text{ is a bijection (both injective and surjective onto } V\text{);} \\[2mm]
& \qquad \qquad \text{(c) } \text{the inverse mapping } f^{-1} : V \to U \text{ satisfies } f^{-1} \in C^p(V, \mathbb{R}^m). \\[3.5mm]
& \qquad \text{2. \textit{Homeomorphism and Smooth Diffeomorphism:}} \quad \text{A } C^0\text{-diffeomorphism } f : U \to V \text{ is called} \\[2mm]
& \qquad \quad \text{a \textit{homeomorphism}} \text{ between } U \text{ and } V. \text{ Whenever } p \ge 1 \text{ (} p \in \mathbb{N} \text{ or } p = \infty\text{), } f \text{ is called} \\[2mm]
& \qquad \quad \text{a \textit{smooth diffeomorphism}} \text{ (of class } C^p\text{).}
\end{align}
$$

>[!danger]+ Intuition: Reversible Smooth Deformations Without Tearing or Folding
>A homeomorphism $f : U \to V$ bends and stretches an open region $U \subseteq \mathbb{R}^m$ continuously without tearing or gluing distinct points together, ensuring that nearby points correspond to nearby points in both directions. Requiring $f$ to be a smooth $C^p$-diffeomorphism ($p \ge 1$) imposes the stricter geometric requirement that no infinitesimal creases, cusps, or infinite-compression folds appear in either direction: every smooth curve in $U$ maps to a smooth curve in $V$ with matching tangent structure, and every smooth curve in $V$ pulls back smoothly to $U$.

>[!info]+ Remark: Homeomorphisms Versus $C^p$-Diffeomorphisms
>By *Theorem: Derivative of an Inverse Mapping Between Euclidean Spaces* in [[Chapter 3 - The Basic Laws of Differentiation]], every $C^p$-diffeomorphism $f : U \to V$ of smoothness order $p \ge 1$ automatically has an invertible differential at every point $x \in U$: $\det J_f(x) \neq 0$ everywhere on $U$, and $J_{f^{-1}}(f(x)) = [J_f(x)]^{-1}$. Smoothness of $f$ together with bijectivity is nevertheless insufficient to guarantee smoothness of $f^{-1}$. The scalar cubic mapping $f : \mathbb{R} \to \mathbb{R}$ defined by $f(t) := t^3$ belongs to $C^\infty(\mathbb{R}, \mathbb{R})$ and is a global bijection whose inverse $f^{-1}(s) = s^{1/3}$ is continuous, making $f$ a $C^0$-homeomorphism; yet $f'(0) = 0$ prevents $f^{-1}$ from being differentiable at $s = 0$, so $f$ fails to be a $C^1$-diffeomorphism on any neighborhood of $0$.

### The Inverse Function Theorem in $\mathbb{R}^m$
Viewing the relation $y = f(x)$ as the implicit equation $F(x, y) := f(x) - y = 0$ on $G \times \mathbb{R}^m$ identifies the partial Jacobi matrix $F'_x(x_0, y_0)$ with $J_f(x_0)$. Whenever $\det J_f(x_0) \neq 0$, *Theorem: The Implicit Function Theorem* in [[Chapter 5 - The Implicit Function Theorem]] produces a local inverse $g(y)$ on an open neighborhood $V(y_0)$, and applying the resulting interiority property to $g$ itself establishes that $U(x_0) := g(V(y_0))$ is open in $\mathbb{R}^m$, promoting invertible tangent linearization at a single point to a local $C^p$-diffeomorphism.

$$
\begin{align}
& \textbf{Theorem: The Inverse Function Theorem in } \mathbb{R}^m \\[5mm]
& \quad \text{Let } m \in \mathbb{N}, \text{ let } p \in \mathbb{N} \cup \{\infty\} \text{ with } p \ge 1, \text{ let } G \subseteq \mathbb{R}^m \text{ be an open set (in particular, a domain in } \mathbb{R}^m\text{),} \\[2mm]
& \quad \text{and let } f : G \to \mathbb{R}^m \text{ be a mapping satisfying:} \\[3.5mm]
& \qquad \text{1. } f \in C^p(G, \mathbb{R}^m); \\[2mm]
& \qquad \text{2. } y_0 := f(x_0) \text{ at a point } x_0 \in G; \\[2mm]
& \qquad \text{3. the differential } df(x_0) : T_{x_0}\mathbb{R}^m \to T_{y_0}\mathbb{R}^m \text{ is invertible (equivalently, } \det J_f(x_0) = \det f'(x_0) \neq 0\text{).} \\[3.5mm]
& \quad \text{Then there exist an open neighborhood } U(x_0) \subseteq G \text{ of } x_0 \text{ (which may be chosen connected) and an open} \\[2mm]
& \quad \text{neighborhood } V(y_0) \subseteq \mathbb{R}^m \text{ of } y_0 \text{ such that:} \\[3.5mm]
& \qquad \text{(a) the restriction } f|_{U(x_0)} : U(x_0) \to V(y_0) \text{ is a } C^p\text{-diffeomorphism;} \\[2mm]
& \qquad \text{(b) for every } x \in U(x_0) \text{ and } y = f(x) \in V(y_0), \text{ } df(x) \text{ is invertible (} \det J_f(x) \neq 0\text{) and} \\[3.5mm]
& \qquad \qquad d(f^{-1})(y) = [df(x)]^{-1}, \qquad (f^{-1})'(y) = J_{f^{-1}}(y) = \bigl[J_f(x)\bigr]^{-1} = \bigl[J_f\bigl(f^{-1}(y)\bigr)\bigr]^{-1} \in \mathbb{R}^{m, m}.
\end{align}
$$
(see [[Proof of the Inverse Function Theorem in R^m]])

##### Local Diffeomorphism Versus Global Fold in $\mathbb{R}^2$
```easy-tikz
title $\text{Inverse Function Theorem: Local } C^p\text{-Diffeomorphism vs. Global Fold}$
xlabel $x^1 / y^1$
ylabel $x^2 / y^2$
show x from 0.0 to 12.0 and y from 0.0 to 8.0
axes on the edges
size 12 x 8
draw a circle at (2.4, 5.2) with radius 1.45, in teal, thick
draw a point at (2.4, 5.2) with label $x_0 \in U(x_0)$, in teal
draw a point at (1.5, 6.85) with label $\det J_f(x_0) \neq 0$, in teal
draw a circle at (2.4, 1.8) with radius 1.05, in orange, thick
draw a point at (2.4, 1.8) with label $x_1 \in U(x_1)$, in orange
draw a circle at (9.4, 4.6) with radius 1.65, in green, thick
draw a point at (9.4, 4.6) with label $y_0 = f(x_0) = f(x_1) \in V(y_0)$, in green
draw an arrow from (4.05, 5.45) to (7.55, 5.05), in teal, very thick
draw a point at (5.8, 5.65) with label $f|_{U(x_0)} : U(x_0) \to V(y_0)$, in teal
draw an arrow from (7.55, 4.35) to (4.05, 4.75), in purple, very thick
draw a point at (5.8, 4.15) with label $(f|_{U(x_0)})^{-1} \in C^p$, in purple
draw an arrow from (3.55, 2.05) to (7.75, 4.05), in orange, very thick
draw a point at (5.9, 2.65) with label $\text{Global non-injectivity (second sheet)}$, in orange
draw a line from (7.6, 1.1) to (11.2, 2.2), in red, dashed
draw a point at (9.4, 1.15) with label $\text{Fold locus } \det J_f = 0 \text{ (IFT fails)}$, in red
```

>[!danger]+ Intuition: Local Invertibility from Invertible Tangent Linearization
>Near $x_0 \in G$, the Taylor approximation $f(x_0 + h) = f(x_0) + df(x_0)h + o(\|h\|_2)$ from [[Chapter 2 - The Differential of a Function of Several Variables]] asserts that $f$ behaves infinitesimally like the affine map $h \mapsto y_0 + df(x_0)h$. When $df(x_0)$ is invertible, that linear approximation maps small spheres around $0$ bijectively onto nondegenerate ellipsoids around $0$. Because $f$ is $C^p$ ($p \ge 1$), continuity of $J_f$ preserves invertibility throughout a neighborhood $U(x_0)$, preventing the $o(\|h\|_2)$ remainder from folding the image onto itself locally and guaranteeing that every nearby target $y \in V(y_0)$ has a unique nearby preimage $x = f^{-1}(y) \in U(x_0)$.

>[!warning]+ Warning: Local Invertibility Does Not Imply Global Injectivity
>The condition $\det J_f(x) \neq 0$ throughout a domain $G \subseteq \mathbb{R}^m$ guarantees that $f$ is a *local* $C^p$-diffeomorphism around every point of $G$, not that $f$ is globally injective on $G$. Consider the planar exponential mapping $f : \mathbb{R}^2 \to \mathbb{R}^2 \setminus \{(0, 0)\}$ defined by:
>$$
>\begin{gather}
>f(x^1, x^2) := \bigl(e^{x^1}\cos x^2,\;\; e^{x^1}\sin x^2\bigr), \qquad \det J_f(x^1, x^2) = \det \begin{pmatrix} e^{x^1}\cos x^2 & -e^{x^1}\sin x^2 \\ e^{x^1}\sin x^2 & e^{x^1}\cos x^2 \end{pmatrix} = e^{2x^1} > 0. \tag{1}
>\end{gather}
>$$
>Although the Jacobian determinant in step 1 is strictly positive at every point of $\mathbb{R}^2$, $2\pi$-periodicity in $x^2$ gives $f(x^1, x^2 + 2\pi k) = f(x^1, x^2)$ for every $k \in \mathbb{Z}$, wrapping $\mathbb{R}^2$ infinitely many times around the punctured plane. Global injectivity requires additional global structure beyond nonvanishing local Jacobians.

>[!example]- Example: Inverse Kinematics and Joint-Space Diffeomorphism of a Planar Two-Link Manipulator (Robotics)
>**Premise:** Consider a planar two-link revolute robotic manipulator anchored at the origin $(0, 0) \in \mathbb{R}^2$ with rigid link lengths $L_1 = 4\,\mathrm{m}$ and $L_2 = 3\,\mathrm{m}$, shoulder joint angle $\theta^1 \in \mathbb{R}$, and relative elbow joint angle $\theta^2 \in \mathbb{R}$ (in $\mathrm{rad}$). The forward kinematics mapping $f : \mathbb{R}^2 \to \mathbb{R}^2$ maps joint coordinates $\theta = (\theta^1, \theta^2)$ to Cartesian end-effector coordinates $x = (x^1, x^2)$ (in $\mathrm{m}$) via:
>$$
>\begin{gather}
>f(\theta^1, \theta^2) := \bigl(4\cos\theta^1 + 3\cos(\theta^1 + \theta^2),\;\; 4\sin\theta^1 + 3\sin(\theta^1 + \theta^2)\bigr). \tag{2}
>\end{gather}
>$$
>1. Compute the Jacobi matrix $J_f(\theta^1, \theta^2)$ and its determinant $\det J_f(\theta^1, \theta^2)$, and identify the locus of singular configurations where *Theorem: The Inverse Function Theorem in $\mathbb{R}^m$* fails.
>2. Evaluate step 2 at both the elbow-down configuration $\theta_+ := (0, \frac{\pi}{2})$ and the elbow-up configuration $\theta_- := (2\phi_0, -\frac{\pi}{2})$, where $\phi_0 := \arctan\frac{3}{4} \in (0, \frac{\pi}{2})$. Verify that both configurations reach the exact target $x_0 = (4, 3)\,\mathrm{m}$, certify local $C^\infty$-diffeomorphic invertibility around each configuration via *Theorem: The Inverse Function Theorem in $\mathbb{R}^m$*, compute both inverse Jacobi matrices $J_{(f|_{U_\pm})^{-1}}(4, 3)$, and determine the joint-velocity commands $\dot{\theta}_\pm = J_{(f|_{U_\pm})^{-1}}(4, 3) v$ required for an upward end-effector velocity $v = (0, 0.4)\,\mathrm{m\cdot s^{-1}}$.
>3. Prove that on the open strip $\Omega := \mathbb{R} \times (0, \pi)$, $\det J_f(\theta) > 0$ holds at every point so $f$ is a local $C^\infty$-diffeomorphism everywhere on $\Omega$, yet $f|_\Omega$ fails to be globally injective, whereas restricting to $U_0 := (-\frac{\pi}{2}, \frac{\pi}{2}) \times (0, \pi)$ recovers global injectivity onto an open workspace domain.
>
>**Solution:**
>**Step 1: Forward Kinematics Jacobian and Singular Reach Boundaries:**
>Because $f$ in step 2 is built from smooth trigonometric functions on $\mathbb{R}^2$, $f \in C^\infty(\mathbb{R}^2, \mathbb{R}^2)$. Differentiating partially gives:
>$$
>\begin{gather}
>J_f(\theta^1, \theta^2) = \begin{pmatrix} -4\sin\theta^1 - 3\sin(\theta^1 + \theta^2) & -3\sin(\theta^1 + \theta^2) \\ 4\cos\theta^1 + 3\cos(\theta^1 + \theta^2) & 3\cos(\theta^1 + \theta^2) \end{pmatrix}, \tag{3}
>\end{gather}
>$$
>whose determinant simplifies via the sine subtraction identity $\sin(\theta^1 + \theta^2)\cos\theta^1 - \cos(\theta^1 + \theta^2)\sin\theta^1 = \sin\theta^2$ to:
>$$
>\begin{gather}
>\det J_f(\theta^1, \theta^2) = 12\bigl(\sin(\theta^1 + \theta^2)\cos\theta^1 - \cos(\theta^1 + \theta^2)\sin\theta^1\bigr) = 12\sin\theta^2. \tag{4}
>\end{gather}
>$$
>From step 4, $\det J_f(\theta^1, \theta^2) = 0$ precisely when $\theta^2 = k\pi$ ($k \in \mathbb{Z}$), corresponding geometrically to full radial extension ($\theta^2 = 0 \pmod{2\pi}$, $\|x\|_2 = L_1 + L_2 = 7\,\mathrm{m}$) and full retraction ($\theta^2 = \pi \pmod{2\pi}$, $\|x\|_2 = L_1 - L_2 = 1\,\mathrm{m}$). At those collinear fold boundaries, $J_f$ drops rank from $2$ to $1$ and *Theorem: The Inverse Function Theorem in $\mathbb{R}^m$* does not apply.
>
>**Step 2: Local $C^\infty$-Diffeomorphisms and Inverse Jacobians at $x_0 = (4, 3)$:**
>At $\theta_+ = (0, \frac{\pi}{2})$, step 2 gives $f(0, \frac{\pi}{2}) = (4\cos 0 + 3\cos\frac{\pi}{2},\; 4\sin 0 + 3\sin\frac{\pi}{2}) = (4, 3)$. At $\theta_- = (2\phi_0, -\frac{\pi}{2})$ with $\cos\phi_0 = \frac{4}{5}$ and $\sin\phi_0 = \frac{3}{5}$, double-angle identities yield $\cos(2\phi_0) = \frac{16 - 9}{25} = \frac{7}{25}$, $\sin(2\phi_0) = \frac{24}{25}$, $\cos(2\phi_0 - \frac{\pi}{2}) = \sin(2\phi_0) = \frac{24}{25}$, and $\sin(2\phi_0 - \frac{\pi}{2}) = -\cos(2\phi_0) = -\frac{7}{25}$. Evaluating step 2 at $\theta_-$ gives:
>$$
>\begin{gather}
>f(\theta_-) = \left(4\cdot\frac{7}{25} + 3\cdot\frac{24}{25},\;\; 4\cdot\frac{24}{25} - 3\cdot\frac{7}{25}\right) = \left(\frac{100}{25},\; \frac{75}{25}\right) = (4, 3). \tag{5}
>\end{gather}
>$$
>Evaluating step 3 and step 4 at $\theta_+$ and $\theta_-$ produces:
>$$
>\begin{gather}
>J_f(\theta_+) = \begin{pmatrix} -3 & -3 \\ 4 & 0 \end{pmatrix}, \quad \det J_f(\theta_+) = 12 > 0, \qquad J_f(\theta_-) = \begin{pmatrix} -3 & \frac{21}{25} \\[1mm] 4 & \frac{72}{25} \end{pmatrix}, \quad \det J_f(\theta_-) = -12 < 0. \tag{6}
>\end{gather}
>$$
>Because both determinants in step 6 are nonzero, *Theorem: The Inverse Function Theorem in $\mathbb{R}^m$* provides open neighborhoods $U_+$ of $\theta_+$ and $U_-$ of $\theta_-$ and open neighborhoods $V_+, V_-$ of $(4, 3)$ on which $f|_{U_\pm} : U_\pm \to V_\pm$ are $C^\infty$-diffeomorphisms with opposite orientation signs and inverse Jacobi matrices:
>$$
>\begin{gather}
>J_{(f|_{U_+})^{-1}}(4, 3) = \bigl[J_f(\theta_+)\bigr]^{-1} = \begin{pmatrix} 0 & \frac{1}{4} \\[1mm] -\frac{1}{3} & -\frac{1}{4} \end{pmatrix}, \qquad J_{(f|_{U_-})^{-1}}(4, 3) = \bigl[J_f(\theta_-)\bigr]^{-1} = \begin{pmatrix} -\frac{6}{25} & \frac{7}{100} \\[1mm] \frac{1}{3} & \frac{1}{4} \end{pmatrix}. \tag{7}
>\end{gather}
>$$
>Multiplying step 7 by $v = (0, 0.4)^{\mathrm{t}}\,\mathrm{m\cdot s^{-1}}$ yields the instantaneous joint-velocity commands $\dot{\theta}_+ = (0.100, -0.100)^{\mathrm{t}}\,\mathrm{rad\cdot s^{-1}}$ (elbow-down opening) and $\dot{\theta}_- = (0.028, 0.100)^{\mathrm{t}}\,\mathrm{rad\cdot s^{-1}}$ (elbow-up closing).
>
>**Step 3: Everywhere Local Invertibility Without Global Injectivity on $\Omega$:**
>On the open strip $\Omega = \mathbb{R} \times (0, \pi)$, $\sin\theta^2 > 0$ everywhere, so step 4 guarantees $\det J_f(\theta) = 12\sin\theta^2 > 0$ at every point of $\Omega$. By *Theorem: The Inverse Function Theorem in $\mathbb{R}^m$*, $f$ is a local $C^\infty$-diffeomorphism around every $\theta \in \Omega$ (and $f(\Omega)$ is open in $\mathbb{R}^2$). Nevertheless, $2\pi$-periodicity in $\theta^1$ gives $f(0, \frac{\pi}{2}) = f(2\pi, \frac{\pi}{2}) = (4, 3)$ with $(0, \frac{\pi}{2}) \neq (2\pi, \frac{\pi}{2})$ in $\Omega$, demonstrating that everywhere-nonzero Jacobian determinant does not ensure global injectivity. Moreover, on the full domain $\mathbb{R} \times (-\pi, \pi)$, step 5 shows that even points separated by the fold line $\theta^2 = 0$ map to $(4, 3)$. Restricting further to $U_0 = (-\frac{\pi}{2}, \frac{\pi}{2}) \times (0, \pi)$ keeps $\|x\|_2^2 = 25 + 24\cos\theta^2$ strictly decreasing in $\theta^2 \in (0, \pi)$ (uniquely recovering $\theta^2$) and limits the polar angle $\arg(x^1 + i x^2) = \theta^1 + \arctan\bigl(\frac{3\sin\theta^2}{4 + 3\cos\theta^2}\bigr)$ without $2\pi$-wraparound, making $f|_{U_0}$ a global $C^\infty$-diffeomorphism onto the open image $f(U_0)$.

### Local Coordinate Completion and Curvilinear Coordinates
When $k < m$ smooth scalar functions $f^1, \dots, f^k \in C^p(U, \mathbb{R})$ have linearly independent differentials $df^1(x_0), \dots, df^k(x_0)$ at $x_0$, the $k$-by-$m$ Jacobi matrix $J_f(x_0)$ contains an invertible $k$-by-$k$ submatrix. Retaining the remaining $m - k$ Cartesian coordinates completes $(f^1, \dots, f^k)$ to a genuine local $C^p$-diffeomorphism on a neighborhood of $x_0$, straightening the joint level set $\{f^1 = c_1, \dots, f^k = c_k\}$ into coordinate planes.

$$
\begin{align}
& \textbf{Lemma: Local Coordinate Completion of Full-Rank Smooth Systems} \\[5mm]
& \quad \text{Let } m, k \in \mathbb{N} \text{ with } 1 \le k < m, \text{ let } p \in \mathbb{N} \cup \{\infty\} \text{ with } p \ge 1, \text{ let } U \subseteq \mathbb{R}^m \text{ be an open neighborhood} \\[2mm]
& \quad \text{of } x_0 \in \mathbb{R}^m, \text{ and let } f = (f^1, \dots, f^k) \in C^p(U, \mathbb{R}^k) \text{ be a mapping whose Jacobi matrix } J_f(x_0) \in \mathbb{R}^{k, m} \\[2mm]
& \quad \text{has full row rank } k \text{ at } x_0 \text{ (equivalently, } df^1(x_0), \dots, df^k(x_0) \text{ are linearly independent in } (T_{x_0}\mathbb{R}^m)'\text{).} \\[3.5mm]
& \quad \text{Then there exist } m - k \text{ coordinate indices } 1 \le j_1 < j_2 < \cdots < j_{m-k} \le m \text{ and an open neighborhood } W \subseteq U \\[2mm]
& \quad \text{of } x_0 \text{ such that the completed mapping } \Phi : W \to \Phi(W) \subseteq \mathbb{R}^m \text{ defined by} \\[3.5mm]
& \qquad \qquad \Phi(x) := \bigl(f^1(x), \dots, f^k(x),\, x^{j_1}, \dots, x^{j_{m-k}}\bigr) \qquad (x \in W) \\[3.5mm]
& \quad \text{is a } C^p\text{-diffeomorphism onto an open neighborhood } \Phi(W) \text{ of } \Phi(x_0) \text{ in } \mathbb{R}^m \text{ (satisfying } \det J_\Phi(x) \neq 0 \text{ on } W\text{).} \\[2mm]
& \quad \text{In particular, when the leading } k\text{-by-}k \text{ minor of } J_f(x_0) \text{ is nonzero, one may take } (j_1, \dots, j_{m-k}) = (k+1, \dots, m).
\end{align}
$$
(see [[Proof of Local Coordinate Completion of Full-Rank Smooth Systems]])

>[!info]+ Remark: Polar, Spherical, Hyperspherical Coordinates, and Local Level-Curve Rectification
>Local coordinate completion unifies classical curvilinear coordinate systems and level-set flattening:
>1. **Curvilinear coordinate charts:** On $\mathbb{R}^2 \setminus \{(0, 0)\}$, polar coordinates $(r, \varphi)$ satisfy $x^1 = r\cos\varphi$, $x^2 = r\sin\varphi$ with Jacobian determinant $r > 0$, providing local $C^\infty$-diffeomorphisms on every open sector of angular width under $2\pi$. In $\mathbb{R}^3$, spherical coordinates $(r, \theta, \varphi)$ satisfy $x^1 = r\sin\theta\cos\varphi$, $x^2 = r\sin\theta\sin\varphi$, $x^3 = r\cos\theta$ with Jacobian determinant $r^2\sin\theta \neq 0$ off the polar axis; inductively in $\mathbb{R}^m$, hyperspherical coordinates $(r, \theta_1, \dots, \theta_{m-2}, \varphi)$ have Jacobian determinant $r^{m-1}\sin^{m-2}\theta_1 \cdots \sin\theta_{m-2} \neq 0$ on $(0, \infty) \times (0, \pi)^{m-2} \times (-\pi, \pi)$.
>2. **Level-curve and level-surface rectification:** Whenever a scalar function $\phi \in C^p(U, \mathbb{R})$ satisfies $\nabla\phi(x_0) \neq 0$ ($k = 1$), *Lemma: Local Coordinate Completion of Full-Rank Smooth Systems* adjoins $m - 1$ Cartesian coordinates $x^{j_1}, \dots, x^{j_{m-1}}$ to form a $C^p$-diffeomorphism $\Phi(x) = (\phi(x), x^{j_1}, \dots, x^{j_{m-1}})$ sending the curved level set $\{\phi = c\}$ locally onto the flat coordinate hyperplane $\{u^1 = c\}$.

---
# Constant-Rank Mappings and Canonical Rectification
When a mapping $f : U \subseteq \mathbb{R}^m \to \mathbb{R}^n$ connects spaces of unequal dimensions or fails to achieve full rank, the Inverse Function Theorem cannot apply directly. Yet the linear algebraic notion of rank extends pointwise to $f$ via its differential $df(x)$ in [[Chapter 2 - The Differential of a Function of Several Variables]], governing both local openness and whether $f$ can be straightened simultaneously in domain and codomain coordinates.

### Rank of a Differentiable Mapping and Lower Semicontinuity
For any differentiable mapping between Euclidean spaces, the rank of the linear operator $df(x)$ coincides with the matrix rank of the Jacobi matrix $J_f(x)$ and detects whether $f$ compresses dimensions or achieves maximal rank locally.

$$
\begin{align}
& \textbf{Definition: Rank of a Differentiable Mapping at a Point} \\[5mm]
& \quad \text{Let } m, n \in \mathbb{N}, \text{ let } E \subseteq \mathbb{R}^m \text{ be a subset, let } x \in \operatorname{int}(E) \text{ be an interior point of } E, \text{ and let } f : E \to \mathbb{R}^n \\[2mm]
& \quad \text{be differentiable at } x \text{ with differential } df(x) \in \mathcal{L}(T_x\mathbb{R}^m, T_{f(x)}\mathbb{R}^n) \text{ and Jacobi matrix } J_f(x) \in \mathbb{R}^{n, m}. \\[3.5mm]
& \quad \text{The \textit{rank} of the mapping } f \text{ at } x, \text{ denoted } \operatorname{rank} f(x) \text{ (or } \operatorname{rk} df(x)\text{), is the rank of the linear map } df(x) \\[2mm]
& \quad \text{—equivalently, the dimension of its range in } T_{f(x)}\mathbb{R}^n \text{ and the matrix rank of } J_f(x)\text{:} \\[3.5mm]
& \qquad \qquad \operatorname{rank} f(x) := \operatorname{rank} df(x) = \dim \operatorname{range} df(x) = \operatorname{rank} J_f(x) \in \{0, 1, \dots, \min\{m, n\}\}. \\[3.5mm]
& \quad \text{A point } x \text{ is a \textit{regular point}} \text{ of } f \text{ if } \operatorname{rank} f(x) = \min\{m, n\}, \text{ and a \textit{critical (singular) point}} \text{ if} \\[2mm]
& \quad \operatorname{rank} f(x) < \min\{m, n\} \text{ (matching Chapter 4). In particular, } f \text{ is called an \textit{immersion at} } x \text{ if } \operatorname{rank} f(x) = m \\[2mm]
& \quad \text{(requiring } m \le n\text{) and a \textit{submersion at} } x \text{ if } \operatorname{rank} f(x) = n \text{ (requiring } m \ge n\text{).}
\end{align}
$$

Because matrix rank $k_0 \ge 1$ is witnessed by at least one nonzero $k_0$-by-$k_0$ minor determinant, continuity of the first partial derivatives at $x_0$ preserves that nonzero minor on a whole open neighborhood of $x_0$. Consequently, the rank of a smooth mapping cannot drop near $x_0$, even though it can jump upward at points arbitrarily close to $x_0$.

$$
\begin{align}
& \textbf{Proposition: Lower Semicontinuity of the Rank of a Smooth Mapping} \\[5mm]
& \quad \text{Let } m, n \in \mathbb{N}, \text{ let } G \subseteq \mathbb{R}^m \text{ be an open set, let } x_0 \in G, \text{ and let } f : G \to \mathbb{R}^n \text{ be differentiable on } G \\[2mm]
& \quad \text{with all first partial derivatives } \partial_i f^j \text{ continuous at } x_0 \text{ (in particular, } f \in C^p(G, \mathbb{R}^n) \text{ for any } p \ge 1\text{).} \\[2mm]
& \quad \text{Set } k_0 := \operatorname{rank} f(x_0) \in \{0, 1, \dots, \min\{m, n\}\}. \text{ Then:} \\[3.5mm]
& \qquad \text{1. \textit{Local Rank Non-Decrease:}} \quad \text{There exists an open neighborhood } U \subseteq G \text{ of } x_0 \text{ such that} \\[3.5mm]
& \qquad \qquad \operatorname{rank} f(x) \ge \operatorname{rank} f(x_0) = k_0 \qquad \text{for all } x \in U. \\[3.5mm]
& \qquad \quad \text{Consequently, for every } C^1\text{-mapping } f \in C^1(G, \mathbb{R}^n) \text{ and every } r \in \mathbb{N}_0, \text{ the superlevel set} \\[2mm]
& \qquad \quad \{x \in G \mid \operatorname{rank} f(x) \ge r\} \text{ is open in } \mathbb{R}^m. \\[3.5mm]
& \qquad \text{2. \textit{Openness of Maximal-Rank Locus:}} \quad \text{If } \operatorname{rank} f(x_0) = \min\{m, n\}, \text{ then } \operatorname{rank} f(x) = \min\{m, n\} \\[2mm]
& \qquad \quad \text{identically on an open neighborhood } U \subseteq G \text{ of } x_0. \\[3.5mm]
& \qquad \text{3. \textit{Failure of Upper Semicontinuity:}} \quad \text{Rank may strictly increase in arbitrarily small neighborhoods} \\[2mm]
& \qquad \quad \text{of } x_0 \text{ (for instance, } f : \mathbb{R} \to \mathbb{R} \text{ given by } f(x) := x^2 \text{ has } \operatorname{rank} f(0) = 0 \text{ and } \operatorname{rank} f(x) = 1 \text{ for all } x \neq 0\text{).}
\end{align}
$$
(see [[Proof of Lower Semicontinuity of the Rank of a Smooth Mapping]])

>[!warning]+ Warning: Rank Cannot Drop Locally Near Regular Points, Yet Can Jump Upward
>Lower semicontinuity guarantees an asymmetric stability:
>1. **Regular points form an open set:** Whenever $f \in C^1(G, \mathbb{R}^n)$ is a submersion or immersion at $x_0$ ($\operatorname{rank} f(x_0) = \min\{m, n\}$), the rank is pinned at $\min\{m, n\}$ on an entire open neighborhood of $x_0$, so constant-rank hypotheses automatically hold locally around every regular point.
>2. **Critical points need not have locally constant rank:** At any singular point where $\operatorname{rank} f(x_0) < \min\{m, n\}$, the rank can strictly increase in every punctured neighborhood of $x_0$. For instance, $f(x^1, x^2) := \bigl(x^1,\, (x^2)^2\bigr)$ on $\mathbb{R}^2$ has Jacobi matrix $\operatorname{diag}(1, 2 x^2)$, so $\operatorname{rank} f(x^1, 0) = 1$ along the critical axis while $\operatorname{rank} f(x^1, x^2) = 2$ at all points with $x^2 \neq 0$; hence the critical locus $\{x \in G \mid \operatorname{rank} f(x) < \min\{m, n\}\}$ is closed in $G$ rather than open.

### The Constant Rank Theorem and Openness of Submersions
Whenever a $C^p$ mapping $f : U \subseteq \mathbb{R}^m \to \mathbb{R}^n$ maintains constant rank $k$ throughout an open neighborhood of $x_0$, *Lemma: Local Coordinate Completion of Full-Rank Smooth Systems* rectifies the domain coordinates around $x_0$, after which the constant-rank constraint forces the remaining $n - k$ components of $f$ to depend solely on the first $k$ rectified coordinates, enabling a second diffeomorphism in the codomain that flattens $f$ into a canonical linear projection.

$$
\begin{align}
& \textbf{Theorem: The Constant Rank Theorem} \\[5mm]
& \quad \text{Let } m, n \in \mathbb{N}, \text{ let } p \in \mathbb{N} \cup \{\infty\} \text{ with } p \ge 1, \text{ let } U \subseteq \mathbb{R}^m \text{ be an open neighborhood of } x_0 \in \mathbb{R}^m, \\[2mm]
& \quad \text{and let } f : U \to \mathbb{R}^n \text{ satisfy } f \in C^p(U, \mathbb{R}^n). \text{ Assume that } f \text{ has constant rank } k \in \{0, 1, \dots, \min\{m, n\}\} \\[2mm]
& \quad \text{throughout } U\text{:} \\[3.5mm]
& \qquad \qquad \operatorname{rank} f(x) = \operatorname{rank} J_f(x) = k \qquad \text{for every } x \in U. \\[3.5mm]
& \quad \text{Then there exist an open neighborhood } O(x_0) \subseteq U \text{ of } x_0, \text{ an open neighborhood } O(y_0) \subseteq \mathbb{R}^n \text{ of } y_0 := f(x_0) \\[2mm]
& \quad \text{with } f\bigl(O(x_0)\bigr) \subseteq O(y_0), \text{ open neighborhoods } O(u_0) \subseteq \mathbb{R}^m \text{ of } u_0 \text{ and } O(v_0) \subseteq \mathbb{R}^n \text{ of } v_0, \text{ and} \\[2mm]
& \quad C^p\text{-diffeomorphisms } \phi : O(x_0) \to O(u_0) \text{ (} u = \phi(x)\text{, } u_0 := \phi(x_0)\text{) and } \psi : O(y_0) \to O(v_0) \text{ (} v = \psi(y)\text{, } v_0 := \psi(y_0)\text{)} \\[2mm]
& \quad \text{such that the composite mapping } \psi \circ f \circ \phi^{-1} : O(u_0) \to O(v_0) \text{ takes the canonical linear coordinate form:} \\[3.5mm]
& \qquad \qquad (\psi \circ f \circ \phi^{-1})(u^1, \dots, u^m) = (\underbrace{u^1, \dots, u^k}_{k \text{ terms}},\, \underbrace{0, \dots, 0}_{n - k \text{ zeros}}) \qquad \text{for all } u = (u^1, \dots, u^m) \in O(u_0) \\[3.5mm]
& \quad \text{(where the prefix } u^1, \dots, u^k \text{ is absent when } k = 0\text{, and the trailing zeros are absent when } k = n\text{; moreover,} \\[2mm]
& \quad \text{after a constant translation one may take } u_0 = 0 \in \mathbb{R}^m \text{ and } v_0 = 0 \in \mathbb{R}^n\text{).}
\end{align}
$$
(see [[Proof of the Constant Rank Theorem]])

##### Commutative Rectification Square of the Constant Rank Theorem
```easy-tikz
title $\text{Constant Rank Theorem: Commutative } C^p \text{ Rectification Square}$
xlabel $x / u$
ylabel $y / v$
show x from 0.0 to 12.0 and y from 0.0 to 8.0
axes on the edges
size 12 x 8
draw a circle at (2.5, 5.8) with radius 1.25, in teal, thick
draw a point at (2.5, 5.8) with label $x_0 \in O(x_0) \subseteq \mathbb{R}^m$, in teal
draw a circle at (9.5, 5.8) with radius 1.25, in orange, thick
draw a point at (9.5, 5.8) with label $y_0 = f(x_0) \in O(y_0) \subseteq \mathbb{R}^n$, in orange
draw an arrow from (3.95, 5.8) to (8.05, 5.8), in green, very thick
draw a point at (6.0, 6.25) with label $f \in C^p \;\; (\operatorname{rank} f \equiv k)$, in green
draw an arrow from (2.5, 4.35) to (2.5, 2.65), in purple, very thick
draw a point at (1.35, 3.5) with label $\phi \; (C^p\text{-diff.})$, in purple
draw an arrow from (9.5, 4.35) to (9.5, 2.65), in brown, very thick
draw a point at (10.65, 3.5) with label $\psi \; (C^p\text{-diff.})$, in brown
draw a rectangle from (1.2, 0.8) to (3.8, 2.4), in teal, very thick
draw a point at (2.5, 1.6) with label $u_0 \in O(u_0) = B_1 \times B_2$, in teal
draw a rectangle from (8.2, 0.8) to (10.8, 2.4), in orange, very thick
draw a line from (8.3, 1.6) to (10.7, 1.6), in red, very thick
draw a point at (9.5, 1.95) with label $v_0 \in O(v_0) \subseteq \mathbb{R}^n$, in orange
draw a point at (9.5, 1.15) with label $\text{Slice } v^{k+1}=\dots=v^n=0$, in red
draw an arrow from (4.05, 1.6) to (7.95, 1.6), in red, very thick
draw a point at (6.0, 2.05) with label $\psi \circ f \circ \phi^{-1} : (u^1,\dots,u^m) \mapsto (u^1,\dots,u^k, 0,\dots,0)$, in red
```

>[!danger]+ Intuition: Straightening Nonlinear Coordinates to Expose Linear Rank
>Locally near $x_0$, a constant-rank mapping $f$ performs three distinct geometric actions that appear entangled in standard Cartesian coordinates: it collapses $m - k$ redundant input directions, maps $k$ active input directions diffeomorphically onto a curved $k$-dimensional sheet inside $\mathbb{R}^n$, and embeds that sheet cleanly into $n$-dimensional space. The domain diffeomorphism $\phi$ separates the $k$ active coordinates $(u^1, \dots, u^k)$ from the $m - k$ collapsed fibers $(u^{k+1}, \dots, u^m)$ inside a product box $B_1 \times B_2$, while the codomain diffeomorphism $\psi$ unbends the $k$-dimensional image sheet onto the linear subspace $\{v^{k+1} = \dots = v^n = 0\}$. In these adapted charts, $f$ reduces to the elementary projection $(u^1, \dots, u^m) \mapsto (u^1, \dots, u^k, 0, \dots, 0)$.

>[!warning]+ Warning: Failure of Canonical Rectification When Rank Changes at a Point
>The constant-rank assumption on an *open neighborhood* of $x_0$ is indispensable; knowing only $\operatorname{rank} f(x_0) = k$ at the single point $x_0$ does not permit canonical rectification. For instance, the smooth function $f : \mathbb{R} \to \mathbb{R}$ given by $f(x) := x^2$ satisfies $\operatorname{rank} f(0) = 0$ at $x_0 = 0$ and $\operatorname{rank} f(x) = 1$ for every $x \neq 0$. Every canonical rank-$0$ model is locally constant, whereas $f(x) = x^2$ maps every open neighborhood of $0$ onto a half-open interval $[0, \delta)$ rather than a single point $\{0\}$, so no local homeomorphism (and hence no $C^p$-diffeomorphism pair) can conjugate $x^2$ to a constant map near $0$. Even when $f$ is bijective—such as $f(x) := x^3$, which has rank $0$ at $0$ and rank $1$ for $x \neq 0$—every rank-$1$ linear model has nonzero derivative at $0$, whereas $(x^3)'(0) = 0$ prevents $f$ from being $C^1$-conjugate to the identity map.

Specializing *Theorem: The Constant Rank Theorem* to a submersion ($k = n \le m$, guaranteed locally around any point where $\operatorname{rank} f(x_0) = n$ by *Proposition: Lower Semicontinuity of the Rank of a Smooth Mapping*) eliminates the trailing zero coordinates and shows that smooth submersions map open sets to open sets.

$$
\begin{align}
& \textbf{Corollary: Local Openness of Smooth Submersions} \\[5mm]
& \quad \text{Let } m, n \in \mathbb{N} \text{ with } m \ge n, \text{ let } p \in \mathbb{N} \cup \{\infty\} \text{ with } p \ge 1, \text{ let } U \subseteq \mathbb{R}^m \text{ be an open set,} \\[2mm]
& \quad \text{and let } f \in C^p(U, \mathbb{R}^n). \text{ Then:} \\[3.5mm]
& \qquad \text{1. \textit{Pointwise Submersion Interiority:}} \quad \text{If } \operatorname{rank} f(x_0) = n \text{ at a point } x_0 \in U \text{ (equivalently, } df(x_0) \text{ is surjective),} \\[2mm]
& \qquad \quad \text{then there exists an open neighborhood } W \subseteq U \text{ of } x_0 \text{ on which } \operatorname{rank} f(x) = n \text{ identically, and for every} \\[2mm]
& \qquad \quad \text{open neighborhood } \Omega \subseteq U \text{ of } x_0, \text{ the point } y_0 := f(x_0) \text{ is an interior point of } f(\Omega)\text{: } y_0 \in \operatorname{int}\bigl(f(\Omega)\bigr) \\[2mm]
& \qquad \quad \text{(in particular, } f(U) \text{ contains an open neighborhood of } y_0 \text{ in } \mathbb{R}^n\text{).} \\[3.5mm]
& \qquad \text{2. \textit{Global Open-Mapping Property:}} \quad \text{If } \operatorname{rank} f(x) = n \text{ at every point } x \in U \text{ (so } f \text{ is a } C^p\text{-submersion} \\[2mm]
& \qquad \quad \text{on } U\text{), then } f \text{ is an open mapping: for every open subset } G \subseteq U, \text{ } f(G) \text{ is open in } \mathbb{R}^n.
\end{align}
$$
(see [[Proof of Local Openness of Smooth Submersions]])

>[!example]- Example: Metabolic Flux Reachability and Submersion Openness in Michaelis–Menten Enzymatic Kinetics (Biochemical Systems Engineering)
>**Premise:** In biochemical systems engineering, two coupled enzyme-catalyzed pathways operate over the open strictly positive substrate concentration domain $U := (0, \infty)^3 \subset \mathbb{R}^3$, where $s^1, s^2$ are primary pathway substrates and $s^3$ is a shared competitive inhibitor (all in $\mathrm{mmol\cdot L^{-1}}$). The steady-state metabolic synthesis flux mapping $F : U \to \mathbb{R}^2$ (in $\mathrm{mmol\cdot L^{-1}\cdot s^{-1}}$) obeys the Michaelis–Menten feedforward law:
>$$
>\begin{gather}
>F(s^1, s^2, s^3) := \bigl(F^1(s),\; F^2(s)\bigr) := \left(\frac{6 s^1}{1 + s^1 + s^3},\;\; \frac{6 s^2}{1 + s^2 + s^3} + \frac{1}{2}\,F^1(s)\right). \tag{8}
>\end{gather}
>$$
>1. Compute the $2$-by-$3$ Jacobi matrix $J_F(s)$ everywhere on $U$, prove that $\operatorname{rank} F(s) = 2$ at every $s \in U$ (making $F$ a $C^\infty$-submersion on $U$), and invoke *Corollary: Local Openness of Smooth Submersions* to conclude that $F(U)$ is open in $\mathbb{R}^2$ and every operating state admits an open neighborhood of reachable target fluxes.
>2. Determine the *exact* global reachable flux image $F(U) \subset \mathbb{R}^2$ and verify directly that $F(U)$ is an open parallelogram in $\mathbb{R}^2$, as well as characterizing the $1$-dimensional constant-flux fiber $\{s \in U \mid F(s) = (2, 3)\}$ passing through the nominal state $s_0 = (1, 1, 1)$.
>3. Construct an explicit Constant-Rank rectification pair $(\phi, \psi)$ around $s_0 = (1, 1, 1)$ via [[Proof of the Constant Rank Theorem]] with $k = n = 2 < m = 3$, and compute the first-order substrate adjustment $\Delta s = (\Delta s^1, \Delta s^2, 0)$ (holding inhibitor $s^3 = 1$ fixed) achieving a desired flux shift $\Delta v = (0.06, -0.03)$, comparing it against the exact nonlinear solution on the rectified slice.
>
>**Solution:**
>**Step 1: Submersion Verification on $U = (0, \infty)^3$:**
>Because $1 + s^1 + s^3 > 1$ and $1 + s^2 + s^3 > 1$ throughout $U = (0, \infty)^3$, $F \in C^\infty(U, \mathbb{R}^2)$ in step 8. Differentiating partially gives:
>$$
>\begin{gather}
>J_F(s) = \begin{pmatrix} \dfrac{6(1 + s^3)}{(1 + s^1 + s^3)^2} & 0 & -\dfrac{6 s^1}{(1 + s^1 + s^3)^2} \\[3mm] \dfrac{3(1 + s^3)}{(1 + s^1 + s^3)^2} & \dfrac{6(1 + s^3)}{(1 + s^2 + s^3)^2} & -\dfrac{6 s^2}{(1 + s^2 + s^3)^2} - \dfrac{3 s^1}{(1 + s^1 + s^3)^2} \end{pmatrix} \in \mathbb{R}^{2, 3}. \tag{9}
>\end{gather}
>$$
>Evaluating the leading $2$-by-$2$ minor of step 9 gives:
>$$
>\begin{gather}
>\det \frac{\partial(F^1, F^2)}{\partial(s^1, s^2)}(s) = \frac{36(1 + s^3)^2}{(1 + s^1 + s^3)^2 (1 + s^2 + s^3)^2} > 0 \qquad \text{for all } s \in U. \tag{10}
>\end{gather}
>$$
>Because step 10 is strictly positive everywhere on $U$, $\operatorname{rank} F(s) = 2$ for every $s \in U$. By *Corollary: Local Openness of Smooth Submersions*, $F$ is an open mapping: $F(G)$ is open in $\mathbb{R}^2$ for every open subset $G \subseteq U$, guaranteeing full two-dimensional local flux controllability around every operating point $s \in U$.
>
>**Step 2: Exact Open Reachable Flux Image $F(U)$ and Constant-Flux Fiber:**
>Fix any target flux vector $v = (v^1, v^2) \in \mathbb{R}^2$, and set $w^2 := v^2 - \frac{1}{2} v^1$. Solving $F(s) = v$ in step 8 with $s^3 > 0$ as a free parameter is algebraically equivalent to:
>$$
>\begin{gather}
>(6 - v^1) s^1 = v^1(1 + s^3), \qquad (6 - w^2) s^2 = w^2(1 + s^3). \tag{11}
>\end{gather}
>$$
>Because $1 + s^3 > 1 > 0$, positive solutions $s^1 > 0$ and $s^2 > 0$ in step 11 exist if and only if $0 < v^1 < 6$ and $0 < w^2 < 6$, yielding the exact global reachable set:
>$$
>\begin{gather}
>F(U) = \left\{(v^1, v^2) \in \mathbb{R}^2 \;\middle|\; 0 < v^1 < 6,\;\; \frac{1}{2} v^1 < v^2 < 6 + \frac{1}{2} v^1\right\}. \tag{12}
>\end{gather}
>$$
>Defined by four strict linear inequalities in step 12, $F(U)$ is an open parallelogram in $\mathbb{R}^2$, confirming Part 2 of *Corollary: Local Openness of Smooth Submersions*. At the nominal operating state $s_0 = (1, 1, 1) \in U$, step 8 evaluates to $v_0 = F(1, 1, 1) = (2, 3) \in F(U)$, and step 11 parameterizes the entire $1$-dimensional iso-flux fiber explicitly as $\{(s^1, s^2, s^3) \in U \mid s^1 = \frac{1 + s^3}{2},\; s^2 = \frac{1 + s^3}{2},\; s^3 > 0\}$.
>
>**Step 3: Constant-Rank Rectification ($k = n = 2 < m = 3$) and Target Shift Control:**
>Following [[Proof of the Constant Rank Theorem]] with the invertible leading $2$-by-$2$ minor from step 10, define the $C^\infty$ domain coordinate chart $\phi : U \to \phi(U) \subseteq \mathbb{R}^3$ and identity codomain chart $\psi := \operatorname{id}_{\mathbb{R}^2}$:
>$$
>\begin{gather}
>\phi(s^1, s^2, s^3) := \bigl(F^1(s),\; F^2(s),\; s^3\bigr) =: (u^1, u^2, u^3), \qquad \phi^{-1}(u^1, u^2, u^3) = \left(\frac{u^1(1 + u^3)}{6 - u^1},\;\; \frac{(u^2 - \frac{1}{2}u^1)(1 + u^3)}{6 - u^2 + \frac{1}{2}u^1},\;\; u^3\right), \tag{13}
>\end{gather}
>$$
>globally bijective and $C^\infty$-diffeomorphic from $U$ onto $F(U) \times (0, \infty)$ by step 11 and step 12. Under step 13, $(\psi \circ F \circ \phi^{-1})(u^1, u^2, u^3) = (u^1, u^2)$ reduces $F$ globally to canonical linear projection onto the first two coordinates.
>
>At $s_0 = (1, 1, 1)$ ($u_0 = (2, 3, 1)$), the leading $2$-by-$2$ block of step 9 and its inverse are:
>$$
>\begin{gather}
>J_{(F^1, F^2); (s^1, s^2)}(1, 1, 1) = \begin{pmatrix} \frac{4}{3} & 0 \\[1mm] \frac{2}{3} & \frac{4}{3} \end{pmatrix}, \qquad \left[J_{(F^1, F^2); (s^1, s^2)}(1, 1, 1)\right]^{-1} = \begin{pmatrix} \frac{3}{4} & 0 \\[1mm] -\frac{3}{8} & \frac{3}{4} \end{pmatrix}. \tag{14}
>\end{gather}
>$$
>For a target flux shift $\Delta v = (0.06, -0.03)$ at fixed $s^3 = 1$ ($\Delta u^3 = 0$), step 14 prescribes the first-order substrate adjustment:
>$$
>\begin{gather}
>\begin{pmatrix} \Delta s^1 \\ \Delta s^2 \end{pmatrix} = \begin{pmatrix} \frac{3}{4} & 0 \\[1mm] -\frac{3}{8} & \frac{3}{4} \end{pmatrix}\begin{pmatrix} 0.06 \\ -0.03 \end{pmatrix} = \begin{pmatrix} 0.045 \\ -0.045 \end{pmatrix}\,\mathrm{mmol\cdot L^{-1}}, \tag{15}
>\end{gather}
>$$
>yielding $F(1.045, 0.955, 1) \approx (2.0591, 2.9686)$ (within $1.4 \times 10^{-3}$ of $(2.06, 2.97)$), whereas evaluating the exact inverse chart $\phi^{-1}(2.06, 2.97, 1)$ in step 13 hits $(2.06, 2.97)$ exactly at $s_{\mathrm{exact}} = (\frac{4.12}{3.94}, \frac{3.88}{4.06}, 1) \approx (1.04569, 0.95567, 1)$.

---
# Functional Independence and Dependence
In thermodynamics, mechanics, and economics, a system of $n$ state observables $f^1(x), \dots, f^n(x)$ frequently depends on $m$ underlying control parameters $x \in \mathbb{R}^m$. Determining whether the observables satisfy an algebraic or smooth functional identity $F(f^1(x), \dots, f^n(x)) = 0$ near $x_0$, or instead vary freely across an open neighborhood in $\mathbb{R}^n$, translates directly into the constant rank of $J_f(x)$ via the Constant Rank Theorem and submersion openness.

### Functional Independence and the Jacobian Rank Criterion
Formalizing the absence or presence of a nontrivial continuous relation $F(f^1(x), \dots, f^n(x)) = 0$ distinguishes local functional independence from local functional dependence.

$$
\begin{align}
& \textbf{Definition: Functional Independence and Functional Dependence} \\[5mm]
& \quad \text{Let } m, n \in \mathbb{N}, \text{ let } U \subseteq \mathbb{R}^m \text{ be an open neighborhood of } x_0 \in \mathbb{R}^m, \text{ and let } f^1, \dots, f^n \in C(U, \mathbb{R}) \\[2mm]
& \quad \text{be continuous scalar functions forming } f := (f^1, \dots, f^n) : U \to \mathbb{R}^n \text{ with } y_0 := f(x_0) \in \mathbb{R}^n. \\[3.5mm]
& \qquad \text{1. \textit{Functional Independence:}} \quad \text{The system } \{f^1, \dots, f^n\} \text{ is said to be \textit{functionally independent in a neighborhood}} \\[2mm]
& \qquad \quad \text{\textit{of} } x_0 \text{ if for every open neighborhood } V \subseteq \mathbb{R}^n \text{ of } y_0, \text{ every continuous function } F \in C(V, \mathbb{R}), \text{ and every} \\[2mm]
& \qquad \quad \text{open neighborhood } W \subseteq U \text{ of } x_0 \text{ with } f(W) \subseteq V\text{:} \\[3.5mm]
& \qquad \qquad F\bigl(f^1(x), \dots, f^n(x)\bigr) = 0 \;\;\text{for all } x \in W \implies \exists \text{ open neighborhood } V_0 \subseteq V \text{ of } y_0 \text{ such that } F|_{V_0} \equiv 0. \\[3.5mm]
& \qquad \text{2. \textit{Functional Dependence:}} \quad \text{The system } \{f^1, \dots, f^n\} \text{ is called \textit{functionally dependent near} } x_0 \text{ if it is not} \\[2mm]
& \qquad \quad \text{functionally independent in a neighborhood of } x_0 \text{—explicitly, if there exist an open neighborhood } V \subseteq \mathbb{R}^n \\[2mm]
& \qquad \quad \text{of } y_0, \text{ an open neighborhood } W \subseteq U \text{ of } x_0 \text{ with } f(W) \subseteq V, \text{ and a function } F \in C(V, \mathbb{R}) \text{ that does not} \\[2mm]
& \qquad \quad \text{vanish identically on any neighborhood of } y_0, \text{ such that } F\bigl(f^1(x), \dots, f^n(x)\bigr) = 0 \text{ for all } x \in W.
\end{align}
$$

When $f \in C^p(U, \mathbb{R}^n)$ ($p \ge 1$) has constant rank $k$ on an open neighborhood of $x_0$, *Corollary: Local Openness of Smooth Submersions* forces functional independence whenever $k = n$, whereas *Theorem: The Constant Rank Theorem* resolves all remaining $n - k$ components smoothly in terms of $k$ maximal-rank observables whenever $k < n$.

$$
\begin{align}
& \textbf{Proposition: Jacobian Rank Criterion for Functional Independence and Dependence} \\[5mm]
& \quad \text{Let } m, n \in \mathbb{N}, \text{ let } p \in \mathbb{N} \cup \{\infty\} \text{ with } p \ge 1, \text{ let } U \subseteq \mathbb{R}^m \text{ be an open neighborhood of } x_0 \in \mathbb{R}^m, \\[2mm]
& \quad \text{and let } f = (f^1, \dots, f^n) \in C^p(U, \mathbb{R}^n) \text{ with } y_0 := f(x_0) \in \mathbb{R}^n. \text{ Assume that the Jacobi matrix } J_f(x) \in \mathbb{R}^{n, m} \\[2mm]
& \quad \text{has constant rank } k \in \{0, 1, \dots, \min\{m, n\}\} \text{ for every } x \in U. \text{ Then:} \\[3.5mm]
& \qquad \text{1. \textit{Full Row Rank (} } k = n\text{ \textit{):}} \quad \text{If } k = n \text{ (which requires } n \le m\text{), then } \{f^1, \dots, f^n\} \text{ is functionally} \\[2mm]
& \qquad \quad \text{independent in a neighborhood of } x_0. \text{ (Moreover, by lower semicontinuity of rank, } \operatorname{rank} J_f(x_0) = n \\[2mm]
& \qquad \quad \text{at } x_0 \text{ alone already implies constant rank } n \text{ on an open neighborhood of } x_0\text{.)} \\[3.5mm]
& \qquad \text{2. \textit{Deficient Rank (} } k < n\text{ \textit{):}} \quad \text{If } k < n, \text{ then } \{f^1, \dots, f^n\} \text{ is functionally dependent near } x_0. \\[2mm]
& \qquad \quad \text{Specifically:} \\[2mm]
& \qquad \quad \text{(a) If } k = 0, \text{ then } f \text{ is constant on an open neighborhood } W \subseteq U \text{ of } x_0 \text{ (i.e., } f(x) = y_0 \text{ on } W\text{), and} \\[2mm]
& \qquad \qquad F(y) := \|y - y_0\|_2^2 \text{ vanishes identically on } f(W) \text{ without vanishing on any neighborhood of } y_0. \\[2mm]
& \qquad \quad \text{(b) If } 1 \le k < n, \text{ there exist } k \text{ functions among the system—say } f^{j_1}, \dots, f^{j_k} \text{ (where rows } j_1 < \dots < j_k \\[2mm]
& \qquad \qquad \text{are linearly independent in } J_f(x_0)\text{)—an open neighborhood } W \subseteq U \text{ of } x_0, \text{ an open neighborhood} \\[2mm]
& \qquad \qquad V' \subseteq \mathbb{R}^k \text{ of } (f^{j_1}(x_0), \dots, f^{j_k}(x_0)), \text{ and functions } g_i \in C^p(V', \mathbb{R}) \text{ for each } i \in \{1, \dots, n\} \setminus \{j_1, \dots, j_k\} \\[2mm]
& \qquad \qquad \text{such that for all } x \in W\text{:} \\[3.5mm]
& \qquad \qquad \qquad f^i(x) = g_i\bigl(f^{j_1}(x), \dots, f^{j_k}(x)\bigr), \\[3.5mm]
& \qquad \qquad \text{yielding } n - k \text{ non-trivial } C^p \text{ relations } F_i(y) := y^i - g_i(y^{j_1}, \dots, y^{j_k}) = 0 \text{ on } f(W).
\end{align}
$$
(see [[Proof of the Jacobian Rank Criterion for Functional Dependence]])

>[!danger]+ Intuition: Dimension of the Image Sheet Determines Hidden Equations
>In the target space $\mathbb{R}^n$, a mapping $f$ of constant rank $k$ maps a small neighborhood $W$ of $x_0$ onto a curved $k$-dimensional sheet passing through $y_0 = f(x_0)$. When $k = n$, that sheet is an $n$-dimensional open ball containing $y_0$ in its interior, leaving no room for any continuous function $F$ to vanish on $f(W)$ without vanishing identically on an open neighborhood of $y_0$. By contrast, when $k < n$, the image sheet has strictly positive codimension $n - k \ge 1$ in $\mathbb{R}^n$: in adapted Constant-Rank coordinates, the last $n - k$ coordinates depend smoothly on the first $k$, providing $n - k$ explicit equations $f^i = g_i(f^{j_1}, \dots, f^{j_k})$ satisfied everywhere near $x_0$.

>[!warning]+ Warning: Non-Constant Rank Breaks Functional Dependence Relations
>For $k < n$, the constant-rank condition throughout an open neighborhood of $x_0$ cannot be relaxed to a pointwise condition at $x_0$ alone:
>1. **Pointwise zero rank without local constancy:** Taking $m = 1$, $n = 2$, and $f(x) := (x^2, x^3)$ on $\mathbb{R}$ gives $\operatorname{rank} J_f(0) = 0$ at $x_0 = 0$ while $\operatorname{rank} J_f(x) = 1$ for $x \neq 0$. Although the continuous polynomial relation $(y^2)^2 - (y^1)^3 = 0$ holds on $f(\mathbb{R})$, $f$ is not constant near $0$ (violating Part 2(a)), and neither $f^2$ nor $f^1$ can be expressed as a $C^1$ function of the other near $0$ (violating Part 2(b) because $y^1 = (y^2)^{2/3}$ is non-differentiable at $0$ and $y^2 = \pm(y^1)^{3/2}$ is two-valued).
>2. **Pointwise rank drop with pinched wedge image:** Taking $m = n = 2$ and $f(x^1, x^2) := (x^1, x^1 x^2)$ gives $\operatorname{rank} J_f(0, 0) = 1 < 2$, yet $\operatorname{rank} J_f(x^1, x^2) = 2$ for $x^1 \neq 0$. On every neighborhood $W = (-\delta, \delta)^2$, the image $f(W)$ is a pinched double wedge $\{(y^1, y^2) \mid |y^1| < \delta,\; |y^2| < \delta|y^1|\}$ that fails to contain a neighborhood of $(0, 0)$ (admitting $F(y^1, y^2) := \max(0, |y^2| - \delta|y^1|)$), yet admits no smooth relation $f^2 = g(f^1)$ or $f^1 = g(f^2)$ on $W$.

>[!example]- Example: Supercritical van der Waals State Manifold and Constant-Rank Functional Dependence (Chemical Thermodynamics)
>**Premise:** Consider one mole of carbon dioxide modeled as a van der Waals gas with attraction parameter $a = 0.3640\,\mathrm{Pa\cdot m^6\cdot mol^{-2}}$, excluded covolume $b = 4.267 \times 10^{-5}\,\mathrm{m^3\cdot mol^{-1}}$, universal gas constant $R = 8.314\,\mathrm{J\cdot mol^{-1}\cdot K^{-1}}$, and constant molar heat capacity $c_V = \frac{3}{2} R = 12.471\,\mathrm{J\cdot mol^{-1}\cdot K^{-1}}$. Let $T_c := \frac{8 a}{27 R b} \approx 304.01\,\mathrm{K}$ denote the critical temperature, and consider the open supercritical thermodynamic state domain $G_{\mathrm{sup}} := \{(V, T) \in \mathbb{R}^2 \mid V > b,\; T > T_c\} \subset \mathbb{R}^2$. Define the thermodynamic state mapping $\Phi : G_{\mathrm{sup}} \to \mathbb{R}^3$ sending $(V, T)$ to pressure $P$ ($\mathrm{Pa}$), molar internal energy $U$ ($\mathrm{J\cdot mol^{-1}}$), and molar enthalpy $H$ ($\mathrm{J\cdot mol^{-1}}$):
>$$
>\begin{gather}
>\Phi(V, T) := \bigl(P(V, T),\; U(V, T),\; H(V, T)\bigr) := \left(\frac{R T}{V - b} - \frac{a}{V^2},\;\; c_V T - \frac{a}{V},\;\; U(V, T) + P(V, T)\,V\right). \tag{16}
>\end{gather}
>$$
>1. Compute the $3$-by-$2$ Jacobi matrix $J_\Phi(V, T)$ on $G_{\mathrm{sup}}$, and prove that $\operatorname{rank} J_\Phi(V, T) = 2$ identically at every state $(V, T) \in G_{\mathrm{sup}}$ by certifying that the $2$-by-$2$ pressure–energy minor $\det \frac{\partial(P, U)}{\partial(V, T)}$ is strictly negative everywhere on $G_{\mathrm{sup}}$.
>2. Apply *Proposition: Jacobian Rank Criterion for Functional Independence and Dependence* to conclude that $(P, U)$ are functionally independent near every supercritical state, whereas $(P, U, H)$ are functionally dependent via a local $C^\infty$ equation of state $H = g(P, U)$. Derive the exact formulas for $\frac{\partial g}{\partial P}$ and $\frac{\partial g}{\partial U}$ in terms of $(V, T)$ and verify that $\nabla_{(P, U)} g \cdot J_{(P, U)} = \nabla_{(V, T)} H$ identically.
>3. Evaluate $\Phi$, $J_\Phi$, $\det \frac{\partial(P, U)}{\partial(V, T)}$, and the enthalpy sensitivities $\frac{\partial g}{\partial P}$ and $\frac{\partial g}{\partial U}$ at $(V_0, T_0) = (5.0 \times 10^{-4}\,\mathrm{m^3\cdot mol^{-1}},\, 400\,\mathrm{K}) \in G_{\mathrm{sup}}$.
>
>**Solution:**
>**Step 1: Jacobi Matrix and Global Constant-Rank Proof on $G_{\mathrm{sup}}$:**
>On $G_{\mathrm{sup}} = (b, \infty) \times (T_c, \infty)$, $V - b > 0$ and $V > b > 0$, so $\Phi \in C^\infty(G_{\mathrm{sup}}, \mathbb{R}^3)$. Expanding $H(V, T) = c_V T + \frac{R T V}{V - b} - \frac{2 a}{V}$ and differentiating step 16 partially yields the $3$-by-$2$ Jacobi matrix:
>$$
>\begin{gather}
>J_\Phi(V, T) = \begin{pmatrix} \partial_V P & \partial_T P \\ \partial_V U & \partial_T U \\ \partial_V H & \partial_T H \end{pmatrix} = \begin{pmatrix} -\dfrac{R T}{(V - b)^2} + \dfrac{2 a}{V^3} & \dfrac{R}{V - b} \\[3mm] \dfrac{a}{V^2} & c_V \\[3mm] -\dfrac{R b T}{(V - b)^2} + \dfrac{2 a}{V^2} & c_V + \dfrac{R V}{V - b} \end{pmatrix} \in \mathbb{R}^{3, 2}. \tag{17}
>\end{gather}
>$$
>As established in [[Chapter 5 - The Implicit Function Theorem]], the function $\gamma(V) := \frac{(V - b)^2}{V^3}$ attains its unique strict global maximum $\frac{4}{27 b}$ on $(b, \infty)$ at $V = 3b$. Because $T > T_c = \frac{8 a}{27 R b}$ on $G_{\mathrm{sup}}$, one obtains $\frac{R T}{2 a} > \frac{4}{27 b} \ge \frac{(V - b)^2}{V^3}$, which forces $\partial_V P(V, T) = -\frac{R T}{(V - b)^2} + \frac{2a}{V^3} < 0$ everywhere on $G_{\mathrm{sup}}$. Because additionally $\partial_T U = c_V > 0$, $\partial_T P = \frac{R}{V - b} > 0$, and $\partial_V U = \frac{a}{V^2} > 0$, the leading $2$-by-$2$ minor of step 17 satisfies:
>$$
>\begin{gather}
>\det J_{(P, U)}(V, T) = \det \frac{\partial(P, U)}{\partial(V, T)} = (\partial_V P)(\partial_T U) - (\partial_T P)(\partial_V U) < 0 \qquad \text{for all } (V, T) \in G_{\mathrm{sup}}. \tag{18}
>\end{gather}
>$$
>Since $J_\Phi(V, T) \in \mathbb{R}^{3, 2}$ has at most $2$ columns, step 18 forces $\operatorname{rank} J_\Phi(V, T) = 2$ identically across all of $G_{\mathrm{sup}}$.
>
>**Step 2: Functional Independence of $(P, U)$ and Explicit Differential of $H = g(P, U)$:**
>By Part 1 of *Proposition: Jacobian Rank Criterion for Functional Independence and Dependence* and step 18, the subsystem $\Psi(V, T) := (P(V, T), U(V, T))$ has constant maximal rank $k = n = 2$, so $\{P, U\}$ is functionally independent near every supercritical state $(V_0, T_0) \in G_{\mathrm{sup}}$ (and $\Psi$ is a local $C^\infty$-diffeomorphism by *Theorem: The Inverse Function Theorem in $\mathbb{R}^m$*). By Part 2(b) of the same proposition applied to $\Phi$ with $k = 2 < n = 3$, $\{P, U, H\}$ is functionally dependent near every $(V_0, T_0) \in G_{\mathrm{sup}}$: there exists a local $C^\infty$ function $g$ defined near $(P_0, U_0) = \Psi(V_0, T_0)$ such that $H(V, T) = g(P(V, T), U(V, T))$ locally.
>
>Applying *Corollary: Jacobi Matrix, Componentwise, and Differential-Invariance Chain Rule* in [[Chapter 3 - The Basic Laws of Differentiation]] to $H = g \circ \Psi$ yields $\bigl(\partial_P g,\, \partial_U g\bigr) = \bigl(\partial_V H,\, \partial_T H\bigr) \bigl[J_{(P, U)}\bigr]^{-1}$. Using $H = U + P V$ so that $\partial_V H = \partial_V U + P + V\partial_V P$ and $\partial_T H = \partial_T U + V\partial_T P$, matrix inversion of $J_{(P, U)}$ simplifies directly:
>$$
>\begin{align}
>\begin{pmatrix} \partial_P g & \partial_U g \end{pmatrix} &= \bigl(\partial_V U + V\partial_V P + P,\;\; \partial_T U + V\partial_T P\bigr)\,\frac{1}{\det J_{(P, U)}}\begin{pmatrix} \partial_T U & -\partial_T P \\ -\partial_V U & \partial_V P \end{pmatrix} \nonumber \\[2mm]
>&= \left(V + \frac{P\,\partial_T U}{\det J_{(P, U)}},\;\; 1 - \frac{P\,\partial_T P}{\det J_{(P, U)}}\right) = \left(V + \frac{P c_V}{\det J_{(P, U)}},\;\; 1 - \frac{P R}{(V - b)\,\det J_{(P, U)}}\right). \tag{19}
>\end{align}
>$$
>Multiplying step 19 on the right by $J_{(P, U)}$ yields $(V\partial_V P + \partial_V U + P,\; V\partial_T P + \partial_T U) = (\partial_V H, \partial_T H)$, confirming $\nabla_{(P, U)} g \cdot J_{(P, U)} = \nabla_{(V, T)} H$ identically.
>
>**Step 3: Numerical Evaluation for Carbon Dioxide at $(V_0, T_0) = (5.0 \times 10^{-4}\,\mathrm{m^3\cdot mol^{-1}},\, 400\,\mathrm{K})$:**
>Since $T_0 = 400\,\mathrm{K} > T_c \approx 304.01\,\mathrm{K}$, $(V_0, T_0) \in G_{\mathrm{sup}}$ with $V_0 - b = 4.5733 \times 10^{-4}\,\mathrm{m^3\cdot mol^{-1}}$. Evaluating step 16 and step 17 gives:
>$$
>\begin{gather}
>P_0 \approx 5.8158 \times 10^6\,\mathrm{Pa}, \qquad U_0 = 4260.40\,\mathrm{J\cdot mol^{-1}}, \qquad H_0 \approx 7168.29\,\mathrm{J\cdot mol^{-1}}, \tag{20}
>\end{gather}
>$$
>$$
>\begin{gather}
>J_\Phi(V_0, T_0) \approx \begin{pmatrix} -1.0076 \times 10^{10} & 1.8179 \times 10^4 \\[1mm] 1.4560 \times 10^6 & 12.471 \\[1mm] 2.2335 \times 10^6 & 21.561 \end{pmatrix}. \tag{21}
>\end{gather}
>$$
>From step 18 and step 21, $\det J_{(P, U)}(V_0, T_0) \approx -1.5213 \times 10^{11}\,\mathrm{Pa\cdot J\cdot m^{-3}\cdot K^{-1}} < 0$, confirming rank $2$. Evaluating step 19 with step 20 and step 21 yields $\partial_P g(P_0, U_0) \approx 2.3257 \times 10^{-5}\,\mathrm{m^3\cdot mol^{-1}}$ and $\partial_U g(P_0, U_0) \approx 1.6950$ (dimensionless), and verifying the third-row linear combination gives $(2.3257 \times 10^{-5})(-1.0076 \times 10^{10}) + (1.6950)(1.4560 \times 10^6) \approx 2.2335 \times 10^6$ and $(2.3257 \times 10^{-5})(1.8179 \times 10^4) + (1.6950)(12.471) \approx 21.561$, matching row $3$ of step 21 to full precision.

---
# Decomposition of Diffeomorphisms into Elementary Factors
Just as an invertible matrix factors into elementary row operations, an arbitrary $C^p$-diffeomorphism in $\mathbb{R}^m$ admits a local factorization into finitely many one-coordinate-at-a-time diffeomorphisms. In multidimensional integration, this decomposition reduces the change-of-variables formula on $\mathbb{R}^m$ to an iterated sequence of one-dimensional substitutions via Fubini's theorem.

### Elementary Diffeomorphisms and Finite Coordinatewise Factorization
An elementary diffeomorphism alters a single coordinate while leaving all remaining $m - 1$ coordinates untouched.

$$
\begin{align}
& \textbf{Definition: Elementary Diffeomorphism} \\[5mm]
& \quad \text{Let } m \in \mathbb{N}, \text{ let } p \in \mathbb{N} \cup \{\infty\} \text{ with } p \ge 1, \text{ and let } U \subseteq \mathbb{R}^m \text{ be an open set.} \\[3.5mm]
& \quad \text{A } C^p\text{-diffeomorphism } g : U \to V \text{ onto an open set } V := g(U) \subseteq \mathbb{R}^m \text{ is called an \textit{elementary }} C^p\text{-\textit{diffeomorphism}} \\[2mm]
& \quad \text{(or simply an \textit{elementary diffeomorphism}) if there exists a coordinate index } j \in \{1, \dots, m\} \text{ such that } g \\[2mm]
& \quad \text{modifies at most the } j\text{-th coordinate:} \\[3.5mm]
& \qquad \qquad g^i(x^1, \dots, x^m) = x^i \quad \text{for all } i \in \{1, \dots, m\} \setminus \{j\} \\[3.5mm]
& \quad \text{for every } x = (x^1, \dots, x^m) \in U. \text{ (Equivalently, } g(x) = x + (g^j(x) - x^j)e_j \text{ on } U; \text{ in particular, } \det J_g(x) = \frac{\partial g^j}{\partial x^j}(x) \neq 0 \\[2mm]
& \quad \text{on } U, \text{ and } g^{-1} : V \to U \text{ is also an elementary } C^p\text{-diffeomorphism modifying at most the } j\text{-th coordinate.)}
\end{align}
$$

When $f : G \to f(G)$ is an arbitrary $C^p$-diffeomorphism around $x_0 \in G$, peeling off one modified coordinate at a time via *Theorem: The Inverse Function Theorem in $\mathbb{R}^m$* reduces the number of active coordinates inductively—provided a coordinate transposition is first inserted whenever the leading diagonal minor vanishes. Because each transposition itself requires three elementary shears, the total factor count $N$ scales linearly with $m$ rather than being bounded by $m$ itself.

$$
\begin{align}
& \textbf{Proposition: Local Decomposition of a Diffeomorphism into Elementary Diffeomorphisms} \\[5mm]
& \quad \text{Let } m \in \mathbb{N}, \text{ let } p \in \mathbb{N} \cup \{\infty\} \text{ with } p \ge 1, \text{ let } G \subseteq \mathbb{R}^m \text{ be an open set, let } f : G \to f(G) \subseteq \mathbb{R}^m \\[2mm]
& \quad \text{be a } C^p\text{-diffeomorphism onto an open set } f(G), \text{ and fix } x_0 \in G. \\[3.5mm]
& \quad \text{Then there exist a finite integer } N \in \mathbb{N} \text{ (specifically, } N = 1 \text{ when } m = 1, \text{ and } N \le 4m - 3 \text{ in general)}, \\[2mm]
& \quad \text{an open neighborhood } W \subseteq G \text{ of } x_0, \text{ open sets } W_N := W, W_{N-1}, \dots, W_0 := f(W) \subseteq \mathbb{R}^m, \text{ and} \\[2mm]
& \quad \text{elementary } C^p\text{-diffeomorphisms } g_r : W_r \to W_{r-1} \text{ (} r \in \{1, \dots, N\} \text{) such that:} \\[3.5mm]
& \qquad \qquad f(x) = (g_1 \circ g_2 \circ \cdots \circ g_N)(x) \qquad \text{for all } x \in W. \\[3.5mm]
& \quad \text{Moreover, } N \text{ cannot in general be bounded by } m\text{: for } m \ge 2, \text{ a coordinate transposition } \tau_{a,b} \text{ swapping} \\[2mm]
& \quad x^a \text{ and } x^b \text{ (} a \neq b \text{) requires } 3 \text{ elementary diffeomorphisms and cannot be factored into } 2 \text{ elementary diffeomorphisms.}
\end{align}
$$
(see [[Proof of Local Decomposition of a Diffeomorphism into Elementary Diffeomorphisms]])

>[!warning]+ Warning: Why $N = m$ Factors Fails for Coordinate Transpositions
>Since an elementary diffeomorphism alters one coordinate out of $m$, one might conjecture that every $C^p$-diffeomorphism on $\mathbb{R}^m$ decomposes locally into at most $m$ elementary factors. Even for $m = 2$, the linear coordinate swap $\tau(x^1, x^2) := (x^2, x^1)$ refutes that bound: if $\tau = g_1 \circ g_2$ on an open set $W \subseteq \mathbb{R}^2$, then $g_1$ and $g_2$ cannot modify the same coordinate (which would fix the other coordinate identically), and if $g_2$ modifies coordinate $1$ while $g_1$ modifies coordinate $2$, then $g_2^1(x^1, x^2) = (g_1 \circ g_2)^1(x^1, x^2) = x^2$ forces $\det J_{g_2} = \partial_1 g_2^1 = 0$, contradicting that $g_2$ is a diffeomorphism (with the symmetric contradiction when $g_2$ modifies coordinate $2$). Exactly as in Gauss elimination where swapping two variables requires the three-step shear identity $(x^1, x^2) \mapsto (x^1 + x^2, x^2) \mapsto (x^1 + x^2, x^1) \mapsto (x^2, x^1)$, local coordinatewise decomposition requires $3$ factors for a single transposition and up to $4m - 3$ factors in general.

>[!example]- Example: Elementary Shear-Stretch Factorization of Finite Hyperelastic Deformation Versus Rank-One Collapse (Continuum Mechanics)
>**Premise:** In planar finite-strain continuum mechanics, consider the smooth nonlinear elastic deformation $f : \mathbb{R}^2 \to \mathbb{R}^2$ mapping reference material coordinates $X = (X^1, X^2)$ to deformed spatial coordinates $x = f(X)$ via:
>$$
>\begin{gather}
>f(X^1, X^2) := \left(-X^2 + \frac{1}{3}(X^1)^3,\;\; X^1 + \frac{1}{2}(X^2)^2\right). \tag{22}
>\end{gather}
>$$
>1. Compute the deformation gradient $J_f(X)$ and its Jacobian determinant $\det J_f(X)$, verify that $f$ is an orientation-preserving local $C^\infty$-diffeomorphism around the undeformed origin $X_0 = (0, 0)$ (where $J_f(0, 0)$ is a $90^\circ$ rotation), and determine the *plastic collapse locus* $\det J_f(X) = 0$ where local diffeomorphism factorization breaks down (evaluating explicitly at $X_* = (1, -1)$).
>2. Prove that on every open neighborhood $W$ of $(0, 0)$, $f|_W$ *cannot* be decomposed as a composition $g_1 \circ g_2$ of only $2$ elementary diffeomorphisms (confirming why $N = m = 2$ fails in *Proposition: Local Decomposition of a Diffeomorphism into Elementary Diffeomorphisms*).
>3. Construct an explicit finite decomposition $f|_W = h \circ g \circ e_1 \circ e_2 \circ e_3$ into $5$ elementary $C^\infty$-diffeomorphisms on an open neighborhood $W$ of $(0, 0)$ following the algorithm of [[Proof of Local Decomposition of a Diffeomorphism into Elementary Diffeomorphisms]], verify the composition identity algebraically at $X = (0.3, -0.4)$, and verify the determinant product rule $\det J_f = \det J_h \cdot \det J_g \cdot \det J_{e_1} \cdot \det J_{e_2} \cdot \det J_{e_3}$ at $(0, 0)$.
>
>**Solution:**
>**Step 1: Deformation Gradient, Local Regularity at $(0, 0)$, and Rank-One Collapse Locus:**
>Because $f$ in step 22 is polynomial, $f \in C^\infty(\mathbb{R}^2, \mathbb{R}^2)$ with deformation gradient:
>$$
>\begin{gather}
>J_f(X^1, X^2) = \begin{pmatrix} (X^1)^2 & -1 \\ 1 & X^2 \end{pmatrix}, \qquad \det J_f(X^1, X^2) = (X^1)^2 X^2 + 1. \tag{23}
>\end{gather}
>$$
>At $X_0 = (0, 0)$, step 23 evaluates to $J_f(0, 0) = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$ with $\det J_f(0, 0) = +1 > 0$, so *Theorem: The Inverse Function Theorem in $\mathbb{R}^m$* guarantees that $f$ restricts to an orientation-preserving $C^\infty$-diffeomorphism on an open neighborhood of $(0, 0)$. Conversely, local invertibility fails along the hyperbola-like collapse locus $(X^1)^2 X^2 = -1$. At $X_* = (1, -1)$ on this locus, $J_f(1, -1) = \begin{pmatrix} 1 & -1 \\ 1 & -1 \end{pmatrix}$ drops rank to $1$, annihilating material fiber increments along $(1, 1)^{\mathrm{t}}$ and compressing neighborhoods onto a fold curve.
>
>**Step 2: Impossibility of a Two-Factor Elementary Decomposition Near $(0, 0)$:**
>Suppose for contradiction that on some open neighborhood $W$ of $(0, 0)$, $f|_W = g_1 \circ g_2$ with two elementary $C^1$-diffeomorphisms $g_2 : W \to W_1$ and $g_1 : W_1 \to f(W)$.
>- If $g_1$ and $g_2$ modify the same coordinate $j \in \{1, 2\}$, then for the complementary coordinate $i \neq j$, $(g_1 \circ g_2)^i(X^1, X^2) = X^i$ on $W$, contradicting step 22 ($f^1 \not\equiv X^1$ and $f^2 \not\equiv X^2$).
>- If $g_2$ modifies coordinate $1$ ($g_2(X) = (\alpha(X), X^2)$) and $g_1$ modifies coordinate $2$ ($g_1(u) = (u^1, \beta(u))$), then $f^1(X) = (g_1 \circ g_2)^1(X) = \alpha(X) = -X^2 + \frac{1}{3}(X^1)^3$ on $W$, giving $\det J_{g_2}(0, 0) = \partial_1 \alpha(0, 0) = 0$, impossible for a diffeomorphism.
>- If $g_2$ modifies coordinate $2$ ($g_2(X) = (X^1, \alpha(X))$) and $g_1$ modifies coordinate $1$ ($g_1(u) = (\beta(u), u^2)$), then $f^2(X) = (g_1 \circ g_2)^2(X) = \alpha(X) = X^1 + \frac{1}{2}(X^2)^2$ on $W$, giving $\det J_{g_2}(0, 0) = \partial_2 \alpha(0, 0) = 0$, likewise impossible.
>Hence no two-factor decomposition exists on any neighborhood of $(0, 0)$.
>
>**Step 3: Explicit Five-Factor Elementary Factorization Near $(0, 0)$:**
>Because $\partial_1 f^1(0, 0) = 0$ in step 23 while $\partial_2 f^1(0, 0) = -1 \neq 0$, precompose $f$ with the coordinate transposition $\tau(X^1, X^2) := (X^2, X^1)$, which factors globally on $\mathbb{R}^2$ into three elementary $C^\infty$-diffeomorphisms $\tau = e_1 \circ e_2 \circ e_3$:
>$$
>\begin{gather}
>e_3(X^1, X^2) := (X^1 + X^2,\, X^2), \qquad e_2(w^1, w^2) := (w^1,\, w^1 - w^2), \qquad e_1(z^1, z^2) := (z^1 - z^2,\, z^2). \tag{24}
>\end{gather}
>$$
>The swapped mapping $\tilde{f} := f \circ \tau$ is $\tilde{f}(Z^1, Z^2) = \bigl(-Z^1 + \frac{1}{3}(Z^2)^3,\; Z^2 + \frac{1}{2}(Z^1)^2\bigr)$, which now satisfies $\partial_1 \tilde{f}^1(0, 0) = -1 \neq 0$. Defining the elementary $C^\infty$-diffeomorphism $g : \mathbb{R}^2 \to \mathbb{R}^2$ (modifying coordinate $1$) by $g(Z^1, Z^2) := \bigl(-Z^1 + \frac{1}{3}(Z^2)^3,\; Z^2\bigr)$ gives the global $C^\infty$-inverse $g^{-1}(u^1, u^2) = \bigl(-u^1 + \frac{1}{3}(u^2)^3,\; u^2\bigr)$, whence $h := \tilde{f} \circ g^{-1}$ takes the form:
>$$
>\begin{gather}
>h(u^1, u^2) = \left(u^1,\;\; u^2 + \frac{1}{2}\left(-u^1 + \frac{1}{3}(u^2)^3\right)^2\right). \tag{25}
>\end{gather}
>$$
>In step 25, $h$ modifies only coordinate $2$ and satisfies $\partial_{u^2} h^2(0, 0) = 1 \neq 0$ (indeed, $\partial_{u^2} h^2(u) = 1 + (u^2)^2(-u^1 + \frac{1}{3}(u^2)^3) > 0$ on the open neighborhood $V_g := \{(u^1, u^2) \in \mathbb{R}^2 \mid |u^1| < \frac{1}{2},\; |u^2| < \frac{1}{2}\}$, on which $u^2 \mapsto h^2(u^1, u^2)$ is strictly increasing and maps onto open $W_0 := h(V_g)$ as a $C^\infty$-diffeomorphism). Setting $W := \tau(g^{-1}(V_g))$ (an open neighborhood of $(0, 0)$) produces $f|_W = h \circ g \circ e_1 \circ e_2 \circ e_3$ from steps 24 and 25.
>
>Testing at $X = (0.3, -0.4) \in W$ (where $g(\tau(0.3, -0.4)) = (0.4 + 0.009, 0.3) = (0.409, 0.3) \in V_g$):
>$$
>\begin{gather}
>(e_1 \circ e_2 \circ e_3)(0.3, -0.4) = (-0.4, 0.3) \xmapsto{\;g\;} (0.409, 0.3) \xmapsto{\;h\;} (0.409,\; 0.3 + \tfrac{1}{2}(-0.4)^2) = (0.409, 0.380) = f(0.3, -0.4). \tag{26}
>\end{gather}
>$$
>Finally, evaluating Jacobian determinants at $(0, 0)$ gives $\det J_h(0, 0) = 1$, $\det J_g(0, 0) = -1$, $\det J_{e_1}(0, 0) = 1$, $\det J_{e_2}(0, 0) = -1$, and $\det J_{e_3}(0, 0) = 1$, whose product $(1)(-1)(1)(-1)(1) = +1$ matches $\det J_f(0, 0) = +1$ in step 23 (and step 26 confirms the pointwise evaluation).

---
# Smooth Hadamard Factorization, Division, and Morse's Lemma
In [[Chapter 4 - The Basic Facts of Differential Calculus of Real-Valued Functions of Several Variables]], multivariate Taylor's formula approximates a $C^p$ scalar function near a critical point $x_0$ by its quadratic Hessian form plus an asymptotic remainder $o(\|x - x_0\|_2^2)$. Replacing that asymptotic remainder with an exact smooth factorization—Hadamard's Lemma—transforms second-order approximation into exact coordinate rectification: every $C^p$ function ($p \ge 3$) near a nondegenerate critical point reduces under a $C^{p-2}$-diffeomorphism to a pure signed sum of squares, while smooth functions vanishing on a regular hypersurface factor cleanly across the defining equation.

### Nondegenerate Critical Points, Smooth Hadamard Factorization, and Regular Division
Recall from [[Chapter 3 - The Basic Laws of Differentiation]] the definition of the *gradient* $\nabla f(x_0)$ of a differentiable scalar function, and from *Definition: Critical Points, Stationary Points, Hessian Matrix, and Definiteness* in [[Chapter 4 - The Basic Facts of Differential Calculus of Real-Valued Functions of Several Variables]] that $x_0 \in U$ is a *critical (stationary) point* of $f \in C^2(U, \mathbb{R})$ when $\nabla f(x_0) = 0$, with symmetric *Hessian matrix* $H_f(x_0) = \bigl(\frac{\partial^2 f}{\partial x^i \partial x^j}(x_0)\bigr)_{i, j = 1}^m$. Rather than redefining these objects, the next definition classifies critical points according to invertibility and inertia of $H_f(x_0)$.

$$
\begin{align}
& \textbf{Definition: Nondegenerate and Degenerate Critical Points} \\[5mm]
& \quad \text{Let } m \in \mathbb{N}, \text{ let } U \subseteq \mathbb{R}^m \text{ be an open set, let } f \in C^2(U, \mathbb{R}), \text{ and let } x_0 \in U \text{ be a \textit{critical}} \\[2mm]
& \quad \text{\textit{(stationary) point} of } f \text{ in the sense of Chapter 4 } \bigl(\nabla f(x_0) = 0\text{, i.e., } \partial_1 f(x_0) = \cdots = \partial_m f(x_0) = 0\bigr). \\[2mm]
& \quad \text{Let } H_f(x_0) := \left(\frac{\partial^2 f}{\partial x^i \partial x^j}(x_0)\right)_{i, j = 1}^m \in \mathbb{R}^{m, m} \text{ denote the symmetric Hessian matrix of } f \text{ at } x_0. \\[3.5mm]
& \qquad \text{1. \textit{Nondegenerate Critical Point:}} \quad x_0 \text{ is called a \textit{nondegenerate critical point}} \text{ of } f \text{ if } H_f(x_0) \text{ is invertible:} \\[3.5mm]
& \qquad \qquad \det H_f(x_0) = \det\left(\frac{\partial^2 f}{\partial x^i \partial x^j}(x_0)\right)_{i, j = 1}^m \neq 0 \\[3.5mm]
& \qquad \quad \text{(equivalently, the Hessian quadratic form } q_{H_f(x_0)}(h) = h^{\mathrm{t}} H_f(x_0) h \text{ has zero nullity } n_0 = 0\text{).} \\[3.5mm]
& \qquad \text{2. \textit{Degenerate Critical Point:}} \quad x_0 \text{ is called a \textit{degenerate critical point}} \text{ of } f \text{ if } \det H_f(x_0) = 0 \\[2mm]
& \qquad \quad \text{(equivalently, there exists } h \in \mathbb{R}^m \setminus \{0\} \text{ such that } H_f(x_0) h = 0\text{).} \\[3.5mm]
& \qquad \text{3. \textit{Morse Index:}} \quad \text{At a nondegenerate critical point } x_0, \text{ the negative inertia index } k := n_- \in \{0, 1, \dots, m\} \\[2mm]
& \qquad \quad \text{of } H_f(x_0) \text{ (the number of negative diagonal entries in any diagonalization of } q_{H_f(x_0)}\text{) is called} \\[2mm]
& \qquad \quad \text{the \textit{Morse index} of } f \text{ at } x_0.
\end{align}
$$

In [[Chapter 4 - The Basic Facts of Differential Calculus of Real-Valued Functions of Several Variables]], *Lemma: Hadamard's Factorization Lemma for Continuously Differentiable Functions* already established the $C^1 \mapsto C^0$ factorization $f(x) = \sum_{i=1}^m x^i g_i(x)$ when $f(0) = 0$. Extending that formula to arbitrary smoothness order $p \in \mathbb{N} \cup \{\infty\}$ via differentiation under the integral sign yields the general smooth factorization lemma needed for Morse's Lemma.

$$
\begin{align}
& \textbf{Lemma: Smooth Hadamard's Factorization Lemma (} C^p \textbf{ Case)} \\[5mm]
& \quad \text{Let } m \in \mathbb{N}, \text{ let } p \in \mathbb{N} \cup \{\infty\} \text{ with } p \ge 1, \text{ and let } U \subseteq \mathbb{R}^m \text{ be a convex open neighborhood of } 0 \in \mathbb{R}^m \\[2mm]
& \quad \text{(more generally, any open neighborhood of } 0 \text{ star-shaped with respect to } 0\text{, i.e., } x \in U \implies t x \in U \text{ for all } t \in [0, 1]\text{).} \\[2mm]
& \quad \text{Suppose that } f \in C^p(U, \mathbb{R}) \text{ satisfies } f(0) = 0. \\[3.5mm]
& \quad \text{Then there exist } m \text{ functions } g_1, \dots, g_m \in C^{p-1}(U, \mathbb{R}) \text{ (interpreting } C^0 = C \text{ when } p = 1 \text{ and} \\[2mm]
& \quad C^{\infty - 1} := C^\infty \text{ when } p = \infty\text{)—explicitly given by:} \\[3.5mm]
& \qquad \qquad g_i(x) := \int_0^1 \frac{\partial f}{\partial x^i}(t x)\,dt \qquad \bigl(x \in U,\; i \in \{1, \dots, m\}\bigr) \\[3.5mm]
& \quad \text{—such that for every } x = (x^1, \dots, x^m) \in U\text{:} \\[3.5mm]
& \qquad \qquad f(x^1, \dots, x^m) = \sum_{i=1}^m x^i\,g_i(x^1, \dots, x^m) = x^i g_i(x) \qquad \text{and} \qquad g_i(0) = \frac{\partial f}{\partial x^i}(0).
\end{align}
$$
(see [[Proof of Smooth Hadamard's Factorization Lemma]])

>[!info]+ Remark: Differentiation Under the Integral Sign Inside Real Analysis 1
>Establishing $g_i \in C^{p-1}(U, \mathbb{R})$ for $p \ge 2$ requires differentiating $x \mapsto \int_0^1 F(x, t)\,dt$ with respect to $x^j$ across the integral sign. Rather than deferring this justification to parameter-dependent Lebesgue integrals in Real Analysis 2, [[Proof of Smooth Hadamard's Factorization Lemma]] proves the exact differentiation-under-the-integral-sign rule on compact blocks directly from Real Analysis 1 tools: uniform continuity of $\partial_{x^j} F$ on $I^m \times [0, 1]$ from *Proposition: Continuity of Parameter-Dependent Integrals on Compact Blocks* ([[Chapter 4 - The Basic Facts of Differential Calculus of Real-Valued Functions of Several Variables]]), Lagrange's finite-increment theorem along $x_0 + s e_j$, and linearity and monotonicity of the Riemann integral from Module 6. Induction on the derivative order $r \le p - 1$ then establishes $g_i \in C^{p-1}(U, \mathbb{R})$ without external machinery.

When a smooth function $\psi$ vanishes everywhere on the zero set $\{\phi = 0\}$ of a defining function $\phi$ whose gradient never vanishes along $\{\phi = 0\}$, *Lemma: Local Coordinate Completion of Full-Rank Smooth Systems* flattens $\{\phi = 0\}$ locally to $\{v^1 = 0\}$. Applying one-dimensional Hadamard integration along the transverse coordinate $v^1$ produces a local smooth quotient $\theta_{x_0}$ near every point of $\{\phi = 0\}$, which glues unambiguously with the algebraic quotient $\psi / \phi$ on the dense open set $\{\phi \neq 0\}$ to yield a unique global quotient $\theta \in C^{k-1}(D, \mathbb{R})$.

$$
\begin{align}
& \textbf{Proposition: Smooth Division Lemma on Regular Level Sets} \\[5mm]
& \quad \text{Let } m \in \mathbb{N}, \text{ let } k \in \mathbb{N} \cup \{\infty\} \text{ with } k \ge 1, \text{ let } D \subseteq \mathbb{R}^m \text{ be an open set (in particular, a domain in } \mathbb{R}^m\text{),} \\[2mm]
& \quad \text{and let } \phi, \psi \in C^k(D, \mathbb{R}). \text{ Assume that:} \\[3.5mm]
& \qquad \text{1. } \phi(x) = 0 \implies \psi(x) = 0 \qquad \text{for every } x \in D; \\[2mm]
& \qquad \text{2. } \nabla \phi(x) \neq 0 \text{ at every point } x \in D \text{ where } \phi(x) = 0 \text{ (in particular, whenever } \nabla \phi(x) \neq 0 \text{ on all of } D\text{).} \\[3.5mm]
& \quad \text{Then there exists a unique function } \theta \in C^{k-1}(D, \mathbb{R}) \text{ (interpreting } C^0 = C \text{ when } k = 1 \text{ and} \\[2mm]
& \quad C^{\infty - 1} := C^\infty \text{ when } k = \infty\text{) such that:} \\[3.5mm]
& \qquad \qquad \psi(x) = \theta(x)\,\phi(x) \qquad \text{for all } x \in D, \\[3.5mm]
& \quad \text{and at every point } x \in D \text{ where } \phi(x) = 0, \text{ } \nabla \psi(x) = \theta(x)\,\nabla \phi(x) \text{ (when } k \ge 2\text{, and also for } k = 1\text{).}
\end{align}
$$
(see [[Proof of the Smooth Division Lemma on Regular Level Sets]])

>[!example]- Example: Seismic Slowness-Surface Division Across a Regular Hyperboloid Interface Versus Conical Apex Failure (Geophysics)
>**Premise:** In three-dimensional seismic reflection modeling, consider the geological acoustic interface formed by the one-sheet hyperboloid $\phi_1 : \mathbb{R}^3 \to \mathbb{R}$ on $D_1 := \mathbb{R}^3$,
>$$
>\begin{gather}
>\phi_1(x^1, x^2, x^3) := (x^1)^2 + (x^2)^2 - (x^3)^2 - 1, \tag{27}
>\end{gather}
>$$
>alongside a smooth seismic wave-impedance residual $\psi_1 \in C^\infty(\mathbb{R}^3, \mathbb{R})$ and a lower-regularity residual $\psi_2 \in C^1(\mathbb{R}^3, \mathbb{R})$ that both vanish identically on the interface $\{\phi_1 = 0\}$:
>$$
>\begin{gather}
>\psi_1(x^1, x^2, x^3) := \sin\bigl((x^1)^2 + (x^2)^2\bigr) - \sin\bigl((x^3)^2 + 1\bigr), \qquad \psi_2(x) := \phi_1(x)\,\bigl|\phi_1(x)\bigr|. \tag{28}
>\end{gather}
>$$
>Contrast this regular interface with the singular conical fault interface $\phi_0(x^1, x^2, x^3) := (x^1)^2 + (x^2)^2 - (x^3)^2$ on $\mathbb{R}^3$ and the $C^1$ perturbation defined by $\psi_0(x) := \frac{x^1 x^3}{\|x\|_2^2}\,\phi_0(x)$ for $x \neq 0$ and $\psi_0(0) := 0$.
>1. Verify that $\nabla\phi_1(0, 0, 0) = 0$ at the origin (where $\phi_1(0, 0, 0) = -1 \neq 0$), yet $\nabla\phi_1(x) \neq 0$ at *every* point of the zero set $Z_{\phi_1} := \{x \in \mathbb{R}^3 \mid \phi_1(x) = 0\}$, so *Proposition: Smooth Division Lemma on Regular Level Sets* applies globally on $D_1 = \mathbb{R}^3$.
>2. Compute the unique global quotient $\theta_1 \in C^\infty(\mathbb{R}^3, \mathbb{R})$ satisfying $\psi_1 = \theta_1 \phi_1$ explicitly on $\{\phi_1 \neq 0\}$ and on $Z_{\phi_1}$, evaluate $\theta_1(1, 0, 0)$ and $\theta_1(\sqrt{2}, 0, 1)$, and verify $\nabla\psi_1(x_0) = \theta_1(x_0)\nabla\phi_1(x_0)$ on $Z_{\phi_1}$.
>3. Show that $\psi_2 \in C^1(\mathbb{R}^3, \mathbb{R})$ yields $\theta_2(x) = |\phi_1(x)| \in C^0(\mathbb{R}^3, \mathbb{R}) \setminus C^1(\mathbb{R}^3, \mathbb{R})$ (demonstrating sharpness of the $C^{k-1}$ regularity drop in *Proposition: Smooth Division Lemma on Regular Level Sets*), and prove that on the singular cone $\{\phi_0 = 0\}$, $\psi_0 \in C^1(\mathbb{R}^3, \mathbb{R})$ satisfies $\phi_0(x) = 0 \implies \psi_0(x) = 0$ yet admits *no* continuous quotient $\theta_0 \in C^0(\mathbb{R}^3, \mathbb{R})$ satisfying $\psi_0 = \theta_0 \phi_0$ near the conical apex $(0, 0, 0)$.
>
>**Solution:**
>**Step 1: Regularity of the Hyperboloid Zero Set $Z_{\phi_1}$:**
>Differentiating step 27 gives $\nabla\phi_1(x^1, x^2, x^3) = (2 x^1,\, 2 x^2,\, -2 x^3)$. At the origin, $\nabla\phi_1(0, 0, 0) = (0, 0, 0)$ while $\phi_1(0, 0, 0) = -1 \neq 0$. However, at any point $x \in Z_{\phi_1}$, one has $(x^1)^2 + (x^2)^2 = 1 + (x^3)^2 \ge 1$, so:
>$$
>\begin{gather}
>\|\nabla\phi_1(x)\|_2^2 = 4\bigl((x^1)^2 + (x^2)^2 + (x^3)^2\bigr) = 4\bigl(1 + 2(x^3)^2\bigr) \ge 4 > 0 \qquad \text{for all } x \in Z_{\phi_1}. \tag{29}
>\end{gather}
>$$
>Thus Hypothesis 2 of *Proposition: Smooth Division Lemma on Regular Level Sets* holds on all of $D_1 = \mathbb{R}^3$ despite the isolated critical point at the origin outside $Z_{\phi_1}$, as verified in step 29. For any $x \in Z_{\phi_1}$, $\psi_1(x) = \sin((x^3)^2 + 1) - \sin((x^3)^2 + 1) = 0$, verifying Hypothesis 1 as well.
>
>**Step 2: Explicit Global Gluing of $\theta_1 \in C^\infty(\mathbb{R}^3, \mathbb{R})$ and Interface Gradient Alignment:**
>Set $A(x) := (x^1)^2 + (x^2)^2$ and $B(x) := (x^3)^2 + 1$, so $\phi_1(x) = A(x) - B(x)$ and $\psi_1(x) = \sin A(x) - \sin B(x)$ in step 28. On the open complement $D_+ := \{\phi_1 \neq 0\} = \{A \neq B\}$, algebraic division uniquely determines:
>$$
>\begin{gather}
>\theta_1(x) = \frac{\sin A(x) - \sin B(x)}{A(x) - B(x)}. \tag{30}
>\end{gather}
>$$
>Applying the Newton–Leibniz formula to $t \mapsto \sin\bigl((1 - t)B(x) + t A(x)\bigr)$ on $[0, 1]$ yields the globally valid integral representation across all of $\mathbb{R}^3$ agreeing with step 30 on $D_+$:
>$$
>\begin{gather}
>\theta_1(x) = \int_0^1 \cos\Bigl((1 - t)\bigl((x^3)^2 + 1\bigr) + t\bigl((x^1)^2 + (x^2)^2\bigr)\Bigr)\,dt \in C^\infty(\mathbb{R}^3, \mathbb{R}), \tag{31}
>\end{gather}
>$$
>where $C^\infty$ smoothness follows by differentiation under the integral sign in [[Proof of Smooth Hadamard's Factorization Lemma]]. Along $Z_{\phi_1}$ where $A(x_0) = B(x_0) = (x_0^3)^2 + 1$, step 31 evaluates to $\theta_1(x_0) = \cos\bigl((x_0^3)^2 + 1\bigr)$, giving $\theta_1(1, 0, 0) = \cos(1) \approx 0.5403$ and $\theta_1(\sqrt{2}, 0, 1) = \cos(2) \approx -0.4161$. Computing $\nabla\psi_1(x_0)$ directly from step 28 at $x_0 \in Z_{\phi_1}$ gives:
>$$
>\begin{gather}
>\nabla\psi_1(x_0) = \bigl(2 x_0^1 \cos A(x_0),\; 2 x_0^2 \cos A(x_0),\; -2 x_0^3 \cos B(x_0)\bigr) = \cos\bigl((x_0^3)^2 + 1\bigr)\,\nabla\phi_1(x_0) = \theta_1(x_0)\,\nabla\phi_1(x_0). \tag{32}
>\end{gather}
>$$
>Step 32 confirms the interface gradient identity $\nabla\psi_1(x_0) = \theta_1(x_0)\nabla\phi_1(x_0)$ everywhere on $Z_{\phi_1}$.
>
>**Step 3: Regularity Sharpness ($\psi_2$) and Conical Apex Obstruction ($\psi_0$):**
>Because $s \mapsto s|s|$ lies in $C^1(\mathbb{R}, \mathbb{R})$ with continuous derivative $2|s| \in C^0(\mathbb{R}, \mathbb{R}) \setminus C^1(\mathbb{R}, \mathbb{R})$, $\psi_2 = \phi_1 |\phi_1|$ in step 28 belongs to $C^1(\mathbb{R}^3, \mathbb{R})$ and vanishes on $Z_{\phi_1}$. By uniqueness of continuous quotients across the dense set $D_+$ in [[Proof of the Smooth Division Lemma on Regular Level Sets]], the sole quotient is $\theta_2(x) = |\phi_1(x)|$, which lies in $C^0(\mathbb{R}^3, \mathbb{R})$ yet fails to be differentiable at $(1, 0, 0) \in Z_{\phi_1}$ because $\theta_2(1 + h, 0, 0) = |2h + h^2|$ has left slope $-2$ and right slope $+2$, proving that the drop from $C^k$ to $C^{k-1}$ in *Proposition: Smooth Division Lemma on Regular Level Sets* is sharp.
>
>On the singular cone $\phi_0(x) = (x^1)^2 + (x^2)^2 - (x^3)^2$, the apex $x = 0 \in Z_{\phi_0}$ has $\nabla\phi_0(0) = 0$, violating Hypothesis 2. The function $\psi_0(x) = \frac{x^1 x^3}{\|x\|_2^2}\phi_0(x)$ for $x \neq 0$ with $\psi_0(0) = 0$ satisfies $|\psi_0(x)| \le \|x\|_2^2$ near $0$ (so $\partial_i \psi_0(0) = 0$) and has homogeneous degree-$1$ first partial derivatives for $x \neq 0$ bounded by a constant multiple of $\|x\|_2 \to 0$ as $x \to 0$; hence $\psi_0 \in C^1(\mathbb{R}^3, \mathbb{R})$ and $\phi_0(x) = 0 \implies \psi_0(x) = 0$. On the dense open set $\{\phi_0 \neq 0\}$, any quotient $\theta_0$ must equal $\frac{\psi_0(x)}{\phi_0(x)} = \frac{x^1 x^3}{\|x\|_2^2}$. Evaluating along two radial sequences approaching $(0, 0, 0)$ inside $\{\phi_0 \neq 0\}$ gives:
>$$
>\begin{gather}
>\theta_0\!\left(\frac{1}{n},\, 0,\, 0\right) = 0 \longrightarrow 0, \qquad \theta_0\!\left(\frac{1}{n},\, 0,\, \frac{2}{n}\right) = \frac{2/n^2}{5/n^2} = \frac{2}{5} \longrightarrow \frac{2}{5} \neq 0, \tag{33}
>\end{gather}
>$$
>proving from step 33 that $\theta_0$ admits no continuous extension to $(0, 0, 0)$ and *Proposition: Smooth Division Lemma on Regular Level Sets* fails at the singular apex.

### Morse's Lemma, Critical-Point Isolation, and Index Invariance
Applying *Lemma: Smooth Hadamard's Factorization Lemma ($C^p$ Case)* twice near a nondegenerate critical point $x_0$ of $f \in C^p(G, \mathbb{R})$ ($p \ge 3$) writes $f(x_0 + z) - f(x_0) = \sum_{i, j = 1}^m z^i z^j h_{ij}(z)$ with symmetric $C^{p-2}$ coefficients satisfying $h_{ij}(0) = \frac{1}{2}\partial_{ij} f(x_0)$. Completing the square inductively via local $C^{p-2}$-diffeomorphisms absorbs all higher-order perturbations into nonlinear coordinate axes and reduces $f$ exactly to a canonical signed sum of squares whose negative count is the Morse index $k = n_-(H_f(x_0))$.

$$
\begin{align}
& \textbf{Theorem: Morse's Lemma} \\[5mm]
& \quad \text{Let } m \in \mathbb{N}, \text{ let } p \in \mathbb{N} \cup \{\infty\} \text{ with } p \ge 3, \text{ let } G \subseteq \mathbb{R}^m \text{ be an open set, let } f \in C^p(G, \mathbb{R}), \text{ and let } x_0 \in G \\[2mm]
& \quad \text{be a \textit{nondegenerate critical point} of } f \text{ (so } \nabla f(x_0) = 0 \text{ and } \det H_f(x_0) \neq 0\text{) with Morse index } k := n_- \in \{0, 1, \dots, m\} \\[2mm]
& \quad \text{(where } (n_+, n_-, 0) \text{ is the Sylvester inertia triple of the symmetric Hessian matrix } H_f(x_0)\text{).} \\[3.5mm]
& \quad \text{Then there exist an open neighborhood } V \subseteq \mathbb{R}^m \text{ of } 0 \in \mathbb{R}^m, \text{ an open neighborhood } U \subseteq G \text{ of } x_0, \\[2mm]
& \quad \text{and a } C^{p-2}\text{-diffeomorphism } g : V \to U \text{ (in particular, a } C^1\text{-diffeomorphism when } p = 3, \text{ and a } C^\infty\text{-diffeomorphism} \\[2mm]
& \quad \text{when } p = \infty\text{) satisfying } g(0) = x_0 \text{ such that for all } y = (y^1, \dots, y^m) \in V\text{:} \\[3.5mm]
& \qquad \qquad (f \circ g)(y) = f(x_0) - \sum_{i=1}^k (y^i)^2 + \sum_{i=k+1}^m (y^i)^2 = f(x_0) - \bigl[(y^1)^2 + \cdots + (y^k)^2\bigr] + \bigl[(y^{k+1})^2 + \cdots + (y^m)^2\bigr] \\[3.5mm]
& \quad \text{(where the first bracket is absent when } k = 0 \text{ and the second bracket is absent when } k = m\text{).}
\end{align}
$$
(see [[Proof of Morse's Lemma]])

##### Morse Coordinate Rectification ($k = 0$, $k = 1$) Versus Degenerate Monkey Saddle
```easy-tikz
title $\text{Morse Canonical Forms (} k = 0, \, k = 1 \text{) vs. Degenerate Monkey Saddle}$
xlabel $y^1 / x^1$
ylabel $y^2 / x^2$
show x from 0.0 to 12.0 and y from 0.0 to 8.0
axes on the edges
size 12 x 8
draw a circle at (2.0, 4.2) with radius 0.65, in teal, very thick
draw a circle at (2.0, 4.2) with radius 1.25, in teal, dashed
draw a point at (2.0, 4.2) with label $0 \; (k = 0)$, in teal
draw a point at (2.0, 2.2) with label $\text{Elliptic } (y^1)^2 + (y^2)^2 = c$, in teal
draw a point at (2.0, 6.2) with label $\text{Strict Min } (\det H_f > 0)$, in teal
draw a line from (4.7, 2.9) to (7.3, 5.5), in orange, dashed
draw a line from (4.7, 5.5) to (7.3, 2.9), in orange, dashed
plot 4.65 + 0.55*(x - 6.0)^2 from x = 5.0 to 7.0, in green, very thick
plot 3.75 - 0.55*(x - 6.0)^2 from x = 5.0 to 7.0, in green, very thick
draw a point at (6.0, 4.2) with label $0 \; (k = 1)$, in orange
draw a point at (6.0, 2.2) with label $\text{Hyperbolic } -(y^1)^2 + (y^2)^2 = c$, in orange
draw a point at (6.0, 6.2) with label $\text{Morse Saddle } (\det H_f < 0)$, in green
draw a line from (10.0, 2.75) to (10.0, 5.65), in red, dashed
draw a line from (8.7, 3.45) to (11.3, 4.95), in red, dashed
draw a line from (8.7, 4.95) to (11.3, 3.45), in red, dashed
draw a point at (10.0, 4.2) with label $0 \; (\det H_f = 0)$, in red
draw a point at (10.0, 2.2) with label $\text{Monkey Saddle } (x^1)^3 - 3x^1(x^2)^2 = 0$, in red
draw a point at (10.0, 6.2) with label $\text{6 Sectors (Morse Fails)}$, in red
```

>[!danger]+ Intuition: Absorbing Higher-Order Remainders into Nonlinear Axes
>Taylor's formula approximates $f(x_0 + z) - f(x_0)$ by the constant quadratic form $\frac{1}{2} z^{\mathrm{t}} H_f(x_0) z$ up to an error $o(\|z\|_2^2)$. Hadamard's factorization goes further by writing that difference *exactly* as $z^{\mathrm{t}} H(z) z$, where the symmetric matrix $H(z)$ varies smoothly with $z$ and equals $\frac{1}{2} H_f(x_0)$ at $z = 0$. Because $\det H(0) \neq 0$, the classical Lagrange completing-the-square algorithm from linear algebra can be carried out with smooth $z$-dependent coefficients $H_{ij}(z)$, slightly bending the coordinate axes at each step so that every cubic and higher-order term is swallowed into the square $(y^r)^2$ without altering the signature.

>[!warning]+ Warning: Failure of Morse's Lemma at Degenerate Critical Points and Low Regularity
>Both structural hypotheses in *Theorem: Morse's Lemma* are essential:
>1. **Degenerate critical points ($\det H_f(x_0) = 0$):** At the origin $(0, 0)$ of the monkey saddle $f(x^1, x^2) := (x^1)^3 - 3 x^1 (x^2)^2$, both $\nabla f(0, 0) = (0, 0)$ and $H_f(0, 0) = 0$, so $\det H_f(0, 0) = 0$. Its zero level set $\{f = 0\}$ consists of three intersecting lines dividing any neighborhood of $(0, 0)$ into six alternating positive and negative sectors, whereas every nondegenerate quadratic form in $\mathbb{R}^2$ produces either an isolated point ($k = 0$ or $k = 2$) or two intersecting lines bounding four sectors ($k = 1$). No local homeomorphism—and hence no local diffeomorphism—can carry six sectors onto zero or four sectors.
>2. **Regularity threshold $p \ge 3$ ($C^p \mapsto C^{p-2}$):** Two successive applications of Hadamard's factorization cost two orders of differentiation, reducing $f \in C^p$ to coefficients $h_{ij} \in C^{p-2}$. Requiring $p \ge 3$ ensures $p - 2 \ge 1$ so that the completing-the-square coordinate map $\Psi_r$ is at least $C^1$ and *Theorem: The Inverse Function Theorem in $\mathbb{R}^m$* produces a genuine $C^{p-2}$-diffeomorphism. For $f \in C^2$, $h_{ij}$ is merely $C^0$, and in dimensions $m \ge 2$ a $C^2$ function with a nondegenerate critical point need not admit a $C^1$-diffeomorphic Morse chart.

Nondegeneracy guarantees that critical points cannot accumulate onto $x_0$: either directly via *Theorem: The Inverse Function Theorem in $\mathbb{R}^m$* applied to $\nabla f \in C^1(G, \mathbb{R}^m)$ (valid even for $C^2$ functions), or via the canonical Morse coordinates when $p \ge 3$, $x_0$ stands alone inside an open neighborhood.

$$
\begin{align}
& \textbf{Corollary: Isolation of Nondegenerate Critical Points} \\[5mm]
& \quad \text{Let } m \in \mathbb{N}, \text{ let } G \subseteq \mathbb{R}^m \text{ be an open set, let } f \in C^2(G, \mathbb{R}) \text{ (in particular, } f \in C^p(G, \mathbb{R}) \text{ with } p \ge 3\text{),} \\[2mm]
& \quad \text{and let } x_0 \in G \text{ be a \textit{nondegenerate critical point} of } f \text{ (so } \nabla f(x_0) = 0 \text{ and } \det H_f(x_0) \neq 0\text{).} \\[3.5mm]
& \quad \text{Then } x_0 \text{ is an \textit{isolated critical point} of } f\text{: there exists an open neighborhood } U \subseteq G \text{ of } x_0 \text{ such that} \\[2mm]
& \quad x_0 \text{ is the unique critical point of } f \text{ in } U\text{, i.e.,} \\[3.5mm]
& \qquad \qquad \nabla f(x) \neq 0 \qquad \bigl(\text{equivalently, } df(x) \neq 0\bigr) \qquad \text{for all } x \in U \setminus \{x_0\}.
\end{align}
$$
(see [[Proof of Isolation of Nondegenerate Critical Points]])

Finally, matching the quadratic Taylor form of $f \circ g$ at $0$ against $\frac{1}{2} [J_g(0)]^{\mathrm{t}} H_f(x_0) J_g(0)$ shows by Sylvester's law of inertia that the Morse index $k$ is completely independent of which $C^1$-diffeomorphic chart brings $f$ into Morse canonical form, providing a complete topological classification of nondegenerate critical points into strict local minima ($k = 0$), strict local maxima ($k = m$), and nondegenerate saddles ($1 \le k \le m - 1$).

$$
\begin{align}
& \textbf{Corollary: Invariance of the Morse Index and Classification of Nondegenerate Critical Points} \\[5mm]
& \quad \text{Let } m \in \mathbb{N}, \text{ let } G \subseteq \mathbb{R}^m \text{ be an open set, let } f \in C^3(G, \mathbb{R}), \text{ and let } x_0 \in G \text{ be a} \\[2mm]
& \quad \text{nondegenerate critical point of } f. \text{ Then:} \\[3.5mm]
& \qquad \text{1. \textit{Invariance of the Morse Index:}} \quad \text{If } V_1, V_2 \subseteq \mathbb{R}^m \text{ are open neighborhoods of } 0 \text{ and} \\[2mm]
& \qquad \quad g_1 : V_1 \to U_1 \subseteq G, \text{ } g_2 : V_2 \to U_2 \subseteq G \text{ are any two } C^1\text{-diffeomorphisms onto open neighborhoods of } x_0 \\[2mm]
& \qquad \quad \text{with } g_1(0) = g_2(0) = x_0 \text{ bringing } f \text{ into Morse canonical form:} \\[3.5mm]
& \qquad \qquad (f \circ g_1)(y) = f(x_0) - \sum_{i=1}^{k_1} (y^i)^2 + \sum_{i=k_1+1}^m (y^i)^2 \quad (y \in V_1), \qquad (f \circ g_2)(z) = f(x_0) - \sum_{i=1}^{k_2} (z^i)^2 + \sum_{i=k_2+1}^m (z^i)^2 \quad (z \in V_2), \\[3.5mm]
& \qquad \quad \text{then } k_1 = k_2, \text{ and this common integer equals the negative inertia index } n_- \text{ of } H_f(x_0) \\[2mm]
& \qquad \quad \text{(in particular, the Morse index is invariant under any } C^1\text{-diffeomorphic change of local coordinates).} \\[3.5mm]
& \qquad \text{2. \textit{Local Classification by Morse Index } } k \in \{0, 1, \dots, m\}\text{:} \\[2mm]
& \qquad \quad \text{(a) If } k = 0 \text{ (} H_f(x_0) \succ 0 \text{), then } x_0 \text{ is a \textit{strict local minimum}} \text{ of } f. \\[2mm]
& \qquad \quad \text{(b) If } k = m \text{ (} H_f(x_0) \prec 0 \text{), then } x_0 \text{ is a \textit{strict local maximum}} \text{ of } f. \\[2mm]
& \qquad \quad \text{(c) If } 1 \le k \le m - 1 \text{ (} H_f(x_0) \text{ indefinite), then } x_0 \text{ is a \textit{nondegenerate saddle point}} \text{ (neither a local} \\[2mm]
& \qquad \qquad \text{minimum nor a local maximum), and in any Morse chart } g : V \to U \text{ there exist a } k\text{-dimensional} \\[2mm]
& \qquad \qquad \text{subspace slice on which } f \circ g \text{ attains a strict local maximum at } 0 \text{ and an } (m - k)\text{-dimensional} \\[2mm]
& \qquad \qquad \text{complementary slice on which } f \circ g \text{ attains a strict local minimum at } 0.
\end{align}
$$
(see [[Proof of Invariance of the Morse Index]])

>[!example]- Example: Double-Well Conformational Free-Energy Landscape, Morse Index, and Pitchfork Bifurcation (Molecular Biophysics)
>**Premise:** In molecular biophysics, the effective dimensionless conformational free-energy landscape $V_\mu : \mathbb{R}^2 \to \mathbb{R}$ (in units of $k_B T$) of a macromolecular side-chain transition parameterized by backbone coordinate $x^1 \in \mathbb{R}$, coupled dihedral angle $x^2 \in \mathbb{R}$, and solvent-polarity control parameter $\mu \in \mathbb{R}$ is given by:
>$$
>\begin{gather}
>V_\mu(x^1, x^2) := \frac{1}{4}(x^1)^4 - \frac{\mu}{2}(x^1)^2 + \frac{1}{2}(x^1 + x^2)^2. \tag{34}
>\end{gather}
>$$
>1. Find all critical points of $V_\mu$ as a function of $\mu \in \mathbb{R}$, compute the Hessian matrix $H_{V_\mu}(x)$ at every critical point, determine which critical points are nondegenerate or degenerate via *Definition: Nondegenerate and Degenerate Critical Points*, and apply *Theorem: Morse's Lemma* and *Corollary: Invariance of the Morse Index and Classification of Nondegenerate Critical Points* to classify the critical points across the three regimes $\mu < 0$, $\mu = 0$, and $\mu > 0$.
>2. For $\mu = 4$, construct explicit closed-form $C^\infty$ Morse coordinate diffeomorphisms $g_0$ around the transition-state saddle $p_0 = (0, 0)$ (Morse index $k = 1$) and $g_+$ around the conformational well $p_+ = (2, -2)$ (Morse index $k = 0$), and verify directly by matrix congruence at $0$ that each Morse index matches $n_-(H_{V_4})$ independently of the coordinate chart.
>3. Explain why *Theorem: Morse's Lemma* breaks down at $p_0 = (0, 0)$ when $\mu = 0$ (pitchfork bifurcation), and verify *Corollary: Isolation of Nondegenerate Critical Points* for $\mu = 4$.
>
>**Solution:**
>**Step 1: Critical Points, Hessians, and Regimes Across $\mu \in \mathbb{R}$:**
>Because $V_\mu$ in step 34 is a polynomial on $\mathbb{R}^2$, $V_\mu \in C^\infty(\mathbb{R}^2, \mathbb{R})$. Differentiating step 34 partially yields:
>$$
>\begin{gather}
>\partial_1 V_\mu(x^1, x^2) = (x^1)^3 + (1 - \mu)x^1 + x^2, \qquad \partial_2 V_\mu(x^1, x^2) = x^1 + x^2, \qquad H_{V_\mu}(x^1, x^2) = \begin{pmatrix} 3(x^1)^2 + 1 - \mu & 1 \\ 1 & 1 \end{pmatrix}. \tag{35}
>\end{gather}
>$$
>Setting $\nabla V_\mu = 0$ in step 35 forces $x^2 = -x^1$ from $\partial_2 V_\mu = 0$, reducing $\partial_1 V_\mu = 0$ to $x^1\bigl((x^1)^2 - \mu\bigr) = 0$.
>- **Regime $\mu < 0$:** The unique critical point is $p_0 = (0, 0)$. In step 35, $H_{V_\mu}(0, 0) = \begin{pmatrix} 1 - \mu & 1 \\ 1 & 1 \end{pmatrix}$ has leading principal minors $\Delta_1 = 1 - \mu > 0$ and $\Delta_2 = \det H_{V_\mu}(0, 0) = -\mu > 0$. By Sylvester's Criterion in [[Chapter 4 - The Basic Facts of Differential Calculus of Real-Valued Functions of Several Variables]], $H_{V_\mu}(0, 0) \succ 0$ is nondegenerate with Morse index $k = 0$: $p_0$ is a strict local (and global) minimum representing a single native fold.
>- **Regime $\mu = 0$:** $p_0 = (0, 0)$ remains the sole critical point, yet step 35 gives $H_{V_0}(0, 0) = \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$ with $\det H_{V_0}(0, 0) = 0$, so $p_0$ is *degenerate*.
>- **Regime $\mu > 0$:** Three distinct critical points emerge: $p_0 = (0, 0)$ and $p_\pm := (\pm\sqrt{\mu}, \mp\sqrt{\mu})$. At $p_0 = (0, 0)$, $\det H_{V_\mu}(0, 0) = -\mu < 0$, so $p_0$ is nondegenerate with indefinite Hessian (inertia $(1, 1, 0)$, Morse index $k = 1$), marking a transition-state saddle. At $p_\pm$, $3(x^1)^2 + 1 - \mu = 2\mu + 1$, giving $\Delta_1 = 2\mu + 1 > 0$ and $\Delta_2 = (2\mu + 1) - 1 = 2\mu > 0$, so $p_\pm$ are nondegenerate strict local minima with Morse index $k = 0$ (two bistable folded states).
>
>**Step 2: Explicit Closed-Form Morse Diffeomorphisms at $\mu = 4$:**
>At $\mu = 4$, step 34 becomes $V_4(x^1, x^2) = \frac{1}{4}(x^1)^4 - 2(x^1)^2 + \frac{1}{2}(x^1 + x^2)^2$, with critical points $p_0 = (0, 0)$ ($V_4(0, 0) = 0$) and $p_\pm = (\pm 2, \mp 2)$ ($V_4(p_\pm) = -4$).
>- **Saddle Chart Around $p_0 = (0, 0)$ ($k = 1$):** Restrict to the open strip $U_0 := (-2, 2) \times \mathbb{R}$, where $2 - \frac{1}{4}(x^1)^2 > 1 > 0$, and define $\Psi_0(x^1, x^2) := \bigl(x^1\sqrt{2 - \frac{1}{4}(x^1)^2},\; \frac{1}{\sqrt{2}}(x^1 + x^2)\bigr) \in C^\infty(U_0, \mathbb{R}^2)$. Direct algebra gives $(y^1)^2 = 2(x^1)^2 - \frac{1}{4}(x^1)^4 = 4 - \bigl(2 - \frac{1}{2}(x^1)^2\bigr)^2 \in [0, 4)$ on $U_0$, with $2 - \frac{1}{2}(x^1)^2 > 0$. Setting $V_0 := (-2, 2) \times \mathbb{R}$, the explicit $C^\infty$ inverse $g_0 = \Psi_0^{-1} : V_0 \to U_0$ is:
>  $$
>  \begin{gather}
>  g_0(y^1, y^2) = \left(\frac{y^1}{\sqrt{1 + \frac{1}{2}\sqrt{4 - (y^1)^2}}},\;\; \sqrt{2}\,y^2 - \frac{y^1}{\sqrt{1 + \frac{1}{2}\sqrt{4 - (y^1)^2}}}\right), \tag{36}
>  \end{gather}
>  $$
>  yielding $(V_4 \circ g_0)(y^1, y^2) = -(y^1)^2 + (y^2)^2$ everywhere on $V_0$ from step 36. Computing $J_{g_0}(0, 0) = \begin{pmatrix} \frac{1}{\sqrt{2}} & 0 \\ -\frac{1}{\sqrt{2}} & \sqrt{2} \end{pmatrix}$ ($\det = 1$) and $H_{V_4}(0, 0) = \begin{pmatrix} -3 & 1 \\ 1 & 1 \end{pmatrix}$ from step 35 gives the exact congruence:
>  $$
>  \begin{gather}
>  \frac{1}{2}\bigl[J_{g_0}(0, 0)\bigr]^{\mathrm{t}} H_{V_4}(0, 0)\,J_{g_0}(0, 0) = \frac{1}{2}\begin{pmatrix} \frac{1}{\sqrt{2}} & -\frac{1}{\sqrt{2}} \\ 0 & \sqrt{2} \end{pmatrix}\begin{pmatrix} -3 & 1 \\ 1 & 1 \end{pmatrix}\begin{pmatrix} \frac{1}{\sqrt{2}} & 0 \\ -\frac{1}{\sqrt{2}} & \sqrt{2} \end{pmatrix} = \begin{pmatrix} -1 & 0 \\ 0 & 1 \end{pmatrix}, \tag{37}
>  \end{gather}
>  $$
>  confirming Morse index $k = 1 = n_-(H_{V_4}(0, 0))$ via step 37 and *Corollary: Invariance of the Morse Index and Classification of Nondegenerate Critical Points*.
>- **Conformational Well Chart Around $p_+ = (2, -2)$ ($k = 0$):** Writing $x = (2 + z^1, -2 + z^2)$ on $U_+ := (0, \infty) \times \mathbb{R}$ expresses $V_4(2 + z^1, -2 + z^2) - V_4(2, -2) = \frac{1}{4}\bigl((2 + z^1)^2 - 4\bigr)^2 + \frac{1}{2}(z^1 + z^2)^2 = \bigl(\frac{1}{2} z^1(z^1 + 4)\bigr)^2 + \bigl(\frac{1}{\sqrt{2}}(z^1 + z^2)\bigr)^2$. On $V_+ := (-2, \infty) \times \mathbb{R}$, the explicit $C^\infty$-diffeomorphism
>  $$
>  \begin{gather}
>  g_+(w^1, w^2) = \left(\sqrt{4 + 2 w^1},\;\; -2 + \sqrt{2}\,w^2 - \bigl(-2 + \sqrt{4 + 2 w^1}\bigr)\right) = \left(\sqrt{4 + 2 w^1},\;\; \sqrt{2}\,w^2 - \sqrt{4 + 2 w^1}\right) \tag{38}
>  \end{gather}
>  $$
>  satisfies $g_+(0, 0) = (2, -2)$ and $(V_4 \circ g_+)(w^1, w^2) = -4 + (w^1)^2 + (w^2)^2$ by step 38, with $J_{g_+}(0, 0) = \begin{pmatrix} \frac{1}{2} & 0 \\ -\frac{1}{2} & \sqrt{2} \end{pmatrix}$ and $\frac{1}{2}[J_{g_+}(0, 0)]^{\mathrm{t}} \begin{pmatrix} 9 & 1 \\ 1 & 1 \end{pmatrix} J_{g_+}(0, 0) = I_2$, confirming Morse index $k = 0 = n_-(H_{V_4}(2, -2))$.
>
>**Step 3: Breakdown at $\mu = 0$ and Critical-Point Isolation at $\mu = 4$:**
>At $\mu = 0$, $V_0(t, -t) = \frac{1}{4} t^4$ along the null eigenvector $v = (1, -1)^{\mathrm{t}}$ of $H_{V_0}(0, 0)$. If a $C^1$-diffeomorphism $g$ satisfied $(V_0 \circ g)(y) = \pm(y^1)^2 \pm (y^2)^2$, the congruence formula in *Corollary: Invariance of the Morse Index and Classification of Nondegenerate Critical Points* would force $\frac{1}{2}[J_g(0)]^{\mathrm{t}} H_{V_0}(0, 0) J_g(0) = \operatorname{diag}(\pm 1, \pm 1)$, contradicting $\det H_{V_0}(0, 0) = 0$. Conversely, for $\mu = 4$, all three critical points $p_0 = (0, 0)$ and $p_\pm = (\pm 2, \mp 2)$ are nondegenerate and isolated (here separated by $\|p_+ - p_0\|_2 = 2\sqrt{2}$), satisfying *Corollary: Isolation of Nondegenerate Critical Points*.

---
# References and Further Reading
##### [[Chapter 6 - Some Corollaries of the Implicit Function Theorem|Chapter 6: Some Corollaries of the Implicit Function Theorem]]
- **Inverse Function Theorem** · [Inverse Function Theorem](https://en.wikipedia.org/wiki/Inverse_function_theorem) (*Wikipedia*) — `[Alternative Proof]` Covers local diffeomorphisms, Jacobian invertibility, and direct proofs independent of or dual to the Implicit Function Theorem.
- **Local Invertibility Reference** · [Inverse Function Theorem](https://mathworld.wolfram.com/InverseFunctionTheorem.html) (*Eric W. Weisstein, Wolfram MathWorld*) — `[Context]` Concise reference for local diffeomorphism existence and derivative inversion $(f^{-1})'(y) = [f'(x)]^{-1}$.
- **Constant Rank Theorem** · [Constant Rank Theorem](https://en.wikipedia.org/wiki/Constant_rank_theorem) (*Wikipedia*) — `[Deeper Rigor]` Formalizes canonical local normal forms for smooth mappings of constant Jacobian rank.
- **Morse's Lemma & Critical Point Index** · [Morse Theory](https://en.wikipedia.org/wiki/Morse_theory) (*Wikipedia*) — `[Further Reading]` Contextualizes Morse's Lemma, nondegenerate critical point isolation, and invariance of the Morse index.
