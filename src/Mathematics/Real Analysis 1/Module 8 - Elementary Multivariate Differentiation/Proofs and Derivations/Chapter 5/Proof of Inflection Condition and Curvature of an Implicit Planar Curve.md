---
dg-publish: true
---
Let $U \subseteq \mathbb{R}^2$ be an open set, let $F \in C^2(U, \mathbb{R})$, and let $(x_0, y_0) \in U$ be a noncritical point lying on the implicit planar curve $F(x, y) = 0$, so that $F(x_0, y_0) = 0$ and $\nabla F(x_0, y_0) = \bigl(\partial_x F(x_0, y_0),\, \partial_y F(x_0, y_0)\bigr) \neq (0, 0)$ (by the [[Chapter 3 - The Basic Laws of Multivariate Differentiation|basic laws]] and [[Chapter 4 - The Basic Facts of Multivariate Differentiation|basic facts]] of multivariate differentiation). Define the symmetric second-order differential form at $(x_0, y_0)$ by:
$$
\begin{gather}
Q_F(x_0, y_0) := \Bigl(\partial_{xx} F\,(\partial_y F)^2 - 2\,\partial_{xy} F\,(\partial_x F)(\partial_y F) + \partial_{yy} F\,(\partial_x F)^2\Bigr)(x_0, y_0). \tag{1}
\end{gather}
$$
Because $\nabla F(x_0, y_0) \neq (0, 0)$, at least one of the two first partial derivatives $\partial_y F(x_0, y_0)$ and $\partial_x F(x_0, y_0)$ is non-zero, and $\|\nabla F(x_0, y_0)\|_2 = \sqrt{(\partial_x F(x_0, y_0))^2 + (\partial_y F(x_0, y_0))^2} > 0$.

First establish the local $C^2$ graph representation and second derivative in both non-vanishing coordinate regimes:
- **Regime 1 ($\partial_y F(x_0, y_0) \neq 0$):** Because $F \in C^2(U, \mathbb{R})$, $F(x_0, y_0) = 0$, and $\partial_y F(x_0, y_0) \neq 0$, the [[Proof of the Elementary Implicit Function Theorem in Two Variables|Elementary Implicit Function Theorem in Two Variables]] produces an open rectangle $I_x \times I_y \subseteq U$ containing $(x_0, y_0)$ (on which $\partial_y F \neq 0$ everywhere) together with a unique $C^2$ function $f : I_x \to I_y$ resolving $F(x, y) = 0 \iff y = f(x)$ on $I_x \times I_y$, with $f(x_0) = y_0$ and $f'(x_0) = -\frac{\partial_x F(x_0, y_0)}{\partial_y F(x_0, y_0)}$. Applying Part 3 of the [[Proof of Higher-Order Smoothness and Second Derivative of Implicit Mappings|higher-order smoothness and second derivative theorem for implicit mappings]] ($m = n = 1$, $p = 2$) at $x_0$ together with step 1 yields:
  $$
  \begin{gather}
  f''(x_0) = -\frac{\partial_{xx} F\,(\partial_y F)^2 - 2\,\partial_{xy} F\,(\partial_x F)(\partial_y F) + \partial_{yy} F\,(\partial_x F)^2}{(\partial_y F)^3}(x_0, y_0) = -\frac{Q_F(x_0, y_0)}{\bigl(\partial_y F(x_0, y_0)\bigr)^3}. \tag{2}
  \end{gather}
  $$
- **Regime 2 ($\partial_x F(x_0, y_0) \neq 0$):** Define the swapped open domain $\widetilde{U} := \{(y, x) \in \mathbb{R}^2 \mid (x, y) \in U\}$ (open in $\mathbb{R}^2$ by the [[Proof of the Topological Open-Preimage Characterization of Continuity|topological open-preimage characterization of continuity]] applied to the continuous reflection $(y, x) \mapsto (x, y)$) and the swapped function $\widetilde{F}(y, x) := F(x, y) \in C^2(\widetilde{U}, \mathbb{R})$. Because $\widetilde{F}(y_0, x_0) = 0$ and $\partial_x \widetilde{F}(y_0, x_0) = \partial_x F(x_0, y_0) \neq 0$, the [[Proof of the Elementary Implicit Function Theorem in Two Variables|Elementary Implicit Function Theorem in Two Variables]] yields an open rectangle $J_y \times J_x \subseteq \widetilde{U}$ containing $(y_0, x_0)$ and a unique $C^2$ function $g : J_y \to J_x$ resolving $F(x, y) = 0 \iff x = g(y)$ on $J_x \times J_y$, with $g(y_0) = x_0$ and $g'(y_0) = -\frac{\partial_y F(x_0, y_0)}{\partial_x F(x_0, y_0)}$. By Part 3 of the [[Proof of Higher-Order Smoothness and Second Derivative of Implicit Mappings|higher-order smoothness and second derivative theorem for implicit mappings]] applied to $\widetilde{F}$ and [[Proof of Clairaut's Theorem on Mixed Partial Derivatives|Clairaut's Theorem on Mixed Partial Derivatives]] ($\partial_{yx} F(x_0, y_0) = \partial_{xy} F(x_0, y_0)$), the numerator coincides with step 1:
  $$
  \begin{gather}
  g''(y_0) = -\frac{\partial_{yy} F\,(\partial_x F)^2 - 2\,\partial_{yx} F\,(\partial_y F)(\partial_x F) + \partial_{xx} F\,(\partial_y F)^2}{(\partial_x F)^3}(x_0, y_0) = -\frac{Q_F(x_0, y_0)}{\bigl(\partial_x F(x_0, y_0)\bigr)^3}. \tag{3}
  \end{gather}
  $$

---
# Proposition 1
Assume that $(x_0, y_0)$ is a point of inflection of the local $C^2$ implicit curve.

- If $\partial_y F(x_0, y_0) \neq 0$ and the local representation $y = f(x)$ has an inflection point at $(x_0, f(x_0)) = (x_0, y_0)$, then $f \in C^2(I_x, \mathbb{R})$ ensures that $f''(x_0)$ exists as a finite real number. Applying the [[Proof of Necessary Condition for an Inflection Point|necessary condition for an inflection point]] forces $f''(x_0) = 0$. Substituting $f''(x_0) = 0$ into step 2 and multiplying by $-\bigl(\partial_y F(x_0, y_0)\bigr)^3 \neq 0$ gives $Q_F(x_0, y_0) = 0$.
- Symmetrically, if $\partial_x F(x_0, y_0) \neq 0$ (which necessarily holds whenever $\partial_y F(x_0, y_0) = 0$, since $\nabla F(x_0, y_0) \neq (0, 0)$) and the local representation $x = g(y)$ has an inflection point at $(y_0, g(y_0)) = (y_0, x_0)$, then $g \in C^2(J_y, \mathbb{R})$ ensures $g''(y_0)$ exists in $\mathbb{R}$, so the [[Proof of Necessary Condition for an Inflection Point|necessary condition for an inflection point]] forces $g''(y_0) = 0$. Substituting $g''(y_0) = 0$ into step 3 and multiplying by $-\bigl(\partial_x F(x_0, y_0)\bigr)^3 \neq 0$ again gives $Q_F(x_0, y_0) = 0$.

---
# Proposition 2
First suppose $\partial_y F(x_0, y_0) \neq 0$, so Regime 1 provides the local $C^2$ graph $y = f(x)$ with $f'(x_0) = -\frac{\partial_x F(x_0, y_0)}{\partial_y F(x_0, y_0)}$ and step 2. By the [[Proof of Differential Curvature and Geometric Osculation of Planar Curves|differential curvature formula for planar curves]], the signed curvature $k(x_0)$ of $y = f(x)$ at $x_0$ is:
$$
\begin{gather}
k(x_0) = \frac{f''(x_0)}{\bigl(1 + [f'(x_0)]^2\bigr)^{3/2}}. \tag{4}
\end{gather}
$$
Evaluating the denominator in step 4 yields:
$$
\begin{gather}
1 + [f'(x_0)]^2 = 1 + \frac{\bigl(\partial_x F(x_0, y_0)\bigr)^2}{\bigl(\partial_y F(x_0, y_0)\bigr)^2} = \frac{\bigl(\partial_x F(x_0, y_0)\bigr)^2 + \bigl(\partial_y F(x_0, y_0)\bigr)^2}{\bigl(\partial_y F(x_0, y_0)\bigr)^2} = \frac{\|\nabla F(x_0, y_0)\|_2^2}{\bigl|\partial_y F(x_0, y_0)\bigr|^2}, \tag{5}
\end{gather}
$$
so that raising step 5 to the $3/2$ power gives $\bigl(1 + [f'(x_0)]^2\bigr)^{3/2} = \frac{\|\nabla F(x_0, y_0)\|_2^3}{|\partial_y F(x_0, y_0)|^3}$. Writing $\bigl(\partial_y F(x_0, y_0)\bigr)^3 = \operatorname{sgn}\bigl(\partial_y F(x_0, y_0)\bigr)\,\bigl|\partial_y F(x_0, y_0)\bigr|^3$ (with $\frac{1}{\operatorname{sgn}(\partial_y F(x_0, y_0))} = \operatorname{sgn}\bigl(\partial_y F(x_0, y_0)\bigr) \in \{-1, +1\}$) and substituting step 2 and step 5 into step 4 yields:
$$
\begin{align}
k(x_0) &= -\frac{Q_F(x_0, y_0)}{\operatorname{sgn}\bigl(\partial_y F(x_0, y_0)\bigr)\,\bigl|\partial_y F(x_0, y_0)\bigr|^3} \cdot \frac{\bigl|\partial_y F(x_0, y_0)\bigr|^3}{\|\nabla F(x_0, y_0)\|_2^3} \nonumber \\[2mm]
&= -\operatorname{sgn}\bigl(\partial_y F(x_0, y_0)\bigr)\,\frac{Q_F(x_0, y_0)}{\bigl((\partial_x F(x_0, y_0))^2 + (\partial_y F(x_0, y_0))^2\bigr)^{3/2}}, \tag{6}
\end{align}
$$
establishing the signed curvature formula. Taking absolute values in step 6 (using $|\operatorname{sgn}(\partial_y F(x_0, y_0))| = 1$) gives the unsigned geometric curvature:
$$
\begin{gather}
\kappa(x_0, y_0) = |k(x_0)| = \frac{|Q_F(x_0, y_0)|}{\|\nabla F(x_0, y_0)\|_2^3} = \frac{\bigl|\partial_{xx} F\,(\partial_y F)^2 - 2\,\partial_{xy} F\,(\partial_x F)(\partial_y F) + \partial_{yy} F\,(\partial_x F)^2\bigr|}{\bigl((\partial_x F)^2 + (\partial_y F)^2\bigr)^{3/2}}(x_0, y_0). \tag{7}
\end{gather}
$$

When $\partial_y F(x_0, y_0) = 0$, noncriticality $\nabla F(x_0, y_0) \neq (0, 0)$ forces $\partial_x F(x_0, y_0) \neq 0$, so Regime 2 applies and produces the local $C^2$ graph $x = g(y)$ with $g'(y_0) = -\frac{\partial_y F(x_0, y_0)}{\partial_x F(x_0, y_0)}$ and step 3. Under the coordinate-swapping orthogonal reflection $(x, y) \mapsto (y, x)$, Euclidean arc length $ds = \sqrt{(dx)^2 + (dy)^2}$ and the magnitude of tangent-angle rotation are preserved, so the [[Proof of Differential Curvature and Geometric Osculation of Planar Curves|differential curvature formula for planar curves]] gives the unsigned geometric curvature $\kappa(x_0, y_0) = \frac{|g''(y_0)|}{(1 + [g'(y_0)]^2)^{3/2}}$. Repeating the algebraic simplification of step 5 and step 6 with $x$ and $y$ interchanged—using $1 + [g'(y_0)]^2 = \frac{\|\nabla F(x_0, y_0)\|_2^2}{|\partial_x F(x_0, y_0)|^2}$ and step 3—produces:
$$
\begin{gather}
\kappa(x_0, y_0) = \frac{|g''(y_0)|}{\bigl(1 + [g'(y_0)]^2\bigr)^{3/2}} = \frac{|Q_F(x_0, y_0)|}{\bigl|\partial_x F(x_0, y_0)\bigr|^3} \cdot \frac{\bigl|\partial_x F(x_0, y_0)\bigr|^3}{\|\nabla F(x_0, y_0)\|_2^3} = \frac{|Q_F(x_0, y_0)|}{\|\nabla F(x_0, y_0)\|_2^3}, \tag{8}
\end{gather}
$$
matching step 7 identically (and confirming invariance of $\kappa(x_0, y_0)$ whenever both partial derivatives are non-zero).
$$\textbf{Q.E.D.}$$
