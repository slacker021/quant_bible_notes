---
dg-publish: true
---
# Statement of the Problem and the Elementary Two-Variable Case
Equations of the form $F(x, y) = 0$ appear throughout analysis, geometry, and mechanics whenever variables are coupled by constraints rather than written in explicit functional form $y = f(x)$. In [[Chapter 3 - The Basic Laws of Differentiation]], the tangent space and the differential of a mapping capture local linear behavior; the central task of the implicit function theory is to determine precisely when a nonlinear system $F(x, y) = 0$ near a known solution $(x_0, y_0)$ admits a local functional resolution $y = f(x)$, whether that resolution is unique, and what degree of smoothness it inherits from $F$.

### Implicit Relations, Tangent Linearization, and Local Resolution
Consider the unit-circle relation $F(x, y) := x^2 + y^2 - 1 = 0$ on $\mathbb{R}^2$ (a [[Chapter 3 - The Basic Laws of Differentiation|level set]] of $F$). Globally, the full circle fails the vertical-line test and cannot be represented as the graph of a single function $y = f(x)$ over $[-1, 1]$ ([[Chapter 4 - The Basic Facts of Differential Calculus of Real-Valued Functions of Several Variables]]). Near a point $(x_0, y_0)$ on the circle with $y_0 \neq 0$—such as $(0, 1)$ or $(0, -1)$—the relation nevertheless resolves uniquely inside a small open product rectangle (an [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|open interval]] product $I_x \times I_y$) into the smooth graph $y = +\sqrt{1 - x^2}$ or $y = -\sqrt{1 - x^2}$. By contrast, near $(\pm 1, 0)$ where $y_0 = 0$, the circle admits a vertical tangent: every neighborhood of $(1, 0)$ contains points $x < 1$ with two solutions $\pm\sqrt{1 - x^2}$ and points $x > 1$ with none. Linearizing $F(x, y) = 0$ at $(x_0, y_0)$ via its differential yields:
$$
\begin{gather}
\frac{\partial F}{\partial x}(x_0, y_0)(x - x_0) + \frac{\partial F}{\partial y}(x_0, y_0)(y - y_0) = 0, \tag{1}
\end{gather}
$$
which solves uniquely for the linear increment $y - y_0$ in terms of $x - x_0$ if and only if $\frac{\partial F}{\partial y}(x_0, y_0) \neq 0$. At $(x_0, y_0) = (\pm 1, 0)$ on the circle, $\frac{\partial F}{\partial y}(\pm 1, 0) = 2(0) = 0$, explaining why the linear problem in step 1 becomes singular precisely at the vertical tangents. Formalizing both local satisfaction of $F(x, f(x)) = 0$ and complete graph equivalence on a product neighborhood yields the foundational definition.

$$
\begin{align}
& \textbf{Definition: Implicitly Defined Function (Local Resolution of a System of Equations)} \\[5mm]
& \quad \text{Let } m, n \in \mathbb{N}, \text{ let } U \subseteq \mathbb{R}^m \times \mathbb{R}^n \cong \mathbb{R}^{m+n} \text{ be an open set, let } F = (F^1, \dots, F^n) : U \to \mathbb{R}^n \\[2mm]
& \quad \text{be a mapping, and let } (x_0, y_0) \in U \text{ with } x_0 = (x_0^1, \dots, x_0^m) \in \mathbb{R}^m \text{ and } y_0 = (y_0^1, \dots, y_0^n) \in \mathbb{R}^n \\[2mm]
& \quad \text{be a solution of the system } F(x, y) = 0 \text{ (i.e., } F(x_0, y_0) = 0\text{).} \\[3.5mm]
& \qquad \text{1. \textit{Local Implicit Function:}} \quad \text{A mapping } f : W_x \to W_y \text{ defined on an open neighborhood } W_x \subseteq \mathbb{R}^m \\[2mm]
& \qquad \quad \text{of } x_0 \text{ into an open neighborhood } W_y \subseteq \mathbb{R}^n \text{ of } y_0 \text{ with } W_x \times W_y \subseteq U \text{ is said to be} \\[2mm]
& \qquad \quad \text{\textit{implicitly defined} by the system } F(x, y) = 0 \text{ on } W_x \times W_y \text{ if } f(x_0) = y_0 \text{ and:} \\[3.5mm]
& \qquad \qquad F\bigl(x, f(x)\bigr) = 0 \qquad \text{for all } x \in W_x. \\[3.5mm]
& \qquad \text{2. \textit{Unique Local Resolution (Graph Equivalence):}} \quad \text{The system } F(x, y) = 0 \text{ is \textit{uniquely resolved}} \\[2mm]
& \qquad \quad \text{for } y \text{ in terms of } x \text{ on a product neighborhood } I = I_x^m \times I_y^n \subseteq U \text{ of } (x_0, y_0) \text{ if there exists} \\[2mm]
& \qquad \quad \text{a mapping } f : I_x^m \to I_y^n \text{ such that for every } (x, y) \in I_x^m \times I_y^n: \\[3.5mm]
& \qquad \qquad F(x, y) = 0 \iff y = f(x). \\[3.5mm]
& \qquad \quad \text{Equivalently, the portion of the zero level set } F^{-1}(\{0\}) \cap (I_x^m \times I_y^n) \text{ coincides identically with the graph} \\[2mm]
& \qquad \quad \Gamma_f = \bigl\{(x, f(x)) \mid x \in I_x^m\bigr\}, \text{ and for each } x \in I_x^m \text{ the equation } F(x, y) = 0 \text{ has the unique solution } y = f(x) \in I_y^n.
\end{align}
$$

>[!danger]+ Intuition: Local Projection of Level Curves Versus Global Graph Failure
>An implicit equation $F(x, y) = 0$ carves out a zero level set in $\mathbb{R}^m \times \mathbb{R}^n$ before any coordinate is designated as dependent or independent. Asking whether $y$ is an implicit function of $x$ asks whether a sufficiently small open window $I_x^m \times I_y^n$ centered at $(x_0, y_0)$ isolates a single sheet of that level set whose orthogonal projection onto $I_x^m$ is one-to-one and onto. On that restricted window, every vertical fiber $\{x\} \times I_y^n$ pierces the zero set at a single height $y = f(x)$, turning the abstract constraint $F(x, y) = 0$ into a genuine graph $\Gamma_f$.

>[!warning]+ Warning: Vertical Tangents and Discontinuous Selectors Break Global Implicit Graphs
>Two distinct obstructions prevent $F(x, y) = 0$ from defining a unique smooth function globally on arbitrary neighborhoods:
>1. **Non-uniqueness without a target box and continuity:** On $F(x, y) = x^2 + y^2 - 1 = 0$, the equation $F(x, f(x)) = 0$ holds on $[-1, 1]$ not only for the two continuous branches $\pm\sqrt{1 - x^2}$, but also for infinitely many discontinuous selectors such as:
>
>$$
>\begin{gather}
>\tilde{f}(x) := \begin{cases} +\sqrt{1 - x^2}, & x \in [-1, 1] \cap \mathbb{Q}, \\ -\sqrt{1 - x^2}, & x \in [-1, 1] \setminus \mathbb{Q}. \end{cases} \tag{2}
>\end{gather}
>$$
>
>Requiring graph equivalence $F(x, y) = 0 \iff y = f(x)$ inside a localized target neighborhood $I_y^n$ (such as $I_y = (0, 2)$ around $(0, 1)$) rules out the lower branch $-\sqrt{1 - x^2}$ and eliminates pathological selectors like step 2.
>2. **Failure at vertical tangents ($\partial_y F = 0$):** At $(1, 0)$ on the unit circle, $\partial_y F(1, 0) = 0$ while $\partial_x F(1, 0) = 2 \neq 0$. No open rectangle $I_x \times I_y$ around $(1, 0)$ resolves $y$ as a single-valued function of $x$, even though swapping coordinate roles resolves $x = \sqrt{1 - y^2}$ smoothly near $(1, 0)$.

### The Elementary Implicit Function Theorem in Two Variables
Before treating general nonlinear systems in $\mathbb{R}^m \times \mathbb{R}^n$, the scalar two-variable case $F(x, y) = 0$ establishes the entire analytical mechanism cleanly. Continuity of $\frac{\partial F}{\partial y}$ keeps its sign constant on a small open disk $B((x_0, y_0); 2\beta) \subseteq U$, enforcing strict monotonicity along vertical fibers $y \mapsto F(x, y)$; combining monotonicity with the Intermediate Value Theorem inside a tight rectangle $I_x \times I_y$ traps a unique root $y = f(x)$ and bootstraps regularity from $C^0$ to $C^p$.

$$
\begin{align}
& \textbf{Proposition: Elementary Implicit Function Theorem in Two Variables} \\[5mm]
& \quad \text{Let } U \subseteq \mathbb{R}^2 \text{ be an open neighborhood of a point } (x_0, y_0) \in \mathbb{R}^2, \text{ let } p \in \mathbb{N} \text{ (} p \ge 1 \text{), and suppose} \\[2mm]
& \quad \text{that a function } F : U \to \mathbb{R} \text{ satisfies:} \\[3.5mm]
& \qquad \text{1. } F \in C^p(U, \mathbb{R}); \\[2mm]
& \qquad \text{2. } F(x_0, y_0) = 0; \\[2mm]
& \qquad \text{3. } \frac{\partial F}{\partial y}(x_0, y_0) \neq 0. \\[3.5mm]
& \quad \text{Then there exists an open two-dimensional rectangle } I = I_x \times I_y \subseteq U \text{ containing } (x_0, y_0), \text{ of the form} \\[3.5mm]
& \qquad \qquad I_x := \{x \in \mathbb{R} \mid |x - x_0| < \alpha\}, \qquad I_y := \{y \in \mathbb{R} \mid |y - y_0| < \beta\} \qquad (\alpha, \beta > 0), \\[3.5mm]
& \quad \text{together with a unique function } f : I_x \to I_y \text{ belonging to } C^p(I_x, \mathbb{R}) \text{ such that:} \\[3.5mm]
& \qquad \text{(a) For every point } (x, y) \in I_x \times I_y, \text{ } F(x, y) = 0 \iff y = f(x) \text{ (in particular, } f(x_0) = y_0\text{);} \\[2mm]
& \qquad \text{(b) For every } (x, y) \in I_x \times I_y, \text{ } \frac{\partial F}{\partial y}(x, y) \neq 0, \text{ and the derivative of } f \text{ at every } x \in I_x \text{ is given by:} \\[3.5mm]
& \qquad \qquad f'(x) = -\left[\frac{\partial F}{\partial y}\bigl(x, f(x)\bigr)\right]^{-1} \frac{\partial F}{\partial x}\bigl(x, f(x)\bigr) = -\frac{\partial_x F\bigl(x, f(x)\bigr)}{\partial_y F\bigl(x, f(x)\bigr)}.
\end{align}
$$
(see [[Proof of the Elementary Implicit Function Theorem in Two Variables]])

##### Box Localization and Fiberwise Sign-Change Construction
```easy-tikz
title $\text{Box Localization } I_x \times I_y \subset B\bigl((x_0, y_0); 2\beta\bigr) \text{ and Fiberwise Root } y = f(x)$
xlabel $x$
ylabel $y$
show x from 0.0 to 9.6 and y from 0.0 to 6.4
axes on the edges
size 12 x 8
draw a circle at (4.8, 3.2) with radius 2.8, in teal, thick
draw a rectangle from (3.8, 1.8) to (5.8, 4.6), in orange, very thick
draw a line from (5.45, 1.8) to (5.45, 4.6), in green, dashed
plot 3.2 + 0.65*(x - 4.8) + 0.14*(x - 4.8)^2 from x = 3.2 to 6.4, in purple, very thick
draw a point at (4.8, 3.2) with label $(x_0, y_0)$, in teal
draw a point at (5.45, 3.6817) with label $(x, f(x))$, in purple
draw a point at (5.45, 4.6) with label $F(x, y_0 + \beta) > 0$, in red
draw a point at (5.45, 1.8) with label $F(x, y_0 - \beta) < 0$, in brown
draw a point at (1.9, 5.85) with label $B((x_0, y_0); 2\beta) \subseteq U$, in teal
draw a point at (2.15, 2.8) with label $I_x \times I_y \; (\alpha < \beta)$, in orange
draw a point at (6.4, 4.0) with label $y = f(x) \; (F = 0)$, in purple
draw a point at (5.45, 2.45) with label $\partial_y F > 0 \text{ on fiber}$, in green
```

>[!danger]+ Intuition: Trapping a Unique Monotone Root Inside an Open Rectangle
>After flipping the sign of $F$ if necessary so that $\partial_y F(x_0, y_0) > 0$, continuity keeps $\partial_y F > 0$ on a disk of radius $2\beta$ around $(x_0, y_0)$. Along the central vertical line $x = x_0$, $F(x_0, y)$ increases strictly from a negative value at $y_0 - \beta$ through $0$ at $y_0$ to a positive value at $y_0 + \beta$. Because the top and bottom cap values $F(x, y_0 \pm \beta)$ vary continuously with $x$, shrinking the horizontal half-width $\alpha \in (0, \beta)$ keeps the entire closed rectangle inside the disk of radius $2\beta$ while preserving opposite signs on the top and bottom edges. Every vertical slice $y \mapsto F(x, y)$ across $[y_0 - \beta, y_0 + \beta]$ then crosses zero once and only once, defining $y = f(x)$ without escaping the box.

>[!example]- Example: Spinodal Instability and Critical-Point Breakdown of the van der Waals Isotherm (Chemical Thermodynamics)
>**Premise:** For one mole of carbon dioxide ($a = 0.3640\,\mathrm{Pa\cdot m^6\cdot mol^{-2}}$, $b = 4.267 \times 10^{-5}\,\mathrm{m^3\cdot mol^{-1}}$, $R = 8.314\,\mathrm{J\cdot mol^{-1}\cdot K^{-1}}$) at a fixed absolute temperature $T_0 > 0$, equilibrium pressure $P \in \mathbb{R}$ and molar volume $V \in (b, \infty)$ are coupled on the open domain $U := \mathbb{R} \times (b, \infty) \subset \mathbb{R}^2$ by the implicit van der Waals isotherm relation:
>$$
>\begin{gather}
>F(P, V) := \frac{R T_0}{V - b} - \frac{a}{V^2} - P = 0. \tag{3}
>\end{gather}
>$$
>1. Compute $\partial_P F(P, V)$, $\partial_V F(P, V)$, and $\partial_{VV} F(P, V)$ on $U$, apply *Proposition: Elementary Implicit Function Theorem in Two Variables* to characterize every regular state $(P_0, V_0)$ where $V = f(P)$ is locally uniquely solvable in $C^\infty$ with derivative $f'(P)$ (determining the isothermal compressibility $\kappa_T := -\frac{1}{V} f'(P)$), and identify the *spinodal condition* $\partial_V F(P, V) = 0$ where the implicit-function hypothesis fails.
>2. Prove that for $T_0 > T_c := \frac{8 a}{27 R b}$, $\partial_V F < 0$ everywhere on $(b, \infty)$ (yielding a globally smooth single-phase isotherm $V = f(P)$), whereas at the exact subcritical tensile-limit temperature $T_0 = \frac{a}{4 R b} = \frac{27}{32} T_c$ the spinodal equation $\partial_V F = 0$ possesses two exact physical molar volumes $V_{\mathrm{sp}, 1}, V_{\mathrm{sp}, 2} \in (b, \infty)$ separating stable liquid, unstable spinodal, and stable vapor branches. Evaluate the regular vapor state at $V_0 = 5.0 \times 10^{-4}\,\mathrm{m^3\cdot mol^{-1}}$ and both spinodal states for $\mathrm{CO}_2$.
>3. At the critical temperature $T_0 = T_c$, locate the critical state $(P_c, V_c)$, prove that both $\partial_V F(P_c, V_c) = 0$ and $\partial_{VV} F(P_c, V_c) = 0$ hold simultaneously, and derive the exact cubic identity relating $P - P_c$ to $V - V_c$ to explain why $f'(P) \to -\infty$ (divergent compressibility) at $(P_c, V_c)$.
>
>**Solution:**
>**Step 1: Partial Derivatives, Implicit Compressibility, and the Spinodal Condition:**
>Because $V > b > 0$ throughout $U = \mathbb{R} \times (b, \infty)$, $F$ in step 3 belongs to $C^\infty(U, \mathbb{R})$. Differentiating step 3 partially gives:
>$$
>\begin{gather}
>\frac{\partial F}{\partial P}(P, V) = -1, \qquad \frac{\partial F}{\partial V}(P, V) = -\frac{R T_0}{(V - b)^2} + \frac{2a}{V^3}, \qquad \frac{\partial^2 F}{\partial V^2}(P, V) = \frac{2 R T_0}{(V - b)^3} - \frac{6a}{V^4}. \tag{4}
>\end{gather}
>$$
>By *Proposition: Elementary Implicit Function Theorem in Two Variables*, at every state $(P_0, V_0) \in U$ satisfying $F(P_0, V_0) = 0$ and $\partial_V F(P_0, V_0) \neq 0$, there exists an open rectangle $I_P \times I_V \subseteq U$ and a unique $C^\infty$ implicit volume function $V = f(P)$ on $I_P$ satisfying:
>$$
>\begin{gather}
>f'(P) = -\frac{\partial_P F\bigl(P, f(P)\bigr)}{\partial_V F\bigl(P, f(P)\bigr)} = -\frac{1}{\dfrac{R T_0}{(f(P) - b)^2} - \dfrac{2a}{f(P)^3}}, \qquad \kappa_T = -\frac{f'(P)}{f(P)} = \frac{1}{f(P)\left(\dfrac{R T_0}{(f(P) - b)^2} - \dfrac{2a}{f(P)^3}\right)}. \tag{5}
>\end{gather}
>$$
>Whenever $\partial_V F(P_0, V_0) < 0$ (mechanical stability), step 5 yields $f'(P_0) < 0$ and $\kappa_T > 0$ (volume contracts under compression). Conversely, wherever the spinodal condition $\partial_V F(P, V) = 0$ holds—namely $\frac{R T_0}{(V - b)^2} = \frac{2a}{V^3}$—the denominator of step 5 vanishes and *Proposition: Elementary Implicit Function Theorem in Two Variables* fails to apply.
>
>**Step 2: Critical Temperature Bound and Exact Subcritical Spinodal Threshold ($T_0 = \frac{a}{4 R b}$):**
>From step 4, $\partial_V F(P, V) = 0$ is equivalent to $g(V) := \frac{(V - b)^2}{V^3} = \frac{R T_0}{2 a}$ on $(b, \infty)$. Differentiating $g$ yields:
>$$
>\begin{gather}
>g'(V) = \frac{2(V - b)V^3 - 3V^2(V - b)^2}{V^6} = \frac{(V - b)(3b - V)}{V^4}. \tag{6}
>\end{gather}
>$$
>By step 6, $g'(V) > 0$ on $(b, 3b)$, $g'(3b) = 0$, and $g'(V) < 0$ on $(3b, \infty)$, so $g$ attains a unique strict global maximum on $(b, \infty)$ at $V_c := 3b$ with value $g(3b) = \frac{(2b)^2}{(3b)^3} = \frac{4}{27 b}$. Hence, whenever $T_0 > T_c := \frac{8a}{27 R b}$, one has $\frac{R T_0}{2 a} > \frac{4}{27 b} \ge g(V)$, forcing $\partial_V F(P, V) < 0$ for all $V > b$ and guaranteeing a single globally $C^\infty$ isotherm $V = f(P)$.
>
>At $T_0 = \frac{a}{4 R b} = \frac{27}{32} T_c$, setting $g(V) = \frac{R T_0}{2 a} = \frac{1}{8 b}$ produces the cubic spinodal polynomial:
>$$
>\begin{gather}
>V^3 - 8 b (V - b)^2 = V^3 - 8 b V^2 + 16 b^2 V - 8 b^3 = (V - 2b)(V^2 - 6b V + 4 b^2) = 0. \tag{7}
>\end{gather}
>$$
>The three roots of step 7 are $V_1 = 2b$, $V_2 = (3 + \sqrt{5})b$, and $(3 - \sqrt{5})b < b$ (outside $U$). Because only $V_{\mathrm{sp}, 1} := 2b$ and $V_{\mathrm{sp}, 2} := (3 + \sqrt{5})b$ lie in $(b, \infty)$, substituting into step 3 and step 4 (using $R T_0 = \frac{2a(V_{\mathrm{sp}} - b)^2}{V_{\mathrm{sp}}^3}$) yields the spinodal states and second-derivative signs:
>$$
>\begin{gather}
>\partial_{VV} F(P, V_{\mathrm{sp}}) = \frac{2a(3b - V_{\mathrm{sp}})}{V_{\mathrm{sp}}^4(V_{\mathrm{sp}} - b)}, \qquad \partial_{VV} F(P_{\mathrm{sp}, 1}, 2b) > 0, \qquad \partial_{VV} F(P_{\mathrm{sp}, 2}, (3 + \sqrt{5})b) < 0. \tag{8}
>\end{gather}
>$$
>For $\mathrm{CO}_2$, $T_c \approx 304.01\,\mathrm{K}$ and $T_0 \approx 256.51\,\mathrm{K}$, with liquid spinodal $V_{\mathrm{sp}, 1} = 2b = 8.534 \times 10^{-5}\,\mathrm{m^3\cdot mol^{-1}}$ at exact zero pressure $P_{\mathrm{sp}, 1} = \frac{a}{4 b^2} - \frac{a}{4 b^2} = 0\,\mathrm{Pa}$, and vapor spinodal $V_{\mathrm{sp}, 2} = (3 + \sqrt{5})b \approx 2.2342 \times 10^{-4}\,\mathrm{m^3\cdot mol^{-1}}$ at $P_{\mathrm{sp}, 2} \approx 4.5067 \times 10^6\,\mathrm{Pa}$. Along the stable vapor branch at $V_0 = 5.0 \times 10^{-4}\,\mathrm{m^3\cdot mol^{-1}} > V_{\mathrm{sp}, 2}$, steps 3–5 give $P_0 \approx 3.2073 \times 10^6\,\mathrm{Pa}$, $\partial_V F(P_0, V_0) \approx -4.3727 \times 10^9\,\mathrm{Pa\cdot mol\cdot m^{-3}} \neq 0$, $f'(P_0) \approx -2.2869 \times 10^{-10}\,\mathrm{m^3\cdot mol^{-1}\cdot Pa^{-1}}$, and $\kappa_T \approx 4.5738 \times 10^{-7}\,\mathrm{Pa^{-1}}$. (By contrast, switching roles to view $P = \frac{R T_0}{V - b} - \frac{a}{V^2}$ satisfies $\partial_P F \equiv -1 \neq 0$ everywhere, so $P$ remains a globally smooth $C^\infty$ function of $V$ even across both spinodals.)
>
>**Step 3: Critical-Point Coalescence and Cubic Isotherm Singularity:**
>At $T_0 = T_c = \frac{8 a}{27 R b}$ and $V_c = 3b$, step 3 gives $P_c := \frac{R T_c}{2b} - \frac{a}{9b^2} = \frac{a}{27 b^2}$ ($\approx 7.4044 \times 10^6\,\mathrm{Pa}$ and $V_c = 1.2801 \times 10^{-4}\,\mathrm{m^3\cdot mol^{-1}}$ for $\mathrm{CO}_2$). Evaluating step 4 and step 8 at $(P_c, V_c)$ yields $\partial_V F(P_c, V_c) = 0$ and $\partial_{VV} F(P_c, V_c) = 0$ simultaneously. Factoring the exact pressure deviation along $T_0 = T_c$ gives:
>$$
>\begin{gather}
>P(V, T_c) - P_c = \frac{8 a}{27 b (V - b)} - \frac{a}{V^2} - \frac{a}{27 b^2} = -\frac{a (V - 3b)^3}{27 b^2 V^2 (V - b)} = -\frac{a}{486 b^5}(V - V_c)^3 + O\bigl((V - V_c)^4\bigr). \tag{9}
>\end{gather}
>$$
>Step 9 shows that $P(V, T_c)$ is strictly decreasing across $(b, \infty)$, so a continuous global inverse $V = f(P)$ exists through $(P_c, V_c)$; nevertheless, $(V - V_c) \sim -\bigl(\frac{486 b^5}{a}\bigr)^{1/3}(P - P_c)^{1/3}$ causes $|f'(P)|$ in step 5 to diverge as $|P - P_c|^{-2/3} \to +\infty$, producing a vertical tangent at $(P_c, V_c)$ where differentiability of $f$ breaks down.

---
# Scalar Multivariate Equations and Regular Level Hypersurfaces
Replacing the single parameter $x \in \mathbb{R}$ by a vector of $m$ independent parameters $x = (x^1, \dots, x^m) \in \mathbb{R}^m$ while preserving a single scalar equation $F(x^1, \dots, x^m, y) = 0$ leaves the vertical-fiber monotonicity argument intact and resolves a hypersurface locally as a smooth graph $y = f(x^1, \dots, x^m)$.

### The Scalar Multivariate Implicit Function Theorem
When $\frac{\partial F}{\partial y}(x_0, y_0) \neq 0$, an open ball $B((x_0, y_0); 2\beta) \subseteq U$ of constant sign for $\frac{\partial F}{\partial y}$ contains an $(m+1)$-dimensional open box $I_x^m \times I_y^1$ once the horizontal half-widths $\alpha_i$ satisfy $0 < \alpha_i < \beta / \sqrt{m}$. Freezing all coordinates except $x^i$ and $y$ then reduces the computation of each partial derivative $\frac{\partial f}{\partial x^i}$ directly to the two-variable proposition.

$$
\begin{align}
& \textbf{Proposition: Scalar Multivariate Implicit Function Theorem} \\[5mm]
& \quad \text{Let } m, p \in \mathbb{N} \text{ (} p \ge 1 \text{), let } U \subseteq \mathbb{R}^{m+1} \text{ be an open neighborhood of } (x_0, y_0) = (x_0^1, \dots, x_0^m, y_0) \in \mathbb{R}^m \times \mathbb{R}, \\[2mm]
& \quad \text{and suppose that a function } F : U \to \mathbb{R} \text{ satisfies:} \\[3.5mm]
& \qquad \text{1. } F \in C^p(U, \mathbb{R}); \\[2mm]
& \qquad \text{2. } F(x_0, y_0) = F(x_0^1, \dots, x_0^m, y_0) = 0; \\[2mm]
& \qquad \text{3. } \frac{\partial F}{\partial y}(x_0, y_0) = \frac{\partial F}{\partial y}(x_0^1, \dots, x_0^m, y_0) \neq 0. \\[3.5mm]
& \quad \text{Then there exists an open } (m + 1)\text{-dimensional interval (open box) } I = I_x^m \times I_y^1 \subseteq U \text{ containing } (x_0, y_0), \\[3.5mm]
& \qquad \qquad I_x^m := \bigl\{x = (x^1, \dots, x^m) \in \mathbb{R}^m \;\big|\; |x^i - x_0^i| < \alpha_i,\; i = 1, \dots, m\bigr\}, \qquad I_y^1 := \{y \in \mathbb{R} \mid |y - y_0| < \beta\} \\[3.5mm]
& \quad (\alpha_1, \dots, \alpha_m, \beta > 0), \text{ together with a unique function } f : I_x^m \to I_y^1 \text{ belonging to } C^p(I_x^m, \mathbb{R}) \text{ such that:} \\[3.5mm]
& \qquad \text{(a) For every point } (x, y) \in I_x^m \times I_y^1, \text{ } F(x^1, \dots, x^m, y) = 0 \iff y = f(x^1, \dots, x^m) \text{ (in particular, } f(x_0) = y_0\text{);} \\[2mm]
& \qquad \text{(b) For every } (x, y) \in I_x^m \times I_y^1, \text{ } \frac{\partial F}{\partial y}(x, y) \neq 0, \text{ and for each } i \in \{1, \dots, m\} \text{ the partial derivative } \frac{\partial f}{\partial x^i} \in C^{p-1}(I_x^m, \mathbb{R}) \\[2mm]
& \qquad \quad \text{at every } x \in I_x^m \text{ is given by:} \\[3.5mm]
& \qquad \qquad \frac{\partial f}{\partial x^i}(x) = -\left[\frac{\partial F}{\partial y}\bigl(x, f(x)\bigr)\right]^{-1} \frac{\partial F}{\partial x^i}\bigl(x, f(x)\bigr) = -\frac{\partial_{x^i} F\bigl(x, f(x)\bigr)}{\partial_y F\bigl(x, f(x)\bigr)}, \\[3.5mm]
& \qquad \quad \text{or in differential and gradient form:} \\[3.5mm]
& \qquad \qquad df(x) = -\left[\frac{\partial F}{\partial y}\bigl(x, f(x)\bigr)\right]^{-1} F'_x\bigl(x, f(x)\bigr), \qquad \nabla f(x) = -\frac{1}{\partial_y F\bigl(x, f(x)\bigr)}\,\nabla_x F\bigl(x, f(x)\bigr).
\end{align}
$$
(see [[Proof of the Scalar Multivariate Implicit Function Theorem]])

>[!info]+ Remark: Coordinate Reduction and Partial-Derivative Codomain Precision
>Three technical features of *Proposition: Scalar Multivariate Implicit Function Theorem* merit care:
>1. **Codomain of partial derivatives:** Although the implicit function $f$ takes values inside the bounded interval $I_y^1 = (y_0 - \beta, y_0 + \beta)$, its partial derivatives $\frac{\partial f}{\partial x^i}$ measure slopes and need not remain inside $I_y^1$; hence $\frac{\partial f}{\partial x^i} \in C^{p-1}(I_x^m, \mathbb{R})$.
>2. **Coordinate-indexed derivative vs. differential:** Each scalar partial derivative $\frac{\partial f}{\partial x^i}(x)$ depends specifically on $\frac{\partial F}{\partial x^i}(x, f(x))$, whereas the row vector $F'_x(x, f(x)) := \bigl(\frac{\partial F}{\partial x^1}(x, f(x)), \dots, \frac{\partial F}{\partial x^m}(x, f(x))\bigr)$ assembles the full differential $df(x)$ ([[Chapter 2 - The Differential of a Function of Several Variables]]).
>3. **Dimension-dependent box scaling:** Enclosing $\overline{I_x^m} \times \overline{I_y^1}$ inside the Euclidean disk $B((x_0, y_0); 2\beta) \subseteq U$ requires $\sum_{i=1}^m \alpha_i^2 + \beta^2 < 4\beta^2$, achieved uniformly by choosing $\alpha_i \in (0, \beta/\sqrt{m})$ for each $i \in \{1, \dots, m\}$.

>[!example]- Example: Implicit $C^\infty$ Sensitivity of Kepler's Eccentric Anomaly Equation (Celestial Mechanics)
>**Premise:** In two-body Keplerian orbital mechanics, an elliptical orbit with eccentricity $e \in (-1, 1)$ (physically $e \in [0, 1)$) relates the mean anomaly $M \in \mathbb{R}$ to the eccentric anomaly $E \in \mathbb{R}$ on the open domain $U := \mathbb{R} \times (-1, 1) \times \mathbb{R} \subset \mathbb{R}^3$ via *Kepler's equation*:
>$$
>\begin{gather}
>F(M, e, E) := E - e\sin E - M = 0. \tag{10}
>\end{gather}
>$$
>1. Prove that $F \in C^\infty(U, \mathbb{R})$ and $\partial_E F(M, e, E) \ge 1 - |e| > 0$ everywhere on $U$. Combine *Proposition: Scalar Multivariate Implicit Function Theorem* with global strict monotonicity and asymptotic behavior in $E$ to prove that there exists a globally defined implicit function $E = f(M, e) \in C^\infty\bigl(\mathbb{R} \times (-1, 1),\, \mathbb{R}\bigr)$ uniquely solving step 10 for every $(M, e) \in \mathbb{R} \times (-1, 1)$.
>2. Compute the first partial derivatives $\frac{\partial E}{\partial M}$ and $\frac{\partial E}{\partial e}$ and all three second-order partial derivatives $\frac{\partial^2 E}{\partial M^2}$, $\frac{\partial^2 E}{\partial M \partial e}$, and $\frac{\partial^2 E}{\partial e^2}$ by implicit differentiation, verifying Clairaut symmetry $\frac{\partial^2 E}{\partial M \partial e} = \frac{\partial^2 E}{\partial e \partial M}$.
>3. Evaluate $E$ and all first and second partial derivatives at the exact orbital anchor $(M_0, e_0) = \bigl(\frac{\pi - 1}{2},\, \frac{1}{2}\bigr)$, and analyze the near-parabolic periapsis sensitivity $\frac{\partial E}{\partial M}(0, e)$ as $e \to 1^-$ (evaluating for Halley's Comet at $e = 0.967$).
>
>**Solution:**
>**Step 1: Global Unique Solvability and $C^\infty$ Regularity on $\mathbb{R} \times (-1, 1)$:**
>Because $F$ in step 10 is built from coordinate projections and $\sin E$, $F \in C^\infty(U, \mathbb{R})$. Differentiating partially with respect to $M$, $e$, and $E$ yields:
>$$
>\begin{gather}
>\frac{\partial F}{\partial M}(M, e, E) = -1, \qquad \frac{\partial F}{\partial e}(M, e, E) = -\sin E, \qquad \frac{\partial F}{\partial E}(M, e, E) = 1 - e\cos E \ge 1 - |e| > 0. \tag{11}
>\end{gather}
>$$
>Fix any $(M, e) \in \mathbb{R} \times (-1, 1)$. Because $\partial_E F(M, e, E) \ge 1 - |e| > 0$ for all $E \in \mathbb{R}$, the continuous function $E \mapsto F(M, e, E)$ is strictly increasing on $\mathbb{R}$ and satisfies $|e\sin E| \le |e| < 1$, whence $\lim_{E \to -\infty} F(M, e, E) = -\infty$ and $\lim_{E \to +\infty} F(M, e, E) = +\infty$. By the Intermediate Value Theorem and strict monotonicity, step 10 admits a unique global solution $E = f(M, e) \in \mathbb{R}$ for every $(M, e) \in \mathbb{R} \times (-1, 1)$. At any point $(M_*, e_*) \in \mathbb{R} \times (-1, 1)$ with $E_* := f(M_*, e_*)$, $(M_*, e_*, E_*) \in U$ satisfies $F(M_*, e_*, E_*) = 0$ and $\partial_E F(M_*, e_*, E_*) > 0$ (step 11). By *Proposition: Scalar Multivariate Implicit Function Theorem*, there exists an open neighborhood $I_M \times I_e \times I_E \subseteq U$ on which the local $C^\infty$ implicit solution coincides with $f|_{I_M \times I_e}$ (since $f(M, e)$ is globally unique for each $(M, e)$). Because $(M_*, e_*)$ is arbitrary, $f \in C^\infty(\mathbb{R} \times (-1, 1), \mathbb{R})$.
>
>**Step 2: First- and Second-Order Implicit Orbital Sensitivities:**
>Applying *Proposition: Scalar Multivariate Implicit Function Theorem* with step 11 yields the exact first-order partial derivatives on $\mathbb{R} \times (-1, 1)$:
>$$
>\begin{gather}
>\frac{\partial E}{\partial M} = -\frac{\partial_M F}{\partial_E F} = \frac{1}{1 - e\cos E}, \qquad \frac{\partial E}{\partial e} = -\frac{\partial_e F}{\partial_E F} = \frac{\sin E}{1 - e\cos E}. \tag{12}
>\end{gather}
>$$
>Differentiating step 12 via the Quotient Rule and Chain Rule (with $E = f(M, e)$) yields the second-order sensitivities:
>$$
>\begin{align}
>\frac{\partial^2 E}{\partial M^2} &= -\frac{e\sin E}{(1 - e\cos E)^2}\,\frac{\partial E}{\partial M} = -\frac{e\sin E}{(1 - e\cos E)^3}, \nonumber \\[2mm]
>\frac{\partial^2 E}{\partial M \partial e} &= \frac{\partial}{\partial M}\!\left(\frac{\sin E}{1 - e\cos E}\right) = \frac{\cos E\,(1 - e\cos E) - \sin E\,(e\sin E)}{(1 - e\cos E)^2}\,\frac{\partial E}{\partial M} = \frac{\cos E - e(\cos^2 E + \sin^2 E)}{(1 - e\cos E)^3} = \frac{\cos E - e}{(1 - e\cos E)^3}, \nonumber \\[2mm]
>\frac{\partial^2 E}{\partial e^2} &= \frac{\cos E\,\partial_e E\,(1 - e\cos E) - \sin E\,(-\cos E + e\sin E\,\partial_e E)}{(1 - e\cos E)^2} = \frac{\sin E\bigl[2\cos E - e(1 + \cos^2 E)\bigr]}{(1 - e\cos E)^3}. \tag{13}
>\end{align}
>$$
>Computing the reversed mixed derivative directly from step 12 confirms $\frac{\partial}{\partial e}\bigl((1 - e\cos E)^{-1}\bigr) = \frac{\cos E - e\sin E\,\partial_e E}{(1 - e\cos E)^2} = \frac{\cos E - e}{(1 - e\cos E)^3}$, matching step 13 identically in accordance with Clairaut's theorem ([[Chapter 4 - The Basic Facts of Differential Calculus of Real-Valued Functions of Several Variables]]).
>
>**Step 3: Exact Anchor Evaluation and Near-Parabolic Periapsis Amplification:**
>At $(M_0, e_0) = \bigl(\frac{\pi - 1}{2},\, \frac{1}{2}\bigr)$, direct substitution into step 10 gives $\frac{\pi}{2} - \frac{1}{2}\sin\frac{\pi}{2} - \frac{\pi - 1}{2} = 0$, uniquely identifying $E_0 = \frac{\pi}{2}$ (with $\sin E_0 = 1$, $\cos E_0 = 0$, $1 - e_0\cos E_0 = 1$). Evaluating steps 12 and 13 at $(M_0, e_0, E_0)$ produces:
>$$
>\begin{gather}
>\frac{\partial E}{\partial M} = 1, \qquad \frac{\partial E}{\partial e} = 1, \qquad \frac{\partial^2 E}{\partial M^2} = -\frac{1}{2}, \qquad \frac{\partial^2 E}{\partial M \partial e} = -\frac{1}{2}, \qquad \frac{\partial^2 E}{\partial e^2} = -\frac{1}{2}. \tag{14}
>\end{gather}
>$$
>Conversely, at periapsis $M = 0$ ($E = 0$), step 12 gives $\frac{\partial E}{\partial M}(0, e) = \frac{1}{1 - e}$, which diverges as $e \to 1^-$. For Halley's Comet ($e = 0.967$), $\frac{\partial E}{\partial M}(0, 0.967) = \frac{1}{0.033} \approx 30.3030$, reflecting rapid periapsis traversal; at the parabolic limit $e = 1$, $\partial_E F(0, 1, 0) = 1 - 1 = 0$, signaling failure of *Proposition: Scalar Multivariate Implicit Function Theorem* as Kepler's equation collapses to the cubic $E - \sin E = \frac{1}{6}E^3 + O(E^5) = M$.

### Regular Level Hypersurfaces and Gradient Orthogonality
In [[Chapter 3 - The Basic Laws of Differentiation]], the *gradient* $\nabla F(x_0)$ of a differentiable scalar function $F : G \to \mathbb{R}$ points in the direction of steepest ascent. When $x_0$ lies on a *level set* $S_c := \{x \in G \mid F(x) = c\}$ and is noncritical ($\nabla F(x_0) \neq 0$), at least one coordinate partial derivative $\partial_k F(x_0)$ fails to vanish. Permuting coordinate $x^k$ to the dependent slot and invoking *Proposition: Scalar Multivariate Implicit Function Theorem* reveals that $S_c$ is locally a $C^p$ graph hypersurface over the remaining $m - 1$ coordinates, while converting the asymmetric graph tangent hyperplane of [[Chapter 4 - The Basic Facts of Differential Calculus of Real-Valued Functions of Several Variables]] into a coordinate-symmetric equation normal to $\nabla F(x_0)$.

$$
\begin{align}
& \textbf{Corollary: Regular Level Hypersurfaces and Gradient Orthogonality} \\[5mm]
& \quad \text{Let } m, p \in \mathbb{N} \text{ with } m \ge 2 \text{ and } p \ge 1, \text{ let } G \subseteq \mathbb{R}^m \text{ be an open set, let } F \in C^p(G, \mathbb{R}), \text{ let } c \in \mathbb{R}, \\[2mm]
& \quad \text{and let } x_0 = (x_0^1, \dots, x_0^m) \in S_c := \{x \in G \mid F(x) = c\} \text{ be a point on the } c\text{-level set of } F. \\[2mm]
& \quad \text{Assume that } x_0 \text{ is a \textit{noncritical (regular) point} of } F \text{ (meaning } \nabla F(x_0) \neq 0\text{, i.e., } \partial_k F(x_0) \neq 0 \text{ for at least one } k \in \{1, \dots, m\}\text{).} \\[3.5mm]
& \qquad \text{1. \textit{Local Graph Structure (Regular Level Hypersurface):}} \quad \text{For any index } k \in \{1, \dots, m\} \text{ satisfying } \frac{\partial F}{\partial x^k}(x_0) \neq 0, \\[2mm]
& \qquad \quad \text{write } \hat{x} := (x^1, \dots, x^{k-1}, x^{k+1}, \dots, x^m) \in \mathbb{R}^{m-1}. \text{ There exist an open box } I_{\hat{k}}^{m-1} \subset \mathbb{R}^{m-1} \text{ around } \hat{x}_0 \\[2mm]
& \qquad \quad \text{and an open interval } I_k^1 = (x_0^k - \beta, x_0^k + \beta) \subset \mathbb{R} \text{ such that the permuted product box} \\[3.5mm]
& \qquad \qquad I := \{x \in \mathbb{R}^m \mid \hat{x} \in I_{\hat{k}}^{m-1},\; x^k \in I_k^1\} \subseteq G \\[3.5mm]
& \qquad \quad \text{contains } x_0 \text{ and there exists a unique mapping } f \in C^p(I_{\hat{k}}^{m-1}, I_k^1) \text{ satisfying for all } x \in I: \\[3.5mm]
& \qquad \qquad F(x) = c \iff x^k = f(x^1, \dots, x^{k-1}, x^{k+1}, \dots, x^m). \\[3.5mm]
& \qquad \text{2. \textit{Symmetric Tangent Hyperplane Equation:}} \quad \text{The } (m - 1)\text{-dimensional affine tangent hyperplane } \Pi_{x_0} \subset \mathbb{R}^m \\[2mm]
& \qquad \quad \text{to the local graph } S_c \cap I \text{ at } x_0 \text{ is given by the coordinate-symmetric equation:} \\[3.5mm]
& \qquad \qquad \sum_{i=1}^m \frac{\partial F}{\partial x^i}(x_0)\,(x^i - x_0^i) = dF(x_0)(x - x_0) = \bigl\langle \nabla F(x_0),\, x - x_0 \bigr\rangle = 0. \\[3.5mm]
& \qquad \text{3. \textit{Gradient Orthogonality:}} \quad \text{In } T_{x_0}\mathbb{R}^m \cong \mathbb{R}^m \text{ with the standard Euclidean inner product, the gradient vector } \nabla F(x_0) \\[2mm]
& \qquad \quad \text{is orthogonal to } \Pi_{x_0} - x_0 \text{ and to the velocity vector } \gamma'(0) \text{ of every curve } \gamma : (-\delta, \delta) \to S_c \text{ differentiable at } 0 \text{ with } \gamma(0) = x_0.
\end{align}
$$
(see [[Proof of Regular Level Hypersurfaces and Gradient Orthogonality]])

##### Regular Level Curve, Tangent Line, and Normal Gradient
```easy-tikz
title $\text{Regular Level Curve } F(x) = c\text{, Tangent Line } \langle \nabla F(x_0), x - x_0 \rangle = 0\text{, and Gradient Normal}$
xlabel $x^1$
ylabel $x^2$
show x from 0.0 to 9.0 and y from 0.0 to 6.0
axes on the edges
size 12 x 8
draw a circle at (3.6, 2.8) with radius 2.0, in teal, very thick
draw a circle at (3.6, 2.8) with radius 1.3, in brown, dashed
draw a rectangle from (4.0, 3.7) to (5.6, 5.1), in green, dashed
draw a line from (3.2, 5.6) to (6.4, 3.2), in orange, very thick
draw an arrow from (4.8, 4.4) to (5.85, 5.8), in red, very thick
draw a line from (5.6, 1.5) to (5.6, 4.1), in purple, dashed
draw an arrow from (5.6, 2.8) to (6.9, 2.8), in purple, very thick
draw a point at (4.8, 4.4) with label $x_0$, in teal
draw a point at (5.85, 5.8) with label $\nabla F(x_0) \perp T_{x_0} S_c$, in red
draw a point at (3.2, 5.6) with label $\langle \nabla F(x_0), x - x_0 \rangle = 0$, in orange
draw a point at (4.0, 3.55) with label $x^2 = f(x^1)$, in green
draw a point at (1.75, 4.35) with label $F(x) = c$, in teal
draw a point at (2.35, 3.35) with label $F(x) = c'$, in brown
draw a point at (5.6, 2.8) with label $x_1 \; (\partial_2 F = 0)$, in purple
draw a point at (6.9, 2.8) with label $\nabla F(x_1) \neq 0$, in purple
```

>[!danger]+ Intuition: Freezing Levels Turns the Gradient into the Surface Normal
>Moving along any curve $\gamma(t)$ confined to the level set $S_c$ keeps $F(\gamma(t)) \equiv c$ constant, so the directional rate of change along the velocity $\gamma'(0)$ must be zero. Since that directional rate of change equals $\langle \nabla F(x_0), \gamma'(0) \rangle$, no tangent direction along $S_c$ can possess a component parallel to $\nabla F(x_0)$. Thus the steepest-ascent vector $\nabla F(x_0)$ points strictly perpendicular to the entire $(m-1)$-dimensional tangent hyperplane of $S_c$, while any single non-vanishing partial derivative $\partial_k F(x_0) \neq 0$ allows the local box to re-express $x^k$ smoothly as a graph over the remaining coordinates.

>[!warning]+ Warning: Critical Level Sets Lose Smooth Graph Structure
>When $\nabla F(x_0) = 0$ (so $x_0$ is a critical point on $S_c$), *Corollary: Regular Level Hypersurfaces and Gradient Orthogonality* fails and the level set need not resemble an $(m-1)$-dimensional hypersurface in any neighborhood of $x_0$. Representative degeneracies in $\mathbb{R}^2$ at $(0, 0)$ include:
>$$
>\begin{gather}
>F_1(x^1, x^2) := (x^1)^2 - (x^2)^2 = 0, \qquad F_2(x^1, x^2) := (x^1)^2 + (x^2)^2 = 0, \qquad F_3(x^1, x^2) := (x^2)^2 - (x^1)^3 = 0. \tag{15}
>\end{gather}
>$$
>In step 15, $F_1^{-1}(\{0\})$ forms two intersecting lines $x^2 = \pm x^1$ (a self-crossing node), $F_2^{-1}(\{0\})$ collapses to the isolated point $\{(0, 0)\}$ (a zero-dimensional set), and $F_3^{-1}(\{0\})$ forms a sharp cusp $x^2 = \pm(x^1)^{3/2}$ for $x^1 \ge 0$ lacking a tangent line at $(0, 0)$.

>[!example]- Example: Ray-Envelope Caustics and Cusp Breakdown via Fermat's Optical Path Principle (Geometrical Optics)
>**Premise:** In two-dimensional geometrical optics, consider a smooth parabolic wavefront emitted from the curve $\{(s, \frac{1}{2}s^2) \mid s \in \mathbb{R}\} \subset \mathbb{R}^2$. By Fermat's stationary-phase principle, the optical path rays reaching a receiver point $(x, z) \in \mathbb{R}^2$ correspond to stationary points with respect to the emission parameter $s \in \mathbb{R}$ of the half-squared Euclidean distance function $\Phi(x, z; s) := \frac{1}{2}\bigl[(x - s)^2 + (z - \frac{1}{2}s^2)^2\bigr]$, defining the ray equation $F : \mathbb{R}^3 \to \mathbb{R}$:
>$$
>\begin{gather}
>F(x, z, s) := \frac{\partial \Phi}{\partial s}(x, z; s) = \frac{1}{2} s^3 + (1 - z)s - x = 0. \tag{16}
>\end{gather}
>$$
>1. Apply *Proposition: Scalar Multivariate Implicit Function Theorem* to determine the condition $\partial_s F(x, z, s) \neq 0$ under which the active ray footpoint $s = f(x, z)$ is locally a unique $C^\infty$ function of receiver position $(x, z)$, and compute the sensitivities $\frac{\partial s}{\partial x}$ and $\frac{\partial s}{\partial z}$.
>2. Determine the *caustic envelope* where the implicit-function hypothesis fails ($F(x, z, s) = 0$ and $\partial_s F(x, z, s) = 0$ simultaneously), deriving the explicit Cartesian equation $x^2 = \frac{8}{27}(z - 1)^3$ ($z \ge 1$) and identifying its focal cusp $(0, 1)$ where $\partial_{ss} F = 0$ as well.
>3. Classify the exact ray-branch multiplicity inside and outside the caustic: compute all smooth ray branches and their partial derivatives at the interior caustic point $(x_0, z_0) = (0, 3)$ and at the fold point $(x_c, z_c) = (-1, \frac{5}{2})$, and use *Corollary: Regular Level Hypersurfaces and Gradient Orthogonality* (for fixed $s$) to prove that each ray level curve in $(x, z)$ is orthogonal to $\nabla_{(x, z)} F$ and tangent to the caustic.
>
>**Solution:**
>**Step 1: Regular Ray Branches via the Scalar Multivariate Implicit Function Theorem:**
>On $U = \mathbb{R}^3$, $F \in C^\infty(\mathbb{R}^3, \mathbb{R})$ in step 16 has partial derivatives:
>$$
>\begin{gather}
>\frac{\partial F}{\partial x}(x, z, s) = -1, \qquad \frac{\partial F}{\partial z}(x, z, s) = -s, \qquad \frac{\partial F}{\partial s}(x, z, s) = \frac{3}{2}s^2 + 1 - z. \tag{17}
>\end{gather}
>$$
>By *Proposition: Scalar Multivariate Implicit Function Theorem*, near any point $(x_0, z_0, s_0)$ solving step 16 with $\partial_s F(x_0, z_0, s_0) = \frac{3}{2}s_0^2 + 1 - z_0 \neq 0$, there exists an open box $I_x \times I_z \times I_s$ and a unique $C^\infty$ branch $s = f(x, z)$ solving step 16 with sensitivities:
>$$
>\begin{gather}
>\frac{\partial s}{\partial x}(x, z) = -\frac{\partial_x F}{\partial_s F} = \frac{1}{\frac{3}{2}s^2 + 1 - z}, \qquad \frac{\partial s}{\partial z}(x, z) = -\frac{\partial_z F}{\partial_s F} = \frac{s}{\frac{3}{2}s^2 + 1 - z}. \tag{18}
>\end{gather}
>$$
>
>**Step 2: Caustic Envelope and Focal Cusp Singularity:**
>The implicit-function condition $\partial_s F = 0$ fails along the critical locus where step 16 and step 17 vanish simultaneously:
>$$
>\begin{gather}
>\frac{3}{2}s^2 + 1 - z = 0 \implies z(s) = 1 + \frac{3}{2}s^2, \qquad x(s) = \frac{1}{2}s^3 + \bigl(1 - z(s)\bigr)s = -s^3. \tag{19}
>\end{gather}
>$$
>Eliminating $s = -x^{1/3}$ from step 19 (with $z - 1 = \frac{3}{2}s^2 \ge 0$) produces the semicubical parabola caustic:
>$$
>\begin{gather}
>x^2 = s^6 = \left(\frac{2}{3}(z - 1)\right)^3 = \frac{8}{27}(z - 1)^3 \qquad (z \ge 1). \tag{20}
>\end{gather}
>$$
>At $s = 0$, step 19 gives the focal cusp $(x, z) = (0, 1)$, where $\partial_s F(0, 1, 0) = 0$ and $\partial_{ss} F(0, 1, 0) = 3(0) = 0$ both vanish, coalescing three rays into one.
>
>**Step 3: Branch Multiplicity, Numerical Evaluation, and Envelope Tangency:**
>Because the cubic discriminant of $\frac{1}{2}s^3 + (1 - z)s - x = 0$ has sign opposite to $27 x^2 - 8(z - 1)^3$, step 20 partitions $\mathbb{R}^2$ into the single-ray region $27 x^2 > 8(z - 1)^3$ and the three-ray interior caustic horn $27 x^2 < 8(z - 1)^3$ ($z > 1$):
>- At $(x_0, z_0) = (0, 3)$ (strictly inside the caustic, since $0 < \frac{8}{27}(8)$), step 16 factors as $\frac{1}{2}s(s^2 - 4) = 0$, giving three distinct roots $s_- = -2$, $s_0 = 0$, and $s_+ = +2$. By step 17, $\partial_s F(0, 3, \pm 2) = 4 \neq 0$ and $\partial_s F(0, 3, 0) = -2 \neq 0$, so step 18 yields three separate $C^\infty$ ray sheets with sensitivities $\nabla s_\pm(0, 3) = \bigl(\frac{1}{4}, \pm\frac{1}{2}\bigr)$ and $\nabla s_0(0, 3) = \bigl(-\frac{1}{2}, 0\bigr)$.
>- At the caustic fold $(x_c, z_c) = (-1, \frac{5}{2})$ (corresponding to $s = 1$ in step 19), step 16 factors as $\frac{1}{2}(s - 1)^2(s + 2) = 0$. The root $s = -2$ satisfies $\partial_s F(-1, \frac{5}{2}, -2) = \frac{9}{2} \neq 0$ and persists smoothly with $\nabla s(-1, \frac{5}{2}) = \bigl(\frac{2}{9}, -\frac{4}{9}\bigr)$; at the double root $s = 1$, $\partial_s F(-1, \frac{5}{2}, 1) = 0$ while $\partial_{ss} F(-1, \frac{5}{2}, 1) = 3 \neq 0$, marking the fold edge where two branches merge and annihilate upon exiting the caustic.
>- Finally, for any fixed $s \in \mathbb{R}$, step 16 defines a straight ray line in $(x, z)$ parameterized by $(x, z) = (s, \frac{1}{2}s^2) + t(-s, 1)$ with constant gradient $\nabla_{(x, z)} F = (-1, -s) \neq (0, 0)$ (step 17). By *Corollary: Regular Level Hypersurfaces and Gradient Orthogonality*, the ray direction $(-s, 1)$ satisfies $\langle (-1, -s), (-s, 1) \rangle = 0$; simultaneously, differentiating step 19 gives the caustic velocity $(x'(s), z'(s)) = (-3s^2, 3s) = 3s(-s, 1)$, confirming that every optical ray meets the caustic curve tangentially as its geometric envelope.

---
# The General Implicit Function Theorem and Uniqueness
In full generality, $n$ nonlinear scalar equations $F^1(x, y) = 0, \dots, F^n(x, y) = 0$ couple $m$ independent variables $x \in \mathbb{R}^m$ with $n$ dependent variables $y \in \mathbb{R}^n$. Linearizing $F(x, y) = 0$ at $(x_0, y_0)$ gives $F'_x(x_0, y_0)(x - x_0) + F'_y(x_0, y_0)(y - y_0) = 0$, which determines $y - y_0$ uniquely in terms of $x - x_0$ precisely when the $n$-by-$n$ partial Jacobi matrix $F'_y(x_0, y_0)$ is invertible ($\det F'_y(x_0, y_0) \neq 0$).

### The Implicit Function Theorem for Nonlinear Systems
The general theorem upgrades this linear invertibility condition at a single point $(x_0, y_0)$ into unique $C^p$ resolution of the nonlinear system $F(x, y) = 0$ on an open $(m+n)$-dimensional box $I_x^m \times I_y^n$.

$$
\begin{align}
& \textbf{Theorem: The Implicit Function Theorem} \\[5mm]
& \quad \text{Let } m, n, p \in \mathbb{N} \text{ with } p \ge 1, \text{ let } U \subseteq \mathbb{R}^{m+n} \cong \mathbb{R}^m \times \mathbb{R}^n \text{ be an open neighborhood of } (x_0, y_0) \in \mathbb{R}^m \times \mathbb{R}^n \\[2mm]
& \quad \text{with } x_0 = (x_0^1, \dots, x_0^m) \text{ and } y_0 = (y_0^1, \dots, y_0^n), \text{ and let } F = (F^1, \dots, F^n) : U \to \mathbb{R}^n \text{ satisfy:} \\[3.5mm]
& \qquad \text{1. } F \in C^p(U, \mathbb{R}^n); \\[2mm]
& \qquad \text{2. } F(x_0, y_0) = 0 \in \mathbb{R}^n; \\[2mm]
& \qquad \text{3. } \text{The partial Jacobi matrix with respect to } y\text{,} \\[3.5mm]
& \qquad \qquad F'_y(x_0, y_0) := \left(\frac{\partial F^k}{\partial y^j}(x_0, y_0)\right)_{k, j = 1}^n \in \mathbb{R}^{n, n}, \\[3.5mm]
& \qquad \quad \text{is invertible (equivalently, } \det F'_y(x_0, y_0) \neq 0\text{).} \\[3.5mm]
& \quad \text{Then there exists an open } (m + n)\text{-dimensional product interval } I = I_x^m \times I_y^n \subseteq U \text{ containing } (x_0, y_0), \\[3.5mm]
& \qquad \qquad I_x^m := \{x \in \mathbb{R}^m \mid |x - x_0| < \alpha\}, \qquad I_y^n := \{y \in \mathbb{R}^n \mid |y - y_0| < \beta\} \\[3.5mm]
& \quad \text{(where } |x - x_0| < \alpha \text{ denotes } |x^i - x_0^i| < \alpha_i \text{ for } i = 1, \dots, m \text{ and } |y - y_0| < \beta \text{ denotes } |y^j - y_0^j| < \beta_j \text{ for } j = 1, \dots, n\text{,} \\[2mm]
& \quad \text{with } \alpha_i, \beta_j > 0\text{), together with a unique mapping } f = (f^1, \dots, f^n) : I_x^m \to I_y^n \text{ belonging to } C^p(I_x^m, \mathbb{R}^n) \text{ such that:} \\[3.5mm]
& \qquad \text{(a) For every } (x, y) \in I_x^m \times I_y^n, \text{ } F(x, y) = 0 \iff y = f(x) \text{ (in particular, } f(x_0) = y_0\text{);} \\[2mm]
& \qquad \text{(b) For every } (x, y) \in I_x^m \times I_y^n, \text{ } F'_y(x, y) \text{ is invertible (} \det F'_y(x, y) \neq 0\text{), and the Jacobi matrix (differential) of } f \\[2mm]
& \qquad \quad \text{at every } x \in I_x^m \text{ is given by:} \\[3.5mm]
& \qquad \qquad f'(x) = J_f(x) = -\Bigl[F'_y\bigl(x, f(x)\bigr)\Bigr]^{-1} F'_x\bigl(x, f(x)\bigr) \in \mathbb{R}^{n, m}, \\[3.5mm]
& \qquad \quad \text{where } F'_x(x, y) := \left(\frac{\partial F^k}{\partial x^i}(x, y)\right)_{\substack{1 \le k \le n \\ 1 \le i \le m}} \in \mathbb{R}^{n, m}.
\end{align}
$$
(see [[Proof of the Implicit Function Theorem]])

>[!danger]+ Intuition: Coordinate Elimination by Induction and Linear System Inversion
>Two complementary mechanisms explain why $\det F'_y(x_0, y_0) \neq 0$ unlocks local resolution. In the inductive coordinate-elimination route, nonvanishing of $\det F'_y(x_0, y_0)$ guarantees that row $n$ contains a nonzero entry (permuted to $\partial_{y^n} F^n \neq 0$), allowing the $n$-th equation $F^n(x, y', y^n) = 0$ to be solved for $y^n = \tilde{f}(x, y')$ via *Proposition: Scalar Multivariate Implicit Function Theorem*; substituting $y^n = \tilde{f}(x, y')$ into the remaining $n - 1$ equations produces a reduced system $\Phi(x, y') = 0$ whose determinant $\det \Phi'_{y'}$ factors cleanly out of $\det F'_y$ and therefore remains nonzero. Alternatively, in the variational norm-minimization route, minimizing $\|F(x, y)\|_2^2$ over a compact closed ball $\overline{B}(y_0; r)$ traps the minimizer in the open interior where multivariate Fermat's lemma gives $2[F'_y]^{\mathrm{t}} F = 0$, and invertibility of $[F'_y]^{\mathrm{t}}$ forces $F(x, f(x)) = 0$.

>[!info]+ Remark: Banach Contraction Proof in Real Analysis 2 (Zorich Appendix F)
>Within finite-dimensional Euclidean spaces, [[Proof of the Implicit Function Theorem]] remains completely self-contained using monotonicity and the Intermediate Value Theorem (Method 1) or Heine–Borel compactness and norm minimization (Method 2), without assuming completeness of function spaces or fixed-point theory. In Real Analysis 2, when $X$, $Y$, and $Z$ are normed vector spaces with $Y$ complete (a Banach space), the Implicit Function Theorem admits a coordinate-free proof by reformulating $F(x, y) = 0$ as the fixed-point equation $y = g_x(y)$ for the simplified Newton operator:
>$$
>\begin{gather}
>g_x(y) := y - \bigl[F'_y(x_0, y_0)\bigr]^{-1} F(x, y). \tag{21}
>\end{gather}
>$$
>Because $\partial_y g_x(y) = I_Y - [F'_y(x_0, y_0)]^{-1} F'_y(x, y)$ has operator norm strictly below $\frac{1}{2}$ near $(x_0, y_0)$ and $\|g_x(y_0) - y_0\| < \frac{1}{2}\varepsilon$ near $x_0$, the operator $g_x$ in step 21 maps a complete closed ball $\overline{B}(y_0; \varepsilon)$ into itself as a contraction and possesses a unique fixed point $y = f(x)$ by the Banach–Picard fixed-point theorem—deferring abstract metric completeness and contraction mappings to Real Analysis 2, and iterative numerical solvers (such as bisection and Newton algorithms) to Numerical Analysis.

>[!example]- Example: Branch Selection and Workspace Singularities in Planar Two-Link Inverse Kinematics (Robotics Kinematics)
>**Premise:** A planar two-link revolute robotic arm anchored at the origin $(0, 0) \in \mathbb{R}^2$ has link lengths $L_1 = 3\,\mathrm{m}$ and $L_2 = 2\,\mathrm{m}$, with shoulder angle $\theta^1 \in \mathbb{R}$ and relative elbow angle $\theta^2 \in \mathbb{R}$. Given a Cartesian end-effector target $x = (x^1, x^2) \in \mathbb{R}^2$, the joint configuration $\theta = (\theta^1, \theta^2) \in \mathbb{R}^2$ must solve the $2$-equation inverse-kinematics system $F : \mathbb{R}^4 \to \mathbb{R}^2$:
>$$
>\begin{gather}
>F(x^1, x^2, \theta^1, \theta^2) := \begin{pmatrix} L_1\cos\theta^1 + L_2\cos(\theta^1 + \theta^2) - x^1 \\ L_1\sin\theta^1 + L_2\sin(\theta^1 + \theta^2) - x^2 \end{pmatrix} = \begin{pmatrix} 0 \\ 0 \end{pmatrix}. \tag{22}
>\end{gather}
>$$
>1. Compute the $2$-by-$2$ partial Jacobi matrices $F'_x(x, \theta)$ and $F'_\theta(x, \theta)$ together with $\det F'_\theta(x, \theta)$, apply *Theorem: The Implicit Function Theorem* to show that local $C^\infty$ inverse-kinematics branches $\theta = f(x)$ exist wherever $\sin\theta^2 \neq 0$, and write the explicit joint-velocity Jacobian $f'(x) = J_f(x)$.
>2. At the interior workspace target $x_0 = (3, 2)$, determine both distinct joint configurations—the *elbow-down* configuration $\theta_0^{(+)}$ ($\theta^2 > 0$) and the *elbow-up* configuration $\theta_0^{(-)}$ ($\theta^2 < 0$)—evaluate $f'_\pm(3, 2)$ explicitly on each branch, and explain via *Corollary: Local Uniqueness of Continuous Implicit Solutions* and *Proposition: Global Uniqueness of Implicit Solutions on Convex Product Neighborhoods* why both branches coexist for the same $x_0$ yet remain uniquely isolated locally.
>3. Analyze the kinematic singularities $\sin\theta^2 = 0$ ($\theta^2 \in \{0, \pm\pi\}$) corresponding to the workspace boundaries $\|x\|_2 = L_1 + L_2 = 5$ and $\|x\|_2 = L_1 - L_2 = 1$, proving that $\det F'_\theta = 0$ blocks radial end-effector velocity commands.
>
>**Solution:**
>**Step 1: Joint-Space Jacobian and Implicit Function Theorem Regularity Locus:**
>Because $F$ in step 22 is smooth on $\mathbb{R}^4$ ($F \in C^\infty(\mathbb{R}^4, \mathbb{R}^2)$), computing the partial Jacobi matrices gives $F'_x(x, \theta) = -I_2$ and:
>$$
>\begin{gather}
>F'_\theta(x, \theta) = \begin{pmatrix} -L_1\sin\theta^1 - L_2\sin(\theta^1 + \theta^2) & -L_2\sin(\theta^1 + \theta^2) \\ L_1\cos\theta^1 + L_2\cos(\theta^1 + \theta^2) & L_2\cos(\theta^1 + \theta^2) \end{pmatrix}. \tag{23}
>\end{gather}
>$$
>Evaluating the determinant of step 23 via the angle-difference identity $\sin(\theta^1 + \theta^2)\cos\theta^1 - \cos(\theta^1 + \theta^2)\sin\theta^1 = \sin\theta^2$ yields:
>$$
>\begin{gather}
>\det F'_\theta(x, \theta) = L_1 L_2\bigl(\sin(\theta^1 + \theta^2)\cos\theta^1 - \cos(\theta^1 + \theta^2)\sin\theta^1\bigr) = L_1 L_2 \sin\theta^2 = 6\sin\theta^2. \tag{24}
>\end{gather}
>$$
>By *Theorem: The Implicit Function Theorem*, near any solution $(x_0, \theta_0)$ of step 22 with $\sin\theta_0^2 \neq 0$ (i.e., $\theta_0^2 \notin \pi\mathbb{Z}$), there exists an open product neighborhood $I_x^2 \times I_\theta^2$ and a unique $C^\infty$ inverse-kinematics branch $\theta = f(x)$ solving step 22 on $I_x^2 \times I_\theta^2$, with Jacobi matrix (using $F'_x = -I_2$):
>$$
>\begin{gather}
>f'(x) = -\bigl[F'_\theta(x, f(x))\bigr]^{-1}(-I_2) = \frac{1}{L_1 L_2 \sin\theta^2}\begin{pmatrix} L_2\cos(\theta^1 + \theta^2) & L_2\sin(\theta^1 + \theta^2) \\ -L_1\cos\theta^1 - L_2\cos(\theta^1 + \theta^2) & -L_1\sin\theta^1 - L_2\sin(\theta^1 + \theta^2) \end{pmatrix}. \tag{25}
>\end{gather}
>$$
>
>**Step 2: Exact Elbow-Down and Elbow-Up Branches at $x_0 = (3, 2)$:**
>Setting $(x^1, x^2) = (3, 2)$ in step 22 with $L_1 = 3$ and $L_2 = 2$:
>- *Elbow-down branch $\theta_0^{(+)} = (0, \frac{\pi}{2})$:* Direct substitution yields $(3\cos 0 + 2\cos\frac{\pi}{2},\, 3\sin 0 + 2\sin\frac{\pi}{2}) = (3, 2)$, with $\det F'_\theta = 6\sin\frac{\pi}{2} = 6 \neq 0$ by step 24. Evaluating step 25 at $(x_0, \theta_0^{(+)})$ gives:
>  $$
>  \begin{gather}
>  F'_\theta\bigl(x_0, \theta_0^{(+)}\bigr) = \begin{pmatrix} -2 & -2 \\ 3 & 0 \end{pmatrix}, \qquad f'_+(3, 2) = \frac{1}{6}\begin{pmatrix} 0 & 2 \\ -3 & -2 \end{pmatrix} = \begin{pmatrix} 0 & \frac{1}{3} \\[1mm] -\frac{1}{2} & -\frac{1}{3} \end{pmatrix}. \tag{26}
>  \end{gather}
>  $$
>- *Elbow-up branch $\theta_0^{(-)} = \bigl(2\arctan\frac{2}{3},\, -\frac{\pi}{2}\bigr)$:* Reflecting across the radial vector $(3, 2)$ of angle $\phi = \arctan\frac{2}{3}$ gives $\theta^1 = 2\phi$ and $\theta^2 = -\frac{\pi}{2}$. Using $\cos(2\phi) = \frac{1 - (2/3)^2}{1 + (2/3)^2} = \frac{5}{13}$ and $\sin(2\phi) = \frac{4/3}{13/9} = \frac{12}{13}$, direct evaluation verifies $3\cdot\frac{5}{13} + 2\cdot\frac{12}{13} = 3$ and $3\cdot\frac{12}{13} - 2\cdot\frac{5}{13} = 2$, with $\cos(\theta^1 + \theta^2) = \frac{12}{13}$, $\sin(\theta^1 + \theta^2) = -\frac{5}{13}$, and $\det F'_\theta = 6\sin(-\frac{\pi}{2}) = -6 \neq 0$. Step 25 gives:
>  $$
>  \begin{gather}
>  F'_\theta\bigl(x_0, \theta_0^{(-)}\bigr) = \begin{pmatrix} -2 & \frac{10}{13} \\ 3 & \frac{24}{13} \end{pmatrix}, \qquad f'_-(3, 2) = -\frac{1}{6}\begin{pmatrix} \frac{24}{13} & -\frac{10}{13} \\ -3 & -2 \end{pmatrix} = \begin{pmatrix} -\frac{4}{13} & \frac{5}{39} \\[1mm] \frac{1}{2} & \frac{1}{3} \end{pmatrix}. \tag{27}
>  \end{gather}
>  $$
>Both branches in steps 26 and 27 satisfy step 22 at $x_0 = (3, 2)$ because their angular separation $|\theta_0^{(+),2} - \theta_0^{(-),2}| = \pi$ places them in disjoint local boxes $I_\theta^2$ avoiding the singular hyperplane $\theta^2 = 0$: *Corollary: Local Uniqueness of Continuous Implicit Solutions* guarantees that prescribing continuity at $x_0$ together with the initial configuration $\theta_0^{(+)}$ (or $\theta_0^{(-)}$) isolates a single branch locally, while *Proposition: Global Uniqueness of Implicit Solutions on Convex Product Neighborhoods* fails on any box large enough to contain both $\theta_0^{(+)}$ and $\theta_0^{(-)}$ because the intervening segment crosses $\theta^2 = 0$ where $\det F'_\theta = 0$.
>
>**Step 3: Boundary Singularities and Loss of Radial Controllability:**
>On any solution of step 22, the squared radial distance satisfies $\|x\|_2^2 = L_1^2 + L_2^2 + 2 L_1 L_2 \cos\theta^2 = 13 + 12\cos\theta^2$. Thus $\sin\theta^2 = 0$ occurs precisely at the outer reach boundary $\theta^2 = 0$ ($\|x\|_2 = 5$) and inner reach boundary $\theta^2 = \pm\pi$ ($\|x\|_2 = 1$). At $\theta^2 = 0$, step 23 reduces to:
>$$
>\begin{gather}
>F'_\theta\bigl(x, (\theta^1, 0)\bigr) = \begin{pmatrix} -5\sin\theta^1 & -2\sin\theta^1 \\ 5\cos\theta^1 & 2\cos\theta^1 \end{pmatrix} = \begin{pmatrix} -\sin\theta^1 \\ \cos\theta^1 \end{pmatrix}\begin{pmatrix} 5 & 2 \end{pmatrix}. \tag{28}
>\end{gather}
>$$
>Step 28 has rank $1$: every linearized end-effector velocity $\dot{x} = F'_\theta \dot{\theta}$ is orthogonal to the radial unit vector $(\cos\theta^1, \sin\theta^1)^{\mathrm{t}}$, making an outward radial command $\dot{x} = v_{\mathrm{rad}}(\cos\theta^1, \sin\theta^1)^{\mathrm{t}}$ ($v_{\mathrm{rad}} \neq 0$) impossible to realize—while near $\theta^2 \to 0$, step 25 scales joint velocities by $(\sin\theta^2)^{-1} \to \infty$.

### Local and Convex-Box Uniqueness of Implicit Solutions
*Theorem: The Implicit Function Theorem* guarantees uniqueness of $f$ strictly relative to the small product neighborhood $I_x^m \times I_y^n$: no point $(x, y) \in I_x^m \times I_y^n$ off the graph $y = f(x)$ can solve $F(x, y) = 0$. In practice, however, an implicit solution $\tilde{f}$ may be constructed on a larger or different neighborhood $W$ without specifying a priori that $\tilde{f}(W) \subseteq I_y^n$. Two complementary uniqueness principles close this gap: continuity at $x_0$ forces any local implicit solution to match $f$ near $x_0$, while non-singularity of the *row-perturbed* $y$-Jacobi matrix across a convex target set $V_y$ eliminates multiple solutions even without continuity assumptions.

$$
\begin{align}
& \textbf{Corollary: Local Uniqueness of Continuous Implicit Solutions} \\[5mm]
& \quad \text{Let } m, n, p \in \mathbb{N} \text{ (} p \ge 1 \text{), let } F \in C^p(U, \mathbb{R}^n) \text{ satisfy the hypotheses of } \text{Theorem: The Implicit Function Theorem} \\[2mm]
& \quad \text{at } (x_0, y_0) \in U \subseteq \mathbb{R}^m \times \mathbb{R}^n \text{ (with } F(x_0, y_0) = 0 \text{ and } \det F'_y(x_0, y_0) \neq 0\text{), and let } f : I_x^m \to I_y^n \text{ be the} \\[2mm]
& \quad C^p\text{-mapping resolving } F(x, y) = 0 \text{ on } I_x^m \times I_y^n \subseteq U. \\[3.5mm]
& \quad \text{Suppose that } \tilde{f} : W \to \mathbb{R}^n \text{ is a mapping defined on an open neighborhood } W \subseteq I_x^m \text{ of } x_0 \text{ such that:} \\[3.5mm]
& \qquad \text{1. } (x, \tilde{f}(x)) \in U \text{ and } F\bigl(x, \tilde{f}(x)\bigr) = 0 \text{ for all } x \in W; \\[2mm]
& \qquad \text{2. } \tilde{f}(x_0) = y_0; \\[2mm]
& \qquad \text{3. } \tilde{f} \text{ is continuous at the point } x_0. \\[3.5mm]
& \quad \text{Then there exists an open neighborhood } \Delta \subseteq W \subseteq I_x^m \text{ of } x_0 \text{ such that } \tilde{f}(\Delta) \subseteq I_y^n \text{ and:} \\[3.5mm]
& \qquad \qquad \tilde{f}(x) = f(x) \qquad \text{for all } x \in \Delta.
\end{align}
$$
(see [[Proof of Local Uniqueness of Continuous Implicit Solutions]])

Because the Multivariate Mean-Value Theorem of [[Chapter 4 - The Basic Facts of Differential Calculus of Real-Valued Functions of Several Variables]] applies componentwise to vector-valued mappings $F = (F^1, \dots, F^n)$, each row $F^i_y$ of the difference $F(x, y_2) - F(x, y_1)$ is evaluated at its own intermediate point $P_i = (x, \eta_i)$ on the segment $[y_1, y_2]$. Proving uniqueness without continuity—and establishing uniform operator-norm bounds for the variational proof of the Implicit Function Theorem—therefore rests on invertibility of the *row-perturbed* $y$-Jacobi matrix assembled from $n$ independent evaluation points $P_1, \dots, P_n$.

$$
\begin{align}
& \textbf{Lemma: Row-Perturbed Jacobian Invertibility} \\[5mm]
& \quad \text{Let } m, n \in \mathbb{N}, \text{ let } U \subseteq \mathbb{R}^{m+n} \text{ be an open neighborhood of } (x_0, y_0) \in \mathbb{R}^m \times \mathbb{R}^n, \text{ and let } F = (F^1, \dots, F^n) \in C^1(U, \mathbb{R}^n) \\[2mm]
& \quad \text{satisfy } \det F'_y(x_0, y_0) \neq 0. \text{ For every } n\text{-tuple of points } (P_1, \dots, P_n) \in U^n \text{ with } P_i = (\xi_i, \eta_i) \in \mathbb{R}^m \times \mathbb{R}^n, \\[2mm]
& \quad \text{let } F^i_y(P_i) := \left(\frac{\partial F^i}{\partial y^1}(P_i), \dots, \frac{\partial F^i}{\partial y^n}(P_i)\right) \text{ denote the } i\text{-th row of } F'_y(P_i), \text{ and define the \textit{row-perturbed } } y\text{-\textit{Jacobi matrix}:} \\[3.5mm]
& \qquad \qquad \widetilde{F}'_y(P_1, \dots, P_n) := \begin{pmatrix} F^1_y(P_1) \\ \vdots \\ F^n_y(P_n) \end{pmatrix} = \left(\frac{\partial F^i}{\partial y^j}(\xi_i, \eta_i)\right)_{i, j = 1}^n \in \mathbb{R}^{n, n}. \\[3.5mm]
& \quad \text{Then:} \\[3.5mm]
& \qquad \text{1. There exists an open product box } I = I_x^m \times I_y^n \subseteq U \text{ containing } (x_0, y_0) \text{ such that for all } P_1, \dots, P_n \in I: \\[3.5mm]
& \qquad \qquad \det \widetilde{F}'_y(P_1, \dots, P_n) \neq 0, \\[3.5mm]
& \qquad \quad \text{and consequently } \widetilde{F}'_y(P_1, \dots, P_n) \text{ is invertible.} \\[3.5mm]
& \qquad \text{2. Moreover, for any non-empty compact subset } K \subseteq I, \text{ there exists a constant } M_K > 0 \text{ such that} \\[2mm]
& \qquad \quad \sup_{P_1, \dots, P_n \in K} \bigl\|\bigl[\widetilde{F}'_y(P_1, \dots, P_n)\bigr]^{-1}\bigr\|_{\mathrm{op}} \le M_K < +\infty.
\end{align}
$$
(see [[Proof of Row-Perturbed Jacobian Invertibility]])

Whenever $V_y \subseteq \mathbb{R}^n$ is open and convex and the row-perturbed determinant never vanishes on $W_x \times V_y$, any two solutions $y_1, y_2 \in V_y$ at the same $x \in W_x$ are joined by a line segment lying wholly in $V_y$, yielding a homogeneous linear system whose invertible matrix forces $y_1 = y_2$.

$$
\begin{align}
& \textbf{Proposition: Global Uniqueness of Implicit Solutions on Convex Product Neighborhoods} \\[5mm]
& \quad \text{Let } m, n \in \mathbb{N}, \text{ let } U \subseteq \mathbb{R}^{m+n} \text{ be an open neighborhood of } (x_0, y_0) \in \mathbb{R}^m \times \mathbb{R}^n, \text{ and let } F \in C^1(U, \mathbb{R}^n) \\[2mm]
& \quad \text{satisfy } \det F'_y(x_0, y_0) \neq 0. \text{ Suppose } I = W_x \times V_y \subseteq U \text{ is a product neighborhood of } (x_0, y_0) \text{ such that:} \\[3.5mm]
& \qquad \text{1. } V_y \subseteq \mathbb{R}^n \text{ is open and convex (in particular, an open } n\text{-dimensional box } I_y^n \text{ or an open ball } B(y_0; r)\text{);} \\[2mm]
& \qquad \text{2. } \det \widetilde{F}'_y(P_1, \dots, P_n) \neq 0 \text{ for all } P_1, \dots, P_n \in I \text{ (guaranteed on a sufficiently small box by } \text{Lemma: Row-Perturbed Jacobian Invertibility}\text{).} \\[3.5mm]
& \quad \text{Then for every fixed } x \in W_x, \text{ the system } F(x, y) = 0 \text{ admits \textit{at most one} solution } y \in V_y \text{ (even without continuity} \\[2mm]
& \quad \text{assumptions on } x \mapsto y\text{). Explicitly, if } y_1, y_2 \in V_y \text{ satisfy } F(x, y_1) = F(x, y_2) = 0, \text{ then } y_1 = y_2.
\end{align}
$$
(see [[Proof of Global Uniqueness of Implicit Solutions on Convex Product Neighborhoods]])

>[!warning]+ Warning: Non-Convex Target Boxes Permit Multiple Branches Even with Everywhere Invertible Jacobians
>Both hypotheses in *Proposition: Global Uniqueness of Implicit Solutions on Convex Product Neighborhoods* are genuinely required:
>1. **Even when $\det F'_y \neq 0$ everywhere on a convex target set $V_y$, $\det \widetilde{F}'_y$ can still vanish when $n \ge 2$:** Consider the polar-coordinate map $F : \mathbb{R}^2 \times V_\theta \to \mathbb{R}^2$ on the convex strip $V_\theta := (0, \infty) \times (0, 3\pi)$ given by:
>
>$$
>\begin{gather}
>F\bigl((x^1, x^2), (r, \theta)\bigr) := \begin{pmatrix} r\cos\theta - x^1 \\ r\sin\theta - x^2 \end{pmatrix} = \begin{pmatrix} 0 \\ 0 \end{pmatrix}. \tag{29}
>\end{gather}
>$$
>
>At every single point $(x, (r, \theta)) \in \mathbb{R}^2 \times V_\theta$, the ordinary $y$-Jacobian determinant satisfies $\det F'_{(r, \theta)} = r > 0$. Nevertheless, at $x = (0, 1)$, both $(r_1, \theta_1) = (1, \frac{\pi}{2})$ and $(r_2, \theta_2) = (1, \frac{5\pi}{2})$ lie in $V_\theta$ and solve step 29. Uniqueness fails despite $\det F'_{(r, \theta)} = r > 0$ everywhere because for $P_1 = (x, (1, \theta_1))$ and $P_2 = (x, (1, \theta_2))$ along the connecting segment, the row-perturbed determinant $\det \widetilde{F}'_{(r,\theta)}(P_1, P_2) = \cos\theta_1\cos\theta_2 + \sin\theta_1\sin\theta_2 = \cos(\theta_1 - \theta_2)$ vanishes whenever $|\theta_1 - \theta_2| = \frac{\pi}{2}$.
>2. **Non-convex target sets $V_y$ also break uniqueness for $n = 1$:** On $V_y := (-\infty, -1) \cup (1, \infty)$ for $F(x, y) = y^2 - x = 0$, $\partial_y F(x, y) = 2y \neq 0$ everywhere on $V_y$, yet $y_1 = -2$ and $y_2 = +2$ both solve $F(4, y) = 0$ because $[y_1, y_2]$ exits $V_y$.

---
# Higher-Order Smoothness, Implicit Curve Geometry, and the Legendre Transform
Because the implicit derivative $f'(x) = -[F'_y(x, f(x))]^{-1} F'_x(x, f(x))$ expresses the differential of $f$ algebraically in terms of $F'_x$, $F'_y$, and matrix inversion, higher-order smoothness $f \in C^p$ follows immediately once matrix inversion itself is shown to be $C^\infty$ smooth. This mechanism governs both classical implicit curve geometry (inflection points and curvature) and the multivariate Legendre transform underlying Hamiltonian mechanics and partial differential equations.

### Smoothness of Matrix Inversion and Higher-Order Implicit Derivatives
Identifying $\mathbb{R}^{n, n}$ with $\mathbb{R}^{n^2}$, the general linear group $\mathrm{GL}_n(\mathbb{R})$ of invertible $n$-by-$n$ matrices is the preimage of $\mathbb{R} \setminus \{0\}$ under the continuous determinant polynomial ([[Chapter 3 - Determinants]]), hence an open subset of $\mathbb{R}^{n, n}$. Cramer's adjugate formula expresses every entry of $A^{-1}$ as a rational function of the entries of $A$ with non-vanishing denominator $\det A$, establishing $C^\infty$ regularity and a closed-form differential.

$$
\begin{align}
& \textbf{Lemma: Smoothness of Matrix Inversion on the General Linear Group} \\[5mm]
& \quad \text{Let } n \in \mathbb{N}, \text{ identify } \mathbb{R}^{n, n} \cong \mathbb{R}^{n^2} \text{ via standard matrix entries, and let} \\[3.5mm]
& \qquad \qquad \mathrm{GL}_n(\mathbb{R}) := \{A \in \mathbb{R}^{n, n} \mid \det A \neq 0\} \\[3.5mm]
& \quad \text{denote the set of invertible } n\text{-by-}n \text{ real matrices (the \textit{real general linear group}). Then:} \\[3.5mm]
& \qquad \text{1. \textit{Openness:}} \quad \mathrm{GL}_n(\mathbb{R}) \text{ is an open subset of } \mathbb{R}^{n, n}. \\[3.5mm]
& \qquad \text{2. \textit{Adjugate Representation and } } C^\infty\text{ \textit{Smoothness:}} \quad \text{The matrix inversion mapping } \operatorname{Inv} : \mathrm{GL}_n(\mathbb{R}) \to \mathrm{GL}_n(\mathbb{R}) \\[2mm]
& \qquad \quad \text{defined by } \operatorname{Inv}(A) := A^{-1} \text{ satisfies } \operatorname{Inv}(A) = \frac{1}{\det A}\operatorname{adj}(A) \text{ (with } A^{-1} = (1/A_{1,1}) \text{ when } n = 1\text{,} \\[2mm]
& \qquad \quad \text{and } (A^{-1})_{j, k} = \frac{(-1)^{j+k}\det A^{(k, j)}}{\det A} \text{ for } n \ge 2\text{), and belongs to } C^\infty\bigl(\mathrm{GL}_n(\mathbb{R}), \mathbb{R}^{n, n}\bigr). \\[3.5mm]
& \qquad \text{3. \textit{First Differential and Entrywise Partial Derivatives:}} \quad \text{For every } A \in \mathrm{GL}_n(\mathbb{R}) \text{ and every matrix increment} \\[2mm]
& \qquad \quad H \in T_A\mathbb{R}^{n, n} \cong \mathbb{R}^{n, n}, \text{ the differential } d(\operatorname{Inv})(A) \text{ acts by:} \\[3.5mm]
& \qquad \qquad d(\operatorname{Inv})(A)H = -A^{-1} H A^{-1}, \\[3.5mm]
& \qquad \quad \text{with coordinate partial derivatives } \frac{\partial (A^{-1})}{\partial A_{r, s}} = -A^{-1} E_{r, s} A^{-1}, \text{ i.e., } \frac{\partial (A^{-1})_{j, k}}{\partial A_{r, s}} = -(A^{-1})_{j, r}(A^{-1})_{s, k} \\[2mm]
& \qquad \quad \text{for all } j, k, r, s \in \{1, \dots, n\} \text{ (where } E_{r, s} \in \mathbb{R}^{n, n} \text{ has } 1 \text{ in entry } (r, s) \text{ and } 0 \text{ elsewhere).}
\end{align}
$$
(see [[Proof of Smoothness of Matrix Inversion on the General Linear Group]])

Bootstrapping regularity from $C^1$ to $C^p$ via *Lemma: Smoothness of Matrix Inversion on the General Linear Group* and differentiating $F(x, f(x)) \equiv 0$ twice via the Chain Rule produces the exact second-order partial derivatives and bilinear Hessian-paired second differential of any implicit mapping.

$$
\begin{align}
& \textbf{Proposition: Higher-Order Smoothness and Second Derivative of Implicit Mappings} \\[5mm]
& \quad \text{Let } m, n, p \in \mathbb{N} \text{ with } p \ge 1, \text{ let } U \subseteq \mathbb{R}^{m+n} \text{ be an open neighborhood of } (x_0, y_0), \text{ let } F \in C^p(U, \mathbb{R}^n) \\[2mm]
& \quad \text{satisfy } F(x_0, y_0) = 0 \text{ and } \det F'_y(x_0, y_0) \neq 0, \text{ and let } f : I_x^m \to I_y^n \text{ be a } C^1\text{-mapping resolving } F(x, y) = 0 \\[2mm]
& \quad \text{on an open product box } I = I_x^m \times I_y^n \subseteq U \text{ on which } \det F'_y(x, y) \neq 0 \text{ everywhere, satisfying} \\[3.5mm]
& \qquad \qquad f'(x) = -\Bigl[F'_y\bigl(x, f(x)\bigr)\Bigr]^{-1} F'_x\bigl(x, f(x)\bigr) \qquad \text{for all } x \in I_x^m. \\[3.5mm]
& \quad \text{Then:} \\[3.5mm]
& \qquad \text{1. \textit{Smoothness Bootstrapping:}} \quad f \in C^p(I_x^m, \mathbb{R}^n) \text{ (and } f \in C^\infty(I_x^m, \mathbb{R}^n) \text{ whenever } F \in C^\infty(U, \mathbb{R}^n)\text{).} \\[3.5mm]
& \qquad \text{2. \textit{General Second-Order Partial Derivatives (} } p \ge 2 \text{ \textit{):}} \quad \text{If } p \ge 2, \text{ then for every } x \in I_x^m \text{ (setting } y := f(x)\text{)} \\[2mm]
& \qquad \quad \text{and all } i, k \in \{1, \dots, m\}, \text{ the second partial derivative column } \partial_{ki} f(x) = \bigl(\partial_{ki} f^1(x), \dots, \partial_{ki} f^n(x)\bigr)^{\mathrm{t}} \in \mathbb{R}^n \text{ is:} \\[3.5mm]
& \qquad \qquad \partial_{ki} f(x) = -\Bigl[F'_y(x, y)\Bigr]^{-1} \Bigl[ \partial_{x^k x^i} F(x, y) + \partial_{y^j x^i} F(x, y)\,\partial_k f^j(x) + \partial_{x^k y^a} F(x, y)\,\partial_i f^a(x) + \partial_{y^j y^a} F(x, y)\,\partial_i f^a(x)\,\partial_k f^j(x) \Bigr], \\[3.5mm]
& \qquad \quad \text{(with Einstein summation over } a, j \in \{1, \dots, n\}\text{). Equivalently, in bilinear form for } h_1, h_2 \in \mathbb{R}^m: \\[3.5mm]
& \qquad \qquad d^2 f(x)(h_1, h_2) = -\Bigl[F'_y(x, y)\Bigr]^{-1}\, D^2 F(x, y)\Bigl(\bigl(h_1, df(x)h_1\bigr),\; \bigl(h_2, df(x)h_2\bigr)\Bigr), \\[3.5mm]
& \qquad \quad \text{where } D^2 F^r(x, y)(u, v) := u^{\mathrm{t}} H_{F^r}(x, y)\,v \text{ for } r \in \{1, \dots, n\}. \\[3.5mm]
& \qquad \text{3. \textit{Planar Specialization (} } m = n = 1, \; p \ge 2 \text{ \textit{):}} \quad \text{When } m = n = 1 \text{ and } p \ge 2, \text{ for all } x \in I_x \text{ (with } y = f(x)\text{):} \\[3.5mm]
& \qquad \qquad f''(x) = -\frac{\partial_{xx} F + 2\,\partial_{xy} F\,f'(x) + \partial_{yy} F\,\bigl(f'(x)\bigr)^2}{\partial_y F} = -\frac{\partial_{xx} F\,(\partial_y F)^2 - 2\,\partial_{xy} F\,(\partial_x F)(\partial_y F) + \partial_{yy} F\,(\partial_x F)^2}{(\partial_y F)^3}, \\[3.5mm]
& \qquad \quad \text{with all partial derivatives of } F \text{ evaluated at } (x, f(x)).
\end{align}
$$
(see [[Proof of Higher-Order Smoothness and Second Derivative of Implicit Mappings]])

In two dimensions ($m = n = 1$), the numerator $Q_F$ appearing in $f''(x)$ is symmetric under exchanging $x$ and $y$, enabling a coordinate-independent geometric characterization of inflection points and curvature along any regular implicit planar curve $F(x, y) = 0$, even at vertical tangents where $\partial_y F = 0$ yet $\partial_x F \neq 0$.

$$
\begin{align}
& \textbf{Proposition: Inflection Condition and Curvature of an Implicit Planar Curve} \\[5mm]
& \quad \text{Let } U \subseteq \mathbb{R}^2 \text{ be an open set, let } F \in C^2(U, \mathbb{R}), \text{ and let } (x_0, y_0) \in U \text{ be a noncritical point} \\[2mm]
& \quad \text{lying on the implicit planar curve } F(x, y) = 0 \text{ (so } F(x_0, y_0) = 0 \text{ and } \nabla F(x_0, y_0) = (\partial_x F(x_0, y_0), \partial_y F(x_0, y_0)) \neq (0, 0)\text{).} \\[2mm]
& \quad \text{Define the symmetric second-order differential form } Q_F(x_0, y_0) \text{ by:} \\[3.5mm]
& \qquad \qquad Q_F(x_0, y_0) := \Bigl(\partial_{xx} F\,(\partial_y F)^2 - 2\,\partial_{xy} F\,(\partial_x F)(\partial_y F) + \partial_{yy} F\,(\partial_x F)^2\Bigr)(x_0, y_0). \\[3.5mm]
& \quad \text{Then:} \\[3.5mm]
& \qquad \text{1. \textit{Necessary Inflection Condition:}} \quad \text{If } (x_0, y_0) \text{ is a point of inflection of the local } C^2 \text{ implicit curve} \\[2mm]
& \qquad \quad \text{(meaning that the local representation } y = f(x) \text{ when } \partial_y F(x_0, y_0) \neq 0\text{, or } x = g(y) \text{ when } \partial_x F(x_0, y_0) \neq 0\text{,} \\[2mm]
& \qquad \quad \text{transitions between strict convexity and strict concavity at } (x_0, y_0)\text{), then:} \\[3.5mm]
& \qquad \qquad Q_F(x_0, y_0) = \Bigl(\partial_{xx} F\,(\partial_y F)^2 - 2\,\partial_{xy} F\,(\partial_x F)(\partial_y F) + \partial_{yy} F\,(\partial_x F)^2\Bigr)(x_0, y_0) = 0. \\[3.5mm]
& \qquad \text{2. \textit{Curvature Formulas:}} \quad \text{The unsigned geometric curvature } \kappa(x_0, y_0) \ge 0 \text{ of the implicit curve } F(x, y) = 0 \text{ at } (x_0, y_0) \text{ is:} \\[3.5mm]
& \qquad \qquad \kappa(x_0, y_0) = \frac{\bigl|Q_F(x_0, y_0)\bigr|}{\|\nabla F(x_0, y_0)\|_2^3} = \frac{\bigl|\partial_{xx} F\,(\partial_y F)^2 - 2\,\partial_{xy} F\,(\partial_x F)(\partial_y F) + \partial_{yy} F\,(\partial_x F)^2\bigr|}{\bigl((\partial_x F)^2 + (\partial_y F)^2\bigr)^{3/2}}(x_0, y_0). \\[3.5mm]
& \qquad \quad \text{Whenever } \partial_y F(x_0, y_0) \neq 0, \text{ the signed curvature } k(x_0) \text{ of the local graph } y = f(x) \text{ is:} \\[3.5mm]
& \qquad \qquad k(x_0) = -\operatorname{sgn}\bigl(\partial_y F(x_0, y_0)\bigr)\,\frac{Q_F(x_0, y_0)}{\bigl((\partial_x F(x_0, y_0))^2 + (\partial_y F(x_0, y_0))^2\bigr)^{3/2}}.
\end{align}
$$
(see [[Proof of Inflection Condition and Curvature of an Implicit Planar Curve]])

>[!example]- Example: Fold Bifurcation and Curvature Analysis of a Genetic Toggle Switch (Molecular Systems Biology)
>**Premise:** In synthetic molecular systems biology, two mutually repressing genes express dimensionless protein concentrations $u > 0$ and $v > 0$ governed at steady state on the open positive orthant $U := (0, \infty)^3 \subset \mathbb{R}^3$ by a Hill-repression toggle-switch system parameterized by synthesis rate $\alpha_1 > 0$ (with fixed partner synthesis rate $\alpha_2 = 27$ and dissociation threshold $K = 11$):
>$$
>\begin{gather}
>G(\alpha_1, u, v) := \begin{pmatrix} u(1 + v^2) - \alpha_1 \\ v(11 + u^2) - 27 \end{pmatrix} = \begin{pmatrix} 0 \\ 0 \end{pmatrix}. \tag{30}
>\end{gather}
>$$
>1. Compute the $2$-by-$2$ steady-state Jacobi matrix $G_{(u, v)}(\alpha_1, u, v)$ and its determinant, apply *Theorem: The Implicit Function Theorem* at the regular state $(\alpha_{1,0}, u_0, v_0) = (\frac{97}{16}, 1, \frac{9}{4})$ to compute the exact sensitivity vector $\bigl(u'(\frac{97}{16}),\, v'(\frac{97}{16})\bigr)^{\mathrm{t}}$, and determine the fold-bifurcation point $(\alpha_{1,*}, u_*, v_*)$ having $u_* = 5$ where $\det G_{(u, v)} = 0$.
>2. Eliminate $v = \frac{27}{11 + u^2}$ to reduce step 30 to the scalar planar curve $F(\alpha_1, u) := u\bigl(1 + \frac{729}{(11 + u^2)^2}\bigr) - \alpha_1 = 0$ on $(0, \infty)^2$. Apply *Proposition: Higher-Order Smoothness and Second Derivative of Implicit Mappings* at $(\frac{97}{16}, 1)$ to verify $u'(\frac{97}{16})$ and compute $u''(\frac{97}{16})$.
>3. At the fold bifurcation $(\alpha_{1,*}, u_*)$, check that $\nabla F \neq (0, 0)$, use *Proposition: Inflection Condition and Curvature of an Implicit Planar Curve* to compute the exact geometric curvature $\kappa(\alpha_{1,*}, u_*)$, and confirm that the curve turns smoothly into a bistable fold ($\kappa \neq 0$) rather than an inflection point.
>
>**Solution:**
>**Step 1: System Jacobian, Regular Sensitivity, and Fold Threshold:**
>On $U = (0, \infty)^3$, $G \in C^\infty(U, \mathbb{R}^2)$ in step 30 has partial Jacobi matrices:
>$$
>\begin{gather}
>G_{\alpha_1}(\alpha_1, u, v) = \begin{pmatrix} -1 \\ 0 \end{pmatrix}, \qquad G_{(u, v)}(\alpha_1, u, v) = \begin{pmatrix} 1 + v^2 & 2 u v \\ 2 u v & 11 + u^2 \end{pmatrix}, \qquad \det G_{(u, v)} = (1 + v^2)(11 + u^2) - 4 u^2 v^2. \tag{31}
>\end{gather}
>$$
>At $(\alpha_{1,0}, u_0, v_0) = (\frac{97}{16}, 1, \frac{9}{4})$, direct evaluation confirms $G(\frac{97}{16}, 1, \frac{9}{4}) = (1(1 + \frac{81}{16}) - \frac{97}{16},\; \frac{9}{4}(12) - 27) = (0, 0)$ and $\det G_{(u, v)}(\frac{97}{16}, 1, \frac{9}{4}) = \frac{97}{16}(12) - \frac{81}{4} = \frac{291 - 81}{4} = \frac{105}{2} \neq 0$. By *Theorem: The Implicit Function Theorem*, step 30 uniquely defines $(u(\alpha_1), v(\alpha_1)) \in C^\infty$ near $\alpha_{1,0} = \frac{97}{16}$ with derivative:
>$$
>\begin{gather}
>\begin{pmatrix} u'(\frac{97}{16}) \\[1mm] v'(\frac{97}{16}) \end{pmatrix} = -\bigl[G_{(u, v)}\bigr]^{-1} G_{\alpha_1} = -\frac{2}{105}\begin{pmatrix} 12 & -\frac{9}{2} \\[1mm] -\frac{9}{2} & \frac{97}{16} \end{pmatrix}\begin{pmatrix} -1 \\ 0 \end{pmatrix} = \begin{pmatrix} \frac{8}{35} \\[1mm] -\frac{3}{35} \end{pmatrix}. \tag{32}
>\end{gather}
>$$
>At $u_* = 5$, the second equation of step 30 yields $v_* = \frac{27}{11 + 25} = \frac{3}{4}$, and the first yields $\alpha_{1,*} = 5\bigl(1 + \frac{9}{16}\bigr) = \frac{125}{16}$. Checking step 31 at $(\frac{125}{16}, 5, \frac{3}{4})$ gives $\det G_{(u, v)} = \frac{25}{16}(36) - \bigl(\frac{15}{2}\bigr)^2 = \frac{225}{4} - \frac{225}{4} = 0$, locating a fold bifurcation.
>
>**Step 2: Scalar Reduction and Second-Order Implicit Differentiation:**
>Setting $g(u) := u\bigl(1 + \frac{729}{(11 + u^2)^2}\bigr)$, step 30 reduces on $(0, \infty)^2$ to $F(\alpha_1, u) := g(u) - \alpha_1 = 0$. Differentiating $g$ yields:
>$$
>\begin{gather}
>\partial_{\alpha_1} F = -1, \qquad \partial_u F = g'(u) = 1 + 729\frac{11 - 3 u^2}{(11 + u^2)^3} = \frac{u^6 + 33 u^4 - 1824 u^2 + 9350}{(11 + u^2)^3} = \frac{(u^2 - 25)(u^4 + 58 u^2 - 374)}{(11 + u^2)^3}. \tag{33}
>\end{gather}
>$$
>At $(\alpha_{1,0}, u_0) = (\frac{97}{16}, 1)$, step 33 gives $\partial_u F = 1 + \frac{729(8)}{1728} = 1 + \frac{27}{8} = \frac{35}{8} \neq 0$, whence $u'(\frac{97}{16}) = -\frac{-1}{35/8} = \frac{8}{35}$ (confirming step 32). Differentiating $g'(u)$ gives:
>$$
>\begin{gather}
>\partial_{uu} F(\alpha_1, u) = g''(u) = 729\frac{-6u(11 + u^2) - 6u(11 - 3u^2)}{(11 + u^2)^4} = \frac{8748\,u(u^2 - 11)}{(11 + u^2)^4}. \tag{34}
>\end{gather}
>$$
>At $(\frac{97}{16}, 1)$, step 34 gives $\partial_{uu} F = \frac{8748(1)(-10)}{12^4} = -\frac{87480}{20736} = -\frac{135}{32}$, while $\partial_{\alpha_1 \alpha_1} F = \partial_{\alpha_1 u} F = 0$. Applying *Proposition: Higher-Order Smoothness and Second Derivative of Implicit Mappings* (Part 3) produces:
>$$
>\begin{gather}
>u''\!\left(\frac{97}{16}\right) = -\frac{\partial_{uu} F\,(\partial_{\alpha_1} F)^2}{(\partial_u F)^3} = -\frac{\left(-\frac{135}{32}\right)(-1)^2}{\left(\frac{35}{8}\right)^3} = \frac{135}{32}\cdot\frac{512}{42875} = \frac{2160}{42875} = \frac{432}{8575} \approx 0.05038. \tag{35}
>\end{gather}
>$$
>
>**Step 3: Curvature and Non-Inflection Verification at the Fold Bifurcation:**
>At $(\alpha_{1,*}, u_*) = (\frac{125}{16}, 5)$, step 33 gives $\partial_u F(\frac{125}{16}, 5) = 0$ (vertical tangent in the $(\alpha_1, u)$-plane), yet $\partial_{\alpha_1} F(\frac{125}{16}, 5) = -1 \neq 0$, so $(\frac{125}{16}, 5)$ is a noncritical point of $F$. Evaluating step 34 at $u_* = 5$ yields:
>$$
>\begin{gather}
>\partial_{uu} F\!\left(\frac{125}{16}, 5\right) = g''(5) = \frac{8748(5)(25 - 11)}{36^4} = \frac{612360}{1679616} = \frac{35}{96} > 0. \tag{36}
>\end{gather}
>$$
>Applying *Proposition: Inflection Condition and Curvature of an Implicit Planar Curve* with $\partial_{\alpha_1} F = -1$, $\partial_u F = 0$, $\partial_{\alpha_1 \alpha_1} F = \partial_{\alpha_1 u} F = 0$, and step 36 yields the exact fold curvature:
>$$
>\begin{gather}
>Q_F\!\left(\frac{125}{16}, 5\right) = \frac{35}{96}(-1)^2 = \frac{35}{96} \neq 0, \qquad \kappa\!\left(\frac{125}{16}, 5\right) = \frac{|35/96|}{\bigl((-1)^2 + 0^2\bigr)^{3/2}} = \frac{35}{96} > 0. \tag{37}
>\end{gather}
>$$
>Because $Q_F(\frac{125}{16}, 5) = \frac{35}{96} \neq 0$ in step 37, $(\frac{125}{16}, 5)$ is not an inflection point of the implicit curve; instead, $g'(5) = 0$ and $g''(5) = \frac{35}{96} > 0$ prove that $\alpha_1 = g(u)$ attains a strict local minimum at $u_* = 5$, creating two steady-state branches for $\alpha_1 > \frac{125}{16}$ and eliminating the upper bistable state below the fold threshold $\alpha_1 < \frac{125}{16}$.

### The Local Multivariate Legendre Transform
A hypersurface $y = f(x)$ in $\mathbb{R}^{m+1}$ admits two dual descriptions: pointwise via its heights $f(x)$ over state coordinates $x \in \mathbb{R}^m$, or envelope-wise via the signed vertical intercepts of its supporting tangent hyperplanes ([[Chapter 4 - The Basic Facts of Differential Calculus of Real-Valued Functions of Several Variables]]). Passing from state coordinates $x$ to slope coordinates $\xi = \nabla f(x)$ ([[Chapter 3 - The Basic Laws of Differentiation]]) generalizes the one-dimensional Legendre–Fenchel duality of [[Chapter 4 - The Study of Functions Using Methods of Differential Calculus|Module 5, Chapter 4]] to $m$ variables whenever the gradient relation $\xi = \nabla f(x)$ can be resolved locally for $x = \psi(\xi)$.

$$
\begin{align}
& \textbf{Definition: Local Multivariate Legendre Transform} \\[5mm]
& \quad \text{Let } m \in \mathbb{N}, \text{ let } U \subseteq \mathbb{R}^m \text{ be an open neighborhood of a point } x_0 = (x_0^1, \dots, x_0^m) \in \mathbb{R}^m, \text{ and let } f \in C^1(U, \mathbb{R}). \\[2mm]
& \quad \text{Define the \textit{conjugate (dual) slope variables}} \text{ } \xi = (\xi_1, \dots, \xi_m) \in \mathbb{R}^m \text{ via the gradient relation:} \\[3.5mm]
& \qquad \qquad \xi_i = \frac{\partial f}{\partial x^i}(x^1, \dots, x^m) \qquad \bigl(i \in \{1, \dots, m\}\bigr), \qquad \text{i.e.,} \qquad \xi = \nabla f(x). \\[3.5mm]
& \quad \text{Whenever there exist open neighborhoods } V_x \subseteq U \text{ of } x_0 \text{ and } V_\xi \subseteq \mathbb{R}^m \text{ of } \xi_0 := \nabla f(x_0) \text{ (or an open product box } I_\xi^m \times I_x^m\text{)} \\[2mm]
& \quad \text{together with a differentiable mapping } \psi : V_\xi \to V_x \text{ such that } \xi = \nabla f(x) \iff x = \psi(\xi) \text{ on } V_\xi \times V_x, \\[2mm]
& \quad \text{the \textit{local Legendre transform}} \text{ of } f \text{ at } (x_0, \xi_0) \text{ is the function } f^* : V_\xi \to \mathbb{R} \text{ defined by:} \\[3.5mm]
& \qquad \qquad f^*(\xi_1, \dots, \xi_m) := \sum_{i=1}^m \xi_i\,\psi^i(\xi) - f\bigl(\psi(\xi)\bigr) = \langle \xi, x(\xi) \rangle - f\bigl(x(\xi)\bigr) \qquad \bigl(\xi \in V_\xi,\; x(\xi) := \psi(\xi)\bigr).
\end{align}
$$

##### Geometric Tangency Duality of the Legendre Transform
```easy-tikz
title $\text{Geometric Duality of the Legendre Transform: } f^*(\xi_0) = \xi_0 x_0 - f(x_0)$
xlabel $x$
ylabel $y$
show x from -2.8 to 5.6 and y from -1.8 to 3.8
axes on the center
size 12 x 8
plot 0.25*x^2 + 0.5 from x = -2.6 to 3.4, in teal, very thick
plot 1.3*x from x = -1.2 to 2.85, in green, dashed
plot 1.3*x - 1.19 from x = -0.35 to 3.75, in orange, very thick
draw a line from (2.6, 2.19) to (2.6, 3.38), in purple, very thick
draw a line from (0.0, 0.0) to (0.0, -1.19), in red, very thick
draw a line from (0.7, 0.6225) to (0.7, 0.91), in brown, dashed
draw a point at (-2.1, 1.6025) with label $y = f(x)$, in teal
draw a point at (-1.15, -1.495) with label $y = \xi_0 x$, in green
draw a point at (3.5, 3.36) with label $y = \xi_0 x - f^*(\xi_0)$, in orange
draw a point at (2.6, 2.19) with label $\bigl(x_0, f(x_0)\bigr)$, in teal
draw a point at (2.6, 2.785) with label $f^*(\xi_0) = \xi_0 x_0 - f(x_0)$, in purple
draw a point at (2.6, 3.38) with label $(x_0, \xi_0 x_0)$, in green
draw a point at (0.0, -1.19) with label $\bigl(0, -f^*(\xi_0)\bigr)$, in red
draw a point at (0.7, 0.766) with label $\xi_0 x - f(x) < f^*(\xi_0)$, in brown
```

>[!danger]+ Intuition: Trading State Coordinates for Supporting Hyperplane Slopes
>The tangent hyperplane to the graph $y = f(x)$ at $x_0 = \psi(\xi_0)$ has slope vector $\xi_0 = \nabla f(x_0)$ and passes through $(x_0, f(x_0))$, so its affine equation is $y = \langle \xi_0, x \rangle - \bigl(\langle \xi_0, x_0 \rangle - f(x_0)\bigr) = \langle \xi_0, x \rangle - f^*(\xi_0)$. Consequently, $-f^*(\xi_0)$ is the exact signed $y$-intercept at $x = 0$ of the tangent hyperplane having slope $\xi_0$, and $f^*(\xi_0)$ equals the signed vertical gap between the linear hyperplane $y = \langle \xi_0, x \rangle$ through the origin and the graph $y = f(x)$ at the tangency point $x_0$.

Applying *Theorem: The Implicit Function Theorem* directly to the system $F(\xi, x) := \nabla f(x) - \xi = 0$ shows that the partial Jacobi matrix with respect to $x$ is precisely the [[Chapter 4 - The Basic Facts of Differential Calculus of Real-Valued Functions of Several Variables|Hessian matrix]] $H_f(x_0)$. Whenever $\det H_f(x_0) \neq 0$, the local Legendre transform exists, retains full $C^p$ smoothness, restores $f$ upon a second application (involutivity), intertwines Hessians by matrix inversion, and preserves local strict convexity via [[Chapter 4 - The Basic Facts of Differential Calculus of Real-Valued Functions of Several Variables|Sylvester's Criterion]].

$$
\begin{align}
& \textbf{Theorem: Local Existence, Involutivity, Convexity, and Hessian Duality of the Multivariate Legendre Transform} \\[5mm]
& \quad \text{Let } m, p \in \mathbb{N} \text{ with } p \ge 2, \text{ let } U \subseteq \mathbb{R}^m \text{ be an open neighborhood of } x_0 \in \mathbb{R}^m, \text{ let } f \in C^p(U, \mathbb{R}), \\[2mm]
& \quad \text{and set } \xi_0 := \nabla f(x_0) \in \mathbb{R}^m. \text{ Assume that the Hessian matrix } H_f(x_0) = \left(\frac{\partial^2 f}{\partial x^i \partial x^j}(x_0)\right)_{i, j = 1}^m \in \mathbb{R}^{m, m} \text{ is invertible:} \\[3.5mm]
& \qquad \qquad d(x_0) := \det H_f(x_0) \neq 0. \\[3.5mm]
& \quad \text{Then:} \\[3.5mm]
& \qquad \text{1. \textit{Local Existence and } } C^p \text{ \textit{Regularity:}} \quad \text{There exists an open product neighborhood } I_\xi^m \times I_x^m \subseteq \mathbb{R}^m \times U \text{ of } (\xi_0, x_0) \\[2mm]
& \qquad \quad \text{and a unique mapping } \psi \in C^{p-1}(I_\xi^m, I_x^m) \text{ resolving } \xi = \nabla f(x) \iff x = \psi(\xi) \text{ on } I_\xi^m \times I_x^m. \\[2mm]
& \qquad \quad \text{The resulting local Legendre transform } f^*(\xi) := \sum_{i=1}^m \xi_i \psi^i(\xi) - f(\psi(\xi)) \text{ belongs to } C^p(I_\xi^m, \mathbb{R}) \\[2mm]
& \qquad \quad \text{and satisfies } df^*(\xi) = \sum_{i=1}^m \psi^i(\xi)\,d\xi_i, \text{ i.e., } \nabla_\xi f^*(\xi) = \psi(\xi) \text{ on } I_\xi^m. \\[3.5mm]
& \qquad \text{2. \textit{Symmetric Form and Local Involutivity:}} \quad \text{On } I_\xi^m \times I_x^m, \text{ pairs } (x, \xi) \text{ with } \xi = \nabla f(x) \text{ satisfy the symmetric duality:} \\[3.5mm]
& \qquad \qquad f^*(\xi) + f(x) = \sum_{i=1}^m \xi_i x^i = \langle \xi, x \rangle, \qquad \xi_i = \frac{\partial f}{\partial x^i}(x), \qquad x^i = \frac{\partial f^*}{\partial \xi_i}(\xi) \qquad \bigl(i \in \{1, \dots, m\}\bigr). \\[3.5mm]
& \qquad \quad \text{Moreover, there exist smaller open neighborhoods } J_x^m \subseteq I_x^m \text{ of } x_0 \text{ and } J_\xi^m \subseteq I_\xi^m \text{ of } \xi_0 \text{ on which the local} \\[2mm]
& \qquad \quad \text{Legendre transform } (f^*)^* : J_x^m \to \mathbb{R} \text{ of } f^* \text{ exists and recovers } f \text{ identically: } (f^*)^*(x) = f(x) \text{ for all } x \in J_x^m. \\[3.5mm]
& \qquad \text{3. \textit{Hessian and Cofactor Duality:}} \quad \text{For every corresponding pair } (x, \xi) \in I_x^m \times I_\xi^m \text{ with } \xi = \nabla f(x), \text{ the Hessian matrices} \\[2mm]
& \qquad \quad H_f(x) \text{ and } H_{f^*}(\xi) \text{ are mutually inverse symmetric matrices with determinants } d(x) := \det H_f(x) \neq 0 \text{ and } d^*(\xi) := \det H_{f^*}(\xi) \neq 0\text{:} \\[3.5mm]
& \qquad \qquad H_{f^*}(\xi) = \bigl[H_f(x)\bigr]^{-1}, \qquad d(x) \cdot d^*(\xi) = 1. \\[3.5mm]
& \qquad \quad \text{Letting } d_{ij}(x) \text{ and } d^*_{ij}(\xi) \text{ denote the } (i, j)\text{-cofactors of } H_f(x) \text{ and } H_{f^*}(\xi) \text{ respectively, for all } i, j \in \{1, \dots, m\}: \\[3.5mm]
& \qquad \qquad \frac{\partial^2 f^*}{\partial \xi_i \partial \xi_j}(\xi) = \frac{d_{ij}(x)}{d(x)}, \qquad \frac{\partial^2 f}{\partial x^i \partial x^j}(x) = \frac{d^*_{ij}(\xi)}{d^*(\xi)}. \\[3.5mm]
& \qquad \text{4. \textit{Preservation of Local Convexity:}} \quad \text{If } f \text{ is convex on a convex neighborhood of } x_0 \text{ (i.e., } f((1-t)u + t v) \le (1-t)f(u) + t f(v) \\[2mm]
& \qquad \quad \text{for all } t \in [0, 1]\text{), then } H_f(x_0) \succ 0 \text{ is positive definite, and there exists an open convex neighborhood } B(\xi_0; \rho) \subseteq I_\xi^m \\[2mm]
& \qquad \quad \text{on which } H_{f^*}(\xi) \succ 0 \text{ and } f^* \text{ is strictly convex (with } f^*(\xi) = \max_{x \in B(x_0; r)} (\langle \xi, x \rangle - f(x)) \text{ locally).}
\end{align}
$$
(see [[Proof of Local Existence and Duality of the Multivariate Legendre Transform]])

>[!question]+ Application: Legendre Duality of the Minimal Surface Equation
>Suppose a graph $z = f(x^1, x^2) \in C^2(U, \mathbb{R})$ over an open set $U \subseteq \mathbb{R}^2$ represents a soap-film minimal surface satisfying the quasilinear minimal surface partial differential equation:
>$$
>\begin{gather}
>\bigl(1 + (\partial_2 f)^2\bigr)\partial_{11} f - 2(\partial_1 f)(\partial_2 f)\,\partial_{12} f + \bigl(1 + (\partial_1 f)^2\bigr)\partial_{22} f = 0. \tag{38}
>\end{gather}
>$$
>At any point $x_0 \in U$ where the Gaussian curvature does not vanish—equivalently, where $\det H_f(x_0) \neq 0$—passing to the slope coordinates $\xi_1 = \partial_1 f(x)$ and $\xi_2 = \partial_2 f(x)$ via *Theorem: Local Existence, Involutivity, Convexity, and Hessian Duality of the Multivariate Legendre Transform* yields the $2$-by-$2$ cofactor duality relations $\partial_{11} f = \frac{d^*_{11}}{d^*} = \frac{\partial_{\xi_2 \xi_2} f^*}{d^*}$, $\partial_{12} f = \frac{d^*_{12}}{d^*} = -\frac{\partial_{\xi_1 \xi_2} f^*}{d^*}$, and $\partial_{22} f = \frac{d^*_{22}}{d^*} = \frac{\partial_{\xi_1 \xi_1} f^*}{d^*}$. Substituting these identities into step 38 and multiplying through by $d^*(\xi) \neq 0$ reverses the sign of the mixed term (from the $(1, 2)$-cofactor sign $(-1)^{1+2} = -1$) and converts the quasilinear equation in step 38 into a **linear** partial differential equation for the Legendre transform $f^*(\xi_1, \xi_2)$:
>$$
>\begin{gather}
>(1 + \xi_2^2)\frac{\partial^2 f^*}{\partial \xi_2^2} + 2\xi_1 \xi_2\frac{\partial^2 f^*}{\partial \xi_1 \partial \xi_2} + (1 + \xi_1^2)\frac{\partial^2 f^*}{\partial \xi_1^2} = 0. \tag{39}
>\end{gather}
>$$
>Because every coefficient in step 39 is a quadratic polynomial in $(\xi_1, \xi_2)$ independent of $f^*$ and its derivatives, Legendre duality linearizes the minimal surface equation locally.

>[!info]+ Remark: Relation to the Global Convex Legendre–Fenchel Transform
>In [[Chapter 4 - The Study of Functions Using Methods of Differential Calculus|Module 5, Chapter 4]], *Theorem: The Legendre-Fenchel Duality and Conjugate Convexity* ([[Proof of the Legendre-Fenchel Duality and Conjugate Convexity]]) defines the global conjugate $f^*(\xi) := \sup_x(\langle \xi, x \rangle - f(x))$ globally for arbitrary (possibly non-smooth) convex functions. By contrast, *Theorem: Local Existence, Involutivity, Convexity, and Hessian Duality of the Multivariate Legendre Transform* requires $C^2$ regularity and $\det H_f(x_0) \neq 0$, yet operates locally even when $H_f(x_0)$ is indefinite—precisely the regime of hyperbolic or saddle-shaped minimal surfaces in step 38, where the minimal surface condition forces $\partial_{11} f$ and $\partial_{22} f$ to oppose in sign and yields $\det H_f < 0$.

### Canonical Variables and the Euler–Lagrange to Hamilton Equivalence
In analytical mechanics and the calculus of variations, a physical system with $m$ configuration coordinates $x = (x^1, \dots, x^m)$ and velocities $v = (v^1, \dots, v^m)$ is governed by a Lagrangian $L(t, x, v)$ through the second-order Euler–Lagrange differential equations. Performing a parametric Legendre transform solely with respect to the velocity variable $v$ (treating $(t, x)$ as passive parameters) converts the second-order Euler–Lagrange system into a symmetric first-order system—Hamilton's canonical equations—whenever the velocity Hessian matrix $\bigl(\frac{\partial^2 L}{\partial v^i \partial v^j}\bigr)$ is invertible.

$$
\begin{align}
& \textbf{Proposition: Canonical Equivalence of the Euler–Lagrange and Hamilton Equations} \\[5mm]
& \quad \text{Let } m, k \in \mathbb{N} \text{ with } k \ge 2, \text{ let } \Omega \subseteq \mathbb{R} \times \mathbb{R}^m \times \mathbb{R}^m \text{ be an open neighborhood of } (t_0, x_0, v_0), \\[2mm]
& \quad \text{and let } L \in C^k(\Omega, \mathbb{R}) \text{ be a Lagrangian function of time } t \in \mathbb{R}, \text{ position } x = (x^1, \dots, x^m) \in \mathbb{R}^m, \text{ and velocity } v = (v^1, \dots, v^m) \in \mathbb{R}^m. \\[2mm]
& \quad \text{Assume the \textit{local Legendre nondegeneracy (hyperregularity) condition} holds at } (t_0, x_0, v_0): \\[3.5mm]
& \qquad \qquad \det \left(\frac{\partial^2 L}{\partial v^i \partial v^j}(t_0, x_0, v_0)\right)_{i, j = 1}^m \neq 0, \\[3.5mm]
& \quad \text{and define the conjugate momentum anchor } p_0 = (p_{0,1}, \dots, p_{0,m}) \in \mathbb{R}^m \text{ by } p_{0, i} := \frac{\partial L}{\partial v^i}(t_0, x_0, v_0). \text{ Then:} \\[3.5mm]
& \qquad \text{1. \textit{Local Hamiltonian Construction:}} \quad \text{There exist open product neighborhoods } W_0 = I_t \times I_x^m \times I_{v,0}^m \subseteq \Omega \text{ of } (t_0, x_0, v_0) \\[2mm]
& \qquad \quad \text{and } V = I_t \times I_x^m \times I_p^m \subseteq \mathbb{R}^{1 + 2m} \text{ of } (t_0, x_0, p_0), \text{ an open box } I_v^m \supseteq I_{v,0}^m \text{ with } I_t \times I_x^m \times I_v^m \subseteq \Omega, \\[2mm]
& \qquad \quad \text{and a unique mapping } \psi \in C^{k-1}(V, I_v^m) \text{ resolving the Legendre velocity–momentum relation:} \\[3.5mm]
& \qquad \qquad p_i = \frac{\partial L}{\partial v^i}(t, x, v) \;\; (i = 1, \dots, m) \iff v = \psi(t, x, p) \qquad \text{for all } (t, x, p, v) \in V \times I_v^m, \\[3.5mm]
& \qquad \quad \text{with } \nabla_v L(W_0) \subseteq I_p^m. \text{ Defining the \textit{Hamiltonian}} \text{ } H : V \to \mathbb{R} \text{ as the parametric Legendre transform of } L \text{ in } v: \\[3.5mm]
& \qquad \qquad H(t, x, p) := \sum_{i=1}^m p_i \psi^i(t, x, p) - L\bigl(t, x, \psi(t, x, p)\bigr), \\[3.5mm]
& \qquad \quad \text{one has } H \in C^k(V, \mathbb{R}) \text{ and, for every } (t, x, p) \in V \text{ and } i \in \{1, \dots, m\}: \\[3.5mm]
& \qquad \qquad \frac{\partial H}{\partial p_i}(t, x, p) = \psi^i(t, x, p), \qquad \frac{\partial H}{\partial x^i}(t, x, p) = -\frac{\partial L}{\partial x^i}\bigl(t, x, \psi(t, x, p)\bigr), \qquad \frac{\partial H}{\partial t}(t, x, p) = -\frac{\partial L}{\partial t}\bigl(t, x, \psi(t, x, p)\bigr). \\[3.5mm]
& \qquad \text{2. \textit{Canonical Equivalence:}} \quad \text{For any open subinterval } J \subseteq I_t \text{ and any } C^1 \text{ trajectory } (x, v) : J \to I_x^m \times I_{v,0}^m \\[2mm]
& \qquad \quad \text{paired bijectively with } (x, p) : J \to I_x^m \times I_p^m \text{ via } p(t) = \nabla_v L\bigl(t, x(t), v(t)\bigr) \iff v(t) = \psi\bigl(t, x(t), p(t)\bigr) \text{ (automatically } C^1\text{),} \\[2mm]
& \qquad \quad (x, v) \text{ satisfies the \textit{Euler–Lagrange system} on } J: \\[3.5mm]
& \qquad \qquad \frac{\partial L}{\partial x^i}\bigl(t, x(t), v(t)\bigr) - \frac{d}{dt}\!\left[\frac{\partial L}{\partial v^i}\bigl(t, x(t), v(t)\bigr)\right] = 0, \qquad \dot{x}^i(t) = v^i(t) \qquad \bigl(i \in \{1, \dots, m\}\bigr) \\[3.5mm]
& \qquad \quad \text{if and only if } (x, p) \text{ satisfies \textit{Hamilton's canonical equations} on } J: \\[3.5mm]
& \qquad \qquad \dot{p}_i(t) = -\frac{\partial H}{\partial x^i}\bigl(t, x(t), p(t)\bigr), \qquad \dot{x}^i(t) = \frac{\partial H}{\partial p_i}\bigl(t, x(t), p(t)\bigr) \qquad \bigl(i \in \{1, \dots, m\}\bigr), \\[3.5mm]
& \qquad \quad \text{and in both cases } x \in C^2(J, I_x^m) \text{ with } \frac{d}{dt} H\bigl(t, x(t), p(t)\bigr) = \frac{\partial H}{\partial t}\bigl(t, x(t), p(t)\bigr) = -\frac{\partial L}{\partial t}\bigl(t, x(t), v(t)\bigr).
\end{align}
$$
(see [[Proof of Canonical Equivalence of the Euler-Lagrange and Hamilton Equations]])

>[!example]- Example: Charged-Particle Lagrangian-to-Hamiltonian Legendre Transform (Relativistic Electrodynamics)
>**Premise:** In special-relativistic electrodynamics, a particle of rest mass $m_0 > 0$ and electric charge $q \in \mathbb{R}$ moving with position $x = (x^1, x^2, x^3) \in \mathbb{R}^3$ and subluminal velocity $v = (v^1, v^2, v^3) \in B(0; c) \subset \mathbb{R}^3$ ($c > 0$) through electromagnetic potentials $\phi \in C^2(\mathbb{R} \times \mathbb{R}^3, \mathbb{R})$ and $A = (A_1, A_2, A_3) \in C^2(\mathbb{R} \times \mathbb{R}^3, \mathbb{R}^3)$ is governed on $\Omega := \mathbb{R} \times \mathbb{R}^3 \times B(0; c) \subset \mathbb{R}^7$ by the relativistic minimal-coupling Lagrangian:
>$$
>\begin{gather}
>L(t, x, v) := -m_0 c^2 \sqrt{1 - \frac{\|v\|_2^2}{c^2}} + q \sum_{i=1}^3 A_i(t, x)\,v^i - q \phi(t, x). \tag{40}
>\end{gather}
>$$
>Define the Lorentz factor $\gamma(v) := \bigl(1 - \|v\|_2^2 / c^2\bigr)^{-1/2} \ge 1$.
>1. Compute the canonical momentum $p_i := \frac{\partial L}{\partial v^i}(t, x, v)$ and the velocity Hessian matrix $H_v L(t, x, v) := \bigl(\frac{\partial^2 L}{\partial v^i \partial v^j}(t, x, v)\bigr)_{i,j=1}^3$. Prove that $H_v L(t, x, v)$ is positive definite on all of $\Omega$ with determinant $\det H_v L(t, x, v) = m_0^3 \gamma(v)^5 > 0$, certifying local Legendre nondegeneracy everywhere on $\Omega$.
>2. Invert $p = \nabla_v L(t, x, v)$ explicitly to obtain $v = \psi(t, x, p)$ on $\mathbb{R} \times \mathbb{R}^3 \times \mathbb{R}^3$, construct the relativistic Hamiltonian $H(t, x, p)$, verify the Hessian duality $H_p H(t, x, p) = [H_v L(t, x, \psi(t, x, p))]^{-1}$ and determinant identity $d \cdot d^* = 1$ of *Theorem: Local Existence, Involutivity, Convexity, and Hessian Duality of the Multivariate Legendre Transform*, and evaluate both Hessians numerically for $m_0 = 1$, $c = 1$, $v_0 = (0.6, 0, 0)$.
>3. Apply *Proposition: Canonical Equivalence of the Euler–Lagrange and Hamilton Equations* to derive Hamilton's canonical equations and prove that $\dot{p}_i = -\frac{\partial H}{\partial x^i}$ recovers the three-dimensional relativistic Lorentz force law $\frac{d}{dt}\bigl(m_0 \gamma(v) v\bigr) = q(E + v \times B)$, where $E := -\nabla_x \phi - \partial_t A$ and $B := \nabla_x \times A$.
>
>**Solution:**
>**Step 1: Canonical Momentum, Velocity Hessian, and Hyperregularity:**
>On $\Omega = \mathbb{R} \times \mathbb{R}^3 \times B(0; c)$, $\|v\|_2 < c$ ensures $1 - \|v\|_2^2 / c^2 > 0$, so $L \in C^2(\Omega, \mathbb{R})$. Differentiating step 40 partially with respect to $v^i$ and $v^j$ yields:
>$$
>\begin{gather}
>p_i = \frac{\partial L}{\partial v^i}(t, x, v) = m_0 \gamma(v)\,v^i + q A_i(t, x), \qquad \frac{\partial^2 L}{\partial v^i \partial v^j}(t, x, v) = m_0 \gamma(v)\left(\delta_{ij} + \frac{\gamma(v)^2}{c^2}\,v^i v^j\right). \tag{41}
>\end{gather}
>$$
>In matrix form, $H_v L(t, x, v) = m_0 \gamma(v)\bigl(I_3 + \frac{\gamma(v)^2}{c^2} v v^{\mathrm{t}}\bigr)$. For every non-zero vector $w \in \mathbb{R}^3 \setminus \{0\}$,
>$$
>\begin{gather}
>w^{\mathrm{t}} H_v L(t, x, v)\,w = m_0 \gamma(v)\left(\|w\|_2^2 + \frac{\gamma(v)^2}{c^2}\langle v, w \rangle^2\right) \ge m_0 \gamma(v)\,\|w\|_2^2 > 0, \tag{42}
>\end{gather}
>$$
>proving $H_v L(t, x, v) \succ 0$ (positive definite) everywhere on $\Omega$ ([[Chapter 4 - The Basic Facts of Differential Calculus of Real-Valued Functions of Several Variables]]). When $v = 0$, $H_v L = m_0 I_3$ has $\det H_v L = m_0^3 = m_0^3 \gamma(0)^5$. When $v \neq 0$, extending $e_1' := v / \|v\|_2$ to an orthonormal basis $\{e_1', e_2', e_3'\}$ of $\mathbb{R}^3$ diagonalizes $H_v L$: $H_v L\,e_1' = m_0\gamma\bigl(1 + \frac{\gamma^2\|v\|_2^2}{c^2}\bigr)e_1' = m_0 \gamma^3 e_1'$ (since $1 + \frac{\|v\|_2^2/c^2}{1 - \|v\|_2^2/c^2} = \gamma^2$) and $H_v L\,e_k' = m_0 \gamma e_k'$ for $k \in \{2, 3\}$. Thus:
>$$
>\begin{gather}
>\det H_v L(t, x, v) = (m_0 \gamma^3)(m_0 \gamma)(m_0 \gamma) = m_0^3 \gamma(v)^5 > 0 \qquad \text{for all } (t, x, v) \in \Omega. \tag{43}
>\end{gather}
>$$
>
>**Step 2: Explicit Legendre Transform, Hamiltonian, and Hessian Duality:**
>Set the kinetic momentum $\pi(t, x, p) := p - q A(t, x) \in \mathbb{R}^3$. From step 41, $\pi = m_0 \gamma(v) v$, so $\|\pi\|_2^2 = m_0^2 \gamma(v)^2 \|v\|_2^2 = m_0^2 c^2(\gamma(v)^2 - 1)$. Solving for $\gamma$ and $v$ on all of $\mathbb{R} \times \mathbb{R}^3 \times \mathbb{R}^3$ yields:
>$$
>\begin{gather}
>\gamma = \frac{\sqrt{m_0^2 c^2 + \|\pi\|_2^2}}{m_0 c}, \qquad v = \psi(t, x, p) = \frac{c\,\bigl(p - q A(t, x)\bigr)}{\sqrt{m_0^2 c^2 + \|p - q A(t, x)\|_2^2}} \in B(0; c). \tag{44}
>\end{gather}
>$$
>Substituting step 40 and step 44 into $H(t, x, p) = \langle p, v \rangle - L(t, x, v)$ cancels $q\langle A, v \rangle$ identically:
>$$
>\begin{align}
>H(t, x, p) &= \langle \pi + q A, v \rangle + m_0 c^2 \gamma^{-1} - q\langle A, v \rangle + q\phi(t, x) \nonumber \\[2mm]
>&= m_0 \gamma \|v\|_2^2 + m_0 c^2 \gamma^{-1} + q\phi(t, x) = m_0 \gamma c^2 + q\phi(t, x) = c\sqrt{m_0^2 c^2 + \|p - q A(t, x)\|_2^2} + q\phi(t, x). \tag{45}
>\end{align}
>$$
>Differentiating step 45 with respect to $p_i$ confirms $\frac{\partial H}{\partial p_i} = \psi^i(t, x, p)$ (step 44), and differentiating a second time gives the momentum Hessian matrix:
>$$
>\begin{gather}
>H_p H(t, x, p) = \frac{c}{\sqrt{m_0^2 c^2 + \|\pi\|_2^2}}\left(I_3 - \frac{\pi \pi^{\mathrm{t}}}{m_0^2 c^2 + \|\pi\|_2^2}\right) = \frac{1}{m_0 \gamma}\left(I_3 - \frac{v v^{\mathrm{t}}}{c^2}\right) \succ 0. \tag{46}
>\end{gather}
>$$
>Multiplying step 41 and step 46 confirms $H_v L \cdot H_p H = \bigl(I_3 + \frac{\gamma^2}{c^2} v v^{\mathrm{t}}\bigr)\bigl(I_3 - \frac{1}{c^2} v v^{\mathrm{t}}\bigr) = I_3 + \bigl(\frac{\gamma^2 - 1}{c^2} - \frac{\gamma^2 \|v\|_2^2}{c^4}\bigr)v v^{\mathrm{t}} = I_3$ (because $\gamma^2 - 1 = \gamma^2 \|v\|_2^2 / c^2$), whence $\det H_p H = m_0^{-3} \gamma^{-5}$ and $d \cdot d^* = (m_0^3 \gamma^5)(m_0^{-3} \gamma^{-5}) = 1$ in full agreement with *Theorem: Local Existence, Involutivity, Convexity, and Hessian Duality of the Multivariate Legendre Transform*. At $m_0 = 1$, $c = 1$, and $v_0 = (0.6, 0, 0)$, one obtains $\gamma_0 = (1 - 0.36)^{-1/2} = \frac{5}{4}$, $H_v L = \operatorname{diag}\bigl(\frac{125}{64},\, \frac{5}{4},\, \frac{5}{4}\bigr)$ ($\det = \frac{3125}{1024}$), and $H_p H = \operatorname{diag}\bigl(\frac{64}{125},\, \frac{4}{5},\, \frac{4}{5}\bigr)$ ($\det = \frac{1024}{3125}$).
>
>**Step 3: Hamilton's Equations and the Relativistic Lorentz Force Law:**
>Because step 43 holds everywhere on $\Omega$, *Proposition: Canonical Equivalence of the Euler–Lagrange and Hamilton Equations* equates the Euler–Lagrange dynamics of step 40 to Hamilton's equations for step 45:
>$$
>\begin{gather}
>\dot{x}^i = \frac{\partial H}{\partial p_i} = \psi^i(t, x, p), \qquad \dot{p}_i = -\frac{\partial H}{\partial x^i} = q\sum_{j=1}^3 v^j \frac{\partial A_j}{\partial x^i}(t, x) - q\frac{\partial \phi}{\partial x^i}(t, x) \qquad (i \in \{1, 2, 3\}). \tag{47}
>\end{gather}
>$$
>Substituting $p_i(t) = m_0 \gamma(v(t))\,v^i(t) + q A_i(t, x(t))$ from step 41 into step 47 and expanding $\frac{d}{dt}A_i(t, x(t)) = \partial_t A_i + \sum_{j=1}^3 v^j \partial_{x^j} A_i$ via the Chain Rule gives:
>$$
>\begin{gather}
>\frac{d}{dt}\bigl(m_0 \gamma(v)\,v^i\bigr) = q\left(-\frac{\partial \phi}{\partial x^i} - \frac{\partial A_i}{\partial t}\right) + q\sum_{j=1}^3 v^j\left(\frac{\partial A_j}{\partial x^i} - \frac{\partial A_i}{\partial x^j}\right) = q\bigl(E_i + (v \times B)_i\bigr), \tag{48}
>\end{gather}
>$$
>recovering the exact relativistic Lorentz force law of step 48 (and matching $\frac{dH}{dt} = \partial_t H = q(\partial_t\phi - \langle v, \partial_t A \rangle) = -\partial_t L$).

---
# References and Further Reading
##### [[Chapter 5 - The Implicit Function Theorem|Chapter 5: The Implicit Function Theorem]]
- **Implicit Function Theorem & Contraction Alternative** · [Implicit Function Theorem](https://en.wikipedia.org/wiki/Implicit_function_theorem) (*Wikipedia*) — `[Alternative Proof]` Contrasts elementary inductive proofs with the Banach fixed-point proof in Banach spaces (paralleling Zorich Appendix F).
- **Implicit Relation Solvability** · [Implicit Function Theorem](https://mathworld.wolfram.com/ImplicitFunctionTheorem.html) (*Eric W. Weisstein, Wolfram MathWorld*) — `[Context]` Summarizes Jacobian non-singularity conditions and implicit differentiation formulas.
- **Implicit Function Theorem & Morse Theory Interface** · [A Comment on the Combination of the Implicit Function Theorem and the Morse Lemma](https://arxiv.org/abs/2212.01250) (*arXiv*) — `[Further Reading]` Examines structural interactions between local implicit solvability and nondegenerate Hessian reductions.
