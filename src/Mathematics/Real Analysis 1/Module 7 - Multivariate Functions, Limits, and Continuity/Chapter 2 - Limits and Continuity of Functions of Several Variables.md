---
dg-publish: true
---
# Limits of Multivariate Mappings
Having established the metric topology of $\mathbb{R}^m$ in [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|Chapter 1]], the theory of limits developed in [[Chapter 2 - Limits of Functions|Module 3]] for real-valued functions extends naturally to mappings $f : X \to \mathbb{R}^n$ ($n \in \mathbb{N}$), where $X$ is an arbitrary set and, in the primary multivariate setting, a subset $E \subseteq \mathbb{R}^m$.

### Limits Over Filter Bases and Coordinatewise Convergence
Recall from [[Chapter 2 - Limits of Functions|Module 3, Chapter 2]] that a *filter base* $\mathcal{B}$ in a set $X$ is a non-empty family of non-empty subsets of $X$ directed downward by inclusion: for any $B_1, B_2 \in \mathcal{B}$, there exists $B_3 \in \mathcal{B}$ such that $B_3 \subseteq B_1 \cap B_2$.

$$
\begin{gather}
\textbf{Definition: Limit of a Vector-Valued Mapping over a Filter Base} \\[5mm]
\text{Let } X \text{ be a non-empty set, } \mathcal{B} \text{ a filter base in } X, \text{ and } f : X \to \mathbb{R}^n \text{ a mapping.} \\[2mm]
\text{A point } A \in \mathbb{R}^n \text{ is the \textit{limit} of } f \text{ over the base } \mathcal{B}, \text{ written } \lim_{\mathcal{B}} f(x) = A, \\[2mm]
\text{if for every neighborhood } V(A) \text{ of } A \text{ in } \mathbb{R}^n \text{ there exists } B \in \mathcal{B} \text{ such that } f(B) \subseteq V(A). \\[3.5mm]
\text{Equivalently, in metric form:} \\[2mm]
\lim_{\mathcal{B}} f(x) = A \iff \forall \varepsilon > 0 \;\exists B \in \mathcal{B} \;\forall x \in B \;\bigl( d(f(x), A) < \varepsilon \bigr) \iff \lim_{\mathcal{B}} d(f(x), A) = 0.
\end{gather}
$$

>[!danger]+ Intuition: Metric Compression Around the Target Vector
>In $\mathbb{R}^n$, the neighborhood condition $f(B) \subseteq V(A)$ states that every open ball centered at $A$ captures the entire image of some sufficiently deep tail element $B \in \mathcal{B}$. Replacing $|f(x) - A| < \varepsilon$ by $d(f(x), A) < \varepsilon$ reduces vector convergence to the scalar convergence of the non-negative distance $d(f(x), A)$ to $0$.

$$
\begin{gather}
\textbf{Definition: Boundedness and Ultimate Boundedness of a Mapping} \\[5mm]
\text{Let } X \text{ be a non-empty set, } \mathcal{B} \text{ a filter base in } X, \text{ and } f : X \to \mathbb{R}^n. \\[2mm]
1.\;\; f \text{ is \textit{bounded} on } X \text{ if } f(X) \text{ is a bounded subset of } \mathbb{R}^n. \\[2mm]
2.\;\; f \text{ is \textit{ultimately bounded} over } \mathcal{B} \text{ if there exists } B \in \mathcal{B} \text{ such that } f(B) \text{ is bounded in } \mathbb{R}^n.
\end{gather}
$$

$$
\begin{gather}
\textbf{Proposition: Uniqueness and Ultimate Boundedness of Limits in } \mathbb{R}^n \\[5mm]
\text{Let } f : X \to \mathbb{R}^n \text{ and let } \mathcal{B} \text{ be a filter base in } X. \text{ If } \lim_{\mathcal{B}} f(x) = A \in \mathbb{R}^n \text{ exists, then:} \\[2mm]
1.\;\; \text{The limit } A \text{ is unique.} \\[2mm]
2.\;\; f \text{ is ultimately bounded over } \mathcal{B}.
\end{gather}
$$
(see [[Proof of the Uniqueness and Ultimate Boundedness of Limits in R^n]])

Because each vector $y = (y^1, \dots, y^n) \in \mathbb{R}^n$ is an ordered $n$-tuple of real numbers, specifying $f : X \to \mathbb{R}^n$ is equivalent to specifying $n$ scalar-valued component functions $f^i : X \to \mathbb{R}$ ($i \in \{1, \dots, n\}$) such that $f(x) = (f^1(x), \dots, f^n(x))$. Applying the [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|Coordinate Equivalence of the Euclidean Distance]] in $\mathbb{R}^n$ yields the fundamental reduction of vector limits to scalar component limits.

$$
\begin{gather}
\textbf{Proposition: Coordinatewise Characterization of Convergence in } \mathbb{R}^n \\[5mm]
\text{Let } f = (f^1, \dots, f^n) : X \to \mathbb{R}^n, \text{ let } A = (A^1, \dots, A^n) \in \mathbb{R}^n, \text{ and let } \mathcal{B} \text{ be a filter base in } X. \text{ Then:} \\[2mm]
\lim_{\mathcal{B}} f(x) = A \iff \lim_{\mathcal{B}} f^i(x) = A^i \quad \text{for every } i \in \{1, \dots, n\}.
\end{gather}
$$
(see [[Proof of the Coordinatewise Characterization of Convergence in R^n]])

### Cauchy Completeness and the Cauchy Criterion in $\mathbb{R}^n$
Specializing to $X = \mathbb{N}$ with the sequence base $\mathcal{B}(\mathbb{N}) = \{ \{k \in \mathbb{N} \mid k > N\} \mid N \in \mathbb{N} \}$ defines sequences $\{y_k\}_{k=1}^\infty$ in $\mathbb{R}^n$.

$$
\begin{gather}
\textbf{Definition: Cauchy (Fundamental) Sequence in } \mathbb{R}^n \\[5mm]
\text{A sequence } \{y_k\}_{k=1}^\infty \text{ of points } y_k \in \mathbb{R}^n \text{ is called a \textit{Cauchy} (or \textit{fundamental}) \textit{sequence} if:} \\[2mm]
\forall \varepsilon > 0 \;\exists N \in \mathbb{N} \;\forall k_1, k_2 > N \;\bigl( d(y_{k_1}, y_{k_2}) < \varepsilon \bigr).
\end{gather}
$$

$$
\begin{gather}
\textbf{Theorem: Cauchy Completeness of } \mathbb{R}^n \\[5mm]
\text{A sequence } \{y_k\}_{k=1}^\infty \text{ in } \mathbb{R}^n \text{ converges to a point in } \mathbb{R}^n \text{ if and only if it is a Cauchy sequence.} \\[2mm]
\text{Consequently, } (\mathbb{R}^n, d) \text{ is a complete metric space for every } n \in \mathbb{N}.
\end{gather}
$$
(see [[Proof of the Cauchy Completeness of R^n]])

To formulate an intrinsic convergence test for arbitrary filter bases without reference to a candidate limit $A$, the oscillation of a vector-valued mapping is defined.

$$
\begin{gather}
\textbf{Definition: Oscillation of a Vector-Valued Mapping on a Set} \\[5mm]
\text{Let } f : X \to \mathbb{R}^n \text{ and let } E \subseteq X \text{ be non-empty. The \textit{oscillation} of } f \text{ on } E \text{ is the diameter of } f(E): \\[2mm]
\omega(f; E) := d(f(E)) = \sup_{x_1, x_2 \in E} d(f(x_1), f(x_2)) \in [0, +\infty].
\end{gather}
$$

$$
\begin{gather}
\textbf{Theorem: Cauchy Criterion for the Existence of a Limit in } \mathbb{R}^n \\[5mm]
\text{Let } X \text{ be a non-empty set, } \mathcal{B} \text{ a filter base in } X, \text{ and } f : X \to \mathbb{R}^n. \text{ Then } \lim_{\mathcal{B}} f(x) \text{ exists in } \mathbb{R}^n \\[2mm]
\text{if and only if for every } \varepsilon > 0 \text{ there exists } B \in \mathcal{B} \text{ such that } \omega(f; B) < \varepsilon.
\end{gather}
$$
(see [[Proof of the Cauchy Criterion for the Existence of a Limit in R^n]])

Composition of mappings preserves limits over compatible filter bases in full generality.

$$
\begin{gather}
\textbf{Theorem: Limit of a Composite Mapping over Filter Bases} \\[5mm]
\text{Let } Y \text{ be a set with filter base } \mathcal{B}_Y, \text{ and let } g : Y \to \mathbb{R}^n \text{ satisfy } \lim_{\mathcal{B}_Y} g(y) = A \in \mathbb{R}^n. \\[2mm]
\text{Let } X \text{ be a set with filter base } \mathcal{B}_X, \text{ and let } f : X \to Y \text{ satisfy the compatibility condition} \\[2mm]
\forall B_Y \in \mathcal{B}_Y \;\exists B_X \in \mathcal{B}_X \;\bigl( f(B_X) \subseteq B_Y \bigr). \\[2mm]
\text{Then the composite mapping } g \circ f : X \to \mathbb{R}^n \text{ has a limit over } \mathcal{B}_X \text{ and:} \\[2mm]
\lim_{\mathcal{B}_X} (g \circ f)(x) = \lim_{\mathcal{B}_Y} g(y) = A.
\end{gather}
$$
(see [[Proof of the Limit of a Composite Mapping over Filter Bases]])

### Canonical Filter Bases, Path-Dependence, and Iterated Limits in $\mathbb{R}^m$
When $X = E \subseteq \mathbb{R}^m$, standard metric filter bases specialize the general definition to punctured neighborhoods and neighborhoods of infinity.

$$
\begin{gather}
\textbf{Definition: Canonical Filter Bases and Infinite Limits in } \mathbb{R}^m \\[5mm]
\text{Let } E \subseteq \mathbb{R}^m \text{ and } a \in \mathbb{R}^m. \text{ Denote } U_E(a) := E \cap U(a), \quad \mathring{U}(a) := U(a) \setminus \{a\}, \quad \mathring{U}_E(a) := E \cap \mathring{U}(a). \\[2mm]
1.\;\; \text{If } a \text{ is a limit point of } E, \text{ the base } x \to a, \; x \in E \text{ is } \mathcal{B}_E(a) := \{ E \cap \mathring{B}(a; \delta) \mid \delta > 0 \}, \text{ so:} \\[2mm]
\lim_{E \ni x \to a} f(x) = A \iff \forall \varepsilon > 0 \;\exists \delta > 0 \;\forall x \in E \;\bigl( 0 < d(x, a) < \delta \implies d(f(x), A) < \varepsilon \bigr). \\[3.5mm]
2.\;\; \text{If } E \text{ is unbounded, the base } x \to \infty, \; x \in E \text{ is } \mathcal{B}_E(\infty) := \{ E \setminus \overline{B}(0; r) \mid r > 0 \}, \text{ so:} \\[2mm]
\lim_{E \ni x \to \infty} f(x) = A \iff \forall \varepsilon > 0 \;\exists r > 0 \;\forall x \in E \;\bigl( d(0, x) > r \implies d(f(x), A) < \varepsilon \bigr). \\[3.5mm]
3.\;\; \text{A mapping } f : X \to \mathbb{R}^n \text{ satisfies } f(x) \to \infty \text{ over a base } \mathcal{B} \text{ if for every ball } B(A; r) \subset \mathbb{R}^n \\[2mm]
\text{there exists } B \in \mathcal{B} \text{ such that } f(B) \subseteq \mathbb{R}^n \setminus B(A; r).
\end{gather}
$$

Just as in one dimension ([[Chapter 2 - Limits of Functions|Module 3, Chapter 2]]), functional limits in $\mathbb{R}^m$ admit an exact sequential characterization.

$$
\begin{gather}
\textbf{Proposition: Sequential (Heine) Characterization of Limits in } \mathbb{R}^m \\[5mm]
\text{Let } E \subseteq \mathbb{R}^m, \text{ let } a \in \mathbb{R}^m \text{ be a limit point of } E, \text{ and let } f : E \to \mathbb{R}^n. \text{ Then } \lim_{E \ni x \to a} f(x) = A \in \mathbb{R}^n \\[2mm]
\text{if and only if for every sequence } \{x_k\}_{k=1}^\infty \subset E \setminus \{a\} \text{ satisfying } \lim_{k \to \infty} x_k = a, \text{ one has } \lim_{k \to \infty} f(x_k) = A.
\end{gather}
$$
(see [[Proof of the Sequential Characterization of Limits in R^m]])

>[!warning]+ Warning: Path-Dependence and Failure of Iterated Limits
>In $\mathbb{R}^1$, a point $a$ can only be approached from the left or the right. In $\mathbb{R}^m$ ($m \ge 2$), there are infinitely many geometric trajectories approaching $a$. Consequently, neither the existence of iterated limits nor agreement along all straight lines suffices to establish a simultaneous multivariate limit:
>1. **Equal iterated limits, nonexistent double limit:** For $f(x^1, x^2) := \frac{x^1 x^2}{(x^1)^2 + (x^2)^2}$ when $(x^1, x^2) \neq (0,0)$ and $f(0,0) := 0$, both $\lim_{x^2 \to 0} \lim_{x^1 \to 0} f(x^1, x^2) = 0$ and $\lim_{x^1 \to 0} \lim_{x^2 \to 0} f(x^1, x^2) = 0$, yet along the diagonal $x^2 = x^1 \neq 0$, $f(x^1, x^1) = \frac{1}{2}$, so $\lim_{(x^1, x^2) \to (0,0)} f(x^1, x^2)$ does not exist.
>2. **Unequal iterated limits:** For $f(x^1, x^2) := \frac{(x^1)^2 - (x^2)^2}{(x^1)^2 + (x^2)^2}$ ($(x^1, x^2) \neq (0,0)$), $\lim_{x^1 \to 0} \lim_{x^2 \to 0} f = 1$ whereas $\lim_{x^2 \to 0} \lim_{x^1 \to 0} f = -1$.
>3. **Existent double limit, nonexistent iterated limit:** For $f(x^1, x^2) := x^1 + x^2 \sin(1/x^1)$ ($x^1 \neq 0$) and $f(0, x^2) := 0$, $\lim_{(x^1, x^2) \to (0,0)} f(x^1, x^2) = 0$ and $\lim_{x^1 \to 0} \lim_{x^2 \to 0} f = 0$, whereas $\lim_{x^2 \to 0} \lim_{x^1 \to 0} f(x^1, x^2)$ does not exist because $\lim_{x^1 \to 0} x^2 \sin(1/x^1)$ fails to exist for $x^2 \neq 0$.
>4. **Agreement along all rays, failure along a parabola:** For $f(x^1, x^2) := \frac{(x^1)^2 x^2}{(x^1)^4 + (x^2)^2}$ ($(x^1, x^2) \neq (0,0)$), along any ray $x^1 = \alpha t, x^2 = \beta t$ ($\beta \neq 0$), $f(\alpha t, \beta t) = \frac{\alpha^2 \beta t}{\alpha^4 t^2 + \beta^2} \to 0$ as $t \to 0$, and $f(x^1, 0) = 0$; yet along the parabola $x^2 = (x^1)^2$, $f(x^1, (x^1)^2) = \frac{1}{2}$ for $x^1 \neq 0$.

##### Radial Rays Versus Parabolic Approach Near the Origin
```easy-tikz
title $\text{Path-Dependent Limit Breakdown of } f(x^1, x^2) = \frac{(x^1)^2 x^2}{(x^1)^4 + (x^2)^2}$
xlabel $x^1$
ylabel $x^2$
show x from -2 to 2 and y from -1.5 to 2.5
axes on the center
size 12 x 8
plot 0.8*x from x = -1.8 to 1.8, in teal, thick
plot -0.5*x from x = -1.8 to 1.8, in green, thick
plot x^2 from x = -1.5 to 1.5, in red, very thick
draw a point at (0, 0) with label $(0,0)$, in purple
draw a point at (1.5, 1.2) with label $x^2 = m x^1 \;(f \to 0)$, in teal
draw a point at (1.2, 2.0) with label $x^2 = (x^1)^2 \;(f \equiv \tfrac{1}{2})$, in red
```

When the joint limit exists alongside the inner one-variable limits, the iterated limit is forced to agree with the joint limit.

$$
\begin{gather}
\textbf{Proposition: Consistency of Double and Iterated Limits} \\[5mm]
\text{Let } f : U \setminus \{(a^1, a^2)\} \to \mathbb{R}^n \text{ be defined on a deleted neighborhood of } (a^1, a^2) \in \mathbb{R}^2. \\[2mm]
\text{Suppose that the joint limit } \lim_{(x^1, x^2) \to (a^1, a^2)} f(x^1, x^2) = A \text{ exists, and that for each } x^1 \text{ in a deleted} \\[2mm]
\text{neighborhood of } a^1 \text{ the inner limit } \varphi(x^1) := \lim_{x^2 \to a^2} f(x^1, x^2) \text{ exists in } \mathbb{R}^n. \\[2mm]
\text{Then the outer limit } \lim_{x^1 \to a^1} \varphi(x^1) \text{ exists and equals } A: \\[2mm]
\lim_{x^1 \to a^1} \left( \lim_{x^2 \to a^2} f(x^1, x^2) \right) = \lim_{(x^1, x^2) \to (a^1, a^2)} f(x^1, x^2) = A.
\end{gather}
$$
(see [[Proof of the Consistency of Double and Iterated Limits]])

>[!example]- Example: Stagnation-Point Velocity Ratio and Dipole Potential in Fluid Mechanics
>**Problem:** In two-dimensional incompressible fluid mechanics, consider the regularized stagnation-point tracer ratio:
>$$
>\begin{gather}
>g_p(x^1, x^2) := \frac{(x^1)^p x^2}{(x^1)^4 + (x^2)^2}, \qquad (x^1, x^2) \in \mathbb{R}^2 \setminus \{(0, 0)\}, \tag{1}
>\end{gather}
>$$
>for integer exponents $p = 2$ and $p = 3$, together with the two-dimensional dipole potential $\Phi(x^1, x^2) := \frac{x^1}{(x^1)^2 + (x^2)^2}$ on $\mathbb{R}^2 \setminus \{(0,0)\}$.
>1. Prove rigorously via the Sequential Characterization of Limits in $\mathbb{R}^2$ that $\lim_{(x^1, x^2) \to (0,0)} g_2(x^1, x^2)$ does not exist and $\lim_{(x^1, x^2) \to (0,0)} \Phi(x^1, x^2)$ neither exists in $\mathbb{R}$ nor diverges to $\infty$.
>2. Prove via $\varepsilon$–$\delta$ estimation that $\lim_{(x^1, x^2) \to (0,0)} g_3(x^1, x^2) = 0$.
>
>**Solution:**
>1. **Non-Existence for $g_2$ and $\Phi$:** For $g_2$, consider the two sequences $u_k := (1/k, 0)$ and $v_k := (1/k, 1/k^2)$ in $\mathbb{R}^2 \setminus \{(0,0)\}$, both converging to $(0,0)$. One computes $g_2(u_k) = 0 \to 0$, whereas $g_2(v_k) = \frac{1/k^4}{1/k^4 + 1/k^4} = \frac{1}{2} \to \frac{1}{2}$. By the Sequential Characterization of Limits in $\mathbb{R}^2$ and limit uniqueness, $\lim_{(x^1, x^2) \to (0,0)} g_2(x^1, x^2)$ does not exist. For $\Phi$, along $w_k := (0, 1/k) \to (0,0)$ one has $\Phi(w_k) = 0$, whereas along $z_k := (1/k, 0) \to (0,0)$ one has $\Phi(z_k) = k \to +\infty$. Thus $\Phi$ is not ultimately bounded near $(0,0)$ (ruling out a finite limit) and takes value $0$ arbitrarily close to $(0,0)$ (ruling out divergence to $\infty$).
>2. **Convergence for $g_3$:** By the AM–GM inequality $2ab \le a^2 + b^2$ applied to $a = (x^1)^2$ and $b = |x^2|$, one obtains:
>$$
>\begin{gather}
>(x^1)^4 + (x^2)^2 \ge 2 (x^1)^2 |x^2|. \tag{2}
>\end{gather}
>$$
>For $(x^1, x^2) \neq (0,0)$, step 2 yields:
>$$
>\begin{gather}
>|g_3(x^1, x^2) - 0| = \frac{|x^1| \cdot (x^1)^2 |x^2|}{(x^1)^4 + (x^2)^2} \le \frac{1}{2} |x^1| \le \frac{1}{2} d((x^1, x^2), (0,0)). \tag{3}
>\end{gather}
>$$
>Given any $\varepsilon > 0$, setting $\delta := 2\varepsilon > 0$ ensures that $0 < d((x^1, x^2), (0,0)) < \delta$ implies $|g_3(x^1, x^2)| < \varepsilon$ by step 3. Hence $\lim_{(x^1, x^2) \to (0,0)} g_3(x^1, x^2) = 0$.

---
# Pointwise and Local Continuity in $\mathbb{R}^m$
Continuity in $\mathbb{R}^m$ preserves the exact neighborhood structure of [[Chapter 1 - Basic Definition of Continuity|Module 4, Chapter 1]] while accommodating multidimensional domains and codomains.

### Definitions, Coordinate Continuity, and Local Properties

$$
\begin{gather}
\textbf{Definition: Pointwise Continuity of a Multivariate Mapping} \\[5mm]
\text{Let } E \subseteq \mathbb{R}^m \text{ and } f : E \to \mathbb{R}^n. \text{ The mapping } f \text{ is \textit{continuous at} } a \in E \text{ if:} \\[2mm]
\forall V(f(a)) \;\exists U_E(a) \;\bigl( f(U_E(a)) \subseteq V(f(a)) \bigr), \\[3.5mm]
\text{or equivalently in metric form:} \\[2mm]
\forall \varepsilon > 0 \;\exists \delta > 0 \;\forall x \in E \;\bigl( d(x, a) < \delta \implies d(f(x), f(a)) < \varepsilon \bigr). \\[3.5mm]
\text{If } a \in E \text{ is a limit point of } E, \text{ this is equivalent to } \lim_{E \ni x \to a} f(x) = f(a). \\[2mm]
\text{The mapping } f \text{ is \textit{continuous on} } E \text{ if it is continuous at every point } a \in E. \\[2mm]
\text{The set of all continuous mappings from } E \text{ to } \mathbb{R}^n \text{ is denoted } C(E, \mathbb{R}^n) \text{ (or } C(E) \text{ when } n = 1\text{).}
\end{gather}
$$

>[!danger]+ Intuition: Simultaneous Perturbation Control Across Variables
>Continuity at $a \in E$ demands that the output vector $f(x)$ remain within tolerance $\varepsilon$ of $f(a)$ whenever $x \in E$ lies inside a sufficiently small Euclidean ball $B(a; \delta)$—controlling *all* $m$ input coordinates simultaneously. Being continuous in each variable separately (holding all other coordinates fixed) is strictly weaker: the function $f(x^1, x^2) = \frac{x^1 x^2}{(x^1)^2 + (x^2)^2}$ ($f(0,0) = 0$) is continuous in $x^1$ for fixed $x^2$ and in $x^2$ for fixed $x^1$ everywhere, yet discontinuous at $(0,0)$.

$$
\begin{gather}
\textbf{Proposition: Coordinatewise Characterization of Continuity in } \mathbb{R}^n \\[5mm]
\text{A mapping } f = (f^1, \dots, f^n) : E \to \mathbb{R}^n \text{ defined on } E \subseteq \mathbb{R}^m \text{ is continuous at } a \in E \\[2mm]
\text{if and only if every scalar component function } f^i : E \to \mathbb{R} \text{ } (i \in \{1, \dots, n\}) \text{ is continuous at } a.
\end{gather}
$$
(see [[Proof of the Coordinatewise Characterization of Continuity in R^n]])

Coordinatewise continuity immediately formalizes continuous curves in $\mathbb{R}^n$.

$$
\begin{gather}
\textbf{Definition: Path in } \mathbb{R}^n \\[5mm]
\text{A \textit{path} in } \mathbb{R}^n \text{ is a continuous mapping } \Gamma : I \to \mathbb{R}^n \text{ defined on an interval } I \subseteq \mathbb{R}. \\[2mm]
\text{The image } \Gamma(I) \subseteq \mathbb{R}^n \text{ is called the \textit{support} (or \textit{trajectory}) of the path.}
\end{gather}
$$

To characterize continuity quantitatively at a point $a \in E$, the oscillation on shrinking relative balls $B_E(a; r) := E \cap B(a; r)$ ($r > 0$) is evaluated in the limit $r \to 0^+$.

$$
\begin{gather}
\textbf{Definition: Oscillation of a Mapping at a Point} \\[5mm]
\text{Let } E \subseteq \mathbb{R}^m, \text{ } a \in E, \text{ and } f : E \to \mathbb{R}^n. \text{ The \textit{oscillation} of } f \text{ at } a \text{ is:} \\[2mm]
\omega(f; a) := \lim_{r \to 0^+} \omega(f; B_E(a; r)).
\end{gather}
$$

The limit $\lim_{r \to 0^+} \omega(f; B_E(a; r))$ always exists in $[0, +\infty]$ because $r \mapsto \omega(f; B_E(a; r))$ is non-decreasing and non-negative.

$$
\begin{gather}
\textbf{Theorem: Local Properties of Continuous Mappings in } \mathbb{R}^m \\[5mm]
\text{Let } E \subseteq \mathbb{R}^m \text{ and } a \in E. \text{ Then:} \\[2mm]
1.\;\; \text{A mapping } f : E \to \mathbb{R}^n \text{ is continuous at } a \text{ if and only if } \omega(f; a) = 0. \\[2mm]
2.\;\; \text{If } f : E \to \mathbb{R}^n \text{ is continuous at } a, \text{ then } f \text{ is bounded on some relative neighborhood } U_E(a). \\[2mm]
3.\;\; \text{If } f : X \to Y \text{ } (X \subseteq \mathbb{R}^m, \; Y \subseteq \mathbb{R}^n) \text{ is continuous at } x_0 \in X \text{ with } f(x_0) = y_0 \in Y, \\[2mm]
\quad \text{and } g : Y \to \mathbb{R}^k \text{ is continuous at } y_0, \text{ then } g \circ f : X \to \mathbb{R}^k \text{ is continuous at } x_0. \\[2mm]
4.\;\; \text{If } f : E \to \mathbb{R} \text{ is continuous at } a \text{ and } f(a) > 0 \text{ (resp. } f(a) < 0\text{), then there exists } U_E(a) \\[2mm]
\quad \text{such that } f(x) > 0 \text{ (resp. } f(x) < 0\text{) for all } x \in U_E(a). \\[2mm]
5.\;\; \text{If } f, g : E \to \mathbb{R} \text{ are continuous at } a \text{ and } \alpha, \beta \in \mathbb{R}, \text{ then } \alpha f + \beta g \text{ and } f \cdot g \text{ are continuous at } a; \\[2mm]
\quad \text{moreover, if } g(x) \neq 0 \text{ on } E, \text{ then } f / g \text{ is continuous at } a.
\end{gather}
$$
(see [[Proof of the Local Properties of Continuous Mappings in R^m]])

In particular, the coordinate projections $\pi_i : \mathbb{R}^m \to \mathbb{R}$ defined by $\pi_i(x) := x^i$ are continuous everywhere on $\mathbb{R}^m$. Combining $\pi_i$ with part 3 and part 5 establishes the continuity of all multivariate polynomials, rational functions on their domains, and compositions such as $(x^1, x^2) \mapsto \sin(x^1) + e^{x^1 x^2}$ or $\arctan(\ln(|x^1| + |x^2| + 1))$. Moreover, the restriction $f|_{\tilde{E}}$ of a continuous mapping $f \in C(E, \mathbb{R}^n)$ to any subset $\tilde{E} \subseteq E$ belongs to $C(\tilde{E}, \mathbb{R}^n)$.

### Topological Characterization, Sublevel Sets, and Oscillation Sets

$$
\begin{gather}
\textbf{Theorem: Topological Open-Preimage Characterization of Continuity} \\[5mm]
\text{A mapping } f : \mathbb{R}^m \to \mathbb{R}^n \text{ is continuous on } \mathbb{R}^m \text{ if and only if for every open set } V \subseteq \mathbb{R}^n, \\[2mm]
\text{the preimage } f^{-1}(V) := \{ x \in \mathbb{R}^m \mid f(x) \in V \} \text{ is open in } \mathbb{R}^m.
\end{gather}
$$
(see [[Proof of the Topological Open-Preimage Characterization of Continuity]])

##### Open-Preimage Characterization of Continuity
```easy-tikz
title $\text{Open-Preimage Pull-Back } B(a; \delta) \subseteq f^{-1}(V) \text{ Under } f : \mathbb{R}^m \to \mathbb{R}^n$
xlabel $x$
ylabel $y$
show x from 0 to 10 and y from 0 to 5
axes on the edges
size 12 x 8
draw a circle at (2.5, 2.5) with radius 1.8, in teal, thick
draw a circle at (2.5, 2.5) with radius 0.65, in orange, thick
draw a point at (2.5, 2.5) with label $a \in B(a; \delta) \subseteq f^{-1}(V)$, in orange
draw a circle at (7.5, 2.5) with radius 1.4, in green, thick
draw a point at (7.5, 2.5) with label $f(a) \in V$, in green
draw an arrow from (4.4, 2.7) to (6.0, 2.7), in purple, very thick
draw a point at (5.2, 3.1) with label $f$, in purple
```

Open-preimage duality immediately governs the topological structure of sublevel and level sets, and coercion at infinity yields compact sublevel sets essential for optimization.

$$
\begin{gather}
\textbf{Proposition: Sublevel, Level, and Coercive Compactness Properties of Continuous Functions} \\[5mm]
\text{Let } f \in C(\mathbb{R}^m, \mathbb{R}) \text{ and } c \in \mathbb{R}. \text{ Then:} \\[2mm]
1.\;\; \text{The strict sublevel set } \{ x \in \mathbb{R}^m \mid f(x) < c \} \text{ is open in } \mathbb{R}^m. \\[2mm]
2.\;\; \text{The sublevel set } \{ x \in \mathbb{R}^m \mid f(x) \le c \} \text{ and the level set } \{ x \in \mathbb{R}^m \mid f(x) = c \} \text{ are closed in } \mathbb{R}^m. \\[2mm]
3.\;\; \text{If } f \text{ is coercive, meaning } \lim_{x \to \infty} f(x) = +\infty, \text{ then } \{ x \in \mathbb{R}^m \mid f(x) \le c \} \text{ and } \{ x \in \mathbb{R}^m \mid f(x) = c \} \\[2mm]
\quad \text{are compact in } \mathbb{R}^m.
\end{gather}
$$
(see [[Proof of the Sublevel, Level, and Coercive Compactness Properties of Continuous Functions]])

Even for an *arbitrary* (possibly discontinuous) function $f : \mathbb{R}^m \to \mathbb{R}$, the points where local oscillation equals or exceeds a positive threshold $\varepsilon > 0$ form a closed set.

$$
\begin{gather}
\textbf{Proposition: Closedness of the Pointwise Oscillation Superlevel Set} \\[5mm]
\text{For any function } f : \mathbb{R}^m \to \mathbb{R} \text{ and any } \varepsilon > 0, \text{ the set:} \\[2mm]
E_\varepsilon := \{ x \in \mathbb{R}^m \mid \omega(f; x) \ge \varepsilon \} \\[2mm]
\text{is closed in } \mathbb{R}^m.
\end{gather}
$$
(see [[Proof of the Closedness of the Pointwise Oscillation Superlevel Set]])

---
# Global Continuity, Compactness, and Path-Connectedness
Moving from local neighborhoods to global domains reveals how compactness and connectedness govern uniform metric control, extreme value attainment, and intermediate values.

### Uniform Continuity and Global Properties on Compact Sets

$$
\begin{gather}
\textbf{Definition: Uniform Continuity on a Subset of } \mathbb{R}^m \\[5mm]
\text{A mapping } f : E \to \mathbb{R}^n \text{ defined on } E \subseteq \mathbb{R}^m \text{ is \textit{uniformly continuous} on } E \text{ if:} \\[2mm]
\forall \varepsilon > 0 \;\exists \delta > 0 \;\forall x_1, x_2 \in E \;\bigl( d(x_1, x_2) < \delta \implies d(f(x_1), f(x_2)) < \varepsilon \bigr).
\end{gather}
$$

$$
\begin{gather}
\textbf{Definition: Path-Connected Set and Domain in } \mathbb{R}^m \\[5mm]
1.\;\; \text{A non-empty subset } E \subseteq \mathbb{R}^m \text{ is \textit{path-connected} if for every pair of points } x_0, x_1 \in E \\[2mm]
\quad \text{there exists a path } \Gamma : [0, 1] \to E \text{ with } \Gamma(0) = x_0 \text{ and } \Gamma(1) = x_1. \\[3.5mm]
2.\;\; \text{A non-empty subset } D \subseteq \mathbb{R}^m \text{ is called a \textit{domain} in } \mathbb{R}^m \text{ if } D \text{ is open and path-connected.}
\end{gather}
$$

>[!warning]+ Warning: Path-Connectedness Versus Topological Connectedness
>In general topology, a set $E$ is *connected* if it cannot be partitioned into two disjoint non-empty relatively open subsets. Every path-connected set is connected, whereas the converse fails in general: the closure of the Topologist's Sine Curve $\{(x, \sin(1/x)) \mid x \in (0, 1]\} \cup (\{0\} \times [-1, 1])$ in $\mathbb{R}^2$ ([[Chapter 1 - Basic Definition of Continuity|Module 4, Chapter 1]]) is connected but not path-connected. On *open* subsets of $\mathbb{R}^m$, however, topological connectedness and path-connectedness are equivalent, justifying the use of path-connectedness to define domains in $\mathbb{R}^m$.

Compact domains enforce the multivariate generalizations of Cantor's Uniform Continuity Theorem and the Weierstrass Boundedness and Extreme Value Theorems from [[Chapter 2 - Properties of Continuous Functions|Module 4, Chapter 2]].

$$
\begin{gather}
\textbf{Theorem: Global Properties of Continuous Mappings on Compact Sets} \\[5mm]
\text{Let } K \subseteq \mathbb{R}^m \text{ be non-empty and compact, and let } f : K \to \mathbb{R}^n \text{ be continuous on } K. \text{ Then:} \\[2mm]
1.\;\; (\text{Heine–Cantor}) \;\; f \text{ is uniformly continuous on } K. \\[2mm]
2.\;\; (\text{Global Boundedness}) \;\; f \text{ is bounded on } K. \\[2mm]
3.\;\; (\text{Extreme Value Attainment}) \;\; \text{If } n = 1 \text{ (so } f : K \to \mathbb{R}\text{), then } f \text{ attains both its global maximum} \\[2mm]
\quad \text{and its global minimum at points } x_{\max}, x_{\min} \in K.
\end{gather}
$$
(see [[Proof of the Global Properties of Continuous Mappings on Compact Sets]])

>[!example]- Example: Uniform Continuity of Regularized Green's Kernels Versus Singularity Breakdown
>**Problem:** In three-dimensional electrostatics and acoustics, let $\eta > 0$ be a regularization length scale and define the smoothed potential kernel $G_\eta : \mathbb{R}^3 \times \mathbb{R}^3 \to \mathbb{R}$ by:
>$$
>\begin{gather}
>G_\eta(x, y) := \frac{1}{\sqrt{d(x, y)^2 + \eta^2}}, \qquad (x, y) \in \mathbb{R}^6. \tag{4}
>\end{gather}
>$$
>1. Prove that $G_\eta$ is uniformly continuous on all of $\mathbb{R}^6$ (even though $\mathbb{R}^6$ is non-compact).
>2. Contrast this with the unregularized field $G_0(x, 0) = \frac{1}{d(x, 0)}$ on the punctured open ball $E := B(0; 1) \setminus \{0\} \subset \mathbb{R}^3$: prove that $G_0(\cdot, 0)$ is continuous on $E$ yet fails to be uniformly continuous on $E$.
>
>**Solution:**
>1. **Uniform Continuity of $G_\eta$:** Set $\varphi(r) := (r^2 + \eta^2)^{-1/2}$ for $r \ge 0$. For any $r_1, r_2 \ge 0$, the Mean Value Theorem gives $|\varphi(r_1) - \varphi(r_2)| = |\varphi'(\xi)| \, |r_1 - r_2|$ for some $\xi$ between $r_1$ and $r_2$, where:
>$$
>\begin{gather}
>|\varphi'(\xi)| = \frac{\xi}{(\xi^2 + \eta^2)^{3/2}} \le \frac{\sqrt{\xi^2 + \eta^2}}{(\xi^2 + \eta^2)^{3/2}} = \frac{1}{\xi^2 + \eta^2} \le \frac{1}{\eta^2}. \tag{5}
>\end{gather}
>$$
>For any $(x_1, y_1), (x_2, y_2) \in \mathbb{R}^6$, the reverse triangle inequality in $\mathbb{R}^3$ and the triangle inequality give:
>$$
>\begin{gather}
>|d(x_1, y_1) - d(x_2, y_2)| \le d(x_1, x_2) + d(y_1, y_2) \le \sqrt{2} \, d((x_1, y_1), (x_2, y_2)), \tag{6}
>\end{gather}
>$$
>since $a + b \le \sqrt{2(a^2 + b^2)}$ for $a, b \ge 0$. Combining steps 5 and 6 yields:
>$$
>\begin{gather}
>|G_\eta(x_1, y_1) - G_\eta(x_2, y_2)| \le \frac{\sqrt{2}}{\eta^2} \, d((x_1, y_1), (x_2, y_2)). \tag{7}
>\end{gather}
>$$
>Given $\varepsilon > 0$, choosing $\delta := \frac{\eta^2 \varepsilon}{\sqrt{2}} > 0$ verifies uniform continuity on $\mathbb{R}^6$.
>2. **Failure of Uniform Continuity for $G_0$:** On $E = B(0; 1) \setminus \{0\}$, $x \mapsto d(x, 0)$ is continuous and strictly positive, so $G_0(x, 0) = 1/d(x, 0)$ is continuous by part 5 of the Local Properties theorem. However, consider the two sequences $u_k := (\frac{1}{k+1}, 0, 0)$ and $v_k := (\frac{1}{2(k+1)}, 0, 0)$ in $E$ ($k \in \mathbb{N}$). Then $d(u_k, v_k) = \frac{1}{2(k+1)} \to 0$ as $k \to \infty$, whereas:
>$$
>\begin{gather}
>|G_0(u_k, 0) - G_0(v_k, 0)| = | (k + 1) - 2(k + 1) | = k + 1 \ge 2. \tag{8}
>\end{gather}
>$$
>Taking $\varepsilon = 1$, no $\delta > 0$ can satisfy the uniform continuity condition because $d(u_k, v_k) < \delta$ for large $k$ while $|G_0(u_k, 0) - G_0(v_k, 0)| \ge 2 > 1$.

>[!example]- Example: Thermodynamic Equilibrium on a Coercive Free-Energy Landscape
>**Problem:** Consider a two-component thermodynamic system characterized by temperature deviation $T \in \mathbb{R}$ and pressure deviation $P \in \mathbb{R}$, governed by a continuous Helmholtz-type free-energy density:
>$$
>\begin{gather}
>F(T, P) := (T^2 - 1)^2 + (P - T^2)^2 + \frac{1}{4}(T^2 + P^2). \tag{9}
>\end{gather}
>$$
>Prove that $F$ is coercive ($\lim_{(T,P) \to \infty} F(T, P) = +\infty$) and attains a global minimum on all of $\mathbb{R}^2$ (a non-compact domain).
>
>**Solution:**
>1. **Coercivity:** Every polynomial is continuous on $\mathbb{R}^2$, so $F \in C(\mathbb{R}^2, \mathbb{R})$. Because $(T^2 - 1)^2 \ge 0$ and $(P - T^2)^2 \ge 0$, step 9 satisfies:
>$$
>\begin{gather}
>F(T, P) \ge \frac{1}{4} \bigl( T^2 + P^2 \bigr) = \frac{1}{4} d((T, P), (0, 0))^2. \tag{10}
>\end{gather}
>$$
>For any $M > 0$, choosing $r := 2\sqrt{M} > 0$ ensures that $d((T, P), (0, 0)) > r$ implies $F(T, P) > \frac{1}{4}(4M) = M$. Thus $\lim_{(T,P) \to \infty} F(T, P) = +\infty$.
>2. **Compact Reduction and Attainment:** Evaluate $F(0, 0) = 1$, and define the sublevel set $K := \{ (T, P) \in \mathbb{R}^2 \mid F(T, P) \le 1 \}$. Since $(0,0) \in K$, $K$ is non-empty. By part 3 of the Sublevel, Level, and Coercive Compactness Properties proposition, $K$ is compact in $\mathbb{R}^2$. By the Extreme Value Attainment part of the Global Properties theorem, $F|_K$ attains a global minimum at some $(T_*, P_*) \in K$. For any $(T, P) \in \mathbb{R}^2 \setminus K$, $F(T, P) > 1 \ge F(T_*, P_*)$, so $(T_*, P_*)$ is a global minimum of $F$ on all of $\mathbb{R}^2$.

>[!example]- Example: Uniform Continuity of Multi-Asset Basket Options Versus Digital Payoff Breakdown
>**Problem:** Let $S = (S^1, \dots, S^m) \in \mathbb{R}_+^m := \{ x \in \mathbb{R}^m \mid x^i \ge 0 \}$ denote the spot prices of $m$ underlying assets, with fixed portfolio weights $w = (w^1, \dots, w^m) \in \mathbb{R}^m$ and strike $K > 0$.
>1. Prove that the basket call payoff $\Psi(S) := \max\bigl(\sum_{i=1}^m w^i S^i - K, \, 0\bigr)$ is uniformly continuous on all of $\mathbb{R}_+^m$.
>2. For a digital basket payoff $\Psi_{\mathrm{dig}}(S) := \mathbf{1}_{\{\sum_{i=1}^m w^i S^i \ge K\}}$, assume $w \neq 0$ and compute the exact pointwise oscillation $\omega(\Psi_{\mathrm{dig}}; S_0)$ at every point $S_0$ on the strike hyperplane $H := \{ S \in \mathbb{R}_+^m \mid \sum_{i=1}^m w^i S^i = K \}$ with $S_0^i > 0$ for all $i$.
>
>**Solution:**
>1. **Uniform Continuity of $\Psi$:** Using $|\max(u, 0) - \max(v, 0)| \le |u - v|$ for all $u, v \in \mathbb{R}$ and the Cauchy–Schwarz inequality ([[Chapter 1 - Inner Products and Norms|Linear Analysis, Module 6]]):
>$$
>\begin{gather}
>|\Psi(S_1) - \Psi(S_2)| \le \left| \sum_{i=1}^m w^i (S_1^i - S_2^i) \right| \le \|w\|_2 \, d(S_1, S_2). \tag{11}
>\end{gather}
>$$
>If $w = 0$, $\Psi \equiv 0$ is constant and uniformly continuous; if $\|w\|_2 > 0$, given $\varepsilon > 0$, choosing $\delta := \frac{\varepsilon}{\|w\|_2} > 0$ in step 11 establishes uniform continuity on $\mathbb{R}_+^m$.
>2. **Oscillation of $\Psi_{\mathrm{dig}}$ on $H$:** Let $S_0 \in H$ have strictly positive coordinates $S_0^i > 0$. Since $S_0 \in H$, $\Psi_{\mathrm{dig}}(S_0) = 1$. Because $w \neq 0$ and all $S_0^i > 0$, for every $r > 0$ sufficiently small ($r < \min_i S_0^i$), the perturbed point $S_r := S_0 - \frac{r}{2 \|w\|_2} w$ lies in $B_{\mathbb{R}_+^m}(S_0; r)$ and satisfies:
>$$
>\begin{gather}
>\sum_{i=1}^m w^i S_r^i = \sum_{i=1}^m w^i S_0^i - \frac{r}{2 \|w\|_2} \|w\|_2^2 = K - \frac{r \|w\|_2}{2} < K. \tag{12}
>\end{gather}
>$$
>Hence $\Psi_{\mathrm{dig}}(S_r) = 0$ by step 12. Since $\Psi_{\mathrm{dig}}$ only takes values in $\{0, 1\}$, $\omega(\Psi_{\mathrm{dig}}; B_{\mathbb{R}_+^m}(S_0; r)) = 1$ for all sufficiently small $r > 0$, yielding $\omega(\Psi_{\mathrm{dig}}; S_0) = 1 \neq 0$. By Theorem 1 of the Local Properties, $\Psi_{\mathrm{dig}}$ is discontinuous at every interior point of $H$ in $\mathbb{R}_+^m$.

### Path-Connectedness, Multivariate Intermediate Values, and Boundary Crossing

$$
\begin{gather}
\textbf{Theorem: Multivariate Intermediate Value Theorem on Path-Connected Sets} \\[5mm]
\text{Let } E \subseteq \mathbb{R}^m \text{ be path-connected and let } f : E \to \mathbb{R} \text{ be continuous on } E. \\[2mm]
\text{If } a, b \in E \text{ satisfy } f(a) = A \text{ and } f(b) = B, \text{ then for every real number } C \text{ between } A \text{ and } B, \\[2mm]
\text{there exists a point } c \in E \text{ such that } f(c) = C.
\end{gather}
$$
(see [[Proof of the Multivariate Intermediate Value Theorem on Path-Connected Sets]])

Path-connectedness is preserved under continuous mappings and unions over shared points, and characterizes standard geometric shapes in $\mathbb{R}^m$ as well as intervals in $\mathbb{R}^1$.

$$
\begin{gather}
\textbf{Proposition: Preservation and Union of Path-Connected Sets} \\[5mm]
1.\;\; \text{If } E \subseteq \mathbb{R}^m \text{ is path-connected and } f : E \to \mathbb{R}^n \text{ is continuous, then } f(E) \text{ is path-connected in } \mathbb{R}^n. \\[2mm]
2.\;\; \text{If } \{E_\alpha\}_{\alpha \in A} \text{ is a family of path-connected subsets of } \mathbb{R}^m \text{ with } \bigcap_{\alpha \in A} E_\alpha \neq \emptyset, \\[2mm]
\quad \text{then } \bigcup_{\alpha \in A} E_\alpha \text{ is path-connected in } \mathbb{R}^m.
\end{gather}
$$
(see [[Proof of the Preservation and Union of Path-Connected Sets]])

$$
\begin{gather}
\textbf{Proposition: Path-Connectedness of Euclidean Balls, Hemispheres, and Spheres} \\[5mm]
\text{Let } a \in \mathbb{R}^m \text{ and } r > 0. \text{ Then:} \\[2mm]
1.\;\; \text{The open ball } B(a; r) \text{ and the closed ball } \overline{B}(a; r) \text{ are path-connected in } \mathbb{R}^m \text{ (in particular, } B(a; r) \text{ is a domain).} \\[2mm]
2.\;\; \text{For } m \ge 2, \text{ the closed hemisphere } S_+(a; r) := \{ x \in S(a; r) \mid x^m \ge a^m \} \text{ is path-connected in } \mathbb{R}^m. \\[2mm]
3.\;\; \text{For } m \ge 2, \text{ the sphere } S(a; r) \text{ is path-connected (and compact) in } \mathbb{R}^m.
\end{gather}
$$
(see [[Proof of the Path-Connectedness of Euclidean Balls, Hemispheres, and Spheres]])

>[!warning]+ Warning: Dimension Restriction $m \ge 2$ for Spheres
>In $\mathbb{R}^1$, the unit sphere $S(0; 1) = \{-1, 1\}$ consists of two isolated points and is not path-connected (any continuous image of $[0, 1]$ must be connected). Thus $m \ge 2$ is strictly required in parts 2 and 3.

$$
\begin{gather}
\textbf{Proposition: Characterization of Path-Connected Subsets of } \mathbb{R} \text{ as Intervals} \\[5mm]
\text{A non-empty subset } E \subseteq \mathbb{R} \text{ is path-connected if and only if } E \text{ is an interval} \\[2mm]
\text{(including singletons, bounded/unbounded open, half-open, or closed intervals, and } \mathbb{R}\text{).}
\end{gather}
$$
(see [[Proof of the Characterization of Path-Connected Subsets of R as Intervals]])

Finally, any continuous path connecting the interior of a set to its exterior must intersect the boundary of the set—a foundational topological separation property in $\mathbb{R}^m$.

$$
\begin{gather}
\textbf{Theorem: Boundary-Crossing Theorem for Paths in } \mathbb{R}^m \\[5mm]
\text{Let } M \subseteq \mathbb{R}^m. \text{ If } x_0 \in \operatorname{int}(M) \text{ and } x_1 \text{ is an exterior point of } M, \\[2mm]
\text{then the support } \Gamma([\alpha, \beta]) \text{ of any path } \Gamma : [\alpha, \beta] \to \mathbb{R}^m \text{ with } \Gamma(\alpha) = x_0 \text{ and } \Gamma(\beta) = x_1 \\[2mm]
\text{intersects the boundary } \partial M. \\[3.5mm]
\text{In particular, for } r > 0, \text{ the punctured space } \mathbb{R}^m \setminus S(0; r) \text{ is not path-connected (and hence not a domain).}
\end{gather}
$$
(see [[Proof of the Boundary-Crossing Theorem for Paths in R^m]])

##### Boundary-Crossing Geometry for a Path in $\mathbb{R}^2$
```easy-tikz
title $\text{Path } \Gamma([\alpha, \beta]) \text{ Crossing } \partial M \text{ from } \operatorname{int}(M) \text{ to } \operatorname{ext}(M)$
xlabel $x^1$
ylabel $x^2$
show x from 0 to 8 and y from 0 to 5.5
axes on the edges
size 12 x 8
draw a circle at (2.8, 2.7) with radius 1.6, in teal, very thick
draw a point at (2.4, 2.7) with label $x_0 \in \operatorname{int}(M)$, in orange
draw a point at (6.6, 3.6) with label $x_1 \in \operatorname{ext}(M)$, in red
draw a line from (2.4, 2.7) to (4.35, 3.1), in purple, very thick
draw a line from (4.35, 3.1) to (6.6, 3.6), in purple, very thick
draw a point at (4.35, 3.1) with label $\Gamma(\gamma) \in \partial M$, in green
draw a point at (1.5, 4.4) with label $\partial M$, in teal
```

>[!example]- Example: Nullcline Intersection in a Multi-Species Lotka–Volterra Ecosystem
>**Problem:** In mathematical ecology, consider an $n$-species Lotka–Volterra system on the strictly positive population orthant $E := \{ x \in \mathbb{R}^n \mid x^i > 0 \text{ for all } i = 1, \dots, n \}$ ($n \ge 2$), with growth-rate vector field $V : E \to \mathbb{R}^n$ given by:
>$$
>\begin{gather}
>V^i(x) := x^i \left( r_i - \sum_{j=1}^n a_{ij} x^j \right), \qquad i \in \{1, \dots, n\}, \tag{13}
>\end{gather}
>$$
>where $r_i > 0$ are intrinsic growth rates and $a_{ii} > 0$ are self-limitation coefficients.
>1. Prove that $V \in C(E, \mathbb{R}^n)$ and that $E$ is a domain in $\mathbb{R}^n$.
>2. Suppose there exist two positive population states $x_0, x_1 \in E$ such that the total biomass rate $S(x) := \sum_{i=1}^n V^i(x)$ satisfies $S(x_0) > 0$ and $S(x_1) < 0$. Prove that there exists a state $x_* \in E$ where total instantaneous biomass change vanishes ($S(x_*) = 0$), and show that if $S(x)$ changes sign across $B(x_0; R) \subset E$, any path from $x_0$ to $x_1$ crosses the zero-growth surface $\partial\{x \in E \mid S(x) > 0\}$.
>
>**Solution:**
>1. **Continuity of $V$ and Domain Property of $E$:** Each component $V^i(x)$ in step 13 is a polynomial in the coordinates $(x^1, \dots, x^n)$, hence continuous on $E$ by part 5 of the Local Properties theorem. By the Coordinatewise Characterization of Continuity in $\mathbb{R}^n$, $V \in C(E, \mathbb{R}^n)$. To see that $E$ is open, for any $x \in E$, set $\delta := \min_{1 \le i \le n} x^i > 0$; for $y \in B(x; \delta)$, Coordinate Equivalence gives $|y^i - x^i| < \delta \le x^i$, so $y^i > 0$ and $B(x; \delta) \subseteq E$. To see that $E$ is path-connected, for any $u, v \in E$, the straight-line path $\Gamma(t) := (1 - t)u + t v$ ($t \in [0, 1]$) is continuous and satisfies $\Gamma^i(t) = (1 - t)u^i + t v^i \ge \min(u^i, v^i) > 0$ for all $t \in [0, 1]$, so $\Gamma([0, 1]) \subseteq E$. Hence $E$ is open and path-connected, i.e., a domain in $\mathbb{R}^n$.
>2. **Zero-Growth Isocline Crossing:** Because $S(x) = \sum_{i=1}^n V^i(x)$ is a finite sum of continuous functions, $S \in C(E, \mathbb{R})$. Since $E$ is path-connected and $S(x_1) < 0 < S(x_0)$, the Multivariate Intermediate Value Theorem guarantees a state $x_* \in E$ with $S(x_*) = 0$. Furthermore, let $M := \{ x \in E \mid S(x) > 0 \}$. By part 4 of the Local Properties theorem, $S(x_0) > 0$ implies $x_0 \in \operatorname{int}(M)$, whereas $S(x_1) < 0$ implies $x_1$ is an exterior point of $M$ (since $x_1 \in \{x \in E \mid S(x) < 0\}$, which is open in $\mathbb{R}^n$ and disjoint from $M$). By the Boundary-Crossing Theorem for Paths in $\mathbb{R}^n$, any continuous trajectory $\Gamma : [0, 1] \to E$ from $x_0$ to $x_1$ must intersect $\partial M$.
