---
dg-publish: true
---
# Linear Space Structure of Integrable Functions
The analytical machinery established in [[Chapter 1 - Definition of the Integral and Description of the Set of Integrable Functions|Chapter 1]] defined the definite Riemann integral as the unique real limit of Riemann sums over tagged partitions as the mesh fineness vanishes. That construction settled the foundational question of integrability and identified broad functional classes—continuous functions, monotone functions, and bounded functions with negligible discontinuity sets—belonging to the integrable family $\mathcal{R}[a, b]$. 

With the existence of the integral established, the operational and algebraic architecture of integration must now be analyzed. Rather than viewing the integral merely as an isolated numerical calculation associated with an individual integrand, modern real analysis conceives of integration as an operator acting upon functional spaces. The family of integrable functions $\mathcal{R}[a, b]$ possesses rich geometric and algebraic structures: it forms an infinite-dimensional real vector space, closed under linear combinations and pointwise products, upon which the definite integral operates as a continuous, positive, linear functional.

### The Algebra of Riemann Integrable Functions
Let $[a, b] \subset \mathbb{R}$ be a non-degenerate compact interval with $a < b$. The space of all real-valued functions defined on $[a, b]$ is denoted by $\mathbb{R}^{[a, b]}$. Under the standard operations of pointwise function addition:
$$
\begin{gather}
(f + g)(x) := f(x) + g(x) \tag{1}
\end{gather}
$$
and pointwise scalar multiplication:
$$
\begin{gather}
(\alpha f)(x) := \alpha f(x) \tag{2}
\end{gather}
$$
for $\alpha \in \mathbb{R}$ and $x \in [a, b]$, the set $\mathbb{R}^{[a, b]}$ constitutes a real vector space. 

To demonstrate that the subset of Riemann integrable functions $\mathcal{R}[a, b] \subset \mathbb{R}^{[a, b]}$ forms a linear subspace, one must establish that any real linear combination of integrable functions remains Riemann integrable, and that the integral operator commutes with scalar scaling and finite summation.

Let $P = \{x_0, x_1, \dots, x_n\}$ be an arbitrary partition of $[a, b]$ with intermediate evaluation nodes $\xi = (\xi_1, \dots, \xi_n)$ where $\xi_i \in [x_{i-1}, x_i]$. For any two functions $f, g: [a, b] \to \mathbb{R}$ and arbitrary real scalars $\alpha, \beta \in \mathbb{R}$, the Riemann sum of the linear combination $h := \alpha f + \beta g$ satisfies an exact discrete algebraic identity:
$$
\begin{gather}
\sigma(\alpha f + \beta g; P, \xi) = \sum_{i=1}^n \big( \alpha f(\xi_i) + \beta g(\xi_i) \big) \Delta x_i \tag{3}
\end{gather}
$$
Distributing the subinterval lengths $\Delta x_i$ and rearranging the finite sum yields:
$$
\begin{gather}
\sigma(\alpha f + \beta g; P, \xi) = \alpha \sum_{i=1}^n f(\xi_i) \Delta x_i + \beta \sum_{i=1}^n g(\xi_i) \Delta x_i = \alpha \sigma(f; P, \xi) + \beta \sigma(g; P, \xi) \tag{4}
\end{gather}
$$
The algebraic identity of step 4 reveals that at the discrete level of Riemann sums, the aggregation operator is strictly linear. Passing to the limit as the partition mesh $\lambda(P) \to 0$ preserves this linear structure: 
$$
\begin{gather}
\textbf{Theorem: Linearity of the Riemann Integral} \\[5mm]
\text{Let } f, g \in \mathcal{R}[a, b] \text{ and let } \alpha, \beta \in \mathbb{R}. \text{ Then the linear combination } (\alpha f + \beta g) \in \mathcal{R}[a, b], \\[2mm]
\text{and the integration operator satisfies the linear relation:} \\[3.5mm]
\int_a^b \big( \alpha f(x) + \beta g(x) \big)\,dx = \alpha \int_a^b f(x)\,dx + \beta \int_a^b g(x)\,dx
\end{gather}
$$
(see [[Proof of the Linearity of the Riemann Integral]])

An immediate consequence of this theorem is that the set of Riemann integrable functions $\mathcal{R}[a, b]$ is a real linear vector space over $\mathbb{R}$, and the definite integral:
$$
\begin{gather}
I: \mathcal{R}[a, b] \to \mathbb{R}, \qquad I(f) := \int_a^b f(x)\,dx \tag{5}
\end{gather}
$$
is a linear functional on $\mathcal{R}[a, b]$. By mathematical induction, the linearity relation extends to any finite linear combination:
$$
\begin{gather}
\int_a^b \left( \sum_{k=1}^m \alpha_k f_k(x) \right) dx = \sum_{k=1}^m \alpha_k \int_a^b f_k(x)\,dx \tag{6}
\end{gather}
$$
for arbitrary functions $f_1, \dots, f_m \in \mathcal{R}[a, b]$ and scalars $\alpha_1, \dots, \alpha_m \in \mathbb{R}$.

>[!danger]+ Intuition: The Integral as an Infinite-Dimensional Dot Product
>In finite-dimensional Euclidean space $\mathbb{R}^n$, the inner product between a vector $v = (v_1, \dots, v_n)$ and the uniform weighting vector $\mathbf{1} = (1, \dots, 1)$ computes the sum of the components: $\langle v, \mathbf{1} \rangle = \sum_{i=1}^n v_i$. The linearity of the inner product $\langle \alpha u + \beta v, \mathbf{1} \rangle = \alpha \langle u, \mathbf{1} \rangle + \beta \langle v, \mathbf{1} \rangle$ is an elementary algebraic property. The Riemann integral represents the continuum counterpart of this discrete dot product. The function $f$ plays the role of an infinite-dimensional vector whose indices are the continuum of points $x \in [a, b]$, and the differential $dx$ acts as the uniform infinitesimal measure. The linearity of the definite integral is the direct analytical manifestation of the distributivity of multiplication over addition extended across the real continuum.

### Integrability of Products and the Algebra Property
While the sum and scalar multiple of integrable functions follow immediately from the linearity of discrete summation, the behavior of the pointwise product of two functions:
$$
\begin{gather}
(fg)(x) := f(x)g(x) \tag{7}
\end{gather}
$$
presents a deeper analytical challenge. In general, the Riemann sum of a product does not decompose into the product of Riemann sums:
$$
\begin{gather}
\sum_{i=1}^n f(\xi_i) g(\xi_i) \Delta x_i \neq \left( \sum_{i=1}^n f(\xi_i) \Delta x_i \right) \left( \sum_{i=1}^n g(\xi_i) \Delta x_i \right) \tag{8}
\end{gather}
$$
Consequently, the integrability of $fg$ cannot be deduced by passing to the limit in an elementary algebraic identity of integral sums.

Instead, the integrability of the product relies on the structural bridge between vector space linearity and the [[Chapter 1 - Definition of the Integral and Description of the Set of Integrable Functions|Continuous Composition Integrability Theorem]]. Recall that if $h \in \mathcal{R}[a, b]$ with range contained in a compact interval $[u, v]$, and if $\phi: [u, v] \to \mathbb{R}$ is continuous, then the composite function $\phi \circ h$ is Riemann integrable on $[a, b]$.

Consider the squaring function $\phi: \mathbb{R} \to \mathbb{R}$ defined by $\phi(t) = t^2$. Because $\phi$ is continuous on all of $\mathbb{R}$, it follows that whenever $h \in \mathcal{R}[a, b]$, the square $h^2 \in \mathcal{R}[a, b]$. 

Now, let $f, g \in \mathcal{R}[a, b]$. By vector space linearity, both the sum $(f + g)$ and the difference $(f - g)$ belong to $\mathcal{R}[a, b]$. Applying the continuous squaring operation yields $(f + g)^2 \in \mathcal{R}[a, b]$ and $(f - g)^2 \in \mathcal{R}[a, b]$. The pointwise product $fg$ can then be isolated via the algebraic polarization identity:
$$
\begin{gather}
f(x)g(x) = \frac{1}{4} \Big( \big( f(x) + g(x) \big)^2 - \big( f(x) - g(x) \big)^2 \Big) \tag{9}
\end{gather}
$$
Because the right-hand side of step 9 is a linear combination of functions already known to be integrable, the product $fg$ must itself be integrable.
$$
\begin{gather}
\textbf{Theorem: Integrability of the Product of Integrable Functions} \\[5mm]
\text{Let } f, g \in \mathcal{R}[a, b]. \text{ Then the pointwise product } fg \text{ is Riemann integrable on } [a, b]: \\[3.5mm]
fg \in \mathcal{R}[a, b]
\end{gather}
$$
(see [[Proof of the Integrability of the Product of Integrable Functions]])

The algebraic implications of this result are profound. A vector space endowed with an associative, bilinear multiplication that distributes over addition is termed an *algebra* over a field. Because pointwise multiplication of real functions is commutative, associative, and distributive over addition, the space $\mathcal{R}[a, b]$ forms a commutative, associative real algebra.

>[!info]+ Remark: Failure of Multiplicativity and the Non-Commutative Product Integral
>It must be emphasized with absolute clarity that while the space $\mathcal{R}[a, b]$ is closed under multiplication, the integral operator itself is *not* multiplicative:
>$$ \int_a^b f(x)g(x)\,dx \neq \left( \int_a^b f(x)\,dx \right) \left( \int_a^b g(x)\,dx \right) $$
>For a concrete demonstration, setting $f(x) = g(x) = x$ on $[0, 1]$ gives $\int_0^1 x^2\,dx = 1/3$, whereas $(\int_0^1 x\,dx)^2 = (1/2)^2 = 1/4 \ne 1/3$. The integral of a product computes the total accumulation of an interactively coupled density, which depends intricately on the spatial covariance of the two functions across the interval.

---
# Domain Decomposition and Additivity Over Subintervals
The preceding results analyzed the behavior of the integral when the domain of integration $[a, b]$ remains fixed while the integrands vary within the functional space $\mathcal{R}[a, b]$. A complementary structural perspective examines the behavior of the integral when the integrand $f$ is fixed while the geometric domain of integration is partitioned, expanded, or inverted.

### Domain Splitting and Piecewise Integration
The geometric intuition of area mandates that if a planar region is divided into two non-overlapping subregions by a vertical line, the total area must equal the sum of the areas of the constituent components. In the language of real analysis, this corresponds to partitioning the interval $[a, b]$ at an intermediate node $c \in (a, b)$ into two adjoining compact subintervals $[a, c]$ and $[c, b]$.

To establish that integrability on the whole interval is completely equivalent to joint integrability on the subintervals, the Darboux upper and lower sums must be analyzed. Any partition $P$ of $[a, b]$ can be refined by adjoining the division point $c$, generating partitions $P'$ of $[a, c]$ and $P''$ of $[c, b]$. The Darboux sums over the refined partition decouple into exact sums:
$$
\begin{gather}
s(f; P \cup \{c\}) = s(f|_{[a, c]}; P') + s(f|_{[c, b]}; P'') \tag{10}
\end{gather}
$$
$$
\begin{gather}
S(f; P \cup \{c\}) = S(f|_{[a, c]}; P') + S(f|_{[c, b]}; P'') \tag{11}
\end{gather}
$$
The difference between the upper and lower sums over $[a, b]$ then decomposes into the sum of the oscillations over $[a, c]$ and $[c, b]$:
$$
\begin{gather}
S(f; P \cup \{c\}) - s(f; P \cup \{c\}) = \big( S(f|_{[a, c]}; P') - s(f|_{[a, c]}; P') \big) + \big( S(f|_{[c, b]}; P'') - s(f|_{[c, b]}; P'') \big) \tag{12}
\end{gather}
$$
Because the terms on the right-hand side of step 12 are strictly non-negative, the oscillation over the whole domain can be made smaller than $\varepsilon$ if and only if the oscillations over both subdomains can simultaneously be made arbitrarily small: 
$$
\begin{gather}
\textbf{Theorem: Interval Additivity of the Definite Integral} \\[5mm]
\text{Let } [a, b] \subset \mathbb{R} \text{ be a compact interval, and let } c \in (a, b). \\[2mm]
\text{A function } f: [a, b] \to \mathbb{R} \text{ is Riemann integrable on } [a, b] \text{ if and only if } f \text{ is Riemann integrable} \\[2mm]
\text{on both subintervals } [a, c] \text{ and } [c, b]: \\[3.5mm]
f \in \mathcal{R}[a, b] \iff f \in \mathcal{R}[a, c] \quad \text{and} \quad f \in \mathcal{R}[c, b] \\[3.5mm]
\text{When these conditions hold, the integral satisfies the domain additivity formula:} \\[3.5mm]
\int_a^b f(x)\,dx = \int_a^c f(x)\,dx + \int_c^b f(x)\,dx
\end{gather}
$$
(see [[Proof of Interval Additivity of the Definite Integral]])

```easy-tikz
title $\text{Interval Additivity of the Definite Integral}$
xlabel $x$
ylabel $y$
show x from 0 to 10 and y from 0 to 6
axes on the edges
size 12 x 8
plot f(x) = 1.0 + 0.4*x + 0.08*x^2 - 0.009*x^3, from x = 1.0 to 9.0, in teal, very thick
draw a line from (1.5, 0) to (1.5, 1.75), in orange, thick
draw a line from (5.0, 0) to (5.0, 3.875), in green, thick
draw a line from (8.5, 0) to (8.5, 4.65), in red, thick
draw a line from (1.5, 0) to (8.5, 0), in gray, thin
raw tool {"type":"points","name":"P1","color":"magenta","points":"(1.5, 1.75);"}
raw tool {"type":"points","name":"P2","color":"purple","points":"(5.0, 3.875);"}
mark (8.5, 4.65) in brown
write "$a$" at (1.5, -0.35) in orange, below
write "$c$" at (5.0, -0.35) in green, below
write "$b$" at (8.5, -0.35) in red, below
write "$y = f(x)$" at (5.6, 4.9) in teal, right
write "$[a, c]$" at (3.25, -0.35) in gray, below
write "$[c, b]$" at (6.75, -0.35) in gray, below
write "$\\int_a^c f(x) \\ dx$" at (3.2, 1.35) in orange, center, large
write "$\\int_c^b f(x) \\ dx$" at (6.7, 2.3) in green, center, large
write "$(a, 1.75)$" at (1.1, 2.1) in magenta, center
write "$(c, 3.875)$" at (4.45, 4.3) in purple, center
write "$(b, 4.65)$" at (8.45, 5.05) in brown, center
```

By finite induction, the interval additivity formula of the Interval Additivity Theorem extends to any finite partition of $[a, b]$ into $m$ consecutive contiguous subintervals:
$$
\begin{gather}
a = c_0 < c_1 < c_2 < \dots < c_m = b \implies \int_a^b f(x)\,dx = \sum_{k=1}^m \int_{c_{k-1}}^{c_k} f(x)\,dx \tag{13}
\end{gather}
$$
This additive property enables the evaluation of integrals for piecewise continuous or piecewise elementary functions by splitting the integration domain at the boundary nodes of regularity.

>[!danger]+ Intuition: Domain Slicing and Flux Conservation
>In continuum physics, the total mass of an inhomogeneous rod extending from $x = a$ to $x = b$ is the spatial integral of its linear mass density $\rho(x)$. If the rod is physically cut into two pieces at an arbitrary internal location $x = c$, the sum of the masses of the two individual fragments must equal the mass of the uncut rod. Mass can neither be created nor destroyed by the purely conceptual act of drawing a boundary at $c$. The interval additivity theorem demonstrates that the Riemann integral faithfully respects this fundamental physical conservation law.

### Directed Intervals and Orientation Inversion
Up to this point, the symbol $\int_a^b f(x)\,dx$ has been defined strictly under the geometric assumption that the lower limit $a$ is strictly less than the upper limit $b$, reflecting integration across a standard positively oriented interval $[a, b]$. 

However, in mechanics, vector analysis, and thermodynamic cycles, integration frequently takes place along oriented curves where motion may proceed from right to left, or where the terminal boundary coincides with the initial point. To endow the definite integral with algebraic flexibility and eliminate the need for conditional case analyses based on the relative ordering of limits, one introduces standard orientation conventions: 
$$
\begin{gather}
\textbf{Definition: Oriented Integrals and Boundary Conventions} \\[5mm]
\text{Let } f \text{ be defined at the point } a \in \mathbb{R}. \text{ The integral over a degenerate interval is defined by:} \\[3.5mm]
\int_a^a f(x)\,dx := 0 \\[3.5mm]
\text{Furthermore, if } a < b \text{ and } f \in \mathcal{R}[a, b], \text{ the integral with reversed orientation is defined by:} \\[3.5mm]
\int_b^a f(x)\,dx := -\int_a^b f(x)\,dx
\end{gather}
$$

The convention $\int_a^a f = 0$ is geometrically natural: an interval of zero length possesses zero measure, collapsing the area of the associated curvilinear trapezoid to zero. The skew-symmetric convention $\int_b^a f = -\int_a^b f$ reflects the reversal of the directed line increment: traversing the domain from $b$ down to $a$ reverses the sign of every subinterval increment $\Delta x_i = x_i - x_{i-1} < 0$.

### The Generalized Orientation Additivity Formula
The remarkable utility of the orientation conventions is that they completely liberate the interval additivity relation from the geometric restriction $a < c < b$. Once orientation is accounted for, the additivity equation holds for *any* three points $a, b, c$, regardless of their relative locations on the real line: 
$$
\begin{gather}
\textbf{Theorem: Generalized Orientation Additivity Formula} \\[5mm]
\text{Let } J \subset \mathbb{R} \text{ be an interval, and let } f: J \to \mathbb{R} \text{ be a function that is Riemann integrable} \\[2mm]
\text{on every compact subinterval of } J. \text{ Then for any three arbitrary points } a, b, c \in J, \\[2mm]
\text{regardless of their relative spatial ordering:} \\[3.5mm]
\int_a^b f(x)\,dx = \int_a^c f(x)\,dx + \int_c^b f(x)\,dx
\end{gather}
$$
(see [[Proof of the Generalized Orientation Additivity Formula]])

To understand why this relation holds unconditionally, consider an alternative permutation where $c$ lies strictly to the right of the terminal point $b$, so that $a < b < c$. By the classical additivity theorem applied to the nested intervals $[a, b]$ and $[b, c]$:
$$
\begin{gather}
\int_a^c f(x)\,dx = \int_a^b f(x)\,dx + \int_b^c f(x)\,dx \tag{14}
\end{gather}
$$
Subtracting $\int_b^c f(x)\,dx$ from both sides of step 14 yields:
$$
\begin{gather}
\int_a^b f(x)\,dx = \int_a^c f(x)\,dx - \int_b^c f(x)\,dx \tag{15}
\end{gather}
$$
Applying the orientation inversion convention $-\int_b^c f(x)\,dx = \int_c^b f(x)\,dx$ transforms step 15 directly into:
$$
\begin{gather}
\int_a^b f(x)\,dx = \int_a^c f(x)\,dx + \int_c^b f(x)\,dx \tag{16}
\end{gather}
$$
The remaining permutations (such as $c < a < b$ or cases involving coincident points) resolve with identical algebraic consistency.

>[!warning]+ Warning: Integrability on the Enclosing Hull
>The validity of the generalized formula $\int_a^b f = \int_a^c f + \int_c^b f$ hinges strictly on the hypothesis that $f$ is integrable on the minimal compact interval enclosing *all three points*, namely $[\min\{a, b, c\}, \max\{a, b, c\}]$. If $c$ is selected outside $[a, b]$ in a region where $f$ exhibits non-integrable singularities, the terms $\int_a^c f$ and $\int_c^b f$ become undefined, rendering the identity invalid.

---
# Order Structure, Monotonicity, and Integral Inequalities
In addition to its vector space and domain-additive structures, the Riemann integral interacts harmoniously with the standard ordering of the real numbers. The preservation of inequalities under integration represents one of the most powerful tools in analysis, enabling the derivation of universal bounds, asymptotic estimates, and functional norms.

### Positivity and Strict Positivity of the Integral
Let $[a, b]$ be an interval with $a < b$. If a function $f: [a, b] \to \mathbb{R}$ is non-negative, satisfying $f(x) \ge 0$ for all $x \in [a, b]$, then for every marked partition $(P, \xi)$, the terms in the Riemann sum satisfy $f(\xi_i) \Delta x_i \ge 0$. Because a finite sum of non-negative real numbers is non-negative, it follows that:
$$
\begin{gather}
\sigma(f; P, \xi) \ge 0 \tag{17}
\end{gather}
$$
Taking the limit as the mesh fineness $\lambda(P) \to 0$, the non-strict inequality is preserved, guaranteeing that $\int_a^b f(x)\,dx \ge 0$.

However, an important analytical distinction arises regarding *strict* positivity. If a non-negative function $f(x) \ge 0$ is not identically zero, does its integral necessarily satisfy $\int_a^b f(x)\,dx > 0$? 

In general, the answer is negative: if $f(x)$ vanishes everywhere on $[a, b]$ except at a single isolated point $x_0$ where $f(x_0) = 1$, then $f$ possesses a single discontinuity, $f \in \mathcal{R}[a, b]$, yet $\int_a^b f(x)\,dx = 0$. However, if the hypothesis of continuity is imposed, strict positivity is restored.

If $f \in C[a, b]$, $f(x) \ge 0$, and there exists some $x_0 \in [a, b]$ where $f(x_0) = c > 0$, then by the permanence of sign property of continuous functions, there exists a neighborhood $[\alpha, \beta] \subset [a, b]$ with $\alpha < \beta$ on which $f(x) \ge c / 2 > 0$. By interval additivity and monotonicity:
$$
\begin{gather}
\int_a^b f(x)\,dx \ge \int_\alpha^\beta f(x)\,dx \ge \frac{c}{2} (\beta - \alpha) > 0 \tag{18}
\end{gather}
$$
This distinction between general integrable functions and continuous functions is critical across functional analysis.

### Monotonicity and Dominated Bounding
The linearity of the integral immediately extends positivity to general inequalities between two functions. Let $f, g \in \mathcal{R}[a, b]$ satisfy the pointwise dominance condition:
$$
\begin{gather}
f(x) \le g(x) \quad \text{for all } x \in [a, b] \tag{19}
\end{gather}
$$
Define the non-negative difference function $h(x) := g(x) - f(x) \ge 0$. By linearity, $h \in \mathcal{R}[a, b]$. Applying the positivity property to $h$ yields:
$$
\begin{gather}
\int_a^b \big( g(x) - f(x) \big)\,dx \ge 0 \implies \int_a^b g(x)\,dx - \int_a^b f(x)\,dx \ge 0 \tag{20}
\end{gather}
$$
which establishes the monotonicity of the integral:
$$
\begin{gather}
\int_a^b f(x)\,dx \le \int_a^b g(x)\,dx \tag{21}
\end{gather}
$$

A direct application of monotonicity provides the universal Darboux bounds for an integrable function. Because every integrable function $f$ is bounded, there exist finite bounds $m := \inf_{x \in [a, b]} f(x)$ and $M := \sup_{x \in [a, b]} f(x)$. The constant functions $m$ and $M$ satisfy $m \le f(x) \le M$ for all $x \in [a, b]$. Integrating this compound inequality yields:
$$
\begin{gather}
\int_a^b m\,dx \le \int_a^b f(x)\,dx \le \int_a^b M\,dx \tag{22}
\end{gather}
$$
Because the integral of a constant $k$ is $k(b - a)$, step 22 collapses to the universal bounding inequality:
$$
\begin{gather}
m(b - a) \le \int_a^b f(x)\,dx \le M(b - a) \tag{23}
\end{gather}
$$

### The Absolute Value Inequality and Norm Properties
Another fundamental consequence of order preservation is the integral triangle inequality. For any real number $u \in \mathbb{R}$, the absolute value satisfies $-|u| \le u \le |u|$. Applying this to an integrable function $f(x)$ gives:
$$
\begin{gather}
-|f(x)| \le f(x) \le |f(x)| \quad \text{for all } x \in [a, b] \tag{24}
\end{gather}
$$
Because the absolute value function $\phi(t) = |t|$ is continuous on $\mathbb{R}$, the Continuous Composition Integrability Theorem guarantees that $|f| \in \mathcal{R}[a, b]$. Integrating the compound inequality of step 24 yields:
$$
\begin{gather}
-\int_a^b |f(x)|\,dx \le \int_a^b f(x)\,dx \le \int_a^b |f(x)|\,dx \tag{25}
\end{gather}
$$
The double inequality of step 25 is equivalent to the absolute value inequality:
$$
\begin{gather}
\left| \int_a^b f(x)\,dx \right| \le \int_a^b |f(x)|\,dx \tag{26}
\end{gather}
$$

$$
\begin{gather}
\textbf{Theorem: Monotonicity and the Absolute Value Integral Inequality} \\[5mm]
\text{Let } f, g \in \mathcal{R}[a, b] \text{ with } a \le b. \\[2mm]
1. \text{ If } f(x) \ge 0 \text{ for all } x \in [a, b], \text{ then } \int_a^b f(x)\,dx \ge 0. \\[2mm]
2. \text{ If } f \in C[a, b], \; f(x) \ge 0 \text{ on } [a, b], \text{ and } \exists x_0 \in [a, b] \text{ such that } f(x_0) > 0, \text{ then } \int_a^b f(x)\,dx > 0. \\[2mm]
3. \text{ If } f(x) \le g(x) \text{ for all } x \in [a, b], \text{ then } \int_a^b f(x)\,dx \le \int_a^b g(x)\,dx. \\[2mm]
4. \text{ If } m \le f(x) \le M \text{ on } [a, b], \text{ then } m(b - a) \le \int_a^b f(x)\,dx \le M(b - a). \\[2mm]
5. \text{ The function } |f| \in \mathcal{R}[a, b], \text{ and the integral satisfies the absolute bound:} \\[3.5mm]
\left| \int_a^b f(x)\,dx \right| \le \int_a^b |f(x)|\,dx
\end{gather}
$$
(see [[Proof of Monotonicity and the Absolute Value Integral Inequality]])

>[!danger]+ Intuition: Destructive Interference and Geometric Length
>The inequality $|\int_a^b f| \le \int_a^b |f|$ represents the continuous limit of the classical triangle inequality for finite sums: $|\sum v_i| \le \sum |v_i|$. When a function oscillates between positive and negative values, integration aggregates signed quantities, causing positive and negative areas to cancel—a phenomenon identical to destructive wave interference in acoustics and electrodynamics. By contrast, integrating $|f|$ rectifies all negative contributions, accumulating the total absolute displacement regardless of direction. Consequently, the net displacement $|\int_a^b f|$ can never exceed the total distance traversed $\int_a^b |f|$.

### The Cauchy-Bunyakovsky-Schwarz Inequality
The combination of linearity, product integrability, and positivity endows the space of integrable functions with a natural inner product structure. For functions $f, g \in \mathcal{R}[a, b]$, define the pairing:
$$
\begin{gather}
\langle f, g \rangle := \int_a^b f(x)g(x)\,dx \tag{27}
\end{gather}
$$
The pairing of step 27 is symmetric ($\langle f, g \rangle = \langle g, f \rangle$) and bilinear:
$$
\begin{gather}
\langle \alpha f_1 + \beta f_2, g \rangle = \alpha \langle f_1, g \rangle + \beta \langle f_2, g \rangle \tag{28}
\end{gather}
$$
Furthermore, for any $f \in \mathcal{R}[a, b]$, the square $f(x)^2 \ge 0$, which implies:
$$
\begin{gather}
\langle f, f \rangle = \int_a^b f(x)^2\,dx \ge 0 \tag{29}
\end{gather}
$$
Thus, $\langle \cdot, \cdot \rangle$ defines a positive semi-definite bilinear form on $\mathcal{R}[a, b]$. 

The central geometric inequality governing any space endowed with a positive semi-definite inner product is the celebrated *Cauchy-Bunyakovsky-Schwarz (CBS) inequality*. In the context of real integration, this inequality was first derived by the Russian mathematician Viktor Bunyakovsky in 1859 (predating Hermann Schwarz's work by two decades).

The analytical derivation proceeds by considering an arbitrary real parameter $\lambda \in \mathbb{R}$. Form the linear combination $\lambda f + g \in \mathcal{R}[a, b]$. Its square is non-negative everywhere:
$$
\begin{gather}
\big( \lambda f(x) + g(x) \big)^2 \ge 0 \quad \text{for all } x \in [a, b] \tag{30}
\end{gather}
$$
Integrating the inequality of step 30 across $[a, b]$ and expanding via linearity yields:
$$
\begin{gather}
Q(\lambda) := \int_a^b \big( \lambda f(x) + g(x) \big)^2\,dx = \lambda^2 \int_a^b f(x)^2\,dx + 2\lambda \int_a^b f(x)g(x)\,dx + \int_a^b g(x)^2\,dx \ge 0 \tag{31}
\end{gather}
$$
The expression $Q(\lambda)$ in step 31 is a quadratic polynomial in $\lambda$:
$$
\begin{gather}
Q(\lambda) = A\lambda^2 + 2B\lambda + C \ge 0 \tag{32}
\end{gather}
$$
where:
$$
\begin{gather}
A := \int_a^b f(x)^2\,dx, \qquad B := \int_a^b f(x)g(x)\,dx, \qquad C := \int_a^b g(x)^2\,dx \tag{33}
\end{gather}
$$
If $A = 0$ and $f$ is continuous, then $f \equiv 0$, in which case $B = 0$ and the inequality reduces to $0 \le 0$, which holds with equality. If $A > 0$, the quadratic $Q(\lambda)$ is non-negative for all real $\lambda$ if and only if its discriminant is non-positive:
$$
\begin{gather}
\Delta = (2B)^2 - 4AC \le 0 \implies 4B^2 - 4AC \le 0 \implies B^2 \le AC \tag{34}
\end{gather}
$$
Substituting the explicit integrals from step 33 into step 34 yields the Cauchy-Bunyakovsky-Schwarz inequality: 
$$
\begin{gather}
\textbf{Theorem: Cauchy-Bunyakovsky-Schwarz Inequality for Integrals} \\[5mm]
\text{Let } f, g \in \mathcal{R}[a, b]. \text{ Then their product satisfies the inequality:} \\[3.5mm]
\left( \int_a^b f(x)g(x)\,dx \right)^2 \le \left( \int_a^b f(x)^2\,dx \right) \left( \int_a^b g(x)^2\,dx \right) \\[3.5mm]
\text{Furthermore, if } f, g \in C[a, b], \text{ equality holds if and only if } f \text{ and } g \text{ are linearly dependent} \\[2mm]
\text{on } [a, b], \text{ meaning there exist scalars } \alpha, \beta \in \mathbb{R}, \text{ not both zero, such that } \alpha f(x) + \beta g(x) \equiv 0.
\end{gather}
$$
(see [[Proof of the Cauchy-Bunyakovsky-Schwarz Inequality for Integrals]])

Taking the square root of both sides of the CBS inequality yields:
$$
\begin{gather}
\left| \int_a^b f(x)g(x)\,dx \right| \le \|f\|_{L^2} \|g\|_{L^2} \tag{35}
\end{gather}
$$
where $\|f\|_{L^2} := \left( \int_a^b f(x)^2\,dx \right)^{1/2}$ defines the standard $L^2$ norm.

>[!info]+ Remark: From Cauchy-Schwarz to $L^2$ Geometry
>The Cauchy-Bunyakovsky-Schwarz inequality guarantees that the angle $\theta$ between two non-zero functions in $C[a, b]$ can be defined rigorously by:
>$$ \cos \theta := \frac{\int_a^b f(x)g(x)\,dx}{\|f\|_{L^2} \|g\|_{L^2}} \in [-1, 1] $$
>Two functions are said to be *orthogonal* if $\int_a^b f(x)g(x)\,dx = 0$. This geometric formulation provides the bedrock for Fourier analysis, orthogonal polynomials (Legendre, Chebyshev, Hermite), and quantum mechanics, where physical observables correspond to self-adjoint operators on pre-Hilbert functional spaces.

---
# The Mean-Value Theorems for Integrals
The differential Mean-Value Theorem established in [[Chapter 1 - Differentiable Functions|Module 5]] connected the global increment of a differentiable function to its instantaneous local derivative at an intermediate point: $f(b) - f(a) = f'(\xi)(b - a)$. In an analogous fashion, the Mean-Value Theorems for integrals link the macroscopic aggregate value of a definite integral to an intermediate state of the integrand: 
```easy-tikz
title $\text{Geometric Interpretation of the First Mean-Value Theorem}$
xlabel $x$
ylabel $y$
show x from 0 to 10 and y from 0 to 6.5
axes on the edges
size 12 x 8
plot f(x) = 1.2 + 0.7*x + 0.02*x^2 - 0.015*x^3, from x = 1.0 to 9.0, in teal, very thick
draw a line from (1.5, 0) to (1.5, 3.5), in orange, thick
draw a line from (8.5, 0) to (8.5, 3.5), in red, thick
draw a line from (1.5, 3.1) to (8.5, 3.1), in green, very thick
draw a line from (4.45, 0) to (4.45, 3.1), in pink, dashed
mark (4.45, 3.1), in pink, large
write "$a$" at (1.5, -0.35) in orange, below
write "$b$" at (8.5, -0.35) in red, below
write "$\\xi$" at (4.45, -0.35) in pink, below
write "$y = f(x)$" at (3.9, 3.8) in teal, right
write "$y = f(\\xi) = \\mu$" at (6.15, 3.5) in green, right
write "$\\text{Area} = f(\\xi)(b - a)$" at (4.65, 1.6) in purple, center
write "$\\text{Deficit}$" at (2.5, 3.5) in orange, above
write "$\\text{Excess}$" at (9.25, 3.7) in red, below
```

### The First Mean-Value Theorem and Integral Averages
Let $f \in \mathcal{R}[a, b]$ with $a < b$, and let $m = \inf_{[a, b]} f$ and $M = \sup_{[a, b]} f$. Dividing the universal Darboux inequality $m(b - a) \le \int_a^b f(x)\,dx \le M(b - a)$ by the positive interval length $(b - a) > 0$ yields:
$$
\begin{gather}
m \le \frac{1}{b - a} \int_a^b f(x)\,dx \le M \tag{36}
\end{gather}
$$
The central quantity in step 36 represents the *integral average* (or arithmetic mean value) of the function $f$ over $[a, b]$:
$$
\begin{gather}
\mu := \frac{1}{b - a} \int_a^b f(x)\,dx \tag{37}
\end{gather}
$$
Step 36 demonstrates that the average $\mu$ always belongs to the range of bounds $[m, M]$.

If the integrand $f$ is continuous on $[a, b]$, the Intermediate Value Theorem (Bolzano-Cauchy theorem) guarantees that $f$ attains every value between its absolute minimum $m$ and absolute maximum $M$. Because $\mu \in [m, M]$, there must exist at least one point $\xi \in [a, b]$ such that $f(\xi) = \mu$: 
$$
\begin{gather}
\textbf{First Mean-Value Theorem for Integrals: } \\[5mm]
\text{Let } f \in \mathcal{R}[a, b] \text{ with } a < b, \text{ and let } m = \inf_{x \in [a, b]} f(x), \; M = \sup_{x \in [a, b]} f(x). \\[2mm]
1. \text{ Average Value Form: There exists a real number } \mu \in [m, M] \text{ such that:} \\[3.5mm]
\int_a^b f(x)\,dx = \mu (b - a) \\[3.5mm]
2. \text{ Continuous Form: If } f \in C[a, b], \text{ then there exists at least one intermediate node } \xi \in [a, b] \text{ such that:} \\[3.5mm]
\int_a^b f(x)\,dx = f(\xi)(b - a)
\end{gather}
$$
(see [[Proof of the First Mean-Value Theorem for Integrals]])

Geometrically, the First Mean-Value Theorem states that the area of the curvilinear trapezoid under $y = f(x)$ over $[a, b]$ is exactly equal to the area of a rectangle having the identical base $[a, b]$ and constant height $f(\xi)$. As illustrated in the accompanying figure, the area of the region where the curve exceeds the horizontal line $y = f(\xi)$ (the excess) precisely balances the area of the region where the curve falls below $y = f(\xi)$ (the deficit).

>[!danger]+ Intuition: The Leveling of Mass and Fluid Incompressibility
>Imagine an incompressible fluid contained in a rectangular tank whose bottom spans $[a, b]$. Suppose the surface of the fluid has been agitated into waves described by the profile $y = f(x)$. If the fluid is allowed to settle under gravity without loss of volume, the chaotic surface will flatten into a perfectly horizontal plane at height $\mu = f(\xi)$. The total volume of fluid is conserved: $\int_a^b f(x)\,dx = \mu (b - a)$. The First Mean-Value Theorem guarantees that for a continuous wave profile, the calm equilibrium level $\mu$ must coincide with the initial fluid height at some spatial coordinate $\xi$.

### The Generalized First Mean-Value Theorem with Weight Function
In many scientific and engineering contexts, physical quantities are distributed non-uniformly across space. For example, when calculating the center of mass of a rod with variable density, or computing the expected value of an asset return under a continuous probability density, the integrand appears as a product $f(x)g(x)$, where $g(x)$ serves as a non-negative weighting factor.

Suppose $f, g \in \mathcal{R}[a, b]$ with $a < b$, and assume that $g$ does not change sign on $[a, b]$—for instance, $g(x) \ge 0$ for all $x \in [a, b]$. Multiplying the Darboux bounds $m \le f(x) \le M$ by the non-negative quantity $g(x) \ge 0$ preserves the inequalities pointwise:
$$
\begin{gather}
m g(x) \le f(x)g(x) \le M g(x) \quad \text{for all } x \in [a, b] \tag{38}
\end{gather}
$$
Integrating the compound inequality of step 38 via monotonicity gives:
$$
\begin{gather}
m \int_a^b g(x)\,dx \le \int_a^b f(x)g(x)\,dx \le M \int_a^b g(x)\,dx \tag{39}
\end{gather}
$$
If $\int_a^b g(x)\,dx = 0$, then step 39 forces $\int_a^b f(x)g(x)\,dx = 0$, and the formula holds for any $\mu$. If $\int_a^b g(x)\,dx > 0$, dividing by this integral yields:
$$
\begin{gather}
m \le \mu := \frac{\int_a^b f(x)g(x)\,dx}{\int_a^b g(x)\,dx} \le M \tag{40}
\end{gather}
$$
If $f$ is continuous, the Intermediate Value Theorem again guarantees the existence of a witness point $\xi \in [a, b]$ such that $f(\xi) = \mu$: 
$$
\begin{gather}
\textbf{Generalized First Mean-Value Theorem for Integrals: } \\[5mm]
\text{Let } f, g \in \mathcal{R}[a, b] \text{ with } a < b. \text{ Let } m = \inf_{x \in [a, b]} f(x), \; M = \sup_{x \in [a, b]} f(x), \\[2mm]
\text{and assume that } g \text{ does not change sign on } [a, b] \text{ (that is, } g(x) \ge 0 \text{ or } g(x) \le 0 \text{ for all } x \in [a, b]\text{)}. \\[2mm]
1. \text{ Bounded Form: There exists a real number } \mu \in [m, M] \text{ such that:} \\[3.5mm]
\int_a^b f(x)g(x)\,dx = \mu \int_a^b g(x)\,dx \\[3.5mm]
2. \text{ Continuous Form: If } f \in C[a, b], \text{ then there exists at least one intermediate node } \xi \in [a, b] \text{ such that:} \\[3.5mm]
\int_a^b f(x)g(x)\,dx = f(\xi) \int_a^b g(x)\,dx
\end{gather}
$$
(see [[Proof of the Generalized First Mean-Value Theorem for Integrals]])

Setting the weight function $g(x) \equiv 1$ recovers the standard First Mean-Value Theorem as an immediate corollary.

>[!warning]+ Warning: Sign Invariance Requirement on the Weight
>The hypothesis that $g(x)$ does not change sign on $[a, b]$ is indispensable. If $g(x)$ alternates between positive and negative values, multiplying $m \le f(x) \le M$ by $g(x)$ reverses the inequality on regions where $g(x) < 0$, causing step 38 to collapse entirely. As demonstrated in the Pathological Gallery, failure of sign invariance can lead to catastrophic mathematical contradictions.

### The Second Mean-Value Theorem: Bonnet and Weierstrass Formulations
While the First Mean-Value Theorem requires the weight function $g(x)$ to maintain a constant sign, many analytical problems involve integrands where the weight oscillates rapidly—such as high-frequency Fourier integrals $\int_a^b f(x) \sin(\omega x)\,dx$. In such cases, the First Mean-Value Theorem is inapplicable. 

To handle oscillatory products, analysis relies on the *Second Mean-Value Theorem* (often associated with Pierre Ossian Bonnet, Karl Weierstrass, and Paul du Bois-Reymond). Rather than constraining the sign of $g(x)$, the Second Mean-Value Theorem transfers structural requirements to $f(x)$, demanding that $f$ be monotonic.

The conceptual engine behind the Second Mean-Value Theorem is the continuous analogue of Abel's summation by parts formula:
$$
\begin{gather}
\sum_{k=1}^n a_k b_k = A_n b_n - \sum_{k=1}^{n-1} A_k (b_{k+1} - b_k) \tag{41}
\end{gather}
$$
where $A_k = \sum_{j=1}^k a_j$. In the continuum, summation by parts transforms into integration by parts, allowing the monotonicity of $f$ to control the accumulation of the integral of $g$.

The Second Mean-Value Theorem exists in two classical formulations: Bonnet's form, which applies to non-negative monotonic functions, and the Weierstrass / du Bois-Reymond form, which applies to general monotonic functions: 
$$
\begin{gather}
\textbf{Second Mean-Value Theorem for Integrals: } \\[5mm]
\text{Let } g \in \mathcal{R}[a, b] \text{ with } a < b. \\[2mm]
1. \text{ Bonnet Form (Non-Negative Monotonic Decreasing):} \\[2mm]
\text{If } f: [a, b] \to \mathbb{R} \text{ is monotonic decreasing and non-negative } (f(x_1) \ge f(x_2) \ge 0 \text{ for } a \le x_1 < x_2 \le b), \\[2mm]
\text{then there exists at least one intermediate point } \xi \in [a, b] \text{ such that:} \\[3.5mm]
\int_a^b f(x)g(x)\,dx = f(a) \int_a^\xi g(x)\,dx \\[3.5mm]
\text{If } f \text{ is monotonic increasing and non-negative } (0 \le f(x_1) \le f(x_2) \text{ for } a \le x_1 < x_2 \le b), \\[2mm]
\text{then there exists at least one intermediate point } \xi \in [a, b] \text{ such that:} \\[3.5mm]
\int_a^b f(x)g(x)\,dx = f(b) \int_\xi^b g(x)\,dx \\[3.5mm]
2. \text{ Weierstrass / du Bois-Reymond Form (General Monotonic):} \\[2mm]
\text{If } f: [a, b] \to \mathbb{R} \text{ is monotonic on } [a, b] \text{ (not necessarily non-negative),} \\[2mm]
\text{then there exists at least one intermediate point } \xi \in [a, b] \text{ such that:} \\[3.5mm]
\int_a^b f(x)g(x)\,dx = f(a) \int_a^\xi g(x)\,dx + f(b) \int_\xi^b g(x)\,dx
\end{gather}
$$
(see [[Proof of the Second Mean-Value Theorem for Integrals]])

Notice that in Bonnet's decreasing formulation, the function $f(x)$ is pulled outside the integral evaluated strictly at the boundary point $a$, leaving only the integral of $g$ evaluated over a truncated subinterval $[a, \xi]$. This property makes the Second Mean-Value Theorem indispensable for bounding oscillatory integrals: if the primitive of $g$ is uniformly bounded, $|\int_a^u g(x)\,dx| \le K$ for all $u \in [a, b]$, then Bonnet's theorem immediately yields:
$$
\begin{gather}
\left| \int_a^b f(x)g(x)\,dx \right| = \left| f(a) \int_a^\xi g(x)\,dx \right| \le K f(a) \tag{42}
\end{gather}
$$
providing an asymptotic bound that is completely independent of the upper limit $b$. This bound is crucial in the study of improper integrals and the convergence of Fourier series, explored in [[Chapter 4 - Improper Integrals|Chapter 5]].

>[!info]+ Remark: Derivation of the Weierstrass Form from Bonnet's Theorem
>The general Weierstrass formulation follows directly from Bonnet's theorem via a vertical translation. If $f$ is monotonic decreasing on $[a, b]$, the shifted function $h(x) := f(x) - f(b)$ satisfies $h(x) \ge 0$ and is monotonic decreasing. Applying Bonnet's theorem to $h(x)g(x)$ yields:
>$$ \int_a^b \big( f(x) - f(b) \big) g(x)\,dx = \big( f(a) - f(b) \big) \int_a^\xi g(x)\,dx $$
>Expanding the left-hand side and rearranging:
>$$ \int_a^b f(x)g(x)\,dx = f(a) \int_a^\xi g(x)\,dx + f(b) \left( \int_a^b g(x)\,dx - \int_a^\xi g(x)\,dx \right) $$
>Applying interval additivity to the bracketed difference produces $\int_a^b g - \int_a^\xi g = \int_\xi^b g$, establishing the Weierstrass identity.

---
# Pathological Gallery: Counterexamples and Converse Singularities

### Converse Failure of Product Integrability
The theorem on product integrability establishes that $f, g \in \mathcal{R}[a, b] \implies fg \in \mathcal{R}[a, b]$. However, the converse implication:
$$
\begin{gather}
fg \in \mathcal{R}[a, b] \centernot\implies f \in \mathcal{R}[a, b] \quad \text{or} \quad g \in \mathcal{R}[a, b] \tag{43}
\end{gather}
$$
is completely false.

>[!example]- Example: Dirichlet-Type Phase Cancellation
>Consider the classic Dirichlet indicator function $\mathcal{D}: [0, 1] \to \mathbb{R}$ defined by $\mathcal{D}(x) = 1$ for $x \in \mathbb{Q}$ and $\mathcal{D}(x) = 0$ for $x \notin \mathbb{Q}$. As demonstrated in Chapter 1, $\mathcal{D} \notin \mathcal{R}[0, 1]$ because its oscillation is $\omega(\mathcal{D}; \Delta_i) = 1$ on every subinterval.
>
>Define two modified functions $f, g: [0, 1] \to \mathbb{R}$ by:
>$$ f(x) := 2\mathcal{D}(x) - 1 = \begin{cases} 1 & \text{if } x \in \mathbb{Q} \cap [0, 1] \\ -1 & \text{if } x \notin \mathbb{Q} \cap [0, 1] \end{cases} \tag{44} $$
>and set $g(x) := f(x)$. 
>
>For any partition $P$ of $[0, 1]$, every subinterval $\Delta_i$ contains both rational and irrational numbers. Thus:
>$$ m_i = \inf_{\Delta_i} f = -1, \qquad M_i = \sup_{\Delta_i} f = 1 \implies \omega(f; \Delta_i) = 2 \tag{45} $$
>The upper and lower Darboux sums satisfy $S(f; P) = 1(1) = 1$ and $s(f; P) = -1(1) = -1$. Because $S(f; P) - s(f; P) = 2 > 0$ for all partitions, neither $f$ nor $g$ is Riemann integrable:
>$$ f \notin \mathcal{R}[0, 1], \qquad g \notin \mathcal{R}[0, 1] \tag{46} $$
>However, computing their pointwise product yields:
>$$ (fg)(x) = f(x)^2 = (\pm 1)^2 = 1 \quad \text{for all } x \in [0, 1] \tag{47} $$
>The product function $fg \equiv 1$ is a constant function, which is continuous and immediately Riemann integrable as a constant function:
>$$ fg \in \mathcal{R}[0, 1], \qquad \int_0^1 (fg)(x)\,dx = 1 \tag{48} $$
>This counterexample proves that the product of two severely pathological, non-integrable functions can collapse into a smooth, constant integrable function.

### Converse Failure of Absolute Value Integrability
Theorem 5 established that if $f \in \mathcal{R}[a, b]$, then $|f| \in \mathcal{R}[a, b]$. However, the converse proposition:
$$
\begin{gather}
|f| \in \mathcal{R}[a, b] \centernot\implies f \in \mathcal{R}[a, b] \tag{49}
\end{gather}
$$
fails dramatically. The absolute value operation rectifies negative values, destroying sign fluctuations that may prevent the original function from possessing a Riemann limit.
>[!example]- Example: Rectification of Oscillatory Discontinuities
>Reconsider the modified Dirichlet function $f(x)$ defined in step 44 over $[0, 1]$:
>$$ f(x) = \begin{cases} 1 & \text{if } x \in \mathbb{Q} \cap [0, 1] \\ -1 & \text{if } x \notin \mathbb{Q} \cap [0, 1] \end{cases} \tag{50} $$
>As established in step 46, $f$ is nowhere continuous and fails the Darboux integrability criterion on every partition, so $f \notin \mathcal{R}[0, 1]$.
>
>However, taking the pointwise absolute value yields:
>$$ |f(x)| = | \pm 1 | = 1 \quad \text{for all } x \in [0, 1] \tag{51} $$
>The rectified function $|f|$ is everywhere constant on $[0, 1]$, hence $|f| \in C[0, 1] \subset \mathcal{R}[0, 1]$ with $\int_0^1 |f(x)|\,dx = 1$.
>
>Therefore, integrability of the absolute magnitude $|f|$ provides zero guarantee regarding the integrability of the signed function $f$.

### Converse Failure of Positivity
The positivity property guarantees that $f(x) \ge 0 \implies \int_a^b f(x)\,dx \ge 0$. The converse claim:
$$
\begin{gather}
\int_a^b f(x)\,dx \ge 0 \centernot\implies f(x) \ge 0 \quad \text{on } [a, b] \tag{52}
\end{gather}
$$
is elementary to refute, yet conceptually instructive.

Furthermore, even if the integral vanishes identically, $\int_a^b f(x)\,dx = 0$, for a non-negative function $f(x) \ge 0$, one cannot conclude that $f(x) \equiv 0$ without continuity:
>[!example]- Example: Measure-Zero Discontinuous Impulses
>Define $f: [0, 1] \to \mathbb{R}$ by:
>$$ f(x) := \begin{cases} 1 & \text{if } x = 1/2 \\ 0 & \text{if } x \in [0, 1] \setminus \{1/2\} \end{cases} \tag{53} $$
>By construction, $f(x) \ge 0$ for all $x \in [0, 1]$, and $f$ is not identically zero since $f(1/2) = 1 > 0$. However, $f$ has only a single point of discontinuity at $x = 1/2$. By the Theorem on Functions with Finitely Many Discontinuities from Chapter 1, $f \in \mathcal{R}[0, 1]$.
>
>For any $\varepsilon > 0$, choosing a partition with a narrow subinterval $[1/2 - \delta, 1/2 + \delta]$ enclosing $x = 1/2$ demonstrates that $S(f; P) \le 2\delta < \varepsilon$, proving:
>$$ \int_0^1 f(x)\,dx = 0 \tag{54} $$
>Thus, $\int_a^b f = 0$ does not imply $f \equiv 0$ unless $f$ is continuous.

### Singularities and Degeneracies of Mean-Value Nodes
The First Mean-Value Theorem guarantees that for $f \in C[a, b]$, there exists $\xi \in [a, b]$ such that $\int_a^b f(x)\,dx = f(\xi)(b - a)$. Two important caveats govern this result: the witness node $\xi$ is generally *not unique*, and if continuity is dropped, such a node $\xi$ may *fail to exist entirely*.

>[!example]- Example: Total Failure of the Mean-Value Node for Discontinuous Integrands
>Consider the Heaviside step function $H: [0, 1] \to \mathbb{R}$ defined by:
>$$ H(x) := \begin{cases} 0 & \text{if } 0 \le x < 1/2 \\ 1 & \text{if } 1/2 \le x \le 1 \end{cases} \tag{55} $$
>Because $H$ is monotonic and has only one jump discontinuity at $x = 1/2$, $H \in \mathcal{R}[0, 1]$.
>By interval additivity, the integral is:
>$$ \int_0^1 H(x)\,dx = \int_0^{1/2} 0\,dx + \int_{1/2}^1 1\,dx = 0 + 1 \times \left(1 - \frac{1}{2}\right) = \frac{1}{2} \tag{56} $$
>The integral average is:
>$$ \mu = \frac{1}{1 - 0} \int_0^1 H(x)\,dx = \frac{1}{2} \tag{57} $$
>While $\mu = 1/2 \in [m, M] = [0, 1]$ (satisfying Part 1 of Theorem 7), the function $H(x)$ takes only the values $0$ and $1$:
>$$ H([0, 1]) = \{0, 1\} \tag{58} $$
>There exists *no point* $\xi \in [0, 1]$ such that $H(\xi) = 1/2$. Part 2 of the First Mean-Value Theorem fails completely when continuity is violated.

### Breakdown of Weighted Mean-Value Theorems Under Sign Change
The Generalized First Mean-Value Theorem requires that the weight function $g(x)$ maintain a constant sign on $[a, b]$. If this condition is violated, the theorem collapses immediately.
