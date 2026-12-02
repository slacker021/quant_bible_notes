---
dg-publish: true
---
# The Space $\mathbb{R}^m$ and Euclidean Metric Geometry
The analytical apparatus developed across [[Chapter 1 - Basic Properties of Real Numbers|Module 2]] through [[Chapter 4 - Improper Integrals|Module 6]] governed scalar-valued functions of a single real variable $x \in \mathbb{R}$. However, physical, biological, engineering, and economic systems rarely depend on a single isolated parameter. The thermodynamic volume of an ideal gas depends jointly on mass, absolute temperature, and pressure; the mechanical state of an $N$-particle ensemble depends on $3N$ spatial coordinates and $3N$ momentum components; and the valuation of a multi-asset derivative depends simultaneously on a vector of underlying asset prices. Formalizing such multi-factor dependencies requires replacing the real line $\mathbb{R}$ with the finite-dimensional coordinate space $\mathbb{R}^m$, equipping it with a rigorous notion of distance, and classifying the geometric and topological subsets on which multivariate functions are defined.

### The Set $\mathbb{R}^m$ and the Euclidean Metric
Recall from [[Chapter 1 - Formal Vector Fields|Linear Analysis, Module 1]] that the $m$-fold Cartesian product of $\mathbb{R}$ consists of all ordered $m$-tuples of real numbers. Endowing this coordinate set with the standard Euclidean distance transforms it into a geometric space suitable for limit operations.

$$
\begin{gather}
\textbf{Definition: The Euclidean Coordinate Space } \mathbb{R}^m \textbf{ and Euclidean Distance} \\[5mm]
\text{For } m \in \mathbb{N}, \text{ let } \mathbb{R}^m := \{ x = (x^1, x^2, \dots, x^m) \mid x^i \in \mathbb{R} \text{ for } i \in \{1, \dots, m\} \} \\[2mm]
\text{denote the set of ordered } m\text{-tuples of real numbers, where } x \text{ is called a \textit{point} of } \mathbb{R}^m \\[2mm]
\text{and } x^i \text{ is called the } i\text{-th \textit{coordinate} of } x. \\[3.5mm]
\text{The \textit{Euclidean distance} between two points } x_1 = (x_1^1, \dots, x_1^m) \in \mathbb{R}^m \text{ and } x_2 = (x_2^1, \dots, x_2^m) \in \mathbb{R}^m \\[2mm]
\text{is the function } d: \mathbb{R}^m \times \mathbb{R}^m \to \mathbb{R} \text{ defined by:} \\[2mm]
d(x_1, x_2) := \sqrt{\sum_{i=1}^m (x_1^i - x_2^i)^2}.
\end{gather}
$$

>[!info]+ Remark: Coordinate Index Notation Convention
>Throughout Module 7, coordinates of a point $x \in \mathbb{R}^m$ are denoted by superscripts $(x^1, \dots, x^m)$, whereas indices enumerating distinct points or sequences are denoted by subscripts, as in $x_k = (x_k^1, \dots, x_k^m)$. This convention prevents notational collisions between coordinate projections and sequence terms. In [[Chapter 1 - Formal Vector Fields|Linear Analysis]], where sequences of vectors are less central, coordinates are written with subscripts $(x_1, \dots, x_m)$, and the Euclidean distance $d(x_1, x_2)$ coincides identically with the induced Euclidean norm $\|x_1 - x_2\|_2$ established in [[Chapter 1 - Inner Products and Norms|Linear Analysis, Module 6]].

>[!danger]+ Intuition: Pythagoras Across Arbitrary Dimensions
>In $\mathbb{R}^1$, the formula $d(x_1, x_2) = \sqrt{(x_1^1 - x_2^1)^2} = |x_1^1 - x_2^1|$ reduces to the absolute difference on the real line. In $\mathbb{R}^2$ and $\mathbb{R}^3$, $d(x_1, x_2)$ is the straight-line Pythagorean distance between two points. Extending the sum of squared coordinate differences to arbitrary $m \in \mathbb{N}$ preserves the essential geometric properties of straight-line separation even when visual intuition no longer applies directly.

To establish that $d$ behaves as a genuine distance function, the abstract axioms of a metric space are introduced.

$$
\begin{gather}
\textbf{Definition: Metric and Metric Space} \\[5mm]
\text{Let } X \text{ be a non-empty set. A function } d: X \times X \to \mathbb{R} \text{ is called a \textit{metric} (or \textit{distance}) on } X \\[2mm]
\text{if for all } x_1, x_2, x_3 \in X \text{ the following four axioms hold:} \\[2mm]
1.\;\; d(x_1, x_2) \ge 0 \quad (\text{non-negativity}); \\[2mm]
2.\;\; d(x_1, x_2) = 0 \iff x_1 = x_2 \quad (\text{identity of indiscernibles}); \\[2mm]
3.\;\; d(x_1, x_2) = d(x_2, x_1) \quad (\text{symmetry}); \\[2mm]
4.\;\; d(x_1, x_3) \le d(x_1, x_2) + d(x_2, x_3) \quad (\text{triangle inequality}). \\[3.5mm]
\text{The ordered pair } (X, d) \text{ is called a \textit{metric space}.}
\end{gather}
$$

The Euclidean distance satisfies all four metric axioms and controls—and is controlled by—the maximum coordinatewise deviation between points.

$$
\begin{gather}
\textbf{Proposition: Metric Axioms and Coordinate Equivalence of the Euclidean Distance} \\[5mm]
\text{The Euclidean distance } d: \mathbb{R}^m \times \mathbb{R}^m \to \mathbb{R} \text{ is a metric on } \mathbb{R}^m. \\[2mm]
\text{Moreover, for all } x_1, x_2 \in \mathbb{R}^m \text{ and every } i \in \{1, \dots, m\}, \text{ the following inequalities hold:} \\[2mm]
|x_1^i - x_2^i| \le d(x_1, x_2) \le \sqrt{m} \max_{1 \le j \le m} |x_1^j - x_2^j|.
\end{gather}
$$
(see [[Proof of the Metric Axioms and Coordinate Equivalence of the Euclidean Distance]])

The bilateral inequality of this proposition establishes a fundamental structural bridge: two points in $\mathbb{R}^m$ are close in the Euclidean metric if and only if every pair of corresponding coordinates is close in $\mathbb{R}$.

---
# Open, Closed, and Boundary Classification of Subsets
With a metric established on $\mathbb{R}^m$, neighborhoods of points and the fundamental topological classes of subsets can be constructed.

### Balls, Spheres, Open Sets, and Closed Sets

$$
\begin{gather}
\textbf{Definition: Open Ball } (\delta\text{-Neighborhood})\textbf{, Closed Ball, and Sphere in } \mathbb{R}^m \\[5mm]
\text{Let } a \in \mathbb{R}^m. \\[2mm]
1.\;\; \text{For } \delta > 0, \text{ the \textit{open ball}} \text{ (or } \delta\text{-\textit{neighborhood}}) \text{ of center } a \text{ and radius } \delta \text{ is:} \\[2mm]
B(a; \delta) := \{ x \in \mathbb{R}^m \mid d(a, x) < \delta \}. \\[3.5mm]
2.\;\; \text{For } r \ge 0, \text{ the \textit{closed ball} of center } a \text{ and radius } r \text{ is:} \\[2mm]
\overline{B}(a; r) := \{ x \in \mathbb{R}^m \mid d(a, x) \le r \}. \\[3.5mm]
3.\;\; \text{For } r \ge 0, \text{ the \textit{sphere} of center } a \text{ and radius } r \text{ is:} \\[2mm]
S(a; r) := \{ x \in \mathbb{R}^m \mid d(a, x) = r \}.
\end{gather}
$$

When $m = 1$, $B(a; \delta)$ is the open interval $(a - \delta, a + \delta)$, $\overline{B}(a; r)$ is the closed interval $[a - r, a + r]$, and $S(a; r)$ is the two-point set $\{a - r, a + r\}$ for $r > 0$. When $m = 2$, these objects are an open disk, a closed disk, and a circle; when $m = 3$, they are a solid open ball, a solid closed ball, and a two-dimensional spherical surface.

$$
\begin{gather}
\textbf{Definition: Open and Closed Subsets of } \mathbb{R}^m \\[5mm]
\text{Let } E \subseteq \mathbb{R}^m. \\[2mm]
1.\;\; \text{A set } G \subseteq \mathbb{R}^m \text{ is \textit{open} in } \mathbb{R}^m \text{ if for every } x \in G \text{ there exists } \delta > 0 \text{ such that } B(x; \delta) \subseteq G. \\[3.5mm]
2.\;\; \text{A set } F \subseteq \mathbb{R}^m \text{ is \textit{closed} in } \mathbb{R}^m \text{ if its complement } \mathbb{R}^m \setminus F \text{ is open in } \mathbb{R}^m.
\end{gather}
$$

>[!danger]+ Intuition: Breathing Room Versus Boundary Containment
>A set $G \subseteq \mathbb{R}^m$ is open if every point inside $G$ possesses positive "breathing room" in all directions simultaneously: one can step a small distance $\delta > 0$ along any trajectory from $x$ without exiting $G$. Conversely, a set $F$ is closed if every point outside $F$ can be surrounded by a small buffer ball completely disjoint from $F$, preventing points of $F$ from approaching an external point arbitrarily closely without containing it.

Both $\mathbb{R}^m$ and the empty set $\emptyset$ are simultaneously open and closed: $\mathbb{R}^m$ contains every ball around every point, and $\emptyset$ satisfies the openness condition vacuously because it contains no points. The elementary metric spheres and balls fall cleanly into these classes.

$$
\begin{gather}
\textbf{Proposition: Topological Classification of Euclidean Balls, Exteriors, and Spheres} \\[5mm]
\text{Let } a \in \mathbb{R}^m \text{ and } r > 0. \text{ Then:} \\[2mm]
1.\;\; \text{The open ball } B(a; r) \text{ and the exterior set } \{ x \in \mathbb{R}^m \mid d(a, x) > r \} \text{ are open in } \mathbb{R}^m. \\[2mm]
2.\;\; \text{The closed ball } \overline{B}(a; r) \text{ and the sphere } S(a; r) \text{ are closed in } \mathbb{R}^m. \text{ (For } r = 0, \; \overline{B}(a; 0) = S(a; 0) = \{a\} \text{ is also closed.)}
\end{gather}
$$
(see [[Proof of the Topological Classification of Euclidean Balls, Exteriors, and Spheres]])

Open and closed sets obey exact structural closure laws under set-theoretic unions and intersections, forming the axioms of the standard Euclidean topology on $\mathbb{R}^m$.

$$
\begin{gather}
\textbf{Proposition: Closure of Open and Closed Set Families under Unions and Intersections} \\[5mm]
1.\;\; \text{The union } \bigcup_{\alpha \in A} G_\alpha \text{ of any family } \{G_\alpha\}_{\alpha \in A} \text{ of open sets in } \mathbb{R}^m \text{ is open in } \mathbb{R}^m. \\[2mm]
2.\;\; \text{The intersection } \bigcap_{i=1}^n G_i \text{ of finitely many open sets in } \mathbb{R}^m \text{ is open in } \mathbb{R}^m. \\[2mm]
3.\;\; \text{The intersection } \bigcap_{\alpha \in A} F_\alpha \text{ of any family } \{F_\alpha\}_{\alpha \in A} \text{ of closed sets in } \mathbb{R}^m \text{ is closed in } \mathbb{R}^m. \\[2mm]
4.\;\; \text{The union } \bigcup_{i=1}^n F_i \text{ of finitely many closed sets in } \mathbb{R}^m \text{ is closed in } \mathbb{R}^m.
\end{gather}
$$
(see [[Proof of the Closure of Open and Closed Set Families under Unions and Intersections]])

>[!warning]+ Warning: Infinite Intersections of Open Sets and Infinite Unions of Closed Sets
>Finiteness in parts 2 and 4 is indispensable. In $\mathbb{R}^m$, the countable intersection of open balls $\bigcap_{k=1}^\infty B(a; 1/k) = \{a\}$ is a closed singleton, not an open set. Dually, the countable union of closed balls $\bigcup_{k=1}^\infty \overline{B}(a; 1 - 1/(k+1)) = B(a; 1)$ is an open ball, not a closed set.

### Neighborhoods, Point Classification, and Closure

$$
\begin{gather}
\textbf{Definition: Neighborhood, Interior, Exterior, and Boundary Points} \\[5mm]
\text{Let } a \in \mathbb{R}^m \text{ and } E \subseteq \mathbb{R}^m. \\[2mm]
1.\;\; \text{An open set } U \subseteq \mathbb{R}^m \text{ satisfying } a \in U \text{ is called a \textit{neighborhood} of } a \text{ in } \mathbb{R}^m. \\[2mm]
2.\;\; x \in \mathbb{R}^m \text{ is an \textit{interior point} of } E \text{ if there exists a neighborhood } U \text{ of } x \text{ such that } U \subseteq E. \\[2mm]
\text{The set of all interior points of } E \text{ is denoted } \operatorname{int}(E) \text{ (or } E^\circ\text{).} \\[2mm]
3.\;\; x \in \mathbb{R}^m \text{ is an \textit{exterior point} of } E \text{ if } x \text{ is an interior point of } \mathbb{R}^m \setminus E. \\[2mm]
4.\;\; x \in \mathbb{R}^m \text{ is a \textit{boundary point} of } E \text{ if } x \text{ is neither an interior point nor an exterior point of } E. \\[2mm]
\text{The set of all boundary points of } E \text{ is called the \textit{boundary} of } E \text{ and denoted } \partial E.
\end{gather}
$$

Equivalently, $x \in \partial E$ if and only if every neighborhood $U$ of $x$ satisfies both $U \cap E \neq \emptyset$ and $U \cap (\mathbb{R}^m \setminus E) \neq \emptyset$. For any $r > 0$, the sphere $S(a; r)$ is the boundary of both $B(a; r)$ and $\overline{B}(a; r)$, whereas the sphere itself has $\operatorname{int}(S(a; r)) = \emptyset$ and $\partial S(a; r) = S(a; r)$. Similarly, the punctured space $\mathbb{R}^m \setminus \{a\}$ has $a$ as a boundary point and possesses no exterior points.

##### Visualization of Point Classification in $\mathbb{R}^2$
```easy-tikz
title $\text{Open Ball Containment and Point Classification in } \mathbb{R}^2$
xlabel $x^1$
ylabel $x^2$
show x from -1 to 7 and y from -1 to 5.5
axes on the edges
size 12 x 8
plot 2.5 + 1.5*sin(x) from x = 0.5 to 5.5, in teal, thick
draw a circle at (2.8, 2.5) with radius 1.7, in teal, thick
draw a circle at (2.4, 2.5) with radius 0.55, in orange, thick
draw a point at (2.4, 2.5) with label $x \in \operatorname{int}(E)$, in orange
draw a circle at (4.5, 2.5) with radius 0.45, in green, dashed
draw a point at (4.5, 2.5) with label $b \in \partial E$, in green
draw a circle at (5.8, 4.2) with radius 0.45, in red, thick
draw a point at (5.8, 4.2) with label $y \in \operatorname{ext}(E)$, in red
```

$$
\begin{gather}
\textbf{Definition: Limit Point and Closure of a Subset of } \mathbb{R}^m \\[5mm]
\text{Let } E \subseteq \mathbb{R}^m. \\[2mm]
1.\;\; \text{A point } a \in \mathbb{R}^m \text{ is a \textit{limit point} (or \textit{accumulation point}) of } E \text{ if for every neighborhood } U(a) \\[2mm]
\text{of } a, \text{ the intersection } E \cap U(a) \text{ is an infinite set.} \\[3.5mm]
2.\;\; \text{The union of } E \text{ and the set } E' \text{ of all limit points of } E \text{ in } \mathbb{R}^m \text{ is called the \textit{closure} of } E \\[2mm]
\text{in } \mathbb{R}^m \text{ and is denoted } \overline{E} := E \cup E'.
\end{gather}
$$

Equivalently, $a$ is a limit point of $E$ if every deleted neighborhood $\mathring{U}(a) := U(a) \setminus \{a\}$ intersects $E$. The closure $\overline{B}(a; r)$ of the open ball $B(a; r)$ for $r > 0$ equals $B(a; r) \cup S(a; r)$, justifying its designation as the closed ball. Closedness admits an exact characterization in terms of limit points.

$$
\begin{gather}
\textbf{Proposition: Characterization of Closed Sets via Limit Points and Closure} \\[5mm]
\text{A subset } F \subseteq \mathbb{R}^m \text{ is closed in } \mathbb{R}^m \text{ if and only if } F = \overline{F} \text{ in } \mathbb{R}^m, \\[2mm]
\text{that is, if and only if } F \text{ contains all of its limit points.}
\end{gather}
$$
(see [[Proof of the Characterization of Closed Sets via Limit Points and Closure]])

The topological operators of closure, boundary, and set difference satisfy fundamental preservation properties.

$$
\begin{gather}
\textbf{Proposition: Closedness of Closure and Boundary and Relative Openness} \\[5mm]
\text{Let } E \subseteq \mathbb{R}^m, \text{ let } G \subseteq \mathbb{R}^m \text{ be open, and let } F \subseteq \mathbb{R}^m \text{ be closed.} \\[2mm]
1.\;\; \text{The closure } \overline{E} \text{ is closed in } \mathbb{R}^m. \\[2mm]
2.\;\; \text{The boundary } \partial E \text{ is closed in } \mathbb{R}^m. \\[2mm]
3.\;\; \text{The set difference } G \setminus F \text{ is open in } \mathbb{R}^m.
\end{gather}
$$
(see [[Proof of the Closedness of Closure and Boundary and Relative Openness]])

>[!example]- Example: Kinematic Workspace of a Planar Two-Link Robotic Arm
>**Problem:** Consider a planar two-link robotic manipulator anchored at the origin $(0, 0) \in \mathbb{R}^2$, with rigid link lengths $L_1 > L_2 > 0$ and unconstrained joint angles $\theta_1, \theta_2 \in [0, 2\pi)$. The reachable end-effector workspace is:
>$$
>\begin{gather}
>W := \left\{ x = (x^1, x^2) \in \mathbb{R}^2 \;\middle|\; L_1 - L_2 \le d(0, x) \le L_1 + L_2 \right\}. \tag{1}
>\end{gather}
>$$
>Determine $\operatorname{int}(W)$, $\partial W$, and the exterior of $W$, and verify whether $W$ is closed in $\mathbb{R}^2$.
>
>**Solution:**
>1. **Decomposition via Balls:** Let $r_1 := L_1 - L_2 > 0$ and $r_2 := L_1 + L_2 > r_1$. By the definition of open and closed balls, the workspace of step 1 is:
>$$
>\begin{gather}
>W = \overline{B}(0; r_2) \setminus B(0; r_1) = \overline{B}(0; r_2) \cap \left( \mathbb{R}^2 \setminus B(0; r_1) \right). \tag{2}
>\end{gather}
>$$
>2. **Closedness:** By the Topological Classification of Euclidean Balls, Exteriors, and Spheres, $\overline{B}(0; r_2)$ is closed and $B(0; r_1)$ is open, so $\mathbb{R}^2 \setminus B(0; r_1)$ is closed. By the Closure of Open and Closed Set Families under Unions and Intersections, the intersection of two closed sets in step 2 is closed in $\mathbb{R}^2$. Hence $W$ is closed and $\overline{W} = W$.
>3. **Interior and Exterior:** Let $A := B(0; r_2) \setminus \overline{B}(0; r_1) = \{ x \in \mathbb{R}^2 \mid r_1 < d(0, x) < r_2 \}$. By part 3 of the Closedness of Closure and Boundary and Relative Openness proposition, $A$ is open in $\mathbb{R}^2$ and $A \subseteq W$, so $A \subseteq \operatorname{int}(W)$. Conversely, if $x \in W$ satisfies $d(0, x) = r_2$, every ball $B(x; \delta)$ contains the radial point $(1 + \frac{\delta}{2 r_2}) x \notin W$; similarly, if $d(0, x) = r_1$, every ball $B(x; \delta)$ contains $(1 - \frac{\min(\delta, r_1)}{2 r_1}) x \notin W$. Thus $\operatorname{int}(W) = \{ x \in \mathbb{R}^2 \mid r_1 < d(0, x) < r_2 \}$ and $\partial W = S(0; r_1) \cup S(0; r_2)$. The exterior is the open set $B(0; r_1) \cup \{ x \in \mathbb{R}^2 \mid d(0, x) > r_2 \}$.

---
# Compactness in $\mathbb{R}^m$
In [[Chapter 3 - Basic Lemmas Connected with the Completeness of the Real Numbers|Module 2]] and [[Chapter 2 - Properties of Continuous Functions|Module 4]], closed bounded intervals $[a, b] \subset \mathbb{R}$ exhibited decisive structural properties via the Borel–Lebesgue and Bolzano–Weierstrass principles. Extending these properties to $\mathbb{R}^m$ isolates the class of *compact* subsets.

### Open Coverings, Blocks, and the Heine–Borel Theorem

$$
\begin{gather}
\textbf{Definition: Compact Subset of } \mathbb{R}^m \\[5mm]
\text{A subset } K \subseteq \mathbb{R}^m \text{ is \textit{compact} if from every covering } \{G_\alpha\}_{\alpha \in A} \text{ of } K \text{ by sets } G_\alpha \\[2mm]
\text{that are open in } \mathbb{R}^m \text{ (meaning } K \subseteq \bigcup_{\alpha \in A} G_\alpha\text{), one can extract a finite subcovering } \\[2mm]
G_{\alpha_1}, G_{\alpha_2}, \dots, G_{\alpha_k} \text{ such that } K \subseteq \bigcup_{j=1}^k G_{\alpha_j}.
\end{gather}
$$

>[!danger]+ Intuition: Finitary Localization from Infinite Covers
>Compactness guarantees that any infinitely fine open-set covering of a set $K$ contains redundancy: finitely many open patches already suffice to cover $K$ entirely. In $\mathbb{R}^1$, the Borel–Lebesgue principle established that every closed bounded interval $[a, b]$ possesses this finite-subcover property.

The natural $m$-dimensional generalization of a closed interval $[a, b]$ is a Cartesian product of closed intervals.

$$
\begin{gather}
\textbf{Definition: Closed } m\text{-Dimensional Interval (Block) in } \mathbb{R}^m \\[5mm]
\text{Given real numbers } a^i \le b^i \text{ for } i \in \{1, \dots, m\}, \text{ the set:} \\[2mm]
I := \left\{ x = (x^1, \dots, x^m) \in \mathbb{R}^m \;\middle|\; a^i \le x^i \le b^i, \quad i = 1, \dots, m \right\} \\[2mm]
\text{is called a \textit{closed } } m\text{-\textit{dimensional interval}} \text{ (or } m\text{-\textit{dimensional block} / \textit{parallelepiped}).}
\end{gather}
$$

$$
\begin{gather}
\textbf{Lemma: Compactness of a Closed } m\text{-Dimensional Interval} \\[5mm]
\text{Every closed } m\text{-dimensional interval } I \subset \mathbb{R}^m \text{ is compact in } \mathbb{R}^m.
\end{gather}
$$
(see [[Proof of the Compactness of a Closed m-Dimensional Interval]])

##### Dyadic Block Bisection in $\mathbb{R}^2$
```easy-tikz
title $\text{Dyadic Bisection of a Closed } 2\text{-Dimensional Block}$
xlabel $x^1$
ylabel $x^2$
show x from 0 to 5 and y from 0 to 5
axes on the edges
size 12 x 8
draw a rectangle from (0.5, 0.5) to (4.5, 4.5), in teal, very thick
draw a line from (2.5, 0.5) to (2.5, 4.5), in orange, dashed
draw a line from (0.5, 2.5) to (4.5, 2.5), in orange, dashed
draw a rectangle from (2.5, 2.5) to (4.5, 4.5), in green, thick
draw a line from (3.5, 2.5) to (3.5, 4.5), in red, dashed
draw a line from (2.5, 3.5) to (4.5, 3.5), in red, dashed
draw a circle at (3.25, 3.75) with radius 0.85, in purple, dashed
draw a point at (3.25, 3.75) with label $\xi \in B(\xi; \delta) \subset G$, in purple
```

Every compact subset of $\mathbb{R}^m$ is necessarily closed, and compactness passes downward to closed subsets.

$$
\begin{gather}
\textbf{Proposition: Closedness of Compact Sets and Compactness of Closed Subsets} \\[5mm]
\text{Let } K \subseteq \mathbb{R}^m \text{ be compact in } \mathbb{R}^m. \text{ Then:} \\[2mm]
1.\;\; K \text{ is closed in } \mathbb{R}^m; \\[2mm]
2.\;\; \text{If } F \subseteq K \text{ is closed in } \mathbb{R}^m, \text{ then } F \text{ is compact in } \mathbb{R}^m.
\end{gather}
$$
(see [[Proof of the Closedness of Compact Sets and Compactness of Closed Subsets]])

To formulate the metric boundedness condition, the diameter of a non-empty subset is defined.

$$
\begin{gather}
\textbf{Definition: Diameter and Boundedness of a Subset of } \mathbb{R}^m \\[5mm]
\text{Let } E \subseteq \mathbb{R}^m \text{ be a non-empty set.} \\[2mm]
1.\;\; \text{The \textit{diameter} of } E \text{ is the extended real quantity:} \\[2mm]
d(E) := \sup_{x_1, x_2 \in E} d(x_1, x_2) \in [0, +\infty]. \\[3.5mm]
2.\;\; E \text{ is \textit{bounded} in } \mathbb{R}^m \text{ if } d(E) < +\infty \text{ (equivalently, if } E \subseteq B(a; r) \text{ for some } a \in \mathbb{R}^m \text{ and } r > 0\text{).}
\end{gather}
$$

>[!info]+ Remark: Convention for the Empty Set
>For $E = \emptyset$, the set of pairs $(x_1, x_2) \in E \times E$ is empty; by convention, the empty set is bounded with diameter $d(\emptyset) := 0$.

$$
\begin{gather}
\textbf{Proposition: Boundedness of Compact Subsets of } \mathbb{R}^m \\[5mm]
\text{If } K \subseteq \mathbb{R}^m \text{ is compact in } \mathbb{R}^m, \text{ then } K \text{ is bounded in } \mathbb{R}^m.
\end{gather}
$$
(see [[Proof of the Boundedness of Compact Subsets of R^m]])

Combining the preceding lemma and propositions yields the central characterization of compactness in finite-dimensional Euclidean spaces.

$$
\begin{gather}
\textbf{Theorem: The Heine–Borel Characterization of Compactness in } \mathbb{R}^m \\[5mm]
\text{A subset } K \subseteq \mathbb{R}^m \text{ is compact in } \mathbb{R}^m \text{ if and only if } K \text{ is closed and bounded in } \mathbb{R}^m.
\end{gather}
$$
(see [[Proof of the Heine-Borel Characterization of Compactness in R^m]])

>[!warning]+ Warning: Failure of Heine–Borel in Infinite-Dimensional Metric Spaces
>The equivalence between compactness and being closed and bounded holds specifically in finite-dimensional Euclidean spaces $\mathbb{R}^m$ (and, more generally, finite-dimensional normed spaces). In infinite-dimensional metric or normed spaces, a closed and bounded set—such as the closed unit ball in the space of bounded sequences—need not be compact.

>[!example]- Example: Compactness and Diameter of a Phase-Space Energy Shell in Statistical Mechanics
>**Problem:** Consider a classical system of $N$ identical particles of mass $m_0 > 0$ confined to an isotropic harmonic potential in $\mathbb{R}^3$. Its microstate $(q, p) \in \mathbb{R}^{3N} \times \mathbb{R}^{3N} \cong \mathbb{R}^{6N}$ has total Hamiltonian energy:
>$$
>\begin{gather}
>H(q, p) = \frac{1}{2m_0} \sum_{j=1}^{3N} (p^j)^2 + \frac{k}{2} \sum_{j=1}^{3N} (q^j)^2, \qquad k > 0. \tag{3}
>\end{gather}
>$$
>For a fixed energy ceiling $E > 0$, define the accessible phase-space shell $K_E := \{ (q, p) \in \mathbb{R}^{6N} \mid H(q, p) \le E \}$. Prove that $K_E$ is compact in $\mathbb{R}^{6N}$ and compute its exact Euclidean diameter $d(K_E)$.
>
>**Solution:**
>1. **Closedness:** Let $z = (q, p) \in \mathbb{R}^{6N} \setminus K_E$, so $H(q, p) > E$. Define $\Delta := H(q, p) - E > 0$. If $z' = (q', p') \in \mathbb{R}^{6N}$ satisfies $d(z, z') < \delta$, then by the Coordinate Equivalence of the Euclidean Distance, $|q'^j - q^j| < \delta$ and $|p'^j - p^j| < \delta$ for all $j$. By the Cauchy–Schwarz inequality and triangle inequality on $\mathbb{R}^{3N}$, choosing $\delta > 0$ sufficiently small so that:
>$$
>\begin{gather}
>\frac{\delta}{2m_0} \bigl( 2\|p\|_2 + \sqrt{3N}\delta \bigr) + \frac{k\delta}{2} \bigl( 2\|q\|_2 + \sqrt{3N}\delta \bigr) < \Delta \tag{4}
>\end{gather}
>$$
>ensures $|H(q', p') - H(q, p)| < \Delta$, whence $H(q', p') > E$ and $B(z; \delta) \subseteq \mathbb{R}^{6N} \setminus K_E$. Thus $\mathbb{R}^{6N} \setminus K_E$ is open, so $K_E$ is closed in $\mathbb{R}^{6N}$.
>2. **Boundedness:** For any $(q, p) \in K_E$, step 3 implies:
>$$
>\begin{gather}
>\sum_{j=1}^{3N} (q^j)^2 \le \frac{2E}{k}, \qquad \sum_{j=1}^{3N} (p^j)^2 \le 2m_0 E. \tag{5}
>\end{gather}
>$$
>Therefore the Euclidean distance from the origin satisfies:
>$$
>\begin{gather}
>d(0, (q, p))^2 = \sum_{j=1}^{3N} (q^j)^2 + \sum_{j=1}^{3N} (p^j)^2 \le 2E \left( \frac{1}{k} + m_0 \right). \tag{6}
>\end{gather}
>$$
>By the triangle inequality, $d(z_1, z_2) \le d(z_1, 0) + d(0, z_2) \le 2\sqrt{2E\left(\frac{1}{k} + m_0\right)}$, so $K_E$ is bounded. By the Heine–Borel Characterization of Compactness in $\mathbb{R}^{6N}$, $K_E$ is compact.
>3. **Exact Diameter:** Set $c := \max\bigl(\frac{1}{k}, m_0\bigr)$. For any $(q, p) \in K_E$, step 3 gives:
>$$
>\begin{gather}
>d(0, (q, p))^2 = \sum_{j=1}^{3N} (q^j)^2 + \sum_{j=1}^{3N} (p^j)^2 \le 2 c \left( \frac{k}{2} \sum_{j=1}^{3N} (q^j)^2 + \frac{1}{2m_0} \sum_{j=1}^{3N} (p^j)^2 \right) = 2c H(q, p) \le 2cE. \tag{7}
>\end{gather}
>$$
>Hence $d(z_1, z_2) \le 2\sqrt{2cE}$. This upper bound is attained: if $c = m_0$, take $z_1 = (0, \sqrt{2m_0 E}\, e_1)$ and $z_2 = -z_1$ (both in $K_E$); if $c = 1/k$, take $z_1 = (\sqrt{2E/k}\, e_1, 0)$ and $z_2 = -z_1$. In both cases $d(z_1, z_2) = 2\sqrt{2cE}$, so $d(K_E) = 2\sqrt{2E \max(m_0, 1/k)}$.

>[!example]- Example: Chemical Reaction Composition Simplex $\Delta^{m-1}$
>**Problem:** In chemical thermodynamics, the molar fractions $x = (x^1, \dots, x^m) \in \mathbb{R}^m$ of an $m$-species reacting mixture ($m \ge 2$) occupy the standard $(m-1)$-simplex:
>$$
>\begin{gather}
>\Delta^{m-1} := \left\{ x \in \mathbb{R}^m \;\middle|\; x^i \ge 0 \text{ for all } i \in \{1, \dots, m\}, \quad \sum_{i=1}^m x^i = 1 \right\}. \tag{8}
>\end{gather}
>$$
>Prove that $\Delta^{m-1}$ is compact in $\mathbb{R}^m$, has empty interior in $\mathbb{R}^m$, and has exact diameter $d(\Delta^{m-1}) = \sqrt{2}$.
>
>**Solution:**
>1. **Closedness:** Define $F_0 := \{x \in \mathbb{R}^m \mid \sum_{i=1}^m x^i = 1\}$ and $F_i := \{x \in \mathbb{R}^m \mid x^i \ge 0\}$ for $i \in \{1, \dots, m\}$. If $y \notin F_0$, let $\eta := |\sum_{i=1}^m y^i - 1| > 0$. For $x \in B(y; \frac{\eta}{m})$, the Coordinate Equivalence inequality gives $|x^i - y^i| < \frac{\eta}{m}$, so $|\sum_{i=1}^m x^i - \sum_{i=1}^m y^i| < \eta$ and $x \notin F_0$; hence $F_0$ is closed. Similarly, if $y \notin F_i$, then $y^i < 0$ and $B(y; |y^i|) \subseteq \mathbb{R}^m \setminus F_i$, so each $F_i$ is closed. Thus $\Delta^{m-1} = F_0 \cap \bigcap_{i=1}^m F_i$ is closed.
>2. **Boundedness and Compactness:** For any $x \in \Delta^{m-1}$, each coordinate satisfies $0 \le x^i \le 1$, so $\Delta^{m-1}$ lies in the closed $m$-dimensional block $[0, 1]^m$. Hence $d(\Delta^{m-1}) \le \sqrt{m} < \infty$, and by the Heine–Borel theorem, $\Delta^{m-1}$ is compact.
>3. **Empty Interior:** For any $x \in \Delta^{m-1}$ and any $\delta > 0$, the perturbed point $x + \frac{\delta}{2}(1, 0, \dots, 0)$ lies in $B(x; \delta)$ but has coordinate sum $1 + \frac{\delta}{2} \neq 1$, so it is not in $\Delta^{m-1}$. Therefore $\operatorname{int}(\Delta^{m-1}) = \emptyset$.
>4. **Exact Diameter:** For any $x, y \in \Delta^{m-1}$, since $x^i, y^i \in [0, 1]$, $(x^i - y^i)^2 \le |x^i - y^i| \cdot 1$ is insufficient; instead use $(x^i - y^i)^2 = (x^i)^2 + (y^i)^2 - 2x^i y^i \le (x^i)^2 + (y^i)^2 \le x^i + y^i$ because $x^i, y^i \ge 0$ and $(x^i)^2 \le x^i$. Summing over $i = 1, \dots, m$ yields:
>$$
>\begin{gather}
>d(x, y)^2 = \sum_{i=1}^m (x^i - y^i)^2 \le \sum_{i=1}^m x^i + \sum_{i=1}^m y^i = 1 + 1 = 2. \tag{9}
>\end{gather}
>$$
>Thus $d(x, y) \le \sqrt{2}$. Evaluating at the pure-species vertices $e_1 = (1, 0, \dots, 0)$ and $e_2 = (0, 1, 0, \dots, 0)$ gives $d(e_1, e_2) = \sqrt{1^2 + (-1)^2} = \sqrt{2}$. Hence $d(\Delta^{m-1}) = \sqrt{2}$.

>[!example]- Example: Feasible Portfolio Allocation Sets With and Without Short-Selling Constraints
>**Problem:** In single-period portfolio theory with $m \ge 2$ risky assets, compare the long-only simplex $\mathcal{W}_{\ge 0} := \{ w \in \mathbb{R}^m \mid w^i \ge 0,\; \sum_{i=1}^m w^i = 1 \}$ against the unconstrained budget hyperplane $\mathcal{W}_{\mathrm{unc}} := \{ w \in \mathbb{R}^m \mid \sum_{i=1}^m w^i = 1 \}$. Prove that $\mathcal{W}_{\ge 0}$ is compact whereas $\mathcal{W}_{\mathrm{unc}}$ is closed but non-compact, and exhibit an explicit open covering of $\mathcal{W}_{\mathrm{unc}}$ with no finite subcovering.
>
>**Solution:**
>1. **Compactness of $\mathcal{W}_{\ge 0}$:** Identical to the simplex analysis of step 8, $\mathcal{W}_{\ge 0}$ is closed and contained in $[0, 1]^m$, hence bounded. By the Heine–Borel theorem, $\mathcal{W}_{\ge 0}$ is compact.
>2. **Closedness and Non-Compactness of $\mathcal{W}_{\mathrm{unc}}$:** As verified for $F_0$ above, $\mathcal{W}_{\mathrm{unc}}$ is closed in $\mathbb{R}^m$. However, for every $k \in \mathbb{N}$, the leveraged portfolio $w_k := (k, 1 - k, 0, \dots, 0)$ belongs to $\mathcal{W}_{\mathrm{unc}}$ and satisfies $d(0, w_k) = \sqrt{k^2 + (1 - k)^2} \ge k$. Thus $\mathcal{W}_{\mathrm{unc}}$ is unbounded, and by the Boundedness of Compact Subsets of $\mathbb{R}^m$, $\mathcal{W}_{\mathrm{unc}}$ is not compact.
>3. **Explicit Open Cover Without Finite Subcover:** Consider the countable open cover $\{ B(0; n) \}_{n=1}^\infty$ of $\mathbb{R}^m$, which covers $\mathcal{W}_{\mathrm{unc}}$. For any finite subcollection $B(0; n_1), \dots, B(0; n_r)$, let $N := \max(n_1, \dots, n_r)$. The portfolio $w_{N+1} = (N + 1, -N, 0, \dots, 0) \in \mathcal{W}_{\mathrm{unc}}$ satisfies $d(0, w_{N+1}) > N + 1 > N$, so $w_{N+1} \notin \bigcup_{j=1}^r B(0; n_j)$.

### Nested Compact Sets, Sequential Compactness, and Set Separation
In direct analogy with [[Chapter 3 - Basic Lemmas Connected with the Completeness of the Real Numbers|Module 2]], open-cover compactness in $\mathbb{R}^m$ implies both the nested-intersection property and sequential compactness.

$$
\begin{gather}
\textbf{Theorem: Cantor's Nested Compact Sets Theorem} \\[5mm]
\text{Let } \{K_n\}_{n=1}^\infty \text{ be a sequence of non-empty compact subsets of } \mathbb{R}^m \text{ such that } K_1 \supseteq K_2 \supseteq \dots \supseteq K_n \supseteq \dots \\[2mm]
\text{Then the intersection } \bigcap_{n=1}^\infty K_n \text{ is non-empty.} \\[2mm]
\text{Moreover, if } \lim_{n \to \infty} d(K_n) = 0, \text{ then } \bigcap_{n=1}^\infty K_n \text{ consists of a single point.}
\end{gather}
$$
(see [[Proof of Cantor's Nested Compact Sets Theorem]])

$$
\begin{gather}
\textbf{Theorem: The Bolzano–Weierstrass Theorem in } \mathbb{R}^m \\[5mm]
\text{Every bounded sequence } \{x_k\}_{k=1}^\infty \text{ in } \mathbb{R}^m \text{ contains a convergent subsequence } \{x_{k_j}\}_{j=1}^\infty. \\[2mm]
\text{Consequently, a subset } K \subseteq \mathbb{R}^m \text{ is compact if and only if every sequence in } K \\[2mm]
\text{contains a subsequence converging to a point in } K.
\end{gather}
$$
(see [[Proof of the Bolzano-Weierstrass Theorem in R^m]])

Finally, measuring the separation between two subsets of $\mathbb{R}^m$ reveals a sharp topological distinction between closed sets and compact sets.

$$
\begin{gather}
\textbf{Definition: Distance Between Subsets of } \mathbb{R}^m \\[5mm]
\text{For two non-empty subsets } E_1, E_2 \subseteq \mathbb{R}^m, \text{ the \textit{distance} between } E_1 \text{ and } E_2 \text{ is defined by:} \\[2mm]
d(E_1, E_2) := \inf_{x_1 \in E_1, \; x_2 \in E_2} d(x_1, x_2).
\end{gather}
$$

>[!warning]+ Warning: Disjoint Closed Sets Can Have Zero Distance
>Unlike points, two disjoint closed subsets $E_1, E_2 \subset \mathbb{R}^m$ need not have strictly positive distance. In $\mathbb{R}^2$, let $E_1 := \{(x^1, x^2) \in \mathbb{R}^2 \mid x^2 \le 0\}$ and $E_2 := \{(x^1, x^2) \in \mathbb{R}^2 \mid x^2 \ge \frac{1}{1 + (x^1)^2}\}$. Both $E_1$ and $E_2$ are closed and $E_1 \cap E_2 = \emptyset$, yet choosing $x_k = (k, 0) \in E_1$ and $y_k = (k, \frac{1}{1+k^2}) \in E_2$ gives $d(x_k, y_k) = \frac{1}{1+k^2} \to 0$ as $k \to \infty$, forcing $d(E_1, E_2) = 0$.

If at least one of the two disjoint closed sets is compact, asymptotic escape to infinity is ruled out and positive separation is guaranteed.

$$
\begin{gather}
\textbf{Proposition: Positive Separation Between Disjoint Compact and Closed Sets} \\[5mm]
\text{Let } K \subseteq \mathbb{R}^m \text{ be non-empty and compact, and let } F \subseteq \mathbb{R}^m \text{ be non-empty and closed.} \\[2mm]
\text{If } K \cap F = \emptyset, \text{ then } d(K, F) > 0.
\end{gather}
$$
(see [[Proof of the Positive Separation Between Disjoint Compact and Closed Sets]])

##### Disjoint Closed Sets ($d = 0$) Versus Compact–Closed Separation ($d > 0$)
```easy-tikz
title $\text{Asymptotic Zero Separation vs. Compact–Closed Positive Separation in } \mathbb{R}^2$
xlabel $x^1$
ylabel $x^2$
show x from -1 to 8 and y from -0.5 to 3.5
axes on the edges
size 12 x 8
plot 0 from x = -0.8 to 4.2, in teal, very thick
plot 1/(1 + x^2) + 0.02 from x = -0.8 to 4.2, in orange, very thick
draw a line from (3.5, 0) to (3.5, 0.095), in red, dashed
draw a point at (2.0, 0) with label $E_1$, in teal
draw a point at (2.0, 0.22) with label $E_2 \; (d = 0)$, in orange
draw a circle at (6.2, 2.1) with radius 0.7, in green, thick
draw a point at (6.2, 2.1) with label $K$, in green
draw a line from (4.8, 0.8) to (7.6, 0.8), in purple, very thick
draw a point at (7.3, 0.8) with label $F$, in purple
draw a line from (6.2, 1.4) to (6.2, 0.8), in red, thick
draw a point at (6.2, 1.1) with label $d(K,F) > 0$, in red
```

>[!example]- Example: Geometric Clearance in Molecular Biophysics Docking
>**Problem:** In rigid-body molecular docking in $\mathbb{R}^3$, a ligand molecule occupies a non-empty compact region $K \subset \mathbb{R}^3$, while a planar lipid bilayer membrane occupies the closed half-space $F := \{ x \in \mathbb{R}^3 \mid x^3 \le 0 \}$. Suppose $K \cap F = \emptyset$.
>1. Prove that there exists a point $x_* \in K$ minimizing the clearance to the membrane $F$, and that $d(K, F) > 0$.
>2. Contrast this with a non-compact excluded-volume barrier $E := \{ (x^1, x^2, x^3) \in \mathbb{R}^3 \mid x^3 \ge e^{-((x^1)^2 + (x^2)^2)} \}$: show that $E \cap F = \emptyset$ and $E$ is closed, yet $d(E, F) = 0$.
>
>**Solution:**
>1. **Compact Ligand Clearance:** Because $K$ is non-empty and compact, $F$ is non-empty and closed, and $K \cap F = \emptyset$, the Positive Separation Between Disjoint Compact and Closed Sets proposition directly guarantees $d(K, F) > 0$. Explicitly, for every $x = (x^1, x^2, x^3) \in K$, $x \notin F$ implies $x^3 > 0$, and the distance from $x$ to $F$ is $\inf_{y \in F} d(x, y) = x^3$ (attained at $(x^1, x^2, 0) \in F$). Choosing a minimizing sequence $\{x_k\}_{k=1}^\infty \subset K$ with $x_k^3 \to \inf_{x \in K} x^3 = d(K, F)$, the Bolzano–Weierstrass Theorem in $\mathbb{R}^3$ yields a subsequence $x_{k_j} \to x_* \in K$ (since $K$ is closed). Coordinatewise convergence gives $x_*^3 = d(K, F)$, and $x_* \in K \implies x_*^3 > 0$.
>2. **Non-Compact Barrier:** For every $x \in E$, $x^3 \ge e^{-((x^1)^2 + (x^2)^2)} > 0$, so $E \cap F = \emptyset$. If a sequence $\{y_k\}_{k=1}^\infty \subset E$ converges to $y = (y^1, y^2, y^3) \in \mathbb{R}^3$, continuity of the univariate exponential function gives $y^3 = \lim_{k \to \infty} y_k^3 \ge \lim_{k \to \infty} e^{-((y_k^1)^2 + (y_k^2)^2)} = e^{-((y^1)^2 + (y^2)^2)}$, so $y \in E$ and $E$ is closed. Taking $u_k = (k, 0, e^{-k^2}) \in E$ and $v_k = (k, 0, 0) \in F$ gives $0 \le d(E, F) \le d(u_k, v_k) = e^{-k^2} \to 0$ as $k \to \infty$, whence $d(E, F) = 0$.
