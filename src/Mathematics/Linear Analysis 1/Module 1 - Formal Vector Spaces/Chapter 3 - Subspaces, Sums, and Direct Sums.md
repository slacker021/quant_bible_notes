---
dg-publish: true
---
# Subspaces, Sums, and Direct Sums
The [[Chapter 2 - Axiomatic Vector Spaces and Elementary Properties|six axioms of Linear Algebra]] govern vast ambient arenas such as $\mathbb{F}^n$, $\mathbb{F}^\infty$, and $\mathbb{R}^{\mathbb{R}}$. Yet physical, analytical, and engineering systems rarely occupy the entirety of an unconstrained ambient space. Conservation laws, boundary conditions, differential equations, and symmetry constraints restrict admissible states to distinguished subsets inside a larger vector space. Whenever such a constrained subset retains closure under vector addition and scalar multiplication, it becomes a *subspace*—a self-contained vector space inheriting all algebraic laws from its ambient parent without requiring re-verification of commutativity, associativity, or distributivity.

Understanding how subspaces interact turns static constraints into constructive architecture. Because set-theoretic unions generally destroy additive closure, linear analysis combines subspaces through *subspace addition*, and isolates non-redundant decompositions through *direct sums*, wherein every composite state separates uniquely into independent structural components.

---
# Subspaces and Closure Criteria

### Subsets Inheriting Vector Space Structure
Rather than constructing a new vector space from scratch for every constrained family of tuples, sequences, or functions, linear analysis identifies when a subset $U$ of an existing vector space $V$ over $\mathbb{F}$ forms a vector space in its own right under the inherited operations:
$$
\begin{gather}
\textbf{Definition: Subspace of a Vector Space} \\[5mm]
\text{Let } V \text{ be a vector space over } \mathbb{F}. \text{ A subset } U \subseteq V \text{ is called a \textit{subspace} of } V \\[2mm]
\text{(also termed a \textit{linear subspace} of } V\text{) if } U \text{ is also a vector space over } \mathbb{F} \text{ with} \\[2mm]
\text{the same additive identity, addition, and scalar multiplication as } V.
\end{gather}
$$
Two extreme subsets are subspaces of every vector space $V$ over $\mathbb{F}$: the trivial singleton $\{0_V\}$, which forms the smallest subspace of $V$, and the entire space $V$, which forms the largest subspace of $V$. By contrast, the empty set $\emptyset$ is never a subspace of $V$, because every vector space must possess an additive identity and therefore contain at least one element.

>[!danger]+ Intuition: Constrained Degrees of Freedom inside an Ambient Space
>An ambient vector space $V$ resembles the unrestricted three-dimensional cabin of an industrial testing chamber, while a subspace $U \subseteq V$ acts like a flat laser-guided track mounted through the origin of that chamber. Any displacement confined to the track can be reversed, doubled, halved, or combined with another displacement along the same track without ever leaving the track. By contrast, a rail shifted away from the origin fails to qualify as a subspace: scaling a point on a shifted rail moves it onto a different parallel line, ejecting the state from the constrained set.

Verifying directly from the definition of a subspace of a vector space that a subset $U \subseteq V$ satisfies all six vector space axioms would be tedious. Because commutativity, associativity, multiplicative identity, and both distributive laws hold universally for all elements of $V$, those algebraic laws are inherited automatically by any subset $U \subseteq V$. Testing whether $U$ is a subspace therefore collapses to checking just three conditions:
$$
\begin{align}
& \textbf{Theorem: Subspace Criterion} \\[5mm]
& \quad \text{Let } V \text{ be a vector space over } \mathbb{F}. \text{ A subset } U \subseteq V \text{ is a subspace of } V \text{ if and only if } U \\[2mm]
& \quad \text{satisfies the following three conditions:} \\[3.5mm]
& \qquad \text{1. Additive Identity: } 0_V \in U \\[2mm]
& \qquad \text{2. Closure under Addition: } u, w \in U \implies u + w \in U \\[2mm]
& \qquad \text{3. Closure under Scalar Multiplication: } a \in \mathbb{F} \text{ and } u \in U \implies au \in U
\end{align}
$$
(see [[Proof of the Subspace Criterion]])

>[!info]- Remark: Equivalent Criteria and Standard Examples across Coordinate and Function Spaces
>The Subspace Criterion admits two useful reformulations and unifies fundamental classes of sets across algebra and real analysis:
>1. **Nonemptiness in Place of Zero Membership:** The additive identity condition $0_V \in U$ may be replaced by the requirement $U \neq \emptyset$, because choosing any $u \in U$ and multiplying by $0_{\mathbb{F}}$ forces $0_{\mathbb{F}} u = 0_V \in U$ via [[Proof of Elementary Arithmetic Properties of Vector Spaces|elementary arithmetic properties of vector spaces]]. In practice, checking whether $0_V \in U$ remains the quickest way both to confirm $U \neq \emptyset$ and to eliminate non-subspaces immediately.
>2. **Single-Step Linear-Combination Test:** A subset $U \subseteq V$ is a subspace of $V$ if and only if $U \neq \emptyset$ and $au + w \in U$ for all scalars $a \in \mathbb{F}$ and all vectors $u, w \in U$. Setting $a = 1$ recovers closure under addition; setting $a = 0_{\mathbb{F}}$ and $w = 0_V$ after obtaining $0_V = u + (-1)u \in U$ recovers closure under scalar multiplication.
>3. **Canonical Subspaces of Coordinate, Function, and Sequence Spaces:** Applying the Subspace Criterion reveals the linear architecture underlying coordinate constraints and classical calculus:
>   - *Linear Coordinate Hyperplanes:* For $b \in \mathbb{F}$, the set $\{(x_1, x_2, x_3, x_4) \in \mathbb{F}^4 : x_3 = 5x_4 + b\}$ is a subspace of $\mathbb{F}^4$ if and only if $b = 0$.
>   - *Continuous Functions:* The set $C([0, 1])$ of continuous real-valued functions on $[0, 1]$ is a subspace of $\mathbb{R}^{[0, 1]}$ by [[Proof of Preservation of Continuity under Algebraic Field Operations|preservation of continuity under algebraic field operations]].
>   - *Differentiable Functions and Derivative Constraints:* The set of differentiable real-valued functions on $\mathbb{R}$ is a subspace of $\mathbb{R}^{\mathbb{R}}$ by [[Proof of The Linearity of Differentiation|the linearity of differentiation]]. Likewise, for $b \in \mathbb{R}$, the set of differentiable functions $f : (0, 3) \to \mathbb{R}$ satisfying $f'(2) = b$ is a subspace of $\mathbb{R}^{(0, 3)}$ if and only if $b = 0$.
>   - *Integral Constraints:* For $b \in \mathbb{R}$, the set of continuous functions $f \in C([0, 1])$ satisfying $\int_0^1 f = b$ is a subspace of $\mathbb{R}^{[0, 1]}$ if and only if $b = 0$, by [[Proof of the Linearity of the Riemann Integral|the linearity of the Riemann integral]].
>   - *Null Sequences:* The set of all complex sequences $(z_1, z_2, \dots) \in \mathbb{C}^\infty$ converging to $0$ is a subspace of $\mathbb{C}^\infty$ by [[Proof of Arithmetic Operations Involving Limits|arithmetic operations involving limits]].
>4. **Geometric Classification in $\mathbb{R}^2$ and $\mathbb{R}^3$:** The subspaces of $\mathbb{R}^2$ are precisely $\{0_{\mathbb{R}^2}\}$, all lines in $\mathbb{R}^2$ passing through the origin, and $\mathbb{R}^2$ itself. Similarly, the subspaces of $\mathbb{R}^3$ are precisely $\{0_{\mathbb{R}^3}\}$, all lines in $\mathbb{R}^3$ passing through the origin, all planes in $\mathbb{R}^3$ passing through the origin, and $\mathbb{R}^3$ itself. Verifying that each listed object satisfies the Subspace Criterion is immediate; proving rigorously that no other subspaces exist in $\mathbb{R}^2$ or $\mathbb{R}^3$ requires the concepts of span and dimension developed in subsequent modules.

```easy-tikz
title $\text{Subspaces versus Non-Subspaces in } \mathbb{R}^2$
xlabel $x_1$
ylabel $x_2$
show x from -3.5 to 4.5 and y from -2.6 to 3.4
axes in the middle
equal scale
size 12 x 8
draw a line from (-3.2, -1.6) to (4.2, 2.1) in teal, very thick
draw a line from (-2.6, 2.08) to (2.8, -2.24) in green, thick
draw a line from (-1.8, -2.4) to (4.2, 0.6) in orange, very thick
draw an arrow from (0.0, 0.0) to (2.0, 1.0) in teal, thick
draw an arrow from (0.0, 0.0) to (-1.5, 1.2) in green, thick
draw a segment from (2.0, 1.0) to (0.5, 2.2), in gray, dashed
draw a segment from (-1.5, 1.2) to (0.5, 2.2), in gray, dashed
draw an arrow from (0.0, 0.0) to (0.5, 2.2) in red, very thick
mark (0.0, 0.0), in black, small
mark (2.0, 1.0), in teal, large
mark (-1.5, 1.2), in green, large
mark (0.5, 2.2), in red, large
write "$U_1$" at (3.6, 1.95) in teal, above
write "$U_2$" at (-2.45, 2.4) in green, left
write "$u$" at (2.05, 0.85) in teal, below
write "$w$" at (-1.6, 1.05) in green, left
write "$u + w \\notin U_1 \\cup U_2$" at (1.25, 2.2) in red
write "$A \\; (0 \\notin A)$" at (3.05, -0.25) in orange, below
```

>[!warning]+ Warning: Independence of Subspace Conditions and Scalar-Field Dependence
>Every hypothesis in the Subspace Criterion is genuinely indispensable, and membership in a subspace depends critically on the ambient scalar field $\mathbb{F}$:
>1. **Scalar-Field Dependence ($\mathbb{R}^2$ inside $\mathbb{C}^2$):** Although $\mathbb{R}^2$ is a real vector space and a subset of $\mathbb{C}^2$, $\mathbb{R}^2$ is *not* a subspace of the complex vector space $\mathbb{C}^2$. Multiplying $(1, 0) \in \mathbb{R}^2$ by the complex scalar $i \in \mathbb{C}$ produces $i(1, 0) = (i, 0) \notin \mathbb{R}^2$, violating closure under complex scalar multiplication.
>2. **Addition and Inverses Without Scalar Multiplication:** A nonempty subset $U \subseteq V$ closed under addition and additive inverses need not be closed under scalar multiplication. In $\mathbb{R}^2$, the integer lattice $\mathbb{Z}^2 := \{(m, n) : m, n \in \mathbb{Z}\}$ contains $(0, 0)$, is closed under addition, and satisfies $-(m, n) \in \mathbb{Z}^2$, yet fails closure under scalar multiplication because $\frac{1}{2}(1, 0) = (\frac{1}{2}, 0) \notin \mathbb{Z}^2$.
>3. **Scalar Multiplication Without Addition:** A nonempty subset $U \subseteq V$ closed under scalar multiplication need not be closed under addition. The coordinate-axes cross $U := \{(x, 0) : x \in \mathbb{R}\} \cup \{(0, y) : y \in \mathbb{R}\} \subseteq \mathbb{R}^2$ satisfies $a u \in U$ for every $a \in \mathbb{R}$ and $u \in U$, yet $(1, 0), (0, 1) \in U$ sum to $(1, 0) + (0, 1) = (1, 1) \notin U$.
>4. **Failure of Additive Closure for Periodic Functions:** A function $f : \mathbb{R} \to \mathbb{R}$ is *periodic* if there exists $p > 0$ such that $f(x + p) = f(x)$ for all $x \in \mathbb{R}$. Although periodic functions contain the zero function and are closed under scalar multiplication, the set of all periodic functions in $\mathbb{R}^{\mathbb{R}}$ is *not* a subspace because sums of functions with incommensurable periods need not be periodic. Explicitly, $f(x) := \cos(x)$ (period $2\pi$) and $g(x) := \cos(\sqrt{2} x)$ (period $2\pi / \sqrt{2}$) are periodic, whereas $h := f + g$ cannot have any period $p > 0$: periodicity $h(p) = h(0)$ would force $\cos(p) + \cos(\sqrt{2} p) = 2$, which holds only when $\cos(p) = \cos(\sqrt{2} p) = 1$, implying $p = 2\pi k$ and $\sqrt{2} p = 2\pi m$ for positive integers $k, m$, contradicting the irrationality of $\sqrt{2}$.

>[!question]+ Application: Linear Solution Sets in Conservation and Differential Models
>Whenever a physical conservation balance, boundary constraint, or differential operator equation is homogeneous—meaning its right-hand side is zero and every term scales linearly—the collection of all valid solutions automatically forms a subspace of the ambient state space. Consequently, any scaled solution and any sum of two solutions remain valid solutions, establishing the principle of linear superposition across continuum mechanics, circuit theory, and structural analysis directly from the vector space axioms alone.

### Intersections and Unions of Subspaces
Given multiple subspaces of $V$, two natural set-theoretic operations suggest themselves: intersecting them to enforce all constraints simultaneously, or taking their union to pool their elements. These two operations behave asymmetrically with respect to the Subspace Criterion.

Intersecting any nonempty family of subspaces preserves the zero vector, additive closure, and scalar closure, guaranteeing that simultaneous homogeneous constraints always carve out a valid subspace:
$$
\begin{gather}
\textbf{Proposition: Arbitrary Intersections of Subspaces} \\[5mm]
\text{Let } V \text{ be a vector space over } \mathbb{F}\text{, and let } \mathcal{C} \text{ be any nonempty collection of subspaces of } V. \\[2mm]
\text{Then the intersection } \bigcap_{U \in \mathcal{C}} U \text{ is a subspace of } V. \\[3.5mm]
\text{In particular, for any two subspaces } V_1, V_2 \subseteq V\text{, the intersection } V_1 \cap V_2 \text{ is a subspace of } V.
\end{gather}
$$
(see [[Proof of Arbitrary Intersections of Subspaces]])

Unions behave sharply differently. Even when two subspaces $U$ and $W$ are lines through the origin in $\mathbb{R}^2$, vectors taken one from $U$ and one from $W$ typically have sums lying off both lines, as illustrated by $u + w \notin U_1 \cup U_2$ in the preceding figure. Over $\mathbb{R}$ and $\mathbb{C}$—indeed over any field satisfying $1 + 1 \neq 0$—a union of two or three subspaces survives as a subspace only in the degenerate case where one subspace already absorbs the rest:
$$
\begin{align}
& \textbf{Proposition: Subspace Criterion for Unions of Two and Three Subspaces} \\[5mm]
& \quad \text{Let } V \text{ be a vector space over } \mathbb{F}. \\[3.5mm]
& \qquad \text{1. If } U \text{ and } W \text{ are subspaces of } V\text{, then } U \cup W \text{ is a subspace of } V \text{ if and only if } U \subseteq W \text{ or } W \subseteq U. \\[2mm]
& \qquad \text{2. If } U_1, U_2, U_3 \text{ are subspaces of } V \text{ (or of a vector space over any field satisfying } 1 + 1 \neq 0\text{),} \\[2mm]
& \qquad \quad \text{then } U_1 \cup U_2 \cup U_3 \text{ is a subspace of } V \text{ if and only if one of } U_1, U_2, U_3 \text{ contains the other two.}
\end{align}
$$
(see [[Proof of Subspace Criterion for Unions of Subspaces]])

>[!warning]+ Warning: Failure of the Three-Subspace Union Criterion over the Binary Field $\mathbb{F}_2$
>Item 2 of the Subspace Criterion for Unions of Two and Three Subspaces relies fundamentally on the scalar field satisfying $1 + 1 \neq 0$ (which holds for $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$). Over the two-element binary field $\mathbb{F}_2 = \{0, 1\}$, consider the ambient coordinate space $V = \mathbb{F}_2^2$ and the three distinct subspaces:
>$$
>\begin{gather}
>U_1 := \{(0, 0), (1, 0)\}, \quad U_2 := \{(0, 0), (0, 1)\}, \quad U_3 := \{(0, 0), (1, 1)\} \tag{1}
>\end{gather}
>$$
>None of the subspaces in step 1 is contained in any other, yet their union equals the entire ambient vector space:
>$$
>\begin{gather}
>U_1 \cup U_2 \cup U_3 = \{(0, 0), (1, 0), (0, 1), (1, 1)\} = \mathbb{F}_2^2 \tag{2}
>\end{gather}
>$$
>Because $\mathbb{F}_2^2$ is a subspace of itself, step 2 exhibits a union of three mutually non-nested subspaces that nevertheless forms a subspace. Over $\mathbb{R}$ or $\mathbb{C}$, scalar multiplication supplies infinitely many distinct scalars to construct sums outside the union whenever no single subspace contains the other two.

---
# Sums of Subspaces

### Combining Subspaces into a Minimal Ambient Subspace
Because the union of non-nested subspaces fails to remain closed under vector addition, linear analysis replaces set union with an algebraic operation constructed directly out of sums of elements from the constituent subspaces:
$$
\begin{gather}
\textbf{Definition: Sum of Subspaces} \\[5mm]
\text{Suppose } V_1, \dots, V_m \text{ are subspaces of a vector space } V \text{ over } \mathbb{F}. \text{ The \textit{sum} of } V_1, \dots, V_m\text{,} \\[2mm]
\text{denoted } V_1 + \cdots + V_m\text{, is the set of all possible sums of elements from } V_1, \dots, V_m: \\[3.5mm]
V_1 + \cdots + V_m := \{v_1 + \cdots + v_m : v_1 \in V_1, \dots, v_m \in V_m\}
\end{gather}
$$

Two coordinate illustrations clarify how subspace addition repairs the failure of set unions:
- **Coordinate Axes in $\mathbb{F}^3$:** Taking $U := \{(x, 0, 0) : x \in \mathbb{F}\}$ and $W := \{(0, y, 0) : y \in \mathbb{F}\}$ produces the coordinate plane $U + W = \{(x, y, 0) : x, y \in \mathbb{F}\}$, whereas $U \cup W$ contains only the two intersecting lines.
- **Coupled Coordinate Subspaces in $\mathbb{F}^4$:** Taking $U := \{(x, x, y, y) : x, y \in \mathbb{F}\}$ and $W := \{(x, x, x, y) : x, y \in \mathbb{F}\}$ couples elements $(a, a, b, b) + (c, c, c, d) = (a + c, a + c, b + c, b + d)$. Because every tuple $(x, x, y, z) \in \mathbb{F}^4$ splits as $(x, x, y, y) + (0, 0, 0, z - y) \in U + W$, the sum equals $U + W = \{(x, x, y, z) : x, y, z \in \mathbb{F}\}$, isolating the shared equality of the first two coordinates.

Just as the union of subsets forms the smallest set containing those subsets, the sum of subspaces always forms a subspace of $V$ and constitutes the smallest subspace containing every summand:
$$
\begin{gather}
\textbf{Theorem: Sum of Subspaces as the Smallest Containing Subspace} \\[5mm]
\text{Suppose } V_1, \dots, V_m \text{ are subspaces of a vector space } V \text{ over } \mathbb{F}. \text{ Then } V_1 + \cdots + V_m \\[2mm]
\text{is a subspace of } V \text{ and is the \textit{smallest} subspace of } V \text{ containing } V_1, \dots, V_m\text{; that is,} \\[2mm]
V_k \subseteq V_1 + \cdots + V_m \text{ for every } k \in \{1, \dots, m\}\text{, and every subspace } W \text{ of } V \\[2mm]
\text{satisfying } V_1, \dots, V_m \subseteq W \text{ also satisfies } V_1 + \cdots + V_m \subseteq W.
\end{gather}
$$
(see [[Proof that Sum of Subspaces is the Smallest Containing Subspace]])

>[!danger]+ Intuition: Subspace Addition as Minimal Closure of Subsystems
>If two independent actuator rails $U$ and $W$ pass through the origin of a workspace, taking their union $U \cup W$ records only positions reachable by activating *one* rail at a time while leaving the other frozen at zero. Activating both rails concurrently accesses every combination $u + w$, filling out the tightest flat workspace $U + W$ capable of housing both rails. Any closed linear room $W'$ big enough to contain both rails individually must also permit simultaneous actuation, and therefore must contain all of $U + W$.

### Algebraic Structure of Subspace Addition
Viewing the collection of all subspaces of $V$ as a mathematical universe equipped with the binary operation $+$ reveals both familiar algebraic laws—commutativity, associativity, and an additive identity—and sharp structural departures from vector addition inside $V$ itself:
$$
\begin{align}
& \textbf{Proposition: Algebraic Properties of Subspace Addition} \\[5mm]
& \quad \text{Let } V \text{ be a vector space over } \mathbb{F}\text{, and let } U, W, V_1, V_2, V_3 \text{ be subspaces of } V. \\[2mm]
& \quad \text{Then subspace addition satisfies the following algebraic laws:} \\[3.5mm]
& \qquad \text{1. Idempotence: } U + U = U \\[2mm]
& \qquad \text{2. Commutativity: } U + W = W + U \\[2mm]
& \qquad \text{3. Associativity: } (V_1 + V_2) + V_3 = V_1 + (V_2 + V_3) \\[2mm]
& \qquad \text{4. Unique Additive Identity: } \{0_V\} \text{ is the unique subspace } Z \subseteq V \text{ satisfying } U + Z = U \text{ for all subspaces } U \subseteq V \\[2mm]
& \qquad \text{5. Additive Invertibility: } \{0_V\} \text{ is the sole subspace of } V \text{ possessing an additive inverse under subspace} \\[2mm]
& \qquad \quad \text{addition (namely } \{0_V\} + \{0_V\} = \{0_V\}\text{); no subspace } U \neq \{0_V\} \text{ admits a subspace } W \text{ with } U + W = \{0_V\}
\end{align}
$$
(see [[Proof of Algebraic Properties of Subspace Addition]])

>[!warning]+ Warning: Failure of Cancellation in Subspace Addition
>Unlike vector addition in $V$—where $v_1 + u = v_2 + u$ forces $v_1 = v_2$—subspace addition does *not* satisfy cancellation. Specifically, $V_1 + U = V_2 + U$ does not imply $V_1 = V_2$.
>
>Consider the subspaces of $\mathbb{R}^2$ given by:
>$$
>\begin{gather}
>U := \{(x, 0) : x \in \mathbb{R}\}, \quad V_1 := \{(0, y) : y \in \mathbb{R}\}, \quad V_2 := \{(y, y) : y \in \mathbb{R}\} \tag{3}
>\end{gather}
>$$
>Every vector $(a, b) \in \mathbb{R}^2$ decomposes both as $(0, b) + (a, 0) \in V_1 + U$ and as $(b, b) + (a - b, 0) \in V_2 + U$, so the subspaces of step 3 yield:
>$$
>\begin{gather}
>V_1 + U = \mathbb{R}^2 = V_2 + U \tag{4}
>\end{gather}
>$$
>Even though step 4 holds identically, $V_1 \neq V_2$ because $(1, 1) \in V_2 \setminus V_1$. Because nonzero subspaces lack additive inverses by item 5 of the Algebraic Properties of Subspace Addition, the common summand $U$ cannot be subtracted from both sides of step 4.

---
# Direct Sums of Subspaces

### Unique Decomposition and the Zero-Representation Criterion
Every vector $v \in V_1 + \cdots + V_m$ admits at least one decomposition $v = v_1 + \cdots + v_m$ with $v_k \in V_k$. In modeling, coordinate resolution, and signal separation, existence alone is frequently insufficient: if a vector admits multiple conflicting representations, attributing a component uniquely to subsystem $V_k$ becomes impossible. Situations in which every representation is unique merit a dedicated definition and symbol:
$$
\begin{align}
& \textbf{Definition: Direct Sum of Subspaces} \\[5mm]
& \quad \text{Suppose } V_1, \dots, V_m \text{ are subspaces of a vector space } V \text{ over } \mathbb{F}. \\[3.5mm]
& \qquad \text{1. The sum } V_1 + \cdots + V_m \text{ is called a \textit{direct sum} if every element of } V_1 + \cdots + V_m \text{ can be} \\[2mm]
& \qquad \quad \text{written in one and only one way as a sum } v_1 + \cdots + v_m\text{, where each } v_k \in V_k. \\[3.5mm]
& \qquad \text{2. When } V_1 + \cdots + V_m \text{ is a direct sum, it is denoted } V_1 \oplus \cdots \oplus V_m\text{, with } \oplus \text{ indicating that} \\[2mm]
& \qquad \quad \text{every element admits a unique decomposition across the summands.}
\end{align}
$$

Two elementary coordinate examples demonstrate this structure:
- **Splitting $\mathbb{F}^3$ into a Plane and a Complementary Line:** Setting $U := \{(x, y, 0) : x, y \in \mathbb{F}\}$ and $W := \{(0, 0, z) : z \in \mathbb{F}\}$ yields $\mathbb{F}^3 = U \oplus W$, because every $(x, y, z) \in \mathbb{F}^3$ splits uniquely as $(x, y, 0) + (0, 0, z)$ with $(x, y, 0) \in U$ and $(0, 0, z) \in W$.
- **Coordinatewise Splitting of $\mathbb{F}^n$:** Letting $V_k \subseteq \mathbb{F}^n$ denote the subspace of lists whose coordinates all vanish except possibly in the $k$-th slot yields $\mathbb{F}^n = V_1 \oplus \cdots \oplus V_n$.

>[!danger]+ Intuition: Unambiguous State Accounting across Independent Channels
>In set theory, a *disjoint union* guarantees that every element of the combined set originates from exactly one constituent subset. Because every subspace of $V$ must contain $0_V$, subspaces can never be disjoint as sets. A *direct sum* $V_1 \oplus \cdots \oplus V_m$ plays the algebraic role of a disjoint union: the summands share the origin $0_V$, yet every vector in their sum encodes a unique address $(v_1, \dots, v_m)$ with zero ambiguity.

Checking uniqueness directly from the definition of a direct sum of subspaces for every single element $v \in V_1 + \cdots + V_m$ would require infinitely many verifications. Linearity compresses all of those checks into a single test at the zero vector $0_V$:
$$
\begin{gather}
\textbf{Theorem: Zero-Representation Criterion for Direct Sums} \\[5mm]
\text{Suppose } V_1, \dots, V_m \text{ are subspaces of a vector space } V \text{ over } \mathbb{F}. \text{ Then } V_1 + \cdots + V_m \\[2mm]
\text{is a direct sum if and only if the only way to write } 0_V \text{ as a sum } v_1 + \cdots + v_m\text{,} \\[2mm]
\text{where each } v_k \in V_k\text{, is by taking } v_1 = \cdots = v_m = 0_V.
\end{gather}
$$
(see [[Proof of Zero-Representation Criterion for Direct Sums]])

```easy-tikz
title $\text{Direct Sum } L_1 \oplus L_2 \text{ versus Redundant Sum } L_1 + L_2 + L_3 \text{ in } \mathbb{R}^2$
xlabel $x_1$
ylabel $x_2$
show x from -3.0 to 4.2 and y from -2.4 to 3.1
axes in the middle
equal scale
size 12 x 8
draw a line from (-2.9, 0.0) to (4.1, 0.0) in teal, dashed
draw a line from (-1.2, -2.4) to (1.5, 3.0) in orange, dashed
draw a line from (-1.4, 2.8) to (1.2, -2.4) in purple, dashed
draw an arrow from (0.0, 0.0) to (2.2, 0.0) in teal, very thick
draw an arrow from (0.0, 0.0) to (1.0, 2.0) in orange, very thick
draw a segment from (2.2, 0.0) to (3.2, 2.0), in orange, dashed
draw a segment from (1.0, 2.0) to (3.2, 2.0), in gray, dashed
draw an arrow from (0.0, 0.0) to (3.2, 2.0) in green, very thick
draw an arrow from (0.0, 0.0) to (-2.0, 0.0) in teal, thick
draw an arrow from (-2.0, 0.0) to (-1.0, 2.0) in orange, thick
draw an arrow from (-1.0, 2.0) to (0.0, 0.0) in purple, thick
mark (0.0, 0.0), in black, small
mark (2.2, 0.0), in teal, large
mark (1.0, 2.0), in orange, large
mark (3.2, 2.0), in green, large
mark (-2.0, 0.0), in teal, large
mark (-1.0, 2.0), in orange, large
write "$L_1$" at (3.85, 0.15) in teal, above
write "$L_2$" at (1.55, 2.8) in orange, right
write "$L_3$" at (-1.45, 2.6) in purple, left
write "$u$" at (1.55, 0.05) in teal, below
write "$w$" at (0.65, 1.2) in orange, right
write "$v = u + w$" at (3.25, 2.15) in green, above
write "$v_1$" at (-1.4, 0.15) in teal, below
write "$v_2$" at (-1.75, 1.05) in orange, left
write "$v_3$" at (-0.85, 0.75) in purple, right
```

When only two subspaces $U$ and $W$ are combined, the Zero-Representation Criterion for Direct Sums simplifies even further to a pure set-intersection test:
$$
\begin{gather}
\textbf{Theorem: Intersection Criterion for Direct Sums of Two Subspaces} \\[5mm]
\text{Suppose } U \text{ and } W \text{ are subspaces of a vector space } V \text{ over } \mathbb{F}. \text{ Then} \\[3.5mm]
U + W \text{ is a direct sum } \iff U \cap W = \{0_V\}.
\end{gather}
$$
(see [[Proof of Intersection Criterion for Direct Sums of Two Subspaces]])

>[!warning]+ Warning: Pairwise Intersection Insufficiency and Non-Uniqueness of Complements
>Extending direct sums beyond two summands and inverting direct-sum equations introduce two critical pitfalls:
>1. **Pairwise Trivial Intersections Do Not Imply a Direct Sum for $m \ge 3$:** The Intersection Criterion for Direct Sums of Two Subspaces applies *exclusively* to two subspaces. For three or more subspaces, verifying $V_i \cap V_j = \{0_V\}$ for every pair $i \neq j$ is insufficient to guarantee a direct sum. In $\mathbb{F}^3$, define:
>$$
>\begin{gather}
>V_1 := \{(x, y, 0) : x, y \in \mathbb{F}\}, \quad V_2 := \{(0, 0, z) : z \in \mathbb{F}\}, \quad V_3 := \{(0, y, y) : y \in \mathbb{F}\} \tag{5}
>\end{gather}
>$$
>The subspaces in step 5 satisfy $V_1 \cap V_2 = V_1 \cap V_3 = V_2 \cap V_3 = \{0_{\mathbb{F}^3}\}$ and $V_1 + V_2 + V_3 = \mathbb{F}^3$, because every $(x, y, z) = (x, y, 0) + (0, 0, z) + (0, 0, 0)$. Nevertheless, $V_1 + V_2 + V_3$ is *not* a direct sum, because $0_{\mathbb{F}^3}$ admits a nontrivial decomposition:
>$$
>\begin{gather}
>(0, 0, 0) = (0, 1, 0) + (0, 0, 1) + (0, -1, -1) \tag{6}
>\end{gather}
>$$
>with $(0, 1, 0) \in V_1$, $(0, 0, 1) \in V_2$, and $(0, -1, -1) \in V_3$. By the Zero-Representation Criterion for Direct Sums, step 6 rules out a direct sum despite trivial pairwise intersections.
>2. **Non-Uniqueness of Direct-Sum Complements:** Knowing $V = V_1 \oplus U$ and $V = V_2 \oplus U$ does *not* imply $V_1 = V_2$. Returning to the subspaces of step 3 in $\mathbb{R}^2$—namely $U = \{(x, 0) : x \in \mathbb{R}\}$, $V_1 = \{(0, y) : y \in \mathbb{R}\}$, and $V_2 = \{(y, y) : y \in \mathbb{R}\}$—direct inspection shows $V_1 \cap U = \{0_{\mathbb{R}^2}\}$ and $V_2 \cap U = \{0_{\mathbb{R}^2}\}$. Combining these intersections with step 4 via the Intersection Criterion for Direct Sums of Two Subspaces yields:
>$$
>\begin{gather}
>\mathbb{R}^2 = V_1 \oplus U = V_2 \oplus U \tag{7}
>\end{gather}
>$$
>Even though step 7 holds, $V_1 \neq V_2$. A subspace $U$ inside $V$ generally admits infinitely many distinct complementary subspaces.

### Canonical Parity Decomposition of Function Spaces
Direct sums operate with equal power inside infinite-dimensional function spaces. Separating real-valued functions on $\mathbb{R}$ by reflection symmetry splits the entire ambient space $\mathbb{R}^{\mathbb{R}}$ into a direct sum of its even and odd subspaces:
$$
\begin{align}
& \textbf{Proposition: Parity Direct-Sum Decomposition of Real-Valued Functions} \\[5mm]
& \quad \text{A function } f : \mathbb{R} \to \mathbb{R} \text{ is called \textit{even}} \text{ if } f(-x) = f(x) \text{ for all } x \in \mathbb{R}\text{, and \textit{odd}} \text{ if } f(-x) = -f(x) \\[2mm]
& \quad \text{for all } x \in \mathbb{R}. \text{ Let } V_e \subseteq \mathbb{R}^{\mathbb{R}} \text{ denote the set of real-valued even functions on } \mathbb{R} \text{ and let } V_o \subseteq \mathbb{R}^{\mathbb{R}} \\[2mm]
& \quad \text{denote the set of real-valued odd functions on } \mathbb{R}. \text{ Then } V_e \text{ and } V_o \text{ are subspaces of } \mathbb{R}^{\mathbb{R}}\text{, and:} \\[3.5mm]
& \qquad \qquad \mathbb{R}^{\mathbb{R}} = V_e \oplus V_o \\[3.5mm]
& \quad \text{with the unique decomposition } f = f_e + f_o \text{ (}f_e \in V_e\text{, } f_o \in V_o\text{) given pointwise for all } x \in \mathbb{R} \text{ by:} \\[3.5mm]
& \qquad \qquad f_e(x) = \frac{1}{2}\big(f(x) + f(-x)\big) \quad \text{and} \quad f_o(x) = \frac{1}{2}\big(f(x) - f(-x)\big)
\end{align}
$$
(see [[Proof of Parity Direct-Sum Decomposition of Real-Valued Functions]])

```easy-tikz
title $\text{Parity Direct-Sum Decomposition } f = f_e + f_o \text{ on } [-2, 2]$
xlabel $x$
ylabel $y$
show x from -2.2 to 2.3 and y from -2.5 to 4.2
axes in the middle
size 12 x 8
plot f(x) = 0.3*x^2 + 0.2*x^3 + 0.3*x + 0.5, from x = -2 to 2, in teal, very thick
plot fe(x) = 0.3*x^2 + 0.5, from x = -2 to 2, in orange, very thick
plot fo(x) = 0.2*x^3 + 0.3*x, from x = -2 to 2, in green, very thick
draw a segment from (1.5, 0.0) to (1.5, 2.8), in gray, dashed
mark (1.5, 1.125), in green, large
mark (1.5, 1.175), in orange, large
mark (1.5, 2.3), in teal, large
mark (0.0, 0.5), in orange, large
mark (0.0, 0.0), in black, small
write "$f(x) = f_e(x) + f_o(x)$" at (0.45, 3.65) in teal, right
write "$f_e(x) \\in V_e$" at (-1.2, 1.95) in orange, left
write "$f_o(x) \\in V_o$" at (-0.7, -1.55) in green, left
write "$x = 1.5$" at (1.5, 0.3) in gray, right
```

>[!question]+ Application: Symmetry Splitting in Wave Mechanics, Control, and Spectral Modeling
>Splitting $\mathbb{R}^{\mathbb{R}} = V_e \oplus V_o$ underpins symmetry reduction across physics and engineering. In symmetric potential wells of quantum mechanics, even and odd spatial envelopes evolve without mixing under reflection-invariant operators; in Fourier and spectral analysis, every real profile separates uniquely into a cosine-compatible even part and a sine-compatible odd part; and in structural aerodynamics, asymmetric surface loads split cleanly into symmetric lift-generating components and antisymmetric rolling-moment components. Because the decomposition is a direct sum over $\mathbb{R}$ (where $1 + 1 \neq 0$ allows division by $2$), each component is uniquely identified and cannot leak into its counterpart.

---
#  Applications of Subspaces, Sums, and Direct Sums

>[!example]- Example: Elemental Conservation Subspaces and Feed Constraints (Chemical Engineering)
>**Premise:**
>Consider a closed gas-phase chemical reactor tracking molar changes of four species arranged in the fixed tuple $(\text{CH}_4, \text{H}_2\text{O}, \text{CO}, \text{H}_2)$ as a state vector $x = (x_1, x_2, x_3, x_4) \in \mathbb{R}^4$ (in moles). Conservation of carbon ($\text{C}$), oxygen ($\text{O}$), and hydrogen ($\text{H}$) atoms restricts admissible reaction-change vectors to subsets satisfying the homogeneous atomic balance equations:
>$$
>\begin{gather}
>U_{\text{C}} := \{x \in \mathbb{R}^4 : x_1 + x_3 = 0\}, \quad U_{\text{O}} := \{x \in \mathbb{R}^4 : x_2 + x_3 = 0\}, \quad U_{\text{H}} := \{x \in \mathbb{R}^4 : 4x_1 + 2x_2 + 2x_4 = 0\} \tag{8}
>\end{gather}
>$$
>
>**Problem Statement:**
>1. Verify via the Subspace Criterion that $U_{\text{H}}$ (and identically $U_{\text{C}}$ and $U_{\text{O}}$) is a subspace of $\mathbb{R}^4$.
>2. Formulate the simultaneous conservation space $U := U_{\text{C}} \cap U_{\text{O}} \cap U_{\text{H}}$ using the [[Proof of Arbitrary Intersections of Subspaces|Arbitrary Intersections of Subspaces]] property, and verify closure concretely using the steam-reforming vector $\nu = (-1, -1, 1, 3)$, an isotopic scaled shift $w = (-2.5, -2.5, 2.5, 7.5)$, and their linear combination $2\nu - w$.
>3. For an open reactor injecting methane and steam at a fixed combined molar feed $b \in \mathbb{R}$, determine for which values of $b$ the constrained state set $W_b := \{x \in \mathbb{R}^4 : x_1 + x_2 = b\}$ forms a subspace of $\mathbb{R}^4$, testing both $b = 0$ and $b = 5.0\text{ mol}$.
>
>**Solution:**
>
>**Step 1: Subspace Verification via the Subspace Criterion:**
>Test $U_{\text{H}}$ against the Subspace Criterion:
>- *Additive Identity:* Substituting $0_{\mathbb{R}^4} = (0, 0, 0, 0)$ gives $4(0) + 2(0) + 2(0) = 0$, so $0_{\mathbb{R}^4} \in U_{\text{H}}$.
>- *Closure under Addition:* If $u = (u_1, u_2, u_3, u_4) \in U_{\text{H}}$ and $w = (w_1, w_2, w_3, w_4) \in U_{\text{H}}$, then $(u + w)_k = u_k + w_k$ satisfies:
>$$
>\begin{gather}
>4(u_1 + w_1) + 2(u_2 + w_2) + 2(u_4 + w_4) = (4u_1 + 2u_2 + 2u_4) + (4w_1 + 2w_2 + 2w_4) = 0 + 0 = 0 \tag{9}
>\end{gather}
>$$
>Hence $u + w \in U_{\text{H}}$.
>- *Closure under Scalar Multiplication:* For any scalar $a \in \mathbb{R}$ and $u \in U_{\text{H}}$, scaling yields:
>$$
>\begin{gather}
>4(au_1) + 2(au_2) + 2(au_4) = a(4u_1 + 2u_2 + 2u_4) = a \cdot 0 = 0 \tag{10}
>\end{gather}
>$$
>Hence $au \in U_{\text{H}}$, so $U_{\text{H}}$ is a subspace of $\mathbb{R}^4$. Identical checks confirm that $U_{\text{C}}$ and $U_{\text{O}}$ are subspaces of $\mathbb{R}^4$.
>
>**Step 2: Simultaneous Stoichiometric Conservation via Subspace Intersection:**
>Any chemically valid closed-reactor change must conserve $\text{C}$, $\text{O}$, and $\text{H}$ simultaneously, lying in $U := U_{\text{C}} \cap U_{\text{O}} \cap U_{\text{H}}$. By the [[Proof of Arbitrary Intersections of Subspaces|Arbitrary Intersections of Subspaces]], $U$ is automatically a subspace of $\mathbb{R}^4$ without re-checking the axioms. Verify this concretely on the steam-reforming vector $\nu = (-1, -1, 1, 3)$ and an isotopic scaled shift $w = (-2.5, -2.5, 2.5, 7.5)$: both satisfy step 8, and their combination $2\nu - w = (0.5, 0.5, -0.5, -1.5)$ also lies in $U$ ($0.5 - 0.5 = 0$, $0.5 - 0.5 = 0$, and $4(0.5) + 2(0.5) + 2(-1.5) = 0$).
>
>**Step 3: Non-Subspace Behavior under a Nonzero External Feed Constraint:**
>Suppose an open reactor injects methane and steam at a fixed combined molar feed $b \in \mathbb{R}$, restricting states to:
>$$
>\begin{gather}
>W_b := \{x \in \mathbb{R}^4 : x_1 + x_2 = b\} \tag{11}
>\end{gather}
>$$
>If $b = 0$, the exact verification of steps 9 and 10 proves $W_0$ is a subspace of $\mathbb{R}^4$. If $b \neq 0$ (for example, $b = 5.0\text{ mol}$), then $0_{\mathbb{R}^4} = (0, 0, 0, 0)$ satisfies $0 + 0 = 0 \neq b$, violating item 1 of the Subspace Criterion. Furthermore, taking $u = (3.0, 2.0, 0, 0) \in W_5$ and $w = (1.0, 4.0, 0, 0) \in W_5$ gives $u + w = (4.0, 6.0, 0, 0)$ with first-two-coordinate sum $4.0 + 6.0 = 10.0 \neq 5.0$, violating additive closure. Thus step 11 defines a subspace of $\mathbb{R}^4$ if and only if $b = 0$.

>[!example]- Example: Clamped and Multi-Pier Beam Deflection Subspaces (Structural Engineering)
>**Premise:**
>In small-deflection Euler–Bernoulli beam analysis along a bridge deck of length $L = 10\text{ m}$, transverse deflection profiles form elements of the space $C([0, 10])$ of continuous real-valued functions on $[0, 10]$. By the Subspace Criterion and [[Proof of Preservation of Continuity under Algebraic Field Operations|preservation of continuity under algebraic field operations]], $C([0, 10])$ is a subspace of $\mathbb{R}^{[0, 10]}$.
>
>Consider the endpoint support sets and intermediate pier support sets indexed by $x_\alpha \in (0, 10)$:
>$$
>\begin{align}
>U_0 &:= \{w \in C([0, 10]) : w(0) = 0\}, \qquad U_{10} := \{w \in C([0, 10]) : w(10) = 0\}, \\[2mm]
>U_\alpha &:= \{w \in C([0, 10]) : w(x_\alpha) = 0\} \tag{12}
>\end{align}
>$$
>
>**Problem Statement:**
>1. Verify via the Subspace Criterion that every individual support set $U_s := \{w \in C([0, 10]) : w(s) = 0\}$ for $s \in [0, 10]$ is a subspace of $C([0, 10])$ and of $\mathbb{R}^{[0, 10]}$.
>2. Formulate the space $U_{\text{bridge}}$ of admissible deflections compatible with endpoint pins and rigid piers at every point in an arbitrary nonempty subset $P \subseteq (0, 10)$ (including $P = \{2.5, 5.0, 7.5\}$ or $P = [4.0, 6.0]$), prove that $U_{\text{bridge}}$ is a subspace of $C([0, 10])$, and verify superposition explicitly for $P = \{5.0\}$ using $w_1(x) = \sin\!\left(\frac{\pi x}{5}\right)$ and $w_2(x) = x(x - 5)(10 - x)$ via $3w_1 - 0.1w_2$.
>3. Determine whether the admissible deflection set $S_\delta := \{w \in C([0, 10]) : w(10) = -0.02\}$ under a right-abutment vertical settlement $\delta = -0.02\text{ m}$ forms a subspace of $C([0, 10])$.
>
>**Solution:**
>
>**Step 1: Verification of Individual Support Subspaces:**
>For any fixed support coordinate $s \in [0, 10]$, let $U_s := \{w \in C([0, 10]) : w(s) = 0\}$.
>- The zero deflection $0_{C([0, 10])}(x) := 0$ satisfies $0_{C([0, 10])}(s) = 0$, so $0_{C([0, 10])} \in U_s$.
>- If $w_1, w_2 \in U_s$ and $a \in \mathbb{R}$, pointwise addition and scalar multiplication give $(w_1 + w_2)(s) = w_1(s) + w_2(s) = 0 + 0 = 0$ and $(aw_1)(s) = a w_1(s) = a \cdot 0 = 0$. Because $C([0, 10])$ is closed under addition and scalar multiplication, $w_1 + w_2, aw_1 \in U_s$.
>- By the Subspace Criterion, every $U_s$ in step 12 is a subspace of $C([0, 10])$ (and therefore of $\mathbb{R}^{[0, 10]}$).
>
>**Step 2: Arbitrary Pier Constraints via Subspace Intersection:**
>Suppose the bridge rests on rigid piers at every point in an arbitrary nonempty subset $P \subseteq (0, 10)$ (for instance $P = \{2.5, 5.0, 7.5\}$, or even an infinite continuous foundation bed $P = [4.0, 6.0]$). All deflections compatible with both endpoint pins and every pier in $P$ form the intersection:
>$$
>\begin{gather}
>U_{\text{bridge}} := U_0 \cap U_{10} \cap \bigcap_{s \in P} U_s \tag{13}
>\end{gather}
>$$
>By the [[Proof of Arbitrary Intersections of Subspaces|Arbitrary Intersections of Subspaces]], step 13 is guaranteed to be a subspace of $C([0, 10])$ regardless of whether $P$ is finite or infinite. For $P = \{5.0\}$, verify explicitly that the two distinct continuous modes $w_1(x) = \sin\!\left(\frac{\pi x}{5}\right)$ and $w_2(x) = x(x - 5)(10 - x)$ both satisfy $w_k(0) = w_k(5) = w_k(10) = 0$, and their scaled superposition $(3w_1 - 0.1 w_2)(x)$ vanishes at $x \in \{0, 5, 10\}$ while remaining continuous on $[0, 10]$.
>
>**Step 3: Failure under Differential Foundation Settlement:**
>If the right abutment experiences a nonzero vertical settlement $\delta = -0.02\text{ m}$, the admissible deflections lie in $S_\delta := \{w \in C([0, 10]) : w(10) = -0.02\}$. Because $0_{C([0, 10])}(10) = 0 \neq -0.02$, the zero function is excluded and $S_\delta$ is not a subspace of $C([0, 10])$.

>[!example]- Example: Homogeneous versus Forced Harmonic Oscillator Solution Sets (Classical Physics)
>**Premise:**
>Consider an undamped mechanical harmonic oscillator of natural angular frequency $\omega > 0$ governed on $\mathbb{R}$ by the second-order differential equation $y''(t) + \omega^2 y(t) = F_0$, where $y : \mathbb{R} \to \mathbb{R}$ is the displacement and $F_0 \in \mathbb{R}$ is a constant external driving acceleration. Let $C^2(\mathbb{R}) \subseteq \mathbb{R}^{\mathbb{R}}$ denote the set of all twice-differentiable real-valued functions on $\mathbb{R}$.
>
>**Problem Statement:**
>1. Prove via the Subspace Criterion and [[Proof of The Linearity of Differentiation|the linearity of differentiation]] that $C^2(\mathbb{R})$ is a subspace of $\mathbb{R}^{\mathbb{R}}$.
>2. For the unforced system ($F_0 = 0$), prove that $U_{\text{hom}} := \{y \in C^2(\mathbb{R}) : y''(t) + \omega^2 y(t) = 0 \text{ for all } t \in \mathbb{R}\}$ is a subspace of $C^2(\mathbb{R})$ and of $\mathbb{R}^{\mathbb{R}}$, and verify superposition for the concrete modes $y_1(t) = 3\cos(\omega t)$ and $y_2(t) = -4\sin(\omega t)$.
>3. For the forced system with $F_0 = 10\text{ m/s}^2$ and $\omega = 2\text{ rad/s}$, determine whether $U_{\text{forced}} := \{y \in C^2(\mathbb{R}) : y''(t) + 4y(t) = 10 \text{ for all } t \in \mathbb{R}\}$ is a subspace using the zero function and the static equilibrium offset $y_p(t) := 2.5$, and show that the difference $y_a - y_b$ of any two forced solutions $y_a, y_b \in U_{\text{forced}}$ lies in $U_{\text{hom}}$.
>
>**Solution:**
>
>**Step 1: Ambient Subspace $C^2(\mathbb{R})$:**
>The identically zero function $0_{\mathbb{R}^{\mathbb{R}}}$ is twice differentiable with $0'' = 0$. If $y_1, y_2 \in C^2(\mathbb{R})$ and $a \in \mathbb{R}$, applying [[Proof of The Linearity of Differentiation|the linearity of differentiation]] once establishes that $y_1 + y_2$ and $ay_1$ are differentiable with $(y_1 + y_2)' = y_1' + y_2'$ and $(ay_1)' = a y_1'$. Applying [[Proof of The Linearity of Differentiation|the linearity of differentiation]] a second time establishes that $y_1' + y_2'$ and $ay_1'$ are differentiable with:
>$$
>\begin{gather}
>(y_1 + y_2)'' = y_1'' + y_2'', \qquad (ay_1)'' = a y_1'' \tag{14}
>\end{gather}
>$$
>By the Subspace Criterion, $C^2(\mathbb{R})$ is a subspace of $\mathbb{R}^{\mathbb{R}}$.
>
>**Step 2: Homogeneous Solution Set ($F_0 = 0$):**
>Define the unforced solution set $U_{\text{hom}} := \{y \in C^2(\mathbb{R}) : y''(t) + \omega^2 y(t) = 0 \text{ for all } t \in \mathbb{R}\}$.
>- *Zero Solution:* $0_{\mathbb{R}^{\mathbb{R}}}''(t) + \omega^2 \cdot 0 = 0$, so $0_{\mathbb{R}^{\mathbb{R}}} \in U_{\text{hom}}$.
>- *Superposition:* For any $y_1, y_2 \in U_{\text{hom}}$ and $a \in \mathbb{R}$, substituting step 14 yields:
>$$
>\begin{align}
>(y_1 + y_2)''(t) + \omega^2 (y_1 + y_2)(t) &= \big(y_1''(t) + \omega^2 y_1(t)\big) + \big(y_2''(t) + \omega^2 y_2(t)\big) = 0 + 0 = 0 \\[2mm]
>(ay_1)''(t) + \omega^2 (ay_1)(t) &= a\big(y_1''(t) + \omega^2 y_1(t)\big) = a \cdot 0 = 0 \tag{15}
>\end{align}
>$$
>Thus $U_{\text{hom}}$ is a subspace of $C^2(\mathbb{R})$ and of $\mathbb{R}^{\mathbb{R}}$ by the Subspace Criterion. For concrete modes $y_1(t) = 3\cos(\omega t)$ and $y_2(t) = -4\sin(\omega t)$ with $y_1'' = -\omega^2 y_1$ and $y_2'' = -\omega^2 y_2$, step 15 guarantees that $c_1 y_1 + c_2 y_2 \in U_{\text{hom}}$ for all $c_1, c_2 \in \mathbb{R}$.
>
>**Step 3: Forced Solution Set ($F_0 \neq 0$):**
>Now set $F_0 = 10\text{ m/s}^2$ and $\omega = 2\text{ rad/s}$, defining $U_{\text{forced}} := \{y \in C^2(\mathbb{R}) : y''(t) + 4y(t) = 10 \text{ for all } t \in \mathbb{R}\}$.
>- The zero displacement satisfies $0'' + 4(0) = 0 \neq 10$, so $0_{\mathbb{R}^{\mathbb{R}}} \notin U_{\text{forced}}$.
>- Although the static equilibrium offset $y_p(t) := 2.5$ belongs to $U_{\text{forced}}$ ($0 + 4(2.5) = 10$), doubling it produces $(2y_p)'' + 4(2y_p) = 20 \neq 10$, showing $2y_p \notin U_{\text{forced}}$.
>- Nevertheless, for any two forced solutions $y_a, y_b \in U_{\text{forced}}$, their difference $y_a - y_b$ satisfies $(y_a - y_b)'' + 4(y_a - y_b) = 10 - 10 = 0$ by step 14, placing $y_a - y_b$ strictly inside the homogeneous subspace $U_{\text{hom}}$.

>[!example]- Example: Even-Odd Parity Direct-Sum Decomposition of an Asymmetric Pressure Profile (Aerodynamics)
>**Premise:**
>In subsonic airfoil testing, an asymmetric surface pressure perturbation across a reference symmetry axis $x \in \mathbb{R}$ is modeled by the continuous profile $p \in \mathbb{R}^{\mathbb{R}}$ defined for all $x \in \mathbb{R}$ by:
>$$
>\begin{gather}
>p(x) := e^{-x^2}\big(3.0 + 4.0 x - 1.0 x^2 + 2.0 x^3\big) \tag{16}
>\end{gather}
>$$
>Because $p(-x) = e^{-x^2}(3.0 - 4.0 x - 1.0 x^2 - 2.0 x^3) \neq \pm p(x)$ (for instance, $p(1) = 8e^{-1}$ while $p(-1) = -4e^{-1}$), $p$ belongs neither to the even subspace $V_e$ nor to the odd subspace $V_o$.
>
>**Problem Statement:**
>1. Apply the Parity Direct-Sum Decomposition of Real-Valued Functions to extract the unique even component $p_e \in V_e$ and odd component $p_o \in V_o$ such that $p = p_e + p_o$.
>2. Verify the parity conditions $p_e(-x) = p_e(x)$ and $p_o(-x) = -p_o(x)$, confirm that $p_e + p_o$ reconstructs $p$ in step 16 identically, and check the values at the stations $x = \pm 1$.
>3. Prove uniqueness of the decomposition against any alternative pair $\tilde{p}_e \in V_e$ and $\tilde{p}_o \in V_o$ satisfying $p = \tilde{p}_e + \tilde{p}_o$ via the Intersection Criterion for Direct Sums of Two Subspaces.
>
>**Solution:**
>
>**Step 1: Extracting the Unique Even and Odd Components:**
>By the Parity Direct-Sum Decomposition of Real-Valued Functions, $\mathbb{R}^{\mathbb{R}} = V_e \oplus V_o$, so $p$ decomposes uniquely into $p = p_e + p_o$ with $p_e \in V_e$ and $p_o \in V_o$ via:
>$$
>\begin{align}
>p_e(x) &= \frac{1}{2}\big(p(x) + p(-x)\big) = \frac{1}{2}e^{-x^2}\Big[(3.0 + 4.0x - x^2 + 2.0x^3) + (3.0 - 4.0x - x^2 - 2.0x^3)\Big] \\[2mm]
>&= e^{-x^2}(3.0 - x^2) \tag{17}
>\end{align}
>$$
>and:
>$$
>\begin{align}
>p_o(x) &= \frac{1}{2}\big(p(x) - p(-x)\big) = \frac{1}{2}e^{-x^2}\Big[(3.0 + 4.0x - x^2 + 2.0x^3) - (3.0 - 4.0x - x^2 - 2.0x^3)\Big] \\[2mm]
>&= e^{-x^2}(4.0x + 2.0x^3) \tag{18}
>\end{align}
>$$
>
>**Step 2: Parity and Reconstruction Verification:**
>Evaluating steps 17 and 18 at $-x$ confirms $p_e(-x) = e^{-x^2}(3.0 - (-x)^2) = p_e(x)$ (hence $p_e \in V_e$) and $p_o(-x) = e^{-x^2}(-4.0x - 2.0x^3) = -p_o(x)$ (hence $p_o \in V_o$). Adding step 17 and step 18 recovers step 16 identically:
>$$
>\begin{gather}
>(p_e + p_o)(x) = e^{-x^2}(3.0 - x^2 + 4.0x + 2.0x^3) = p(x) \tag{19}
>\end{gather}
>$$
>At the stations $x = \pm 1$, $p_e(\pm 1) = 2e^{-1}$, $p_o(1) = 6e^{-1}$, and $p_o(-1) = -6e^{-1}$, checking $p_e(1) + p_o(1) = 8e^{-1} = p(1)$ and $p_e(-1) + p_o(-1) = -4e^{-1} = p(-1)$.
>
>**Step 3: Uniqueness via Intersection Criterion:**
>Suppose an alternative aerodynamic post-processing algorithm claims a second decomposition $p = \tilde{p}_e + \tilde{p}_o$ with $\tilde{p}_e \in V_e$ and $\tilde{p}_o \in V_o$. Subtracting from step 19 yields $p_e - \tilde{p}_e = \tilde{p}_o - p_o$. Because $V_e$ and $V_o$ are subspaces, the left side belongs to $V_e$ and the right side belongs to $V_o$, forcing both into $V_e \cap V_o$. Since any function that is simultaneously even and odd satisfies $h(x) = h(-x) = -h(x)$ and hence $2h(x) = 0$ for all $x \in \mathbb{R}$, $V_e \cap V_o = \{0_{\mathbb{R}^{\mathbb{R}}}\}$. By the Intersection Criterion for Direct Sums of Two Subspaces, $\tilde{p}_e = p_e$ and $\tilde{p}_o = p_o$ identically on $\mathbb{R}$.

>[!example]- Example: Cartesian Gantry Direct Sum versus Over-Actuated Three-Subspace Sum (Robotics)
>**Premise:**
>Consider an automated assembly robot positioning a tool head at displacements $(x, y, z) \in \mathbb{R}^3$ (in meters).
>
>**Problem Statement:**
>1. For a standard 3-axis Cartesian gantry with three perpendicular linear rails aligned along the coordinate subspaces $V_x, V_y, V_z \subseteq \mathbb{R}^3$, write out $V_x, V_y, V_z$ and prove via the Zero-Representation Criterion for Direct Sums that $\mathbb{R}^3 = V_x \oplus V_y \oplus V_z$, ensuring a unique actuator command triple for every end-effector pose.
>2. For an over-actuated gantry combining a planar $xy$-stage $U_1$, a vertical hoist $U_2$, and an auxiliary tilted guide rail $U_3$ aligned along $(t, t, 2t)$ for $t \in \mathbb{R}$, formulate $U_1, U_2, U_3$, verify that $U_1 + U_2 + U_3 = \mathbb{R}^3$, and compute all three pairwise intersections $U_1 \cap U_2$, $U_1 \cap U_3$, and $U_2 \cap U_3$.
>3. Apply the Zero-Representation Criterion for Direct Sums to determine whether $U_1 + U_2 + U_3$ is a direct sum, and exhibit multiple distinct actuator realizations for the target displacement $p = (2.0, 3.0, 4.0) \in \mathbb{R}^3$.
>
>**Solution:**
>
>**Step 1: Standard 3-Axis Cartesian Gantry ($\mathbb{R}^3 = V_x \oplus V_y \oplus V_z$):**
>Three perpendicular linear rails align with the coordinate subspaces:
>$$
>\begin{gather}
>V_x := \{(x, 0, 0) : x \in \mathbb{R}\}, \quad V_y := \{(0, y, 0) : y \in \mathbb{R}\}, \quad V_z := \{(0, 0, z) : z \in \mathbb{R}\} \tag{20}
>\end{gather}
>$$
>Every target displacement $(x, y, z) \in \mathbb{R}^3$ lies in $V_x + V_y + V_z$ via $(x, y, z) = (x, 0, 0) + (0, y, 0) + (0, 0, z)$. To test whether step 20 forms a direct sum, apply the Zero-Representation Criterion for Direct Sums to $0_{\mathbb{R}^3} = v_x + v_y + v_z$ with $v_x = (x, 0, 0) \in V_x$, $v_y = (0, y, 0) \in V_y$, and $v_z = (0, 0, z) \in V_z$:
>$$
>\begin{gather}
>(0, 0, 0) = (x, 0, 0) + (0, y, 0) + (0, 0, z) = (x, y, z) \tag{21}
>\end{gather}
>$$
>Equality of lists in step 21 forces $x = 0$, $y = 0$, and $z = 0$, so $v_x = v_y = v_z = 0_{\mathbb{R}^3}$. Thus $\mathbb{R}^3 = V_x \oplus V_y \oplus V_z$, ensuring that every end-effector pose corresponds to a unique actuator command triple.
>
>**Step 2: Over-Actuated Gantry with Trivial Pairwise Intersections:**
>Suppose instead that a planar $xy$-stage $U_1$, a vertical hoist $U_2$, and an auxiliary tilted guide rail $U_3$ act together on the tool head:
>$$
>\begin{gather}
>U_1 := \{(x, y, 0) : x, y \in \mathbb{R}\}, \quad U_2 := \{(0, 0, z) : z \in \mathbb{R}\}, \quad U_3 := \{(t, t, 2t) : t \in \mathbb{R}\} \tag{22}
>\end{gather}
>$$
>Every target $(x, y, z) \in \mathbb{R}^3$ is reachable as $(x, y, 0) + (0, 0, z) + (0, 0, 0) \in U_1 + U_2 + U_3$, so $U_1 + U_2 + U_3 = \mathbb{R}^3$. Furthermore, testing all three pairwise intersections of step 22 reveals:
>- *Intersection $U_1 \cap U_2$:* $(x, y, 0) = (0, 0, z) \implies x = y = z = 0$, so $U_1 \cap U_2 = \{0_{\mathbb{R}^3}\}$.
>- *Intersection $U_1 \cap U_3$:* $(x, y, 0) = (t, t, 2t) \implies 2t = 0 \implies t = 0 \implies x = y = 0$, so $U_1 \cap U_3 = \{0_{\mathbb{R}^3}\}$.
>- *Intersection $U_2 \cap U_3$:* $(0, 0, z) = (t, t, 2t) \implies t = 0 \implies z = 0$, so $U_2 \cap U_3 = \{0_{\mathbb{R}^3}\}$.
>
>**Step 3: Non-Unique Command Representation and Internal Null-Motion Circulation:**
>Despite trivial pairwise intersections, $U_1 + U_2 + U_3$ is *not* a direct sum. Applying the Zero-Representation Criterion for Direct Sums, the zero displacement $0_{\mathbb{R}^3}$ admits a nontrivial decomposition across step 22:
>$$
>\begin{gather}
>(0, 0, 0) = (-1.0, -1.0, 0) + (0, 0, -2.0) + (1.0, 1.0, 2.0) \tag{23}
>\end{gather}
>$$
>where $(-1.0, -1.0, 0) \in U_1$, $(0, 0, -2.0) \in U_2$, and $(1.0, 1.0, 2.0) \in U_3$. Consequently, a target displacement such as $p = (2.0, 3.0, 4.0) \in \mathbb{R}^3$ admits infinitely many distinct actuator realizations—including both $(2.0, 3.0, 0) + (0, 0, 4.0) + (0, 0, 0)$ and $(1.0, 2.0, 0) + (0, 0, 2.0) + (1.0, 1.0, 2.0)$—illustrating physically how step 23 creates internal actuator antagonism without moving the tool head.

