---
dg-publish: true
---
# Axiomatic Vector Spaces and Elementary Properties
Coordinate spaces $\mathbb{F}^n$ introduced in [[Chapter 1 - Scalar Fields and Coordinate Spaces]] derive their algebraic power not from the visual geometry of arrows in $\mathbb{R}^2$ or $\mathbb{R}^3$, but from the eight operational rules established in [[Proof of Algebraic Properties of Fn]]. Functions defined on an interval, infinite sequences of complex measurements, steady velocity fields in a continuum, and paired real-imaginary wave states obey the exact same algebraic grammar whenever they can be superposed and scaled by elements of the scalar field $\mathbb{F}$.

Rather than proving algebraic theorems separately for coordinate lists, sequences, functions, and physical fields, linear analysis isolates those shared laws as axioms. Any set equipped with operations satisfying those axioms is called a *vector space*, allowing every subsequent theorem derived from the axioms to govern all concrete realizations simultaneously.

---
# The Vector Space Axioms

### Formal Definition and Foundational Instances
Specifying an abstract vector space begins with two binary operations: an internal *addition* combining two elements of a set $V$ and an external *scalar multiplication* pairing an element of $\mathbb{F}$ (either $\mathbb{R}$ or $\mathbb{C}$, as established in [[Chapter 1 - Scalar Fields and Coordinate Spaces]]) with an element of $V$. In the function-mapping language of [[Chapter 4 - Functions and Cardinality]], these operations are functions $+ : V \times V \to V$ and $\cdot : \mathbb{F} \times V \to V$ governed by six structural axioms:
$$
\begin{align}
& \textbf{Definition: Vector Space over } \mathbb{F} \\[5mm]
& \quad \text{Let } \mathbb{F} \text{ denote either } \mathbb{R} \text{ or } \mathbb{C}. \text{ An \textit{addition} on a set } V \text{ is a mapping } + : V \times V \to V \text{ assigning } u + v \in V \text{ to} \\[2mm]
& \quad \text{each pair } (u, v) \in V \times V, \text{ and a \textit{scalar multiplication} on } V \text{ is a mapping } \cdot : \mathbb{F} \times V \to V \text{ assigning} \\[2mm]
& \quad \lambda v \in V \text{ to each } \lambda \in \mathbb{F} \text{ and } v \in V. \text{ A \textit{vector space over }} \mathbb{F} \text{ is a set } V \text{ equipped with an addition and a scalar} \\[2mm]
& \quad \text{multiplication satisfying the following six axioms for all } u, v, w \in V \text{ and all } a, b \in \mathbb{F}: \\[3.5mm]
& \qquad \text{1. Commutativity: } u + v = v + u \\[2mm]
& \qquad \text{2. Associativity: } (u + v) + w = u + (v + w) \text{ and } (ab)v = a(bv) \\[2mm]
& \qquad \text{3. Additive Identity: there exists an element } 0 \in V \text{ such that } v + 0 = v \text{ for all } v \in V \\[2mm]
& \qquad \text{4. Additive Inverse: for every } v \in V, \text{ there exists } w \in V \text{ such that } v + w = 0 \\[2mm]
& \qquad \text{5. Multiplicative Identity: } 1v = v \text{ for all } v \in V \\[2mm]
& \qquad \text{6. Distributive Properties: } a(u + v) = au + av \text{ and } (a + b)v = av + bv \\[3.5mm]
& \quad \text{Elements of a vector space } V \text{ are called \textit{vectors} or \textit{points}. A vector space over } \mathbb{R} \text{ is called a \textit{real}} \\[2mm]
& \quad \text{\textit{vector space}, and a vector space over } \mathbb{C} \text{ is called a \textit{complex vector space}. Throughout the remainder} \\[2mm]
& \quad \text{of this treatise, unless stated otherwise, } V \text{ denotes a vector space over } \mathbb{F}.
\end{align}
$$

Two foundational examples arise immediately from [[Chapter 1 - Scalar Fields and Coordinate Spaces]]:
1. **The Coordinate Space $\mathbb{F}^n$:** Under coordinatewise addition and scalar multiplication, [[Proof of Algebraic Properties of Fn]] confirms that $\mathbb{F}^n$ satisfies every axiom above and is therefore a vector space over $\mathbb{F}$. In particular, $\mathbb{R}^n$ is a real vector space and $\mathbb{C}^n$ is a complex vector space.
2. **The Trivial Vector Space $\{0\}$:** The singleton set $\{0\}$ equipped with $0 + 0 := 0$ and $\lambda 0 := 0$ for every $\lambda \in \mathbb{F}$ satisfies all six axioms vacuously or directly by substitution, forming the simplest vector space over $\mathbb{F}$.

>[!danger]+ Intuition: Abstracting Structure Beyond Coordinate Lists
>Coordinate spaces $\mathbb{F}^n$ behave like one particular physical instrument built from finite numerical registers, whereas the definition of a vector space over $\mathbb{F}$ acts like an engineering protocol. Any system—whether finite arrays, continuous waveforms, or infinite sequences—that supports superposition, scaling, a neutral origin, state reversal, unit scaling, and distributivity honors the same protocol. Once a theorem is proven from the protocol alone, every compliant system inherits the result without a single coordinate-level recalculation.

>[!warning]+ Warning: Type Distinction Between Scalar Zero $0_{\mathbb{F}}$ and Additive Identity $0_V$
>Standard mathematical prose frequently writes $0$ both for the scalar zero in $\mathbb{F}$ and for the additive identity vector in $V$, relying on context to separate them. Whenever both elements appear inside the same formula—such as $0_{\mathbb{F}} v = 0_V$ or $a 0_V = 0_V$—type ambiguity must be eliminated explicitly.
>
>The symbol $0_{\mathbb{F}} \in \mathbb{F}$ denotes the additive identity of the scalar field, whereas $0_V \in V$ denotes the additive identity of the vector space. Adding $0_{\mathbb{F}}$ to a vector $v \in V$ is undefined in general, just as adding $0_V$ to a scalar $a \in \mathbb{F}$ is undefined; only scalar multiplication $0_{\mathbb{F}} v$ and vector addition $v + 0_V$ are valid operations.

>[!warning]+ Warning: Boundary Failures — The Empty Set and the Extended Real Line
>Small perturbations to the domain of a candidate space can break the vector space axioms in subtle ways:
>1. **Why $\emptyset$ Is Not a Vector Space:** The empty set $\emptyset$ fails exactly one axiom in *Definition: Vector Space over $\mathbb{F}$*—the *additive identity* axiom. Because commutativity, associativity, additive inverse, multiplicative identity, and both distributive laws begin with universal quantifiers ("for all $u, v, w \in \emptyset$"), those five statements hold vacuously when no elements exist to falsify them. By contrast, the additive identity axiom asserts the existence of an element $0_V \in V$, which is impossible in $\emptyset$.
>2. **Why $\mathbb{R} \cup \{\infty, -\infty\}$ Fails over $\mathbb{R}$:** Extending $\mathbb{R}$ with two symbols $\infty$ and $-\infty$ under the natural conventions $t + \infty = \infty + \infty = \infty$, $t + (-\infty) = (-\infty) + (-\infty) = -\infty$, $\infty + (-\infty) = 0$, $t\infty = \infty$ for $t > 0$, $0\infty = 0$, and $t\infty = -\infty$ for $t < 0$ violates both *associativity of addition* and *scalar distributivity*:
>$$
>\begin{gather}
>(1 + \infty) + (-\infty) = \infty + (-\infty) = 0 \neq 1 = 1 + 0 = 1 + \big(\infty + (-\infty)\big), \\[2mm]
>(2 + (-1))\infty = 1\infty = \infty \neq 0 = \infty + (-\infty) = 2\infty + (-1)\infty
>\end{gather}
>$$
>Consequently, the extended real line is not a real vector space under these operations.

>[!info]+ Remark: Choosing the Ambient Scalar Field $\mathbb{F}$
>A vector space is never determined by its underlying set $V$ alone; it depends jointly on the scalar field $\mathbb{F}$ and the two operations. For example, $\mathbb{C}$ serves as a complex vector space over $\mathbb{C}$ under ordinary complex addition and multiplication, and also as a real vector space over $\mathbb{R}$ when scalar multiplication is restricted to real numbers. Conversely, $\mathbb{R}$ cannot serve as a complex vector space under ordinary multiplication because $i \cdot 1 = i \notin \mathbb{R}$, violating closure of scalar multiplication $\cdot : \mathbb{C} \times \mathbb{R} \to \mathbb{R}$.

---
# Function Spaces and Sequence Spaces

### Pointwise Operations on Mappings into a Vector Space
When a physical or mathematical observable is indexed by an arbitrary nonempty set $S$ rather than a finite list $\{1, \dots, n\}$, each state corresponds to a function $f : S \to V$ in the rigorous sense of [[Chapter 4 - Functions and Cardinality]]. Two functions $f, g : S \to V$ agree if and only if $f(x) = g(x)$ for every $x \in S$. By evaluating vector addition and scalar multiplication separately at each domain point $x \in S$, the algebraic operations of $V$ lift directly to the set of all mappings $V^S$:
$$
\begin{align}
& \textbf{Definition: Pointwise Function Spaces } V^S\text{, } \mathbb{F}^S\text{, and Sequence Space } \mathbb{F}^\infty \\[5mm]
& \quad \text{Let } S \text{ be a nonempty set and let } V \text{ be a vector space over } \mathbb{F}. \\[3.5mm]
& \quad \text{1. The \textit{function space} } V^S \text{ is the set of all functions } f : S \to V, \text{ equipped with \textit{pointwise addition}} \\[2mm]
& \qquad \text{and \textit{pointwise scalar multiplication} defined for all } f, g \in V^S, \; \lambda \in \mathbb{F}, \text{ and } x \in S \text{ by:} \\[3.5mm]
& \qquad \qquad (f + g)(x) := f(x) + g(x) \quad \text{and} \quad (\lambda f)(x) := \lambda f(x) \\[3.5mm]
& \quad \text{2. Setting } V = \mathbb{F} \text{ yields the scalar-valued \textit{function space} } \mathbb{F}^S \text{ of all functions } S \to \mathbb{F}. \\[3.5mm]
& \quad \text{3. Setting } V = \mathbb{F} \text{ and } S = \mathbb{N} := \{1, 2, 3, \dots\} \text{ yields the \textit{sequence space} } \mathbb{F}^\infty := \mathbb{F}^{\mathbb{N}}, \text{ consisting of} \\[2mm]
& \qquad \text{all infinite sequences } (x_1, x_2, \dots) \text{ with } x_k \in \mathbb{F} \text{ for all } k \in \mathbb{N}, \text{ under entrywise operations:} \\[3.5mm]
& \qquad \qquad (x_1, x_2, \dots) + (y_1, y_2, \dots) := (x_1 + y_1, x_2 + y_2, \dots), \qquad \lambda(x_1, x_2, \dots) := (\lambda x_1, \lambda x_2, \dots) \\[3.5mm]
& \quad \text{4. Identifying each tuple } (x_1, \dots, x_n) \in \mathbb{F}^n \text{ with the function } k \mapsto x_k \text{ on } \{1, \dots, n\} \text{ realizes } \mathbb{F}^n \cong \mathbb{F}^{\{1, \dots, n\}}.
\end{align}
$$

In the special case $S = [0, 1]$ and $\mathbb{F} = \mathbb{R}$, the space $\mathbb{R}^{[0, 1]}$ consists of all real-valued functions defined on the unit interval. Every operation in $\mathbb{R}^{[0, 1]}$ acts vertically along each fixed coordinate $x \in [0, 1]$, adding or scaling the function values at $x$ independently of all other domain points:
```easy-tikz
title $\text{Pointwise Operations in the Function Space } \mathbb{R}^{[0, 1]}$
xlabel $x$
ylabel $y$
show x from -0.08 to 1.12 and y from 0.0 to 2.25
axes on the edges
size 12 x 8
plot f(x) = 0.6 + 0.4*sin(3.14159*x), from x = 0 to 1, in teal, very thick
plot g(x) = 0.3 + 0.9*x, from x = 0 to 1, in orange, very thick
plot sum(x) = 0.9 + 0.9*x + 0.4*sin(3.14159*x), from x = 0 to 1, in green, very thick
plot scaled(x) = 1.2 + 0.8*sin(3.14159*x), from x = 0 to 1, in red, very thick
draw a segment from (0.5, 0.0) to (0.5, 2.2), in gray, dashed
mark (0.5, 0.75), in orange, large
mark (0.5, 1.0), in teal, large
mark (0.5, 1.75), in green, large
mark (0.5, 2.0), in red, large
write "$f(x)$" at (0.12, 0.78) in teal, left
write "$g(x)$" at (0.85, 0.98) in orange, right
write "$(f + g)(x)$" at (0.82, 1.88) in green, above
write "$2f(x)$" at (0.20, 1.72) in red, left
write "$x = 0.5$" at (0.5, 0.1) in gray, right
```

Because each axiom of a vector space reduces at every argument $x \in S$ to the corresponding axiom in the target space $V$, pointwise operations turn $V^S$—and consequently $\mathbb{F}^S$ and $\mathbb{F}^\infty$—into a genuine vector space over $\mathbb{F}$:
$$
\begin{gather}
\textbf{Proposition: Vector Space Structure of Function Spaces } V^S \\[5mm]
\text{Let } S \text{ be a nonempty set and let } V \text{ be a vector space over } \mathbb{F}. \text{ Under pointwise addition and} \\[2mm]
\text{pointwise scalar multiplication, } V^S \text{ is a vector space over } \mathbb{F} \text{ whose additive identity is the} \\[2mm]
\text{zero function } 0_{V^S} : S \to V \text{ defined by } 0_{V^S}(x) := 0_V \text{ for all } x \in S, \text{ and in which the} \\[2mm]
\text{additive inverse of each } f \in V^S \text{ is the function } -f : S \to V \text{ given by } (-f)(x) := -f(x) \text{ for all } x \in S. \\[3.5mm]
\text{In particular, } \mathbb{F}^S \text{ and } \mathbb{F}^\infty \text{ are vector spaces over } \mathbb{F} \text{ for every nonempty set } S.
\end{gather}
$$
(see [[Proof of Vector Space Structure of Function Spaces]])

>[!danger]+ Intuition: Function Spaces as Infinite-Channel Coordinate Systems
>In [[Chapter 1 - Scalar Fields and Coordinate Spaces]], an element of $\mathbb{F}^n$ acts like a telemetry table indexed by $n$ discrete sensor slots $\{1, \dots, n\}$. Moving to $\mathbb{F}^\infty$ extends the slot list to an unending countably infinite tape indexed by $\mathbb{N}$, while moving to $\mathbb{R}^{[0, 1]}$ replaces discrete slot numbers with a continuous dial $x \in [0, 1]$. Even when $S$ is uncountable, addition and scalar multiplication still operate slot by slot without mixing different indices.

>[!question]+ Application: Modeling Continuous Fields and Infinite Streams Without Coordinates
>Many quantitative models describe quantities that vary continuously across space or persist over an unbounded discrete horizon—for instance, steady temperature distributions along a beam in $\mathbb{R}^{[0, L]}$, spatial velocity fields in $(\mathbb{R}^3)^\Omega$, or discrete-time digital communication streams in $\mathbb{C}^\infty$. Treating $V^S$ directly as a vector space over $\mathbb{F}$ ensures that algebraic superposition and scaling remain exact prior to any numerical grid discretization or finite-window truncation.

---
# Elementary Arithmetic Consequences of the Axioms

### Uniqueness of Identity, Inverses, and Subtraction
In *Definition: Vector Space over $\mathbb{F}$*, the additive identity axiom guarantees only that *at least one* additive identity exists, and the additive inverse axiom guarantees only that every vector possesses *at least one* additive inverse. Before subtraction or negation symbols can be written unambiguously, uniqueness must follow strictly from the axioms:
$$
\begin{gather}
\textbf{Proposition: Uniqueness of Additive Identity and Additive Inverses} \\[5mm]
\text{If } V \text{ be a vector space over } \mathbb{F}, \text{then: } \\[3.5mm]
\text{1. } V \text{ has a unique additive identity } 0_V \in V. \\[2mm]
\text{2. Every vector } v \in V \text{ has a unique additive inverse } w \in V \text{ satisfying } v + w = 0_V.
\end{gather}
$$
(see [[Proof of Uniqueness of Additive Identity and Inverses]])

Uniqueness of the additive inverse authorizes the standard notation $-v$ for the unique additive inverse of $v \in V$, together with vector *subtraction* for any $v, w \in V$:
$$
\begin{gather}
w - v := w + (-v) \quad \text{for all } v, w \in V \tag{1}
\end{gather}
$$

Because $-v$ is uniquely determined by $v$, the difference $w - v$ of step 1 is a single well-defined vector in $V$ satisfying $(w - v) + v = w$.

### Cancellation, Zero Scaling, and Negation Rules
Notice that *Definition: Vector Space over $\mathbb{F}$* never stipulates explicitly that $0_{\mathbb{F}} v = 0_V$, that $a 0_V = 0_V$, or that $(-1)v = -v$. Each of those arithmetic identities is a deductive theorem proved solely from the six axioms—chiefly via the distributive laws, which form the sole algebraic bridge linking vector addition with scalar multiplication:
$$
\begin{align}
& \textbf{Proposition: Elementary Arithmetic Properties of Vector Spaces} \\[5mm]
& \quad \text{Let } V \text{ be a vector space over } \mathbb{F}. \text{ For all scalars } a \in \mathbb{F} \text{ and all vectors } v \in V: \\[3.5mm]
& \qquad \text{1. Scalar Zero Scaling: } 0_{\mathbb{F}} v = 0_V \\[2mm]
& \qquad \text{2. Zero Vector Scaling: } a 0_V = 0_V \\[2mm]
& \qquad \text{3. Negation via } (-1)\text{: } (-1)v = -v \\[2mm]
& \qquad \text{4. Double Negation: } -(-v) = v \\[2mm]
& \qquad \text{5. Zero-Product Property: } av = 0_V \implies (a = 0_{\mathbb{F}}) \lor (v = 0_V)
\end{align}
$$
(see [[Proof of Elementary Arithmetic Properties of Vector Spaces]])

>[!info]+ Remark: Cancellation and Unique Solvability of Linear Equations
>Together, *Proposition: Uniqueness of Additive Identity and Additive Inverses* and *Proposition: Elementary Arithmetic Properties of Vector Spaces* guarantee standard algebraic cancellation inside any vector space $V$:
>1. **Additive Cancellation:** If $u + w = v + w$ for $u, v, w \in V$, adding $-w$ to both sides yields $u = v$.
>2. **Scalar Cancellation:** If $au = av$ for $a \in \mathbb{F} \setminus \{0_{\mathbb{F}}\}$ and $u, v \in V$, then $a(u - v) = 0_V$ implies $u - v = 0_V$, hence $u = v$.
>3. **Unique Solvability:** For any $v, w \in V$ and any nonzero scalar $a \in \mathbb{F} \setminus \{0_{\mathbb{F}}\}$, the equation $v + ax = w$ possesses the unique solution $x = a^{-1}(w - v) \in V$.

### Redundancy Analysis: Replacing the Additive Inverse Axiom
Every axiomatic framework invites scrutiny regarding logical economy: could one axiom be traded for a simpler algebraic identity without altering the mathematical universe defined by the system? Replacing the additive inverse axiom in *Definition: Vector Space over $\mathbb{F}$* by the scalar-zero condition $0_{\mathbb{F}} v = 0_V$ leaves the exact same class of vector spaces:
$$
\begin{gather}
\textbf{Proposition: Equivalent Characterization of the Additive Inverse Axiom} \\[5mm]
\text{In } \textbf{Definition: Vector Space over } \mathbb{F}\text{, replacing the additive inverse axiom with the condition} \\[3.5mm]
0_{\mathbb{F}} v = 0_V \quad \text{for all } v \in V \\[3.5mm]
\text{leaves the collection of vector spaces over } \mathbb{F} \text{ unchanged.}
\end{gather}
$$
(see [[Proof of Equivalent Characterization of Additive Inverse Axiom]])

>[!info]+ Remark: Why Additive Inverse Cannot Simply Be Deleted
>Attempting to drop the additive inverse axiom *without* substituting $0_{\mathbb{F}} v = 0_V$ alters the class of structures strictly. In the proof of $v + (-1)v = (1 + (-1))v = 0_{\mathbb{F}} v$, scalar distributivity and multiplicative identity carry the sum only as far as $0_{\mathbb{F}} v$; reaching $0_V$ requires either the presence of additive inverses (to cancel $0_{\mathbb{F}} v$ in $0_{\mathbb{F}} v + 0_{\mathbb{F}} v = 0_{\mathbb{F}} v$) or the explicit postulation of $0_{\mathbb{F}} v = 0_V$.

---
# Complexification of a Real Vector Space

### Extending Real Structures to Complex Scalars
Real vector spaces arise naturally from physical measurements, yet oscillatory and spectral phenomena frequently require scaling by complex numbers $a + bi \in \mathbb{C}$. Just as $\mathbb{C}$ extends $\mathbb{R}$ by adjoining pairs $(a, b) \in \mathbb{R}^2$ written as $a + bi$ and $\mathbb{C}^n$ extends $\mathbb{R}^n$ via pairs of real tuples, any real vector space $V$ admits a canonical extension—its *complexification* $V_{\mathbb{C}}$—built from ordered pairs $(u, v) \in V \times V$:
$$
\begin{align}
& \textbf{Definition: Complexification of a Real Vector Space} \\[5mm]
& \quad \text{Let } V \text{ be a real vector space. The \textit{complexification} of } V\text{, denoted } V_{\mathbb{C}}\text{, is the Cartesian product} \\[2mm]
& \quad V \times V \text{ whose ordered pairs } (u, v) \text{ with } u, v \in V \text{ are written formally as } u + iv. \\[3.5mm]
& \quad \text{1. \textit{Addition} on } V_{\mathbb{C}} \text{ is defined for all } u_1, v_1, u_2, v_2 \in V \text{ by:} \\[3.5mm]
& \qquad \qquad (u_1 + iv_1) + (u_2 + iv_2) := (u_1 + u_2) + i(v_1 + v_2) \\[3.5mm]
& \quad \text{2. \textit{Complex scalar multiplication} on } V_{\mathbb{C}} \text{ is defined for all } a, b \in \mathbb{R} \text{ and } u, v \in V \text{ by:} \\[3.5mm]
& \qquad \qquad (a + bi)(u + iv) := (au - bv) + i(av + bu)
\end{align}
$$

Geometrically, $V_{\mathbb{C}}$ joins a *real slice* $V \times \{0_V\}$ and an *imaginary slice* $\{0_V\} \times V$ meeting only at the origin $0_V + i0_V$. Multiplication by the imaginary unit $i = 0 + 1i$ sends $u + iv$ to $-v + iu$, performing an algebraic quarter-turn analogous to counterclockwise $90^\circ$ rotation in the complex plane:
```easy-tikz
title $\text{ Embedding } V \text{ into } V_{\mathbb{C}}$
xlabel $\text{Real Slice } V \times \{0_V\}$
ylabel $\text{Imaginary Slice } \{0_V\} \times V$
show x from -2.2 to 3.4 and y from -0.8 to 3.3
axes in the middle
equal scale
size 12 x 8
draw an arrow from (0.0, 0.0) to (2.6, 0.0) in teal, very thick
draw an arrow from (0.0, 0.0) to (0.0, 1.4) in orange, very thick
draw a line from (2.6, 0.0) to (2.6, 1.4) in gray, dashed
draw a line from (0.0, 1.4) to (2.6, 1.4) in gray, dashed
draw an arrow from (0.0, 0.0) to (2.6, 1.4) in green, very thick
draw a line from (-1.4, 0.0) to (-1.4, 2.6) in gray, dashed
draw a line from (0.0, 2.6) to (-1.4, 2.6) in gray, dashed
draw an arrow from (0.0, 0.0) to (-1.4, 2.6) in red, very thick
plot rot(t) = (2.953*cos(t), 2.953*sin(t)), from t = 0.4939 to 2.0647, in purple, dashed
mark (2.6, 1.4), in green, large
mark (-1.4, 2.6), in red, large
write "$u$" at (1.5, -0.25) in teal, below
write "$iv$" at (0.22, 0.75) in orange, right
write "$u + iv$" at (2.7, 1.5) in green, right
write "$i(u + iv) = -v + iu$" at (-1.35, 2.95) in red
write "$-v$" at (-0.85, -0.25) in gray, below
write "$iu$" at (0.22, 2.15) in gray, right
write "$\\times i$" at (0.95, 2.85) in purple, above
```

Under these operations, $V_{\mathbb{C}}$ satisfies every complex vector space axiom while containing an isomorphic copy of the original real space $V$:
$$
\begin{gather}
\textbf{Proposition: Complex Vector Space Structure of the Complexification } V_{\mathbb{C}} \\[5mm]
\text{For every real vector space } V, \text{ the complexification } V_{\mathbb{C}} \text{ equipped with the addition and complex} \\[2mm]
\text{scalar multiplication above is a complex vector space with additive identity } 0_{V_{\mathbb{C}}} = 0_V + i0_V \\[2mm]
\text{and additive inverse } -(u + iv) = (-u) + i(-v). \text{ Moreover, the embedding } u \mapsto u + i0_V \\[2mm]
\text{identifies } V \text{ with the real slice } \{u + i0_V : u \in V\} \subseteq V_{\mathbb{C}} \text{ while preserving addition and real scaling.}
\end{gather}
$$
(see [[Proof of Complex Vector Space Structure of Complexification]])

>[!danger]+ Intuition: Paired Real States and Quarter-Turn Phase Rotation
>A complexified vector $u + iv \in V_{\mathbb{C}}$ acts like a two-channel quadrature recorder tracking an in-phase state $u \in V$ alongside a paired quadrature state $v \in V$. Purely real states live in the first channel as $u + i0_V$. Multiplying by a complex scalar $a + bi$ scales both channels and rotates energy between them according to $(au - bv) + i(av + bu)$—generalizing the transition from $\mathbb{R}^n$ to $\mathbb{C}^n$ to arbitrary real vector spaces, including function spaces.

>[!question]+ Application: Real-to-Complex Lifting in Oscillatory and Spectral Models
>When a physical system has real-valued spatial configurations $V$ (such as displacement fields or real-valued acoustic pressures), introducing complex phases $e^{i\phi} = \cos\phi + i\sin\phi$ is impossible directly inside $V$. Embedding $V$ into $V_{\mathbb{C}}$ via $u \mapsto u + i0_V$ provides a mathematically rigorous arena where complex scalar multiplication operates without leaving the space, permitting phase shifts and complex attenuations to obey all vector space axioms.

---
# Applications of Vectors
The six vector space axioms and their elementary arithmetic consequences unify superposition, cancellation, and complex phase extension across thermodynamics, signal processing, fluid mechanics, optics, and acoustics.

>[!example]- Example: Steady-State Thermal Profile Superposition (Thermodynamics)
>**Premise:**
>Heat conduction along an insulated cylindrical metallic rod of length $L = 2\text{ m}$ occupies the interval $S = [0, 2]$. Under steady-state conditions, temperature deviations $T : [0, 2] \to \mathbb{R}$ (in kelvins relative to an ambient reference of $300\text{ K}$) form elements of the real function space $\mathbb{R}^{[0, 2]}$.
>
>Two independent boundary and volumetric heating regimes induce the following steady-state temperature deviation profiles on $[0, 2]$:
>$$
>\begin{gather}
>T_1(x) = 12 - 4x, \qquad T_2(x) = 3x^2 - 6x + 5 \quad \text{for all } x \in [0, 2] \tag{2}
>\end{gather}
>$$
>
>**Problem Statement:**
>1. Determine the combined steady-state profile $T_1 + T_2 \in \mathbb{R}^{[0, 2]}$ via pointwise superposition, and evaluate $(T_1 + T_2)(x)$ at the endpoints and midpoint $x = 0, 1, 2$.
>2. For dimensionless intensity factors $\lambda = 0.5 \in \mathbb{R}$ and $\mu = -1.5 \in \mathbb{R}$, verify both vector distributivity $\lambda(T_1 + T_2) = \lambda T_1 + \lambda T_2$ and scalar distributivity $(\lambda + \mu)T_1 = \lambda T_1 + \mu T_1$ across every coordinate $x \in [0, 2]$.
>3. Identify the additive identity $0_{\mathbb{R}^{[0, 2]}}$ corresponding to uniform ambient equilibrium at $300\text{ K}$, and compute the unique additive inverse $-T_1$ required for an active cooling jacket to cancel $T_1$ back to $0_{\mathbb{R}^{[0, 2]}}$.
>
>**Solution:**
>
>**Step 1: Pointwise Superposition of Thermal Profiles:**
>By *Definition: Pointwise Function Spaces $V^S$, $\mathbb{F}^S$, and Sequence Space $\mathbb{F}^\infty$* and *Proposition: Vector Space Structure of Function Spaces $V^S$*, the combined steady-state profile $T_1 + T_2 \in \mathbb{R}^{[0, 2]}$ is defined pointwise at every $x \in [0, 2]$ by adding the entries of step 2:
>$$
>\begin{gather}
>(T_1 + T_2)(x) = (12 - 4x) + (3x^2 - 6x + 5) = 3x^2 - 10x + 17 \tag{3}
>\end{gather}
>$$
>Evaluating step 3 at the endpoints and midpoint ($x = 0, 1, 2$) gives $(T_1 + T_2)(0) = 12 + 5 = 17\text{ K}$, $(T_1 + T_2)(1) = 8 + 2 = 10\text{ K}$, and $(T_1 + T_2)(2) = 4 + 5 = 9\text{ K}$.
>
>**Step 2: Distributivity Across Scaled Heat Loads:**
>With the two heating sources weighted by $\lambda = 0.5 \in \mathbb{R}$ and $\mu = -1.5 \in \mathbb{R}$, applying vector distributivity to step 3 produces:
>$$
>\begin{align}
>\big(\lambda(T_1 + T_2)\big)(x) &= 0.5(3x^2 - 10x + 17) = 1.5x^2 - 5x + 8.5 \\[2mm]
>(\lambda T_1 + \lambda T_2)(x) &= (6 - 2x) + (1.5x^2 - 3x + 2.5) = 1.5x^2 - 5x + 8.5 \tag{4}
>\end{align}
>$$
>Similarly, applying scalar distributivity to $T_1$ yields:
>$$
>\begin{align}
>\big((\lambda + \mu)T_1\big)(x) &= (-1.0)(12 - 4x) = -12 + 4x \\[2mm]
>(\lambda T_1 + \mu T_1)(x) &= (6 - 2x) + (-18 + 6x) = -12 + 4x \tag{5}
>\end{align}
>$$
>Step 4 and step 5 verify both distributive laws identically at every coordinate $x \in [0, 2]$.
>
>**Step 3: Equilibrium Reference and Thermal Cooling Inverse:**
>The additive identity in $\mathbb{R}^{[0, 2]}$ is the identically zero deviation $0_{\mathbb{R}^{[0, 2]}}(x) = 0$, corresponding to uniform ambient equilibrium at $300\text{ K}$. To cancel the primary profile $T_1$ completely back to $0_{\mathbb{R}^{[0, 2]}}$, an active cooling jacket must apply the unique additive inverse of $T_1$, which by item 3 of *Proposition: Elementary Arithmetic Properties of Vector Spaces* equals $(-1)T_1$:
>$$
>\begin{gather}
>(-T_1)(x) = (-1)(12 - 4x) = -12 + 4x \quad \text{for all } x \in [0, 2] \tag{6}
>\end{gather}
>$$
>Adding step 6 to $T_1$ yields $(T_1 + (-T_1))(x) = (12 - 4x) + (-12 + 4x) = 0$ at every point along the rod.

>[!example]- Example: Baseband Signal Cancellation (Digital Signal Processing)
>**Premise:**
>In discrete-time digital communications, complex baseband waveforms sampled at integer instants $k \in \mathbb{N}$ form elements of the complex sequence space $\mathbb{C}^\infty = \mathbb{C}^{\mathbb{N}}$. Consider a transmitted pilot sequence $s = (s_1, s_2, s_3, \dots) \in \mathbb{C}^\infty$ and an interfering echo sequence $r = (r_1, r_2, r_3, \dots) \in \mathbb{C}^\infty$ defined for every $k \in \mathbb{N}$ by:
>$$
>\begin{gather}
>s_k := (2 + i)\left(\frac{i}{2}\right)^{k-1}, \qquad r_k := (1 - 3i)\left(\frac{i}{2}\right)^{k-1} \tag{7}
>\end{gather}
>$$
>Inspecting the first three samples of step 7 gives:
>$$
>\begin{align}
>s &= \left(2 + i,\; -\frac{1}{2} + i,\; -\frac{1}{2} - \frac{1}{4}i,\; \dots\right) \in \mathbb{C}^\infty \\[2mm]
>r &= \left(1 - 3i,\; \frac{3}{2} + \frac{1}{2}i,\; -\frac{1}{4} + \frac{3}{4}i,\; \dots\right) \in \mathbb{C}^\infty \tag{8}
>\end{align}
>$$
>
>**Problem Statement:**
>1. Compute the $k$-th entries of the received sum $s + r$ and the echo-subtracted difference $s - r = s + (-r)$ for every $k \in \mathbb{N}$.
>2. Suppose two receiver filter branches apply complex gains $a_1, a_2 \in \mathbb{C}$ to the pilot signal $s$ and their output difference vanishes identically across every sample index $k \in \mathbb{N}$ ($a_1 s - a_2 s = 0_{\mathbb{C}^\infty}$). Prove using the zero-product property that $a_1 = a_2$.
>3. Determine the exact complex gain $\lambda \in \mathbb{C}$ required to synthesize a scaled pilot copy $\lambda s$ that cancels the echo $r$ across the entire infinite sequence ($r + \lambda s = 0_{\mathbb{C}^\infty}$), and verify that $\lambda s$ equals the exact additive inverse $-r$ in $\mathbb{C}^\infty$.
>
>**Solution:**
>
>**Step 1: Entrywise Superposition and Subtraction:**
>By *Definition: Pointwise Function Spaces $V^S$, $\mathbb{F}^S$, and Sequence Space $\mathbb{F}^\infty$* and step 1, the received sum $s + r$ and echo-subtracted difference $s - r = s + (-r)$ have $k$-th entries:
>$$
>\begin{align}
>(s + r)_k &= \big((2 + i) + (1 - 3i)\big)\left(\frac{i}{2}\right)^{k-1} = (3 - 2i)\left(\frac{i}{2}\right)^{k-1} \\[2mm]
>(s - r)_k &= \big((2 + i) - (1 - 3i)\big)\left(\frac{i}{2}\right)^{k-1} = (1 + 4i)\left(\frac{i}{2}\right)^{k-1} \tag{9}
>\end{align}
>$$
>
>**Step 2: Zero-Product Criterion for Filter Gain Identification:**
>Because the output difference between the two receiver filter branches vanishes identically across every sample index $k \in \mathbb{N}$:
>$$
>\begin{gather}
>a_1 s - a_2 s = 0_{\mathbb{C}^\infty} \tag{10}
>\end{gather}
>$$
>By item 3 of *Proposition: Elementary Arithmetic Properties of Vector Spaces* and scalar distributivity, step 10 rewrites as:
>$$
>\begin{gather}
>a_1 s + (-1)(a_2 s) = a_1 s + (-a_2)s = (a_1 - a_2)s = 0_{\mathbb{C}^\infty} \tag{11}
>\end{gather}
>$$
>By item 5 of *Proposition: Elementary Arithmetic Properties of Vector Spaces* (the zero-product property), step 11 implies either $a_1 - a_2 = 0_{\mathbb{C}}$ or $s = 0_{\mathbb{C}^\infty}$. Because $s_1 = 2 + i \neq 0_{\mathbb{C}}$ in step 8, $s \neq 0_{\mathbb{C}^\infty}$; hence $a_1 - a_2 = 0_{\mathbb{C}}$, forcing $a_1 = a_2$. Even a single nonzero sample completely rules out distinct gains producing identical outputs.
>
>**Step 3: Exact Echo-Nulling Gain:**
>To synthesize a scaled pilot copy $\lambda s$ that cancels the echo $r$ across the entire infinite sequence ($r + \lambda s = 0_{\mathbb{C}^\infty}$), the complex gain $\lambda \in \mathbb{C}$ must satisfy $(1 - 3i) + \lambda(2 + i) = 0_{\mathbb{C}}$ at $k = 1$:
>$$
>\begin{gather}
>\lambda = -\frac{1 - 3i}{2 + i} = -\frac{(1 - 3i)(2 - i)}{(2 + i)(2 - i)} = -\frac{-1 - 7i}{5} = \frac{1}{5} + \frac{7}{5}i \in \mathbb{C} \tag{12}
>\end{gather}
>$$
>Multiplying $s_k$ by step 12 yields $\lambda s_k = \left(\frac{1}{5} + \frac{7}{5}i\right)(2 + i)\left(\frac{i}{2}\right)^{k-1} = (-1 + 3i)\left(\frac{i}{2}\right)^{k-1} = -r_k$ for every $k \in \mathbb{N}$, proving that $\lambda s$ equals the exact additive inverse $-r$ in $\mathbb{C}^\infty$.

>[!example]- Example: Steady Laminar Velocity Fields (Fluid Mechanics)
>**Premise:**
>Let $\Omega := \{(x, y, z) \in \mathbb{R}^3 : x^2 + y^2 < 4,\; 0 < z < 10\}$ denote the interior of a cylindrical conduit of radius $2\text{ m}$ and length $10\text{ m}$. At each point $(x, y, z) \in \Omega$, an incompressible steady fluid velocity is a vector in $V = \mathbb{R}^3$ (measured in $\text{m/s}$). By *Proposition: Vector Space Structure of Function Spaces $V^S$*, the collection $(\mathbb{R}^3)^\Omega$ of all vector-valued velocity fields $\mathbf{v} : \Omega \to \mathbb{R}^3$ forms a real vector space under pointwise addition and scalar multiplication.
>
>Consider an axial parabolic Poiseuille profile $\mathbf{v}_1 \in (\mathbb{R}^3)^\Omega$ and a rigid-swirl cross-drift profile $\mathbf{v}_2 \in (\mathbb{R}^3)^\Omega$ defined for all $(x, y, z) \in \Omega$ by:
>$$
>\begin{align}
>\mathbf{v}_1(x, y, z) &:= \big(0,\; 0,\; 4 - (x^2 + y^2)\big) \in \mathbb{R}^3 \\[2mm]
>\mathbf{v}_2(x, y, z) &:= (-0.5 y,\; 0.5 x,\; 0.2 x) \in \mathbb{R}^3 \tag{13}
>\end{align}
>$$
>
>**Problem Statement:**
>1. Compute the pointwise helical superposition $\mathbf{v}_1 + \mathbf{v}_2 \in (\mathbb{R}^3)^\Omega$ and evaluate it at the interior sample point $p = (1, 1, 5) \in \Omega$.
>2. Identify the additive identity (stagnant field) of $(\mathbb{R}^3)^\Omega$, compute the flow-reversal inverse $-(\mathbf{v}_1 + \mathbf{v}_2)$, and evaluate it at $p = (1, 1, 5)$.
>3. For scalars $\alpha = 1.5 \in \mathbb{R}$ and $\beta = -0.5 \in \mathbb{R}$, verify scalar distributivity $\big((\alpha + \beta)(\mathbf{v}_1 + \mathbf{v}_2)\big)(p) = \big(\alpha(\mathbf{v}_1 + \mathbf{v}_2)\big)(p) + \big(\beta(\mathbf{v}_1 + \mathbf{v}_2)\big)(p)$ at $p$.
>
>**Solution:**
>
>**Step 1: Pointwise Field Superposition:**
>Adding the two fields of step 13 pointwise produces a helical velocity field $\mathbf{v}_1 + \mathbf{v}_2 \in (\mathbb{R}^3)^\Omega$:
>$$
>\begin{gather}
>(\mathbf{v}_1 + \mathbf{v}_2)(x, y, z) = \big(-0.5 y,\; 0.5 x,\; 4 - (x^2 + y^2) + 0.2 x\big) \tag{14}
>\end{gather}
>$$
>At the interior sample point $p = (1, 1, 5) \in \Omega$ (satisfying $1^2 + 1^2 = 2 < 4$), $\mathbf{v}_1(p) = (0, 0, 2)$ and $\mathbf{v}_2(p) = (-0.5, 0.5, 0.2)$, so step 14 evaluates to $(\mathbf{v}_1 + \mathbf{v}_2)(p) = (-0.5, 0.5, 2.2)\text{ m/s}$.
>
>**Step 2: Zero Stagnant Field and Flow-Reversal Inverse:**
>The additive identity of $(\mathbb{R}^3)^\Omega$ is the stagnant field $0_{(\mathbb{R}^3)^\Omega}(x, y, z) := (0, 0, 0) = 0_{\mathbb{R}^3}$ for every $(x, y, z) \in \Omega$. By *Proposition: Vector Space Structure of Function Spaces $V^S$*, the flow-reversal inverse of step 14 is obtained pointwise as:
>$$
>\begin{gather}
>\big(-(\mathbf{v}_1 + \mathbf{v}_2)\big)(x, y, z) = \big(0.5 y,\; -0.5 x,\; (x^2 + y^2) - 4 - 0.2 x\big) \tag{15}
>\end{gather}
>$$
>Evaluating step 15 at $p = (1, 1, 5)$ gives $(0.5, -0.5, -2.2)$, whose coordinatewise sum with $(-0.5, 0.5, 2.2)$ is $0_{\mathbb{R}^3}$.
>
>**Step 3: Verification of Scalar Distributivity at $p$:**
>Let $\alpha = 1.5 \in \mathbb{R}$ and $\beta = -0.5 \in \mathbb{R}$. Because $\alpha + \beta = 1.0$, evaluating $\big((\alpha + \beta)(\mathbf{v}_1 + \mathbf{v}_2)\big)(p)$ directly gives $(-0.5, 0.5, 2.2)$. Scaling separately first produces:
>$$
>\begin{align}
>\big(\alpha(\mathbf{v}_1 + \mathbf{v}_2)\big)(p) &= 1.5(-0.5, 0.5, 2.2) = (-0.75, 0.75, 3.3) \\[2mm]
>\big(\beta(\mathbf{v}_1 + \mathbf{v}_2)\big)(p) &= -0.5(-0.5, 0.5, 2.2) = (0.25, -0.25, -1.1) \tag{16}
>\end{align}
>$$
>Adding the two vectors in step 16 gives $(-0.75 + 0.25,\; 0.75 - 0.25,\; 3.3 - 1.1) = (-0.5, 0.5, 2.2)$, confirming scalar distributivity in $(\mathbb{R}^3)^\Omega$.

>[!example]- Example: Quadrature Spatial Wave Amplitudes via Complexification (Optics)
>**Premise:**
>In monochromatic scalar wave optics over an optical cavity $[0, L]$, real-valued spatial field amplitudes belong to the real vector space $V = \mathbb{R}^{[0, L]}$. To model optical phase retardations, $V$ is embedded inside its complexification $V_{\mathbb{C}} = V \times V$, where an analytic field envelope $w = u + iv \in V_{\mathbb{C}}$ pairs an in-phase envelope $u \in V$ with a quadrature envelope $v \in V$.
>
>Consider the spatial envelopes $u, v \in \mathbb{R}^{[0, L]}$ defined for $x \in [0, L]$ by:
>$$
>\begin{gather}
>u(x) := 4\cos\!\left(\frac{\pi x}{L}\right), \qquad v(x) := 2\sin\!\left(\frac{\pi x}{L}\right) \tag{17}
>\end{gather}
>$$
>so that $w = u + iv \in V_{\mathbb{C}}$. From [[Chapter 5 - Complex Numbers and Elementary Functions]], a phase shift by angle $\phi \in \mathbb{R}$ corresponds to the unit-modulus complex scalar $e^{i\phi} = \cos\phi + i\sin\phi \in \mathbb{C}$.
>
>**Problem Statement:**
>1. Apply a quarter-wave-plate retardation of $\phi_1 = \pi / 3$ to $w$ via complex scalar multiplication in $V_{\mathbb{C}}$ to determine the transformed state $w_1 := e^{i\pi/3} w$.
>2. Pass $w_1$ through a second optical element imparting $\phi_2 = \pi / 6$, compute $e^{i\pi/6}(e^{i\pi/3} w)$, and verify consistency with scalar associativity $(e^{i\pi/6} e^{i\pi/3})w$.
>3. Evaluate the action of a pure real attenuation $r = 0.25 + 0i \in \mathbb{C}$ on an embedded zero-quadrature profile $u + i0_V$ in the real slice $V \times \{0_V\}$.
>
>**Solution:**
>
>**Step 1: Phase Retardation via Complex Scalar Multiplication:**
>Applying a quarter-wave-plate retardation of $\phi_1 = \pi / 3$ to $w$ scales $w$ by $e^{i\pi/3} = \frac{1}{2} + i\frac{\sqrt{3}}{2}$. By *Definition: Complexification of a Real Vector Space*, the transformed state $w_1 := e^{i\pi/3} w$ is:
>$$
>\begin{align}
>w_1 &= \left(\frac{1}{2} + \frac{\sqrt{3}}{2}i\right)(u + iv) = \left(\frac{1}{2}u - \frac{\sqrt{3}}{2}v\right) + i\left(\frac{1}{2}v + \frac{\sqrt{3}}{2}u\right) \\[2mm]
>&= \left[2\cos\!\left(\frac{\pi x}{L}\right) - \sqrt{3}\sin\!\left(\frac{\pi x}{L}\right)\right] + i\left[2\sqrt{3}\cos\!\left(\frac{\pi x}{L}\right) + \sin\!\left(\frac{\pi x}{L}\right)\right] \tag{18}
>\end{align}
>$$
>
>**Step 2: Sequential Phase Shift and Scalar Associativity:**
>Passing $w_1$ through a second optical element imparting $\phi_2 = \pi / 6$ scales step 18 by $e^{i\pi/6} = \frac{\sqrt{3}}{2} + \frac{1}{2}i$:
>$$
>\begin{align}
>\text{Re}(e^{i\pi/6} w_1) &= \frac{\sqrt{3}}{2}\left(\frac{1}{2}u - \frac{\sqrt{3}}{2}v\right) - \frac{1}{2}\left(\frac{1}{2}v + \frac{\sqrt{3}}{2}u\right) = \left(\frac{\sqrt{3}}{4} - \frac{\sqrt{3}}{4}\right)u - \left(\frac{3}{4} + \frac{1}{4}\right)v = -v \\[2mm]
>\text{Im}(e^{i\pi/6} w_1) &= \frac{\sqrt{3}}{2}\left(\frac{1}{2}v + \frac{\sqrt{3}}{2}u\right) + \frac{1}{2}\left(\frac{1}{2}u - \frac{\sqrt{3}}{2}v\right) = \left(\frac{3}{4} + \frac{1}{4}\right)u + \left(\frac{\sqrt{3}}{4} - \frac{\sqrt{3}}{4}\right)v = u \tag{19}
>\end{align}
>$$
>Substituting step 17 into step 19 yields:
>$$
>\begin{gather}
>e^{i\pi/6}(e^{i\pi/3} w) = -v + iu = -2\sin\!\left(\frac{\pi x}{L}\right) + i\,4\cos\!\left(\frac{\pi x}{L}\right) \tag{20}
>\end{gather}
>$$
>By *Proposition: Complex Vector Space Structure of the Complexification $V_{\mathbb{C}}$*, scalar associativity gives $e^{i\pi/6}(e^{i\pi/3} w) = (e^{i\pi/6} e^{i\pi/3})w = e^{i\pi/2} w = i(u + iv) = -v + iu$, matching step 20 identically.
>
>**Step 3: Real Embedding of Zero-Quadrature Profiles:**
>Under the real embedding $u \mapsto u + i0_V$, a pure real attenuation $r = 0.25 + 0i \in \mathbb{C}$ acts by $0.25(u + i0_V) = 0.25 u + i0_V = \cos(\pi x/L) + i0_V$, keeping the wave confined strictly to the real slice $V \times \{0_V\}$.

>[!example]- Example: Multiplicative Intensity Ratios versus Clipped Saturation (Acoustics)
>**Premise:**
>In architectural acoustics, strictly positive acoustic intensity ratios $u = I / I_{\text{ref}} \in (0, \infty)$ combine multiplicatively across cascaded gain stages and scale as powers under logarithmic decibel amplification. Define $V := (0, \infty)$ over $\mathbb{R}$ equipped with nonstandard operations $\oplus : V \times V \to V$ and $\odot : \mathbb{R} \times V \to V$:
>$$
>\begin{gather}
>u \oplus v := u \cdot v, \qquad a \odot u := u^a \quad \text{for all } u, v \in (0, \infty) \text{ and } a \in \mathbb{R} \tag{21}
>\end{gather}
>$$
>
>**Problem Statement:**
>1. Verify all six axioms of *Definition: Vector Space over $\mathbb{F}$* for $(V, \oplus, \odot)$ over $\mathbb{R}$, identify its additive identity $0_V$ and additive inverse of $u \in V$, and confirm vector distributivity for $u = 4$, $v = 25$, and $a = 0.5$ along with $0_{\mathbb{R}} \odot u = 0_V$ and $(-1) \odot u = u^{-1}$.
>2. Contrast $(V, \oplus, \odot)$ with a hardware-clipped acoustic intensity system on the bounded interval $W := [0, 100]$ (in $\text{W/m}^2$) governed by saturated addition $u \boxplus v := \min(u + v, 100)$ and clipped scaling $a \boxtimes u := \min\big(\max(au, 0), 100\big)$. Identify the additive identity $0_W$ and demonstrate explicit failures of the additive inverse axiom and both distributive laws.
>
>**Solution:**
>
>**Step 1: Axiomatic Verification of $(V, \oplus, \odot)$:**
>Every axiom of *Definition: Vector Space over $\mathbb{F}$* holds for step 21:
>- *Closure:* For $u, v > 0$ and $a \in \mathbb{R}$, both $uv > 0$ and $u^a > 0$ belong to $(0, \infty)$.
>- *Commutativity and Associativity:* $u \oplus v = uv = vu = v \oplus u$, $(u \oplus v) \oplus w = (uv)w = u(vw) = u \oplus (v \oplus w)$, and $(ab) \odot u = u^{ab} = (u^b)^a = a \odot (b \odot u)$.
>- *Additive Identity and Inverse:* The vector additive identity is $0_V := 1 \in (0, \infty)$, since $u \oplus 1 = u \cdot 1 = u$ for all $u > 0$. For each $u > 0$, the additive inverse is $u^{-1} = 1/u \in (0, \infty)$, since $u \oplus u^{-1} = u(1/u) = 1 = 0_V$.
>- *Multiplicative Identity and Distributivity:* $1 \odot u = u^1 = u$, $a \odot (u \oplus v) = (uv)^a = u^a v^a = (a \odot u) \oplus (a \odot v)$, and $(a + b) \odot u = u^{a+b} = u^a u^b = (a \odot u) \oplus (b \odot u)$.
>
>For numerical ratios $u = 4$ and $v = 25$ with exponent $a = 0.5$:
>$$
>\begin{gather}
>0.5 \odot (4 \oplus 25) = (100)^{0.5} = 10 = 2 \cdot 5 = (0.5 \odot 4) \oplus (0.5 \odot 25) \tag{22}
>\end{gather}
>$$
>Consistent with *Proposition: Elementary Arithmetic Properties of Vector Spaces*, multiplying by the scalar $0_{\mathbb{R}}$ yields $0_{\mathbb{R}} \odot u = u^0 = 1 = 0_V$, while $(-1) \odot u = u^{-1}$, confirming step 22 and the axiomatic identities inside a non-Euclidean arithmetic.
>
>**Step 2: Non-Example — Hardware-Clipped Acoustic Intensities:**
>An amplifier hardware limiter restricts acoustic intensities to the bounded interval $W := [0, 100]$ (in $\text{W/m}^2$) with saturated addition and clipped real scaling:
>$$
>\begin{gather}
>u \boxplus v := \min(u + v, 100), \qquad a \boxtimes u := \min\big(\max(au, 0), 100\big) \quad \text{for } u, v \in W,\; a \in \mathbb{R} \tag{23}
>\end{gather}
>$$
>Although $0_W := 0 \in W$ acts as an additive identity ($\min(u + 0, 100) = u$ for all $u \in [0, 100]$), $(W, \boxplus, \boxtimes)$ fails to be a real vector space on multiple axioms simultaneously:
>- *Failure of Additive Inverse:* For $u = 20 \in W$, every $w \in [0, 100]$ satisfies $20 \boxplus w = \min(20 + w, 100) \ge 20 > 0_W$, so $20$ has no additive inverse in $W$.
>- *Failure of Both Distributive Laws:* Taking $a = 0.5$, $u = 70$, and $v = 70$ in step 23 violates vector distributivity, while taking $a = 2$, $b = -1$, and $u = 70$ violates scalar distributivity:
>$$
>\begin{align}
>0.5 \boxtimes (70 \boxplus 70) &= 0.5 \boxtimes 100 = 50 \neq 70 = 35 \boxplus 35 = (0.5 \boxtimes 70) \boxplus (0.5 \boxtimes 70) \\[2mm]
>(2 + (-1)) \boxtimes 70 &= 1 \boxtimes 70 = 70 \neq 100 = 100 \boxplus 0 = (2 \boxtimes 70) \boxplus ((-1) \boxtimes 70) \tag{24}
>\end{align}
>$$
>Step 24 demonstrates concretely why nonlinear saturation destroys vector space structure even when closure on $W$ is artificially enforced by clipping.

