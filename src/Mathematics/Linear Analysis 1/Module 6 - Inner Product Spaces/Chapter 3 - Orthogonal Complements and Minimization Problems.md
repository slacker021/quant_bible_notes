---
dg-publish: true
---
# Orthogonal Complements and Minimization Problems
Prior chapters endowed vector spaces over $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ with [[Chapter 1 - Inner Products and Norms|inner products]] $\langle \cdot, \cdot \rangle$, induced norms $\|\cdot\|$, [[Chapter 2 - Orthonormal Bases|orthonormal bases]], and the Riesz representation theorem. Those tools resolve how vectors are measured and expanded within a single ambient space, yet optimization, regression, and linear operator inversion all pose a complementary structural question: given a subspace $U$ of an inner product space $V$, how does every vector $v \in V$ split orthogonally relative to $U$, which operator isolates the best approximation to $v$ inside $U$, and how can an inconsistent or underdetermined linear equation $Tx = b$ be solved as cleanly as possible when $T$ fails to be invertible? *Orthogonal complements*, *orthogonal projections*, and the *pseudoinverse* answer these questions uniformly across coordinate spaces, polynomial spaces, and linear operator algebras.

Throughout this chapter, $\mathbb{F}$ denotes either $\mathbb{R}$ or $\mathbb{C}$ as a [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]], $V$ and $W$ denote inner product spaces over $\mathbb{F}$ (not necessarily finite-dimensional unless explicitly stated), and $\langle \cdot, \cdot \rangle$ and $\|\cdot\|$ denote their [[Chapter 1 - Inner Products and Norms|inner products and induced norms]]. Building on [[Chapter 3 - Subspaces, Sums, and Direct Sums|direct sums]], [[Chapter 2 - Bases|bases]], [[Chapter 3 - Dimension|dimension]], [[Chapter 2 - Null Spaces and Ranges|null spaces and ranges]], [[Chapter 4 - Invertibility and Isomorphisms|isomorphisms]], [[Chapter 6 - Duality|duality]], [[Chapter 1 - Invariant Subspaces|invariant subspaces]], and [[Chapter 2 - Orthonormal Bases|orthonormal bases]], this chapter develops orthogonal complements and finite-dimensional orthogonal direct sums (together with their infinite-dimensional failure), orthogonal projections and their idempotent and invariant-subspace characterizations, a basis-free proof of the Riesz representation theorem, best subspace approximation, and the Moore–Penrose pseudoinverse for optimal least-squares and minimum-norm linear system solving.

---
# Orthogonal Complements and Direct-Sum Decompositions

### Orthogonal Complements and Elementary Lattice Properties
The [[Chapter 6 - Duality|annihilator]] $U^0 \subseteq V'$ collected all linear functionals vanishing on a subset $U \subseteq V$. Inside an inner product space $V$, replacing linear functionals by vectors via the pairing $u \mapsto \langle u, v \rangle$ selects the *orthogonal complement* of $U$ directly inside $V$:
$$
\begin{align}
& \textbf{Definition: Orthogonal Complement} \\[5mm]
& \quad \text{Let } V \text{ be an inner product space over } \mathbb{F}\text{, and let } U \subseteq V \text{ be a subset of } V. \\[2mm]
& \quad \text{The \textit{orthogonal complement} of } U \text{ in } V\text{, denoted by } U^\perp\text{, is the set of all vectors in } V \\[2mm]
& \quad \text{that are orthogonal to every vector in } U\text{:} \\[3.5mm]
& \qquad \qquad U^\perp := \{v \in V : \langle u, v \rangle = 0_{\mathbb{F}} \text{ for all } u \in U\}.
\end{align}
$$
Although $U^\perp$ depends on the ambient inner product space $V$ as well as on the subset $U$, the ambient space $V$ is fixed by context and omitted from the notation. Because orthogonality is symmetric ($\langle u, v \rangle = 0_{\mathbb{F}} \iff \langle v, u \rangle = 0_{\mathbb{F}}$), the condition $v \in U^\perp$ is equally characterized by $\langle v, u \rangle = 0_{\mathbb{F}}$ for all $u \in U$.

>[!danger]+ Intuition: The Perpendicular Annihilator Space
>Every element $u \in U$ acts as a linear probe measuring directional alignment inside $V$. Requiring $\langle u, v \rangle = 0_{\mathbb{F}}$ for all $u \in U$ filters out every state $v \in V$ that registers zero reading on all probes in $U$. Because imposing homogeneous linear equations preserves sums and scalar multiples, $U^\perp$ automatically forms a subspace of $V$ even when $U$ itself is an arbitrary discrete set of vectors.

##### Canonical Examples of Orthogonal Complements (Axler 6.47)
- **Single Point vs. Plane in $\mathbb{R}^3$:** If $V = \mathbb{R}^3$ and $U = \{(2, 3, 5)\}$ consists of a single point, then $U^\perp = \{(x, y, z) \in \mathbb{R}^3 : 2x + 3y + 5z = 0\}$ is the plane through the origin with normal vector $(2, 3, 5)$. Conversely, if $U = \{(x, y, z) \in \mathbb{R}^3 : 2x + 3y + 5z = 0\}$, then $U^\perp = \{(2t, 3t, 5t) : t \in \mathbb{R}\}$ is the perpendicular line through the origin.
- **Lines and Planes Through the Origin in $\mathbb{R}^3$:** More generally, if $U$ is a plane in $\mathbb{R}^3$ containing the origin, then $U^\perp$ is the line through the origin perpendicular to $U$; if $U$ is a line in $\mathbb{R}^3$ containing the origin, then $U^\perp$ is the plane through the origin perpendicular to $U$.
- **Coordinate Subspaces of $\mathbb{F}^5$:** If $V = \mathbb{F}^5$ and $U = \{(a, b, 0, 0, 0) \in \mathbb{F}^5 : a, b \in \mathbb{F}\}$, then $U^\perp = \{(0, 0, x, y, z) \in \mathbb{F}^5 : x, y, z \in \mathbb{F}\}$.
- **Partitioned Orthonormal Basis:** If $e_1, \dots, e_m, f_1, \dots, f_n$ is an orthonormal basis of $V$, then $\big(\operatorname{span}(e_1, \dots, e_m)\big)^\perp = \operatorname{span}(f_1, \dots, f_n)$.

Immediate consequences of the definition of the orthogonal complement mirror the inclusion-reversing and boundary laws of [[Chapter 6 - Duality|annihilators]], while replacing the dual ambient space with $V$ itself:
$$
\begin{align}
& \textbf{Proposition: Elementary Properties of Orthogonal Complements} \\[5mm]
& \quad \text{Let } V \text{ be an inner product space over } \mathbb{F}\text{, and let } U, G, H \subseteq V \text{ be subsets of } V. \text{ Then:} \\[3.5mm]
& \qquad \text{(a) } U^\perp \text{ is a subspace of } V. \\[2mm]
& \qquad \text{(b) } \{0_V\}^\perp = V. \\[2mm]
& \qquad \text{(c) } V^\perp = \{0_V\}. \\[2mm]
& \qquad \text{(d) } U \cap U^\perp \subseteq \{0_V\} \text{ (with equality when } U \text{ is a subspace of } V\text{).} \\[2mm]
& \qquad \text{(e) } G \subseteq H \implies H^\perp \subseteq G^\perp. \\[2mm]
& \qquad \text{(f) For any finite list } v_1, \dots, v_m \in V\text{, } \{v_1, \dots, v_m\}^\perp = \big(\operatorname{span}(v_1, \dots, v_m)\big)^\perp.
\end{align}
$$
(see [[Proof of Elementary Properties of Orthogonal Complements]])

### Finite-Dimensional Orthogonal Direct Sums and Infinite-Dimensional Obstructions
Every subspace $U$ of a finite-dimensional vector space $V$ admits infinitely many [[Chapter 2 - Bases|algebraic complements]] $W$ satisfying $V = U \oplus W$ as a [[Chapter 3 - Subspaces, Sums, and Direct Sums|direct sum]]. Inside an inner product space, the [[Chapter 2 - Orthonormal Bases|Gram–Schmidt procedure]] produces a canonical, geometrically distinguished complement whenever $U$ is finite-dimensional—even if the ambient space $V$ itself is infinite-dimensional:
$$
\begin{align}
& \textbf{Theorem: Direct-Sum Decomposition of a Subspace and Its Orthogonal Complement} \\[5mm]
& \quad \text{Let } V \text{ be an inner product space over } \mathbb{F}\text{, and let } U \text{ be a finite-dimensional subspace of } V. \text{ Then:} \\[3.5mm]
& \qquad \qquad V = U \oplus U^\perp.
\end{align}
$$
(see [[Proof of Direct-Sum Decomposition of a Subspace and Its Orthogonal Complement]])

Combining the [[Proof of Direct-Sum Decomposition of a Subspace and Its Orthogonal Complement|direct-sum decomposition of a subspace and its orthogonal complement]] with the [[Chapter 3 - Dimension|direct-sum dimension formula]] immediately determines $\dim U^\perp$ in finite dimensions:
$$
\begin{align}
& \textbf{Corollary: Dimension of the Orthogonal Complement} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional inner product space over } \mathbb{F}\text{, and let } U \text{ be a subspace of } V. \text{ Then:} \\[3.5mm]
& \qquad \qquad \dim U^\perp = \dim V - \dim U.
\end{align}
$$
(see [[Proof of Dimension of the Orthogonal Complement]])

Whereas an arbitrary subset $U$ satisfies $U \subseteq (U^\perp)^\perp$, taking the orthogonal complement twice recovers a finite-dimensional subspace $U$ identically:
$$
\begin{align}
& \textbf{Theorem: Double Orthogonal Complement Recovery} \\[5mm]
& \quad \text{Let } V \text{ be an inner product space over } \mathbb{F}\text{, and let } U \text{ be a finite-dimensional subspace of } V. \text{ Then:} \\[3.5mm]
& \qquad \qquad U = (U^\perp)^\perp.
\end{align}
$$
(see [[Proof of Double Orthogonal Complement Recovery]])

[[Proof of Double Orthogonal Complement Recovery|Double orthogonal complement recovery]] yields an indispensable criterion for proving that a finite-dimensional subspace $U$ fills the entire ambient space $V$: it suffices to verify that no nonzero vector in $V$ is orthogonal to $U$.
$$
\begin{align}
& \textbf{Corollary: Trivial Orthogonal Complement Criterion for Full Space} \\[5mm]
& \quad \text{Let } V \text{ be an inner product space over } \mathbb{F}\text{, and let } U \text{ be a finite-dimensional subspace of } V. \text{ Then:} \\[3.5mm]
& \qquad \qquad U^\perp = \{0_V\} \quad \Longleftrightarrow \quad U = V.
\end{align}
$$
(see [[Proof of Trivial Orthogonal Complement Criterion for Full Space]])

Finite-dimensionality of $U$ cannot be omitted from [[Proof of Direct-Sum Decomposition of a Subspace and Its Orthogonal Complement|direct-sum decomposition of a subspace and its orthogonal complement]], [[Proof of Double Orthogonal Complement Recovery|double orthogonal complement recovery]], or the [[Proof of Trivial Orthogonal Complement Criterion for Full Space|trivial orthogonal complement criterion for the full space]]. In infinite-dimensional inner product spaces, an infinite-dimensional proper subspace can be dense enough to annihilate every orthogonal vector while failing to equal $V$:
$$
\begin{align}
& \textbf{Proposition: Failure of Orthogonal Direct-Sum Decomposition in Infinite Dimensions} \\[5mm]
& \quad \text{Let } V := C([-1, 1], \mathbb{R}) \text{ be equipped with the } L^2 \text{ inner product } \langle f, g \rangle := \int_{-1}^1 f(x)g(x)\,dx, \\[2mm]
& \quad \text{and let } U := \{f \in V : f(0) = 0\}. \text{ Then } U \text{ is a proper subspace of } V \text{ satisfying:} \\[3.5mm]
& \qquad \text{(a) } U^\perp = \{0_V\}. \\[2mm]
& \qquad \text{(b) } V \neq U \oplus U^\perp, \quad (U^\perp)^\perp = V \neq U, \quad \text{and } U^\perp = \{0_V\} \text{ does not imply } U = V.
\end{align}
$$
(see [[Proof of Failure of Orthogonal Direct-Sum Decomposition in Infinite Dimensions]])

---
# Orthogonal Projections and Basis-Free Riesz Representation

### Definition and Core Operator Properties of Orthogonal Projections
By the [[Proof of Direct-Sum Decomposition of a Subspace and Its Orthogonal Complement|direct-sum decomposition of a subspace and its orthogonal complement]], whenever $U$ is a finite-dimensional subspace of an inner product space $V$, every vector $v \in V$ decomposes uniquely as $v = u + w$ with $u \in U$ and $w \in U^\perp$. Extracting the $U$-component $u$ defines the *orthogonal projection* onto $U$:
$$
\begin{align}
& \textbf{Definition: Orthogonal Projection} \\[5mm]
& \quad \text{Let } V \text{ be an inner product space over } \mathbb{F}\text{, and let } U \text{ be a finite-dimensional subspace of } V. \\[2mm]
& \quad \text{The \textit{orthogonal projection} of } V \text{ onto } U \text{ is the operator } P_U \in \mathcal{L}(V) \text{ defined as follows:} \\[2mm]
& \quad \text{for each } v \in V\text{, write } v = u + w \text{ with } u \in U \text{ and } w \in U^\perp\text{, and set:} \\[3.5mm]
& \qquad \qquad P_U v := u.
\end{align}
$$
Uniqueness of the representation $v = u + w$ guaranteed by $V = U \oplus U^\perp$ ensures that $P_U v$ is unambiguously well-defined for every $v \in V$, even when $V$ is infinite-dimensional.

>[!danger]+ Intuition: Perpendicular Shadow onto a Closed Subspace
>Think of $U$ as an illuminated screen inside $V$ and light rays arriving strictly perpendicular to $U$—that is, parallel to $U^\perp$. Any vector $v \in V$ casts a unique perpendicular shadow $P_U v$ onto $U$, discarding the perpendicular offset $w = v - P_U v \in U^\perp$. Because dropping perpendicularly along $U^\perp$ avoids any slant, the shadow $P_U v$ is never longer than $v$ itself ($\|P_U v\| \le \|v\|$) and acts as the identity on vectors already lying inside $U$.

##### Projection onto a One-Dimensional Subspace (Axler 6.56)
When $U = \operatorname{span}(u)$ for a single nonzero vector $u \in V \setminus \{0_V\}$, [[Proof of One-Dimensional Orthogonal Decomposition|one-dimensional orthogonal decomposition]] splits every $v \in V$ as $v = \frac{\langle v, u \rangle}{\|u\|^2}u + \big(v - \frac{\langle v, u \rangle}{\|u\|^2}u\big)$, where the first term lies in $U$ and the second lies in $U^\perp$. Consequently, the orthogonal projection onto $U = \operatorname{span}(u)$ is given explicitly by:
$$
\begin{gather}
P_U v = \frac{\langle v, u \rangle}{\|u\|^2}\,u \qquad \text{for every } v \in V. \tag{1}
\end{gather}
$$
Setting $v = u$ in step 1 gives $P_U u = u$, while taking $v \in \{u\}^\perp$ gives $P_U v = 0_V$.

Generalizing step 1 to an arbitrary finite-dimensional subspace $U \subseteq V$ yields twelve core algebraic, geometric, and metric properties of $P_U$, including its Fourier expansion in any orthonormal basis of $U$ and its identification with the Riesz representing vector of $u \mapsto \langle u, v \rangle$ restricted to $U$:
$$
\begin{align}
& \textbf{Theorem: Algebraic and Metric Properties of Orthogonal Projections} \\[5mm]
& \quad \text{Let } V \text{ be an inner product space over } \mathbb{F}\text{, and let } U \text{ be a finite-dimensional subspace of } V. \text{ Then:} \\[3.5mm]
& \qquad \text{(a) } P_U \in \mathcal{L}(V). \\[2mm]
& \qquad \text{(b) } P_U u = u \text{ for every } u \in U. \\[2mm]
& \qquad \text{(c) } P_U w = 0_V \text{ for every } w \in U^\perp. \\[2mm]
& \qquad \text{(d) } \operatorname{range} P_U = U. \\[2mm]
& \qquad \text{(e) } \operatorname{null} P_U = U^\perp. \\[2mm]
& \qquad \text{(f) } v - P_U v \in U^\perp \text{ for every } v \in V. \\[2mm]
& \qquad \text{(g) } P_U^2 = P_U \text{ (idempotence).} \\[2mm]
& \qquad \text{(h) } \|P_U v\| \le \|v\| \text{ for every } v \in V \text{ (non-expansiveness).} \\[2mm]
& \qquad \text{(i) For any orthonormal basis } e_1, \dots, e_m \text{ of } U \text{ and any } v \in V\text{, } P_U v = \sum_{k=1}^m \langle v, e_k \rangle e_k. \\[2mm]
& \qquad \text{(j) When } V \text{ is finite-dimensional, } P_{U^\perp} = I_V - P_U. \\[2mm]
& \qquad \text{(k) For finite-dimensional subspaces } X, Y \subseteq V\text{, } P_X P_Y = 0_{\mathcal{L}(V)} \text{ iff } \langle x, y \rangle = 0_{\mathbb{F}} \text{ for all } x \in X, \; y \in Y. \\[2mm]
& \qquad \text{(l) For each } v \in V\text{, } P_U v \text{ is the unique vector in } U \text{ representing } \varphi(u) := \langle u, v \rangle \text{ on } U \text{ via } \varphi(u) = \langle u, P_U v \rangle.
\end{align}
$$
(see [[Proof of Algebraic and Metric Properties of Orthogonal Projections]])

>[!example]- Example: Orthogonal Force and Reaction Decomposition in a Constrained Mechanical Linkage (Structural & Mechanical Engineering)
>In a four-degree-of-freedom spatial mechanism modeled over $\mathbb{R}^4$ with the Euclidean inner product, virtual admissible displacements are confined to the two-dimensional constraint subspace $U := \operatorname{span}(u_1, u_2)$, where
>$$
>\begin{gather}
>u_1 := (1, 2, 2, 0), \qquad u_2 := (2, -1, 0, 2). \tag{2}
>\end{gather}
>$$
>An external actuator applies the generalized load $f := (5, 2, 0, 5) \in \mathbb{R}^4$. Compute an orthonormal basis of $U$, resolve $f$ into its active generalized force $P_U f \in U$ and its zero-work constraint reaction $P_{U^\perp} f \in U^\perp$, and verify the Pythagorean energy conservation identity $\|P_U f\|^2 + \|P_{U^\perp} f\|^2 = \|f\|^2$.
>
>**Step 1 (Normalize the Constraint Basis):**
>Evaluating inner products on step 2 gives $\langle u_1, u_2 \rangle = 1(2) + 2(-1) + 2(0) + 0(2) = 0$, $\|u_1\|^2 = 1^2 + 2^2 + 2^2 + 0^2 = 9$, and $\|u_2\|^2 = 2^2 + (-1)^2 + 0^2 + 2^2 = 9$. Because $u_1$ and $u_2$ are already orthogonal with norm $3$, dividing by $3$ yields an orthonormal basis $e_1, e_2$ of $U$:
>$$
>\begin{gather}
>e_1 := \frac{1}{3}(1, 2, 2, 0), \qquad e_2 := \frac{1}{3}(2, -1, 0, 2). \tag{3}
>\end{gather}
>$$
>
>**Step 2 (Compute $P_U f$ and $P_{U^\perp} f$):**
>By part (i) of the [[Proof of Algebraic and Metric Properties of Orthogonal Projections|algebraic and metric properties of orthogonal projections]], evaluating the inner products against step 3 gives $\langle f, e_1 \rangle = \frac{1}{3}(5 + 4 + 0 + 0) = 3$ and $\langle f, e_2 \rangle = \frac{1}{3}(10 - 2 + 0 + 10) = 6$. Summing the components produces the active force $P_U f$:
>$$
>\begin{gather}
>P_U f = 3e_1 + 6e_2 = (1, 2, 2, 0) + 2(2, -1, 0, 2) = (5, 0, 2, 4). \tag{4}
>\end{gather}
>$$
>By part (j) of the same theorem, the constraint reaction is $P_{U^\perp} f = f - P_U f = (5, 2, 0, 5) - (5, 0, 2, 4) = (0, 2, -2, 1)$. Checking orthogonality against step 2 confirms $\langle P_{U^\perp} f, u_1 \rangle = 4 - 4 = 0$ and $\langle P_{U^\perp} f, u_2 \rangle = -2 + 2 = 0$, so $P_{U^\perp} f \in U^\perp$.
>
>**Step 3 (Verify Pythagorean Squared-Norm Conservation):**
>Computing the squared norms from step 4 gives $\|P_U f\|^2 = 5^2 + 0^2 + 2^2 + 4^2 = 45$ and $\|P_{U^\perp} f\|^2 = 0^2 + 2^2 + (-2)^2 + 1^2 = 9$, while $\|f\|^2 = 5^2 + 2^2 + 0^2 + 5^2 = 54 = 45 + 9$. Thus $\|P_U f\|^2 + \|P_{U^\perp} f\|^2 = \|f\|^2$, and $\|P_U f\| = \sqrt{45} < \sqrt{54} = \|f\|$ in agreement with part (h).

### Structural Characterizations and Invariant Subspaces
Every idempotent operator $P \in \mathcal{L}(V)$ ($P^2 = P$) on an arbitrary vector space induces an algebraic direct-sum decomposition $V = \operatorname{range} P \oplus \operatorname{null} P$ via its [[Chapter 2 - Null Spaces and Ranges|null space and range]], acting as the identity on $\operatorname{range} P$ and vanishing on $\operatorname{null} P$. However, an arbitrary idempotent projection is generally *oblique* ($\operatorname{null} P \neq (\operatorname{range} P)^\perp$) and can strictly expand norms ($\|Pv\| > \|v\|$). On a finite-dimensional inner product space, either perpendicularity between null space and range or the contraction bound $\|Pv\| \le \|v\|$ is necessary and sufficient to upgrade an idempotent operator $P$ into an orthogonal projection $P_U$:
$$
\begin{align}
& \textbf{Theorem: Structural Characterizations of Orthogonal Projections} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional inner product space over } \mathbb{F}\text{, and let } P \in \mathcal{L}(V). \\[2mm]
& \quad \text{The following three conditions are equivalent:} \\[3.5mm]
& \qquad \text{(a) There exists a subspace } U \subseteq V \text{ such that } P = P_U. \\[2mm]
& \qquad \text{(b) } P^2 = P \text{ and } \langle w, u \rangle = 0_{\mathbb{F}} \text{ for all } w \in \operatorname{null} P \text{ and all } u \in \operatorname{range} P \text{ (that is, } \operatorname{null} P \perp \operatorname{range} P\text{).} \\[2mm]
& \qquad \text{(c) } P^2 = P \text{ and } \|P v\| \le \|v\| \text{ for all } v \in V.
\end{align}
$$
(see [[Proof of Structural Characterizations of Orthogonal Projections]])

```easy-tikz
title $P(x_1, x_2) = (x_1 - 2x_2, 0)$ vs. $P_U(x_1, x_2) = (x_1, 0)$
xlabel $x_1$
ylabel $x_2$
show x from -3.6 to 2.8 and y from -2.7 to 2.8
axes in the middle
equal scale
size 12 x 8
plot circle(t) = (2.236068*cos(t), 2.236068*sin(t)), from t = 0 to 6.283185, in gray, dashed
draw a line from (-3.5, 0.0) to (2.5, 0.0) in teal, very thick
draw a line from (-3.3, -1.65) to (2.4, 1.2) in orange, dashed
draw an arrow from (0.0, 0.0) to (1.0, 2.0) in blue, very thick
draw an arrow from (0.0, 0.0) to (1.0, 0.0) in green, very thick
draw an arrow from (0.0, 0.0) to (-3.0, 0.0) in red, very thick
draw a segment from (1.0, 2.0) to (1.0, 0.0) in purple, thick
draw a segment from (1.0, 2.0) to (-3.0, 0.0) in orange, very thick
draw a segment from (0.8, 0.0) to (0.8, 0.2) in purple, thick
draw a segment from (0.8, 0.2) to (1.0, 0.2) in purple, thick
mark (1.0, 2.0), in blue, large
mark (1.0, 0.0), in green, large
mark (-3.0, 0.0), in red, large
write "$v = (1, 2), \\; \\|v\\| = \\sqrt{5}$" at (0.3, 2.45) in blue, right
write "$P_U v = (1, 0)$" at (0.25, -0.65) in green, right
write "$\\|P_U v\\| = 1 \\le \\|v\\|$" at (0.25, -1.15) in green, right
write "$Pv = (-3, 0)$" at (-3.45, -0.45) in red, right, small
write "$\\|Pv\\| = 3 > \\|v\\|$" at (-3.45, -0.85) in red, right, small
write "$U = \\operatorname{range} P$" at (2.7, 0.32) in teal, left
write "$\\operatorname{null} P = \\operatorname{span}((2, 1))$" at (-0.25, 1.78) in orange, left
write "$\\text{Circle of radius } \\|v\\|$" at (0.2, -2.42) in gray, right
```

A subspace $U \subseteq V$ is [[Chapter 1 - Invariant Subspaces|invariant]] under $T \in \mathcal{L}(V)$ when $T(U) \subseteq U$. Orthogonal projections express both single-subspace invariance and simultaneous invariance of $(U, U^\perp)$ purely through operator algebra:
$$
\begin{align}
& \textbf{Proposition: Invariant Subspaces via Orthogonal Projection Commutation} \\[5mm]
& \quad \text{Let } V \text{ be an inner product space over } \mathbb{F}\text{, let } T \in \mathcal{L}(V)\text{, and let } U \subseteq V \text{ be a finite-dimensional subspace.} \\[3.5mm]
& \qquad \text{(1) } U \text{ is invariant under } T \quad \Longleftrightarrow \quad P_U T P_U = T P_U. \\[2mm]
& \qquad \text{(2) When } V \text{ is finite-dimensional, both } U \text{ and } U^\perp \text{ are invariant under } T \quad \Longleftrightarrow \quad P_U T = T P_U.
\end{align}
$$
(see [[Proof of Invariant Subspaces via Orthogonal Projection Commutation]])

### Basis-Free Riesz Representation via Orthogonal Complements
The finite-dimensional Riesz representation theorem can be proved by expanding a linear functional $\varphi \in V'$ against an [[Chapter 2 - Orthonormal Bases|orthonormal basis]] $e_1, \dots, e_n$ to construct $v = \sum_{k=1}^n \overline{\varphi(e_k)}\,e_k$. Orthogonal complements yield an entirely basis-free proof: for any nonzero $\varphi \in V'$, the [[Proof of Dimension of the Orthogonal Complement|dimension formula for the orthogonal complement]] shows that $(\operatorname{null} \varphi)^\perp$ is one-dimensional, and scaling any nonzero vector $w \in (\operatorname{null} \varphi)^\perp$ by $\overline{\varphi(w)}/\|w\|^2$ constructs the unique representing vector directly. Moreover, this identification maps every orthonormal basis $e_1, \dots, e_n$ of $V$ directly to its [[Chapter 6 - Duality|dual basis]]:
$$
\begin{align}
& \textbf{Theorem: Riesz Representation Theorem via Orthogonal Complements (Basis-Free Proof)} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional inner product space over } \mathbb{F}. \text{ For each } v \in V\text{, define } \varphi_v \in V' \text{ by:} \\[3.5mm]
& \qquad \qquad \varphi_v(u) := \langle u, v \rangle \qquad \text{for every } u \in V. \\[3.5mm]
& \quad \text{Then the map } v \mapsto \varphi_v \text{ is a bijection from } V \text{ onto } V'\text{, which is linear when } \mathbb{F} = \mathbb{R} \\[2mm]
& \quad \text{and conjugate-linear when } \mathbb{F} = \mathbb{C}. \text{ Moreover, for any orthonormal basis } e_1, \dots, e_n \text{ of } V, \\[2mm]
& \quad \text{the dual basis of } e_1, \dots, e_n \text{ in } V' \text{ (in the sense of [[Chapter 6 - Duality]]) is precisely } \varphi_{e_1}, \dots, \varphi_{e_n}.
\end{align}
$$
(see [[Proof of the Riesz Representation Theorem via Orthogonal Complements]])

>[!warning]+ Warning: Non-Linearity of $v \mapsto \varphi_v$ over $\mathbb{C}$ and Failure of $V = U \oplus U^\perp$ in Infinite Dimensions
>Two structural restrictions govern the Riesz map and orthogonal complements:
>1. **Conjugate-Linearity of $v \mapsto \varphi_v$ over $\mathbb{C}$:** For $\lambda \in \mathbb{F}$ and $u, v \in V$, sesquilinearity yields $\varphi_{\lambda v}(u) = \langle u, \lambda v \rangle = \overline{\lambda}\langle u, v \rangle = (\overline{\lambda}\varphi_v)(u)$, so $\varphi_{\lambda v} = \overline{\lambda}\varphi_v$. When $\mathbb{F} = \mathbb{R}$, $\overline{\lambda} = \lambda$ and $v \mapsto \varphi_v$ is a linear isomorphism $V \cong V'$; when $\mathbb{F} = \mathbb{C}$, $v \mapsto \varphi_v$ is *not* linear unless $\lambda \in \mathbb{R}$, because complex conjugation intervenes whenever scalars are pulled out of the second slot.
>2. **Failure of $V = U \oplus U^\perp$ and $U = (U^\perp)^\perp$ in Infinite Dimensions:** As established by the [[Proof of Failure of Orthogonal Direct-Sum Decomposition in Infinite Dimensions|failure of orthogonal direct-sum decomposition in infinite dimensions]], an infinite-dimensional subspace $U \subsetneq V$ can satisfy $U^\perp = \{0_V\}$ without equaling $V$, breaking $V = U \oplus U^\perp$ and $(U^\perp)^\perp = U$ simultaneously and blocking the construction of $P_U$.

---
# Minimization Problems and Best Subspace Approximation

### Closest Vectors in Finite-Dimensional Subspaces
A central variational problem across approximation theory, signal processing, and numerical analysis asks: given a finite-dimensional subspace $U \subseteq V$ and a target vector $v \in V$, which vector $u \in U$ minimizes the distance $\|v - u\|$? Applying the Pythagorean theorem to the orthogonal decomposition $v - u = (v - P_U v) + (P_U v - u)$ proves that the orthogonal projection $P_U v$ is the *unique* global minimizer:
$$
\begin{align}
& \textbf{Theorem: Best Approximation in a Finite-Dimensional Subspace} \\[5mm]
& \quad \text{Let } V \text{ be an inner product space over } \mathbb{F}\text{, let } U \text{ be a finite-dimensional subspace of } V\text{,} \\[2mm]
& \quad \text{let } v \in V\text{, and let } u \in U. \text{ Then:} \\[3.5mm]
& \qquad \qquad \|v - P_U v\| \le \|v - u\|, \\[3.5mm]
& \quad \text{with equality if and only if } u = P_U v.
\end{align}
$$
(see [[Proof of Best Approximation in a Finite-Dimensional Subspace]])

```easy-tikz
title $\text{Orthogonal Direct Sum and Best Approximation}$
xlabel $x_1$
ylabel $x_2$
show x from -0.8 to 5.4 and y from -0.7 to 3.6
axes in the middle
equal scale
size 12 x 8
draw a line from (-0.6, 0.0) to (5.1, 0.0) in teal, very thick
draw a line from (0.0, -0.5) to (0.0, 3.3) in purple, dashed
draw an arrow from (0.0, 0.0) to (2.6, 2.6) in blue, very thick
draw an arrow from (0.0, 0.0) to (2.6, 0.0) in green, very thick
draw an arrow from (2.6, 0.0) to (2.6, 2.6) in purple, very thick
draw a segment from (0.0, 2.6) to (2.6, 2.6) in purple, dashed
draw a segment from (2.6, 0.0) to (4.6, 0.0) in orange, very thick
draw a segment from (4.6, 0.0) to (2.6, 2.6) in red, very thick
draw a segment from (2.6, 0.28) to (2.88, 0.28) in purple, thick
draw a segment from (2.88, 0.28) to (2.88, 0.0) in purple, thick
mark (2.6, 2.6), in blue, large
mark (2.6, 0.0), in green, large
mark (4.6, 0.0), in orange, large
mark (0.0, 2.6), in purple, large
write "$v$" at (1.15, 1.45) in blue, left
write "$P_U v$" at (1.35, -0.35) in green, below
write "$u \\in U$" at (4.6, -0.35) in orange, below
write "$w = v - P_U v \\in U^\\perp$" at (2.1, 2.75) in purple, left
write "$v - P_U v$" at (2.52, 1.4) in purple, left
write "$P_U v - u$" at (3.6, -0.35) in orange, below
write "$v - u$" at (3.75, 1.45) in red, right
write "$U$" at (4.95, 0.2) in teal, above
```

>[!danger]+ Intuition: Pythagoras Forces Uniqueness of the Perpendicular Foot
>Because $v - P_U v$ lies in $U^\perp$ while $P_U v - u$ lies in $U$, the three points $v$, $P_U v$, and $u$ always form a right triangle with its right angle pinned at $P_U v$. Consequently, $\|v - u\|^2 = \|v - P_U v\|^2 + \|P_U v - u\|^2$: moving away from the perpendicular foot $P_U v$ to any other $u \in U$ adds the strictly positive squared hypotenuse increment $\|P_U v - u\|^2 > 0$, making $P_U v$ the strictly closest point in $U$ to $v$.

Combining [[Proof of Best Approximation in a Finite-Dimensional Subspace|best approximation in a finite-dimensional subspace]] with the orthonormal-basis formula in part (i) of the [[Proof of Algebraic and Metric Properties of Orthogonal Projections|algebraic and metric properties of orthogonal projections]] yields concrete global polynomial approximations that outperform local Taylor expansions across entire intervals:

##### Least-Squares Polynomial Approximation of $\sin x$ vs. Taylor Truncation (Axler 6.63)
Consider finding a real polynomial $u \in \mathcal{P}_5(\mathbb{R})$ of degree at most $5$ that minimizes the $L^2$ squared deviation $\int_{-\pi}^{\pi} |\sin x - u(x)|^2\,dx$ on $[-\pi, \pi]$. Equipping $V := C([-\pi, \pi], \mathbb{R})$ with the inner product
$$
\begin{gather}
\langle f, g \rangle := \int_{-\pi}^{\pi} f(x)g(x)\,dx, \tag{5}
\end{gather}
$$
applying the [[Chapter 2 - Orthonormal Bases|Gram–Schmidt procedure]] to $1, x, x^2, x^3, x^4, x^5$ in step 5 produces an orthonormal basis $e_1, \dots, e_6$ of $U := \mathcal{P}_5(\mathbb{R})$. Evaluating $P_U v = \sum_{k=1}^6 \langle v, e_k \rangle e_k$ for $v(x) := \sin x$ gives the unique best $L^2$ approximation on $[-\pi, \pi]$ (with exact $\pi$-rational coefficients rounded to six significant figures):
$$
\begin{gather}
u(x) = 0.987862x - 0.155271x^3 + 0.00564312x^5. \tag{6}
\end{gather}
$$
Compare step 6 against the degree-$5$ Taylor polynomial $p(x) := x - \frac{x^3}{3!} + \frac{x^5}{5!}$ centered at $0$. While $p(x)$ matches derivatives locally near $x = 0$, its error grows rapidly for $|x| > 2$: at $x = 3$, $|\sin 3 - p(3)| \approx 0.4$, whereas the global orthogonal projection in step 6 satisfies $|\sin 3 - u(3)| \approx 0.001$—improving accuracy near the boundary by roughly two orders of magnitude.

>[!example]- Example: Best Quadratic Calibration of an Exponential Optical Absorbance Curve (Chemical Engineering / Spectroscopy)
>In Beer–Lambert spectrophotometric decay calibration over normalized path length $x \in [0, 1]$, an instrument's true transmittance profile is $v(x) := e^{-x}$ inside $V := C([0, 1], \mathbb{R})$ endowed with the $L^2$ inner product $\langle f, g \rangle := \int_0^1 f(x)g(x)\,dx$. Approximate $v$ as closely as possible in $L^2$ norm within the quadratic calibration subspace $U := \mathcal{P}_2(\mathbb{R})$ by computing $P_U v$ and the exact minimum $L^2$ residual $\|v - P_U v\|$.
>
>**Step 1 (Deploy the Shifted Legendre Orthonormal Basis of $\mathcal{P}_2(\mathbb{R})$):**
>Applying [[Chapter 2 - Orthonormal Bases|Gram–Schmidt]] to $1, x, x^2$ on $[0, 1]$ gives the shifted Legendre orthonormal basis $e_1, e_2, e_3$ of $U = \mathcal{P}_2(\mathbb{R})$:
>$$
>\begin{gather}
>e_1(x) = 1, \qquad e_2(x) = \sqrt{3}\,(2x - 1), \qquad e_3(x) = \sqrt{5}\,(6x^2 - 6x + 1). \tag{7}
>\end{gather}
>$$
>
>**Step 2 (Compute Orthogonal Projection Coefficients):**
>Using [[Chapter 2 - Linearity, Additivity, and Monotonicity of the Integral|linearity of the integral]] for the exponential moments $\int_0^1 e^{-x}\,dx = 1 - e^{-1}$, $\int_0^1 x e^{-x}\,dx = 1 - 2e^{-1}$, and $\int_0^1 x^2 e^{-x}\,dx = 2 - 5e^{-1}$, pairing $v(x) = e^{-x}$ with step 7 yields:
>$$
>\begin{gather}
>\langle v, e_1 \rangle = 1 - e^{-1}, \qquad \langle v, e_2 \rangle = \sqrt{3}\,(1 - 3e^{-1}), \qquad \langle v, e_3 \rangle = \sqrt{5}\,(7 - 19e^{-1}). \tag{8}
>\end{gather}
>$$
>By part (i) of the [[Proof of Algebraic and Metric Properties of Orthogonal Projections|algebraic and metric properties of orthogonal projections]] and [[Proof of Best Approximation in a Finite-Dimensional Subspace|best approximation in a finite-dimensional subspace]], the unique closest quadratic polynomial $P_U v \in \mathcal{P}_2(\mathbb{R})$ is:
>$$
>\begin{gather}
>(P_U v)(x) = \sum_{k=1}^3 \langle v, e_k \rangle e_k(x) = (33 - 87e^{-1}) + (-204 + 552e^{-1})x + (210 - 570e^{-1})x^2. \tag{9}
>\end{gather}
>$$
>
>**Step 3 (Evaluate Exact Minimum $L^2$ Approximation Error):**
>The squared norm of $v$ is $\|v\|^2 = \int_0^1 e^{-2x}\,dx = \frac{1 - e^{-2}}{2}$. Because $v - P_U v \perp P_U v$, the Pythagorean theorem and Parseval's identity on step 8 give $\|P_U v\|^2 = \sum_{k=1}^3 |\langle v, e_k \rangle|^2 = 249 - 1350e^{-1} + 1833e^{-2}$. Subtracting yields the exact squared minimum error:
>$$
>\begin{gather}
>\|v - P_U v\|^2 = \|v\|^2 - \|P_U v\|^2 = \frac{1 - e^{-2}}{2} - \big(249 - 1350e^{-1} + 1833e^{-2}\big) \approx 3.7671 \times 10^{-6}, \tag{10}
>\end{gather}
>$$
>so the optimal root-mean-square error is $\|v - P_U v\| \approx 0.001941$, establishing sub-$0.2\%$ quadratic fidelity over $[0, 1]$.

---
# The Pseudoinverse and Optimal Linear Systems

### Canonical Bijection and Definition of the Pseudoinverse
Consider a linear equation $Tx = b$ where $T \in \mathcal{L}(V, W)$ and $b \in W$. If $T$ is invertible, the unique solution is $x = T^{-1}b$; when $T$ fails to be injective or surjective, $T^{-1}$ does not exist. Nevertheless, restricting $T$ to the orthogonal complement $(\operatorname{null} T)^\perp$ strips away the non-injective kernel while preserving the full range of $T$, producing a canonical [[Chapter 4 - Invertibility and Isomorphisms|linear isomorphism]]:
$$
\begin{align}
& \textbf{Lemma: Bijective Restriction of a Linear Map to the Orthogonal Complement of Its Null Space} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional inner product space over } \mathbb{F}\text{, let } W \text{ be an inner product space over } \mathbb{F}\text{,} \\[2mm]
& \quad \text{and let } T \in \mathcal{L}(V, W). \text{ Then the restriction } T|_{(\operatorname{null} T)^\perp} \text{ is a linear isomorphism} \\[2mm]
& \quad \text{from } (\operatorname{null} T)^\perp \text{ onto } \operatorname{range} T.
\end{align}
$$
(see [[Proof of Bijective Restriction of a Linear Map to the Orthogonal Complement of Its Null Space]])

Because $V$ is finite-dimensional, $\operatorname{range} T \subseteq W$ is also finite-dimensional, so both $P_{\operatorname{range} T} \in \mathcal{L}(W)$ and $(T|_{(\operatorname{null} T)^\perp})^{-1} : \operatorname{range} T \to (\operatorname{null} T)^\perp$ are well-defined. Composing them produces the *pseudoinverse* (or *Moore–Penrose inverse*) of $T$:
$$
\begin{align}
& \textbf{Definition: Pseudoinverse (Moore–Penrose Inverse) of a Linear Map} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional inner product space over } \mathbb{F}\text{, let } W \text{ be an inner product space over } \mathbb{F}\text{,} \\[2mm]
& \quad \text{and let } T \in \mathcal{L}(V, W). \text{ The \textit{pseudoinverse}} \text{ (or \textit{Moore–Penrose inverse}) of } T\text{,} \\[2mm]
& \quad \text{denoted by } T^\dagger \in \mathcal{L}(W, V)\text{, is the linear map from } W \text{ to } V \text{ defined by:} \\[3.5mm]
& \qquad \qquad T^\dagger w := \big(T|_{(\operatorname{null} T)^\perp}\big)^{-1} P_{\operatorname{range} T} w \qquad \text{for every } w \in W.
\end{align}
$$
By the definition of the pseudoinverse of a linear map, if $w \in (\operatorname{range} T)^\perp$, then $P_{\operatorname{range} T} w = 0_W$ and hence $T^\dagger w = 0_V$; if $w \in \operatorname{range} T$, then $T^\dagger w$ is the unique vector in $(\operatorname{null} T)^\perp$ satisfying $T(T^\dagger w) = w$.

>[!danger]+ Intuition: Four-Subspace Routing via Orthogonal Slicing
>Every linear map $T \in \mathcal{L}(V, W)$ splits the domain into $V = (\operatorname{null} T)^\perp \oplus \operatorname{null} T$ and the codomain into $W = \operatorname{range} T \oplus (\operatorname{range} T)^\perp$, collapsing $\operatorname{null} T$ to zero and mapping $(\operatorname{null} T)^\perp$ bijectively onto $\operatorname{range} T$. Running this correspondence in reverse takes any $w \in W$, discards its unreachable component in $(\operatorname{range} T)^\perp$ by projecting orthogonally onto $\operatorname{range} T$ via $P_{\operatorname{range} T}$, and lifts that shadow back across the isomorphism $(T|_{(\operatorname{null} T)^\perp})^{-1}$ into the minimum-length preimage inside $(\operatorname{null} T)^\perp$.

```easy-tikz
title Four-Subspace Routing of $T^\dagger$
xlabel $x_1$
ylabel $x_2$
show x from 0.0 to 12.6 and y from 0.0 to 6.8
axes on the edges
equal scale
size 12 x 8
draw a segment from (0.6, 1.0) to (4.6, 1.0) in gray, very thick
draw a segment from (4.6, 1.0) to (4.6, 3.1) in gray, very thick
draw a segment from (0.6, 3.1) to (0.6, 1.0) in gray, very thick
draw a segment from (0.6, 3.1) to (4.6, 3.1) in teal, very thick
draw a segment from (4.6, 3.1) to (4.6, 5.6) in teal, very thick
draw a segment from (4.6, 5.6) to (0.6, 5.6) in teal, very thick
draw a segment from (0.6, 5.6) to (0.6, 3.1) in teal, very thick
draw a segment from (8.0, 1.0) to (12.0, 1.0) in red, very thick
draw a segment from (12.0, 1.0) to (12.0, 3.1) in red, very thick
draw a segment from (8.0, 3.1) to (8.0, 1.0) in red, very thick
draw a segment from (8.0, 3.1) to (12.0, 3.1) in blue, very thick
draw a segment from (12.0, 3.1) to (12.0, 5.6) in blue, very thick
draw a segment from (12.0, 5.6) to (8.0, 5.6) in blue, very thick
draw a segment from (8.0, 5.6) to (8.0, 3.1) in blue, very thick
write "$V = (\\operatorname{null} T)^\\perp \\oplus \\operatorname{null} T$" at (2.6, 5.95) in teal, above
write "$W = \\operatorname{range} T \\oplus (\\operatorname{range} T)^\\perp$" at (10.0, 5.95) in blue, above
write "$(\\operatorname{null} T)^\\perp$" at (1.5, 4.8) in teal
write "$\\operatorname{null} T$" at (1.6, 1.95) in gray, below
write "$\\operatorname{range} T$" at (8.85, 4.8) in blue
write "$(\\operatorname{range} T)^\\perp$" at (9.0, 3.05) in red, below
mark (2.6, 4.15), in teal, large
mark (10.3, 4.15), in blue, large
mark (10.3, 1.95), in red, large
write "$T^\\dagger w$" at (2.35, 4.15) in teal, left
write "$P_{\\operatorname{range} T} w$" at (10.3, 4.35) in blue, above
write "$w \\in W$" at (10.3, 1.75) in red, below
draw an arrow from (10.3, 2.15) to (10.3, 3.95) in red, very thick
write "$P_{\\operatorname{range} T}$" at (10.5, 2.65) in red, right
draw an arrow from (4.75, 4.65) to (7.85, 4.65) in teal, very thick
draw an arrow from (7.85, 4.15) to (4.75, 4.15) in blue, very thick
write "$T|_{(\\operatorname{null} T)^\\perp} \\text{ (iso.)}$" at (6.3, 4.88) in teal
write "$(T|_{(\\operatorname{null} T)^\\perp})^{-1}$" at (6.3, 4.0) in blue, below
draw an arrow from (4.75, 1.85) to (7.85, 3.45) in gray, dashed
write "$T(\\operatorname{null} T) = \\{0_W\\}$" at (6.3, 1.95) in gray, below
write "$T^\\dagger\\big((\\operatorname{range} T)^\\perp\\big) = \\{0_V\\}$" at (6.3, 0.08) in red
```

Just like ordinary inverses, $T^\dagger$ obeys clean composition, null-range, involution, and reflexive identities—and whenever $T$ is already an orthogonal projection, $P_U^\dagger = P_U$:
$$
\begin{align}
& \textbf{Theorem: Algebraic Properties of the Pseudoinverse} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional inner product space over } \mathbb{F}\text{, let } W \text{ be an inner product space over } \mathbb{F}\text{,} \\[2mm]
& \quad \text{and let } T \in \mathcal{L}(V, W). \text{ Then:} \\[3.5mm]
& \qquad \text{(a) If } T \text{ is invertible, then } T^\dagger = T^{-1}. \\[2mm]
& \qquad \text{(b) } T T^\dagger = P_{\operatorname{range} T}. \\[2mm]
& \qquad \text{(c) } T^\dagger T = P_{(\operatorname{null} T)^\perp}. \\[2mm]
& \qquad \text{(d) } T = T P_{(\operatorname{null} T)^\perp} = P_{\operatorname{range} T} T. \\[2mm]
& \qquad \text{(e) } \operatorname{null} T^\dagger = (\operatorname{range} T)^\perp \text{ and } \operatorname{range} T^\dagger = (\operatorname{null} T)^\perp. \\[2mm]
& \qquad \text{(f) } T T^\dagger T = T \text{ and } T^\dagger T T^\dagger = T^\dagger. \\[2mm]
& \qquad \text{(g) When } W \text{ is finite-dimensional, } (T^\dagger)^\dagger = T. \\[2mm]
& \qquad \text{(h) For any subspace } U \subseteq V\text{, } P_U^\dagger = P_U.
\end{align}
$$
(see [[Proof of Algebraic Properties of the Pseudoinverse]])

In particular, parts (b) and (c) of the [[Proof of Algebraic Properties of the Pseudoinverse|algebraic properties of the pseudoinverse]] immediately recover one-sided inverses: if $T$ is surjective ($\operatorname{range} T = W$), then $T T^\dagger = I_W$; if $T$ is injective ($\operatorname{null} T = \{0_V\}$), then $T^\dagger T = I_V$.

### Least-Squares Fits and Minimum-Norm Solutions
The set of all exact solutions to a consistent linear equation $Tx = b_0$ forms an [[Chapter 5 - Products and Quotients of Vector Spaces|affine translate]] $x_0 + \operatorname{null} T$. When $Tx = b$ may be either inconsistent or underdetermined, the [[Proof of Optimal Least-Squares and Minimum-Norm Solution via the Pseudoinverse|optimal least-squares and minimum-norm solution via the pseudoinverse]] establishes that $x = T^\dagger b$ simultaneously accomplishes two nested optimizations: first, $T^\dagger b$ belongs to the affine translate $T^\dagger b + \operatorname{null} T$ of all vectors minimizing the residual norm $\|Tx - b\|$; second, among all such least-squares minimizers in $T^\dagger b + \operatorname{null} T$, $T^\dagger b$ is the *unique* vector of smallest norm $\|x\|$:
$$
\begin{align}
& \textbf{Theorem: Optimal Least-Squares and Minimum-Norm Solution via the Pseudoinverse} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional inner product space over } \mathbb{F}\text{, let } W \text{ be an inner product space over } \mathbb{F}\text{,} \\[2mm]
& \quad \text{let } T \in \mathcal{L}(V, W)\text{, and let } b \in W. \text{ Then:} \\[3.5mm]
& \qquad \text{(a) For all } x \in V\text{,} \\[3.5mm]
& \qquad \qquad \|T(T^\dagger b) - b\| \le \|Tx - b\|, \\[3.5mm]
& \qquad \quad \text{with equality if and only if } x \in T^\dagger b + \operatorname{null} T. \\[3.5mm]
& \qquad \text{(b) If } x \in T^\dagger b + \operatorname{null} T\text{, then:} \\[3.5mm]
& \qquad \qquad \|T^\dagger b\| \le \|x\|, \\[3.5mm]
& \qquad \quad \text{with equality if and only if } x = T^\dagger b.
\end{align}
$$
(see [[Proof of Optimal Least-Squares and Minimum-Norm Solution via the Pseudoinverse]])

##### Explicit Pseudoinverse of a Rank-Deficient Map $\mathbb{F}^4 \to \mathbb{F}^3$ (Axler 6.71)
Let $T \in \mathcal{L}(\mathbb{F}^4, \mathbb{F}^3)$ be defined by $T(a, b, c, d) := (a + b + c, 2c + d, 0)$, which is neither injective nor surjective. Then $\operatorname{range} T = \{(x, y, 0) : x, y \in \mathbb{F}\}$, so $P_{\operatorname{range} T}(x, y, z) = (x, y, 0)$, while $\operatorname{null} T = \{(a, b, c, d) \in \mathbb{F}^4 : a + b + c = 0 \text{ and } 2c + d = 0\}$ has basis $(-1, 1, 0, 0), (-1, 0, 1, -2)$. For any $(x, y, z) \in \mathbb{F}^3$, the vector $(a, b, c, d) = T^\dagger(x, y, z) = (T|_{(\operatorname{null} T)^\perp})^{-1}(x, y, 0)$ is uniquely pinned down by requiring $T(a, b, c, d) = (x, y, 0)$ together with orthogonality to both basis vectors of $\operatorname{null} T$:
$$
\begin{gather}
a + b + c = x, \qquad 2c + d = y, \qquad -a + b = 0, \qquad -a + c - 2d = 0. \tag{11}
\end{gather}
$$
Solving the linear system in step 11 gives $a = \frac{1}{11}(5x - 2y)$, $b = \frac{1}{11}(5x - 2y)$, $c = \frac{1}{11}(x + 4y)$, and $d = \frac{1}{11}(-2x + 3y)$, yielding:
$$
\begin{gather}
T^\dagger(x, y, z) = \frac{1}{11}(5x - 2y, \, 5x - 2y, \, x + 4y, \, -2x + 3y). \tag{12}
\end{gather}
$$
Applying $T$ to step 12 produces:
$$
\begin{gather}
T\big(T^\dagger(x, y, z)\big) = (x, y, 0) = P_{\operatorname{range} T}(x, y, z), \tag{13}
\end{gather}
$$
illustrating part (b) of the [[Proof of Algebraic Properties of the Pseudoinverse|algebraic properties of the pseudoinverse]] directly.

>[!example]- Example: Overdetermined Trilateration Range-Offset Fitting via $T^\dagger$ (Geodesy & Satellite Navigation)
>In linearized planar differential GNSS surveying, a receiver's horizontal position correction $x = (x_1, x_2) \in \mathbb{R}^2$ is monitored by three reference beacons whose linearized range-offset model defines an injective, non-surjective linear map $T \in \mathcal{L}(\mathbb{R}^2, \mathbb{R}^3)$:
>$$
>\begin{gather}
>T(x_1, x_2) := (x_1 + 3x_2, \, 2x_1 + 3x_2, \, 2x_1). \tag{14}
>\end{gather}
>$$
>Construct $T^\dagger \in \mathcal{L}(\mathbb{R}^3, \mathbb{R}^2)$ explicitly via the definition of the pseudoinverse of a linear map, then compute the optimal least-squares position estimate $T^\dagger b$ and minimum residual norm $\|T(T^\dagger b) - b\|$ for the noisy range measurement $b := (1, 11, 2) \in \mathbb{R}^3$.
>
>**Step 1 (Orthonormal Basis of $\operatorname{range} T$ and Formula for $P_{\operatorname{range} T}$):**
>From step 14, $\operatorname{range} T = \operatorname{span}(c_1, c_2)$ where $c_1 := T(1, 0) = (1, 2, 2)$ and $c_2 := T(0, 1) = (3, 3, 0)$. Since $c_1, c_2$ are linearly independent, $\operatorname{null} T = \{0_{\mathbb{R}^2}\}$ and $(\operatorname{null} T)^\perp = \mathbb{R}^2$. Applying Gram–Schmidt to $c_1, c_2$ gives $\|c_1\| = 3$, $f_1 := \frac{1}{3}(1, 2, 2)$, and $w_2 := c_2 - \langle c_2, f_1 \rangle f_1 = (3, 3, 0) - 3 \cdot \frac{1}{3}(1, 2, 2) = (2, 1, -2)$ with $\|w_2\| = 3$, producing the orthonormal basis:
>$$
>\begin{gather}
>f_1 = \frac{1}{3}(1, 2, 2) = \frac{1}{3}c_1, \qquad f_2 = \frac{1}{3}(2, 1, -2) = \frac{1}{3}(c_2 - c_1). \tag{15}
>\end{gather}
>$$
>For any $y = (y_1, y_2, y_3) \in \mathbb{R}^3$, part (i) of the [[Proof of Algebraic and Metric Properties of Orthogonal Projections|algebraic and metric properties of orthogonal projections]] and step 15 give:
>$$
>\begin{gather}
>P_{\operatorname{range} T} y = \langle y, f_1 \rangle f_1 + \langle y, f_2 \rangle f_2 = \frac{y_1 + 2y_2 + 2y_3}{9}c_1 + \frac{2y_1 + y_2 - 2y_3}{9}(c_2 - c_1) = \frac{-y_1 + y_2 + 4y_3}{9}c_1 + \frac{2y_1 + y_2 - 2y_3}{9}c_2. \tag{16}
>\end{gather}
>$$
>
>**Step 2 (Evaluate $T^\dagger$ via $(T|_{(\operatorname{null} T)^\perp})^{-1} P_{\operatorname{range} T}$):**
>Because $T(x_1, x_2) = x_1 c_1 + x_2 c_2$ is an isomorphism from $(\operatorname{null} T)^\perp = \mathbb{R}^2$ onto $\operatorname{range} T = \operatorname{span}(c_1, c_2)$, reading the $c_1$- and $c_2$-coefficients directly off step 16 yields the explicit pseudoinverse:
>$$
>\begin{gather}
>T^\dagger(y_1, y_2, y_3) = \frac{1}{9}(-y_1 + y_2 + 4y_3, \; 2y_1 + y_2 - 2y_3). \tag{17}
>\end{gather}
>$$
>
>**Step 3 (Compute Least-Squares Estimate and Minimum Residual Norm for $b = (1, 11, 2)$):**
>Substituting $b = (1, 11, 2)$ into step 17 gives $T^\dagger b = \frac{1}{9}(-1 + 11 + 8, \, 2 + 11 - 4) = (2, 1)$. Evaluating $T(T^\dagger b)$ via step 14 yields $T(2, 1) = (5, 7, 4)$, so the residual vector is $T(T^\dagger b) - b = (4, -4, 2)$. Checking orthogonality confirms $\langle (4, -4, 2), c_1 \rangle = 4 - 8 + 4 = 0$ and $\langle (4, -4, 2), c_2 \rangle = 12 - 12 = 0$, verifying $T(T^\dagger b) - b \in (\operatorname{range} T)^\perp$. By part (a) of the [[Proof of Optimal Least-Squares and Minimum-Norm Solution via the Pseudoinverse|optimal least-squares and minimum-norm solution theorem]], the unique best-fit position correction is $x = (2, 1)$ with minimum residual norm $\|T(2, 1) - b\| = \sqrt{4^2 + (-4)^2 + 2^2} = 6$.

>[!example]- Example: Minimum-Norm Joint-Velocity Inversion for a Redundant Planar Manipulator (Robotics / Kinematics)
>A three-joint redundant robotic arm operating at a fixed configuration maps joint angular velocities $q = (q_1, q_2, q_3) \in \mathbb{R}^3$ to planar end-effector velocities $v = (v_x, v_y) \in \mathbb{R}^2$ via the surjective, non-injective differential kinematics map $T \in \mathcal{L}(\mathbb{R}^3, \mathbb{R}^2)$:
>$$
>\begin{gather}
>T(q_1, q_2, q_3) := (2q_1 + q_2 - q_3, \; q_1 - q_2 + 2q_3). \tag{18}
>\end{gather}
>$$
>Characterize $\operatorname{null} T$ and $(\operatorname{null} T)^\perp$, derive a closed-form formula for $T^\dagger \in \mathcal{L}(\mathbb{R}^2, \mathbb{R}^3)$, and find the unique minimum-norm joint velocity achieving the target end-effector velocity $b := (4, 5) \in \mathbb{R}^2$.
>
>**Step 1 (Determine $\operatorname{null} T$ and $(\operatorname{null} T)^\perp$):**
>Setting $T(q_1, q_2, q_3) = (0, 0)$ in step 18 requires $2q_1 + q_2 - q_3 = 0$ and $q_1 - q_2 + 2q_3 = 0$. Adding the two equations gives $3q_1 + q_3 = 0$, so $q_3 = -3q_1$ and $q_2 = q_1 + 2q_3 = -5q_1$. Thus:
>$$
>\begin{gather}
>\operatorname{null} T = \operatorname{span}\big((1, -5, -3)\big), \qquad (\operatorname{null} T)^\perp = \{(q_1, q_2, q_3) \in \mathbb{R}^3 : q_1 - 5q_2 - 3q_3 = 0\}. \tag{19}
>\end{gather}
>$$
>
>**Step 2 (Invert $T|_{(\operatorname{null} T)^\perp}$ to Construct $T^\dagger$):**
>Because $T$ is surjective, $\operatorname{range} T = \mathbb{R}^2$ and $P_{\operatorname{range} T} = I_{\mathbb{R}^2}$. Thus for any $(v_x, v_y) \in \mathbb{R}^2$, the vector $(q_1, q_2, q_3) = T^\dagger(v_x, v_y)$ is the unique triple satisfying $T(q_1, q_2, q_3) = (v_x, v_y)$ together with the $(\operatorname{null} T)^\perp$ condition from step 19:
>$$
>\begin{gather}
>2q_1 + q_2 - q_3 = v_x, \qquad q_1 - q_2 + 2q_3 = v_y, \qquad q_1 - 5q_2 - 3q_3 = 0. \tag{20}
>\end{gather}
>$$
>Adding the first two equations in step 20 yields $q_3 = v_x + v_y - 3q_1$, and substituting into the second gives $q_2 = 2v_x + v_y - 5q_1$. Inserting both expressions into $q_1 - 5q_2 - 3q_3 = 0$ gives $q_1 - 5(2v_x + v_y - 5q_1) - 3(v_x + v_y - 3q_1) = 35q_1 - 13v_x - 8v_y = 0$, whence:
>$$
>\begin{gather}
>T^\dagger(v_x, v_y) = \frac{1}{35}(13v_x + 8v_y, \; 5v_x - 5v_y, \; -4v_x + 11v_y). \tag{21}
>\end{gather}
>$$
>
>**Step 3 (Verify Minimum-Norm Solution for $b = (4, 5)$):**
>Evaluating step 21 at $b = (4, 5)$ gives $T^\dagger(4, 5) = \big(\frac{92}{35}, -\frac{1}{7}, \frac{39}{35}\big)$. Checking step 18 confirms $T\big(\frac{92}{35}, -\frac{5}{35}, \frac{39}{35}\big) = \big(\frac{184 - 5 - 39}{35}, \frac{92 + 5 + 78}{35}\big) = (4, 5)$, while the null-space inner product gives $\frac{92}{35} - 5\big(-\frac{1}{7}\big) - 3\big(\frac{39}{35}\big) = \frac{92 + 25 - 117}{35} = 0$. Every other joint velocity realizing $(4, 5)$ belongs to the affine translate $T^\dagger(4, 5) + \operatorname{span}\big((1, -5, -3)\big)$, and by part (b) of the [[Proof of Optimal Least-Squares and Minimum-Norm Solution via the Pseudoinverse|optimal least-squares and minimum-norm solution theorem]], $T^\dagger(4, 5)$ uniquely minimizes joint-velocity energy $\|q\|^2$.

>[!example]- Example: Orthogonal Factor Decomposition and Minimum-Norm Portfolio Replication (Quantitative Finance / Statistical Arbitrage)
>Consider a four-asset equity universe modeled in $\mathbb{R}^4$ under the Euclidean inner product.
>
>**Part A (Factor vs. Idiosyncratic Return Separation):** Two systematic risk factors (market and size-tilt) span the factor subspace $U := \operatorname{span}(f_1, f_2) \subseteq \mathbb{R}^4$, where $f_1 := \frac{1}{2}(1, 1, 1, 1)$ and $f_2 := \frac{1}{2}(1, -1, 1, -1)$ form an orthonormal list ($\langle f_1, f_2 \rangle = 0$, $\|f_1\| = \|f_2\| = 1$). Given an observed asset return vector $r := (5, 1, 3, -1) \in \mathbb{R}^4$, separate $r$ into its systematic factor exposure $P_U r$ and its factor-neutral idiosyncratic alpha residual $P_{U^\perp} r$. By parts (i) and (j) of the [[Proof of Algebraic and Metric Properties of Orthogonal Projections|algebraic and metric properties of orthogonal projections]], $\langle r, f_1 \rangle = \frac{1}{2}(5 + 1 + 3 - 1) = 4$ and $\langle r, f_2 \rangle = \frac{1}{2}(5 - 1 + 3 + 1) = 4$, giving:
>$$
>\begin{gather}
>P_U r = 4f_1 + 4f_2 = (4, 0, 4, 0), \qquad P_{U^\perp} r = r - P_U r = (1, 1, -1, -1). \tag{22}
>\end{gather}
>$$
>From step 22, $\langle P_{U^\perp} r, f_1 \rangle = \langle P_{U^\perp} r, f_2 \rangle = 0$, and total return variance decomposes orthogonally as $\|r\|^2 = 36 = 32 + 4 = \|P_U r\|^2 + \|P_{U^\perp} r\|^2$.
>
>**Part B (Minimum-Norm Replicating Portfolio under a Degenerate Factor Map):** Suppose portfolio weights $w = (w_1, w_2, w_3, w_4) \in \mathbb{R}^4$ generate three style-basket exposures via the non-injective, non-surjective linear map $T \in \mathcal{L}(\mathbb{R}^4, \mathbb{R}^3)$:
>$$
>\begin{gather}
>T(w_1, w_2, w_3, w_4) := (w_1 + w_2, \; w_3 + w_4, \; 2w_1 + 2w_2 - w_3 - w_4). \tag{23}
>\end{gather}
>$$
>Compute $T^\dagger \in \mathcal{L}(\mathbb{R}^3, \mathbb{R}^4)$ and the optimal minimum-leverage replicating portfolio $T^\dagger b$ for the infeasible exposure target $b := (4, 1, 1) \in \mathbb{R}^3$.
>
>**Step 1 (Decompose Domain and Codomain Orthogonally):**
>From step 23, $\operatorname{null} T = \{(a, -a, c, -c) : a, c \in \mathbb{R}\}$ (redundant intra-pair long–short spreads), so $(\operatorname{null} T)^\perp = \{(w_1, w_1, w_3, w_3) : w_1, w_3 \in \mathbb{R}\}$. In the codomain, $\operatorname{range} T = \{(x, y, 2x - y) : x, y \in \mathbb{R}\}$, whose orthogonal complement is the one-dimensional line $(\operatorname{range} T)^\perp = \operatorname{span}\big((2, -1, -1)\big)$ of squared norm $\|(2, -1, -1)\|^2 = 6$. Applying part (j) of the [[Proof of Algebraic and Metric Properties of Orthogonal Projections|algebraic and metric properties of orthogonal projections]] together with step 1 yields $P_{\operatorname{range} T} = I_{\mathbb{R}^3} - P_{(\operatorname{range} T)^\perp}$:
>$$
>\begin{gather}
>P_{\operatorname{range} T}(x, y, z) = (x, y, z) - \frac{2x - y - z}{6}(2, -1, -1) = \left(\frac{x + y + z}{3}, \; \frac{2x + 5y - z}{6}, \; \frac{2x - y + 5z}{6}\right). \tag{24}
>\end{gather}
>$$
>
>**Step 2 (Construct $T^\dagger$ and Evaluate $T^\dagger b$):**
>For any $(x, y, z) \in \mathbb{R}^3$, writing $P_{\operatorname{range} T}(x, y, z) = (u, v, 2u - v)$ from step 24 and solving $T(w_1, w_1, w_3, w_3) = (2w_1, 2w_3, 4w_1 - 2w_3) = (u, v, 2u - v)$ inside $(\operatorname{null} T)^\perp$ gives $w_1 = \frac{u}{2}$ and $w_3 = \frac{v}{2}$, hence:
>$$
>\begin{gather}
>T^\dagger(x, y, z) = \left(\frac{x + y + z}{6}, \; \frac{x + y + z}{6}, \; \frac{2x + 5y - z}{12}, \; \frac{2x + 5y - z}{12}\right). \tag{25}
>\end{gather}
>$$
>Evaluating step 25 at $b = (4, 1, 1)$ gives $T^\dagger b = (1, 1, 1, 1)$ with $T(T^\dagger b) = (2, 2, 2) = P_{\operatorname{range} T}(4, 1, 1)$ and residual $T(T^\dagger b) - b = (-2, 1, 1) \in (\operatorname{range} T)^\perp$. By the [[Proof of Optimal Least-Squares and Minimum-Norm Solution via the Pseudoinverse|optimal least-squares and minimum-norm solution theorem]], $w = (1, 1, 1, 1)$ achieves the minimum tracking error $\|T(1, 1, 1, 1) - b\| = \sqrt{6}$ while minimizing gross quadratic portfolio leverage $\|w\|^2 = 4$ across the entire optimal affine set $(1, 1, 1, 1) + \operatorname{null} T$.
