---
dg-publish: true
---
# Inner Products and Norms
Modules 1 through 5 developed the algebraic architecture of vector spaces over $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$, the invariants of basis and dimension, the theory of linear maps, matrices, quotients, and duality, the factorization of polynomials, and the spectral structure of invariant subspaces and operators. Throughout those investigations, vector spaces supported addition and scalar multiplication, yet lacked intrinsic notions of length, distance, angle, and perpendicularity. In Euclidean geometry, those metric features govern projections, energy minimization, and geometric congruence; lifting them onto arbitrary real and complex vector spaces requires equipping a vector space with an *inner product*.

Throughout this chapter, $\mathbb{F}$ denotes either $\mathbb{R}$ or $\mathbb{C}$ in the sense of [[Chapter 1 - Scalar Fields and Coordinate Spaces]], $V$ and $W$ denote vector spaces over $\mathbb{F}$ (not necessarily finite-dimensional unless explicitly stated), and complex conjugation $\overline{\lambda}$ and modulus $|\lambda|$ on $\mathbb{C}$ follow [[Chapter 1 - Polynomials and Factorization]]. Building upon [[Chapter 2 - Axiomatic Vector Spaces and Elementary Properties]], [[Chapter 1 - Vector Space of Linear Maps]], [[Chapter 2 - Null Spaces and Ranges]], and [[Chapter 5 - Products and Quotients of Vector Spaces]], this chapter establishes inner products, induced norms, orthogonality, the Pythagorean theorem, one-dimensional orthogonal decomposition, the Cauchy–Schwarz inequality, the triangle and parallelogram laws, real and complex polarization, the Jordan–von Neumann characterization of inner-product norms, and uniqueness of closest points on midpoint-convex sets.

---
# Inner Products

### From Euclidean Dot Products to Inner Product Spaces
On $\mathbb{R}^2$ and $\mathbb{R}^3$, arrows anchored at the origin carry a natural Euclidean length: the length of $(a, b) \in \mathbb{R}^2$ is $\sqrt{a^2 + b^2}$, and the length of $(a, b, c) \in \mathbb{R}^3$ is $\sqrt{a^2 + b^2 + c^2}$. Generalizing this quantity to $\mathbb{R}^n$ assigns to each coordinate vector $x = (x_1, \dots, x_n) \in \mathbb{R}^n$ the Euclidean length $\sqrt{x_1^2 + \cdots + x_n^2}$. Because the square root operation destroys linearity, it is algebraically superior to extract the underlying bilinear pairing whose diagonal recovers squared length—namely, the *dot product*:
$$
\begin{align}
& \textbf{Definition: Dot Product on }\mathbb{R}^n \\[5mm]
& \quad \text{Let } n \text{ be a positive integer. For } x = (x_1, \dots, x_n) \in \mathbb{R}^n \text{ and } y = (y_1, \dots, y_n) \in \mathbb{R}^n, \\[2mm]
& \quad \text{the \textit{dot product} of } x \text{ and } y\text{, denoted by } x \cdot y \in \mathbb{R}\text{, is defined by:} \\[3.5mm]
& \qquad \qquad x \cdot y := x_1 y_1 + x_2 y_2 + \cdots + x_n y_n = \sum_{k=1}^n x_k y_k.
\end{align}
$$

To extend the dot product seamlessly to complex vector spaces, the complex modulus identity $|z_k|^2 = z_k \overline{z_k}$ from [[Chapter 1 - Polynomials and Factorization]] dictates the required modification. On $\mathbb{C}^n$, a nonnegative real squared length for $z = (z_1, \dots, z_n)$ cannot equal $z_1^2 + \cdots + z_n^2$, because $i^2 = -1 < 0$; instead, $|z_1|^2 + \cdots + |z_n|^2 = z_1 \overline{z_1} + \cdots + z_n \overline{z_n}$. Pairing two vectors $w = (w_1, \dots, w_n)$ and $z = (z_1, \dots, z_n)$ in $\mathbb{C}^n$ via $w_1 \overline{z_1} + \cdots + w_n \overline{z_n}$ preserves linearity in $w$ while reversing the order of arguments conjugates the value. With the convention that for $\lambda \in \mathbb{C}$, the inequalities $\lambda \ge 0$ and $\lambda > 0$ assert that $\lambda$ is real and satisfies $\lambda \ge 0$ or $\lambda > 0$ respectively, abstracting these properties defines an *inner product* on an arbitrary vector space over $\mathbb{F}$:
$$
\begin{align}
& \textbf{Definition: Inner Product and Inner Product Space} \\[5mm]
& \quad \text{Let } V \text{ be a vector space over } \mathbb{F}. \text{ An \textit{inner product} on } V \text{ is a function } \langle \cdot, \cdot \rangle : V \times V \to \mathbb{F} \\[2mm]
& \quad \text{assigning to each ordered pair } (u, v) \in V \times V \text{ a scalar } \langle u, v \rangle \in \mathbb{F} \text{ and satisfying the following five axioms:} \\[3.5mm]
& \qquad \text{1. \textit{Positivity:}} \quad \langle v, v \rangle \ge 0 \text{ for all } v \in V. \\[2mm]
& \qquad \text{2. \textit{Definiteness:}} \quad \langle v, v \rangle = 0_{\mathbb{F}} \text{ if and only if } v = 0_V. \\[2mm]
& \qquad \text{3. \textit{Additivity in the First Slot:}} \quad \langle u + v, w \rangle = \langle u, w \rangle + \langle v, w \rangle \text{ for all } u, v, w \in V. \\[2mm]
& \qquad \text{4. \textit{Homogeneity in the First Slot:}} \quad \langle \lambda u, v \rangle = \lambda \langle u, v \rangle \text{ for all } \lambda \in \mathbb{F} \text{ and all } u, v \in V. \\[2mm]
& \qquad \text{5. \textit{Conjugate Symmetry:}} \quad \langle u, v \rangle = \overline{\langle v, u \rangle} \text{ for all } u, v \in V. \\[3.5mm]
& \quad \text{When } \mathbb{F} = \mathbb{R}\text{, every scalar equals its own complex conjugate, so conjugate symmetry simplifies to \textit{symmetry}:} \\[2mm]
& \qquad \qquad \langle u, v \rangle = \langle v, u \rangle \qquad \text{for all } u, v \in V. \\[3.5mm]
& \quad \text{An \textit{inner product space} is a vector space } V \text{ over } \mathbb{F} \text{ equipped with a specified inner product } \langle \cdot, \cdot \rangle \text{ on } V. \\[2mm]
& \quad \text{Unless explicitly stated otherwise, whenever } \mathbb{F}^n \text{ is treated as an inner product space, it is endowed with the} \\[2mm]
& \quad \text{\textit{Euclidean inner product} } \langle (w_1, \dots, w_n), (z_1, \dots, z_n) \rangle := \sum_{k=1}^n w_k \overline{z_k}.
\end{align}
$$

A function $\langle \cdot, \cdot \rangle : V \times V \to \mathbb{F}$ that is linear in its first argument and conjugate-linear in its second argument (or vice versa) is said to exhibit *sesquilinearity* (from the Latin prefix *sesqui-*, meaning "one and a half," reflecting full linearity in one slot and conjugate-linearity in the other). Every inner product over $\mathbb{C}$ is sesquilinear, whereas over $\mathbb{R}$ sesquilinearity reduces to *bilinearity*.

>[!danger]+ Intuition: Inner Products as Directional Measurement Probes
>An inner product operates like a calibrated geometric probe inside a vector space $V$. Fixing a reference vector $v \in V$ turns $u \mapsto \langle u, v \rangle$ into a linear detector that measures the signed (or complex-phased) component of any state $u$ aligned with $v$. Pairing a vector with itself via $\langle v, v \rangle$ measures squared intrinsic intensity, which must stay strictly positive for every nonzero state (positivity and definiteness) so that no nontrivial state can register zero self-intensity.

>[!warning]+ Warning: Mathematicians' vs. Physicists' Slot Conventions and Failed Axioms
>Two structural pitfalls recur when working with inner products:
>1. **Slot Convention Between Mathematics and Physics:** Under *Definition: Inner Product and Inner Product Space*, the inner product is linear in the first slot and conjugate-linear in the second slot ($\langle \lambda u, \mu v \rangle = \lambda \overline{\mu}\langle u, v \rangle$). Many quantum mechanics and physics texts adopt the opposite convention—conjugate-linear in the first slot ("bra" $\langle u \rvert$) and linear in the second slot ("ket" $\lvert v \rangle$), giving $\langle \lambda u \mid \mu v \rangle = \overline{\lambda}\mu \langle u \mid v \rangle$. Whenever translating formulas across disciplines, the conjugate slot must be checked explicitly.
>2. **Failure of Individual Inner-Product Axioms:** None of the axioms in *Definition: Inner Product and Inner Product Space* is redundant. For instance, the map $((x_1, x_2), (y_1, y_2)) \mapsto |x_1 y_1| + |x_2 y_2|$ on $\mathbb{R}^2$ satisfies positivity, definiteness, and symmetry, yet fails both additivity and homogeneity in the first slot: for $u = (1, 0)$, $v = (-1, 0)$, and $w = (1, 0)$, $\langle u + v, w \rangle = 0 \neq 2 = \langle u, w \rangle + \langle v, w \rangle$, and $\langle (-1)u, w \rangle = 1 \neq -1 = -\langle u, w \rangle$. Conversely, the map $((x_1, x_2, x_3), (y_1, y_2, y_3)) \mapsto x_1 y_1 + x_3 y_3$ on $\mathbb{R}^3$ satisfies positivity, first-slot linearity, and symmetry, yet fails definiteness because $(0, 1, 0) \neq 0_{\mathbb{R}^3}$ yields self-product $0$.

### Canonical Examples and Analytic Well-Definedness
Because inner product axioms require only vector-space operations and scalar conjugation, inner products arise naturally across finite-dimensional coordinate spaces, weighted spaces, continuous function spaces, and polynomial spaces:

##### Canonical Realizations of Inner Product Spaces
1. **Euclidean Inner Product on $\mathbb{F}^n$:** Defining $\langle w, z \rangle := w_1 \overline{z_1} + \cdots + w_n \overline{z_n}$ for $w = (w_1, \dots, w_n)$ and $z = (z_1, \dots, z_n)$ in $\mathbb{F}^n$ recovers the dot product on $\mathbb{R}^n$ when $\mathbb{F} = \mathbb{R}$.
2. **Positively Weighted Inner Product on $\mathbb{F}^n$:** For any positive real weights $c_1, \dots, c_n > 0$, setting $\langle w, z \rangle := c_1 w_1 \overline{z_1} + \cdots + c_n w_n \overline{z_n}$ defines a valid inner product on $\mathbb{F}^n$ that stretches coordinates anisotropically.
3. **$L^2$-Type Inner Product on $C([-1, 1], \mathbb{R})$:** On the vector space of continuous real-valued functions on $[-1, 1]$, setting $\langle f, g \rangle := \int_{-1}^1 f(x) g(x) \, dx$ defines an inner product.
4. **Sobolev-Type Inner Product on $\mathcal{P}(\mathbb{R})$:** On the space of real polynomials $\mathcal{P}(\mathbb{R})$, setting $\langle p, q \rangle := p(0) q(0) + \int_{-1}^1 p'(x) q'(x) \, dx$ defines an inner product pairing boundary values with derivative energy.
5. **Exponentially Weighted Laguerre Inner Product on $\mathcal{P}(\mathbb{R})$:** On $\mathcal{P}(\mathbb{R})$, setting $\langle p, q \rangle := \int_0^\infty p(x) q(x) e^{-x} \, dx$ defines an inner product over the unbounded half-line $[0, \infty)$.

>[!info]+ Remark: Well-Definedness of Integral Inner Products
>Checking that the integral pairings above satisfy *Definition: Inner Product and Inner Product Space* invokes results from Real Analysis:
>- On $[-1, 1]$, if $f$ and $g$ are continuous, their product $fg$ is continuous and therefore Riemann integrable by [[Chapter 1 - Definition of the Integral and Description of the Set of Integrable Functions]]. Positivity follows from monotonicity of the integral applied to $f^2 \ge 0$. For definiteness, if $\int_{-1}^1 (f(x))^2 \, dx = 0$ and $f(x_0) \neq 0$ at some $x_0 \in [-1, 1]$, continuity forces $(f(x))^2 \ge \frac{1}{2}(f(x_0))^2 > 0$ on a subinterval of positive length, contradicting $\int_{-1}^1 (f(x))^2 \, dx = 0$; hence $f$ vanishes identically. Similarly, for $\langle p, q \rangle := p(0)q(0) + \int_{-1}^1 p'q'$, $\langle p, p \rangle = 0$ forces both $p(0) = 0$ and $p' = 0$ on $[-1, 1]$, making $p$ constant and therefore identically $0$.
>- On $[0, \infty)$, for any $p, q \in \mathcal{P}(\mathbb{R})$, polynomial growth of $|p(x)q(x)|$ is dominated as $x \to \infty$ by the decay of $e^{-x}$ (for every degree $m \ge 0$, $x^m e^{-x/2} \to 0$), so $\int_0^\infty |p(x)q(x)| e^{-x} \, dx$ converges absolutely by comparison with $\int_0^\infty e^{-x/2} \, dx = 2$ in [[Chapter 4 - Improper Integrals]]. Positivity and definiteness follow because $(p(x))^2 e^{-x} \ge 0$ is continuous with $e^{-x} > 0$ everywhere on $[0, \infty)$.

### Algebraic Properties, Pullbacks, Products, and Complexifications
From additivity and homogeneity in the first slot together with conjugate symmetry, the algebraic behavior of the second slot and the vanishing of products with $0_V$ follow immediately:
$$
\begin{align}
& \textbf{Proposition: Elementary Algebraic Properties of an Inner Product} \\[5mm]
& \quad \text{Let } V \text{ be an inner product space over } \mathbb{F}. \text{ Then:} \\[3.5mm]
& \qquad \text{1. For each fixed } v \in V\text{, the map } u \mapsto \langle u, v \rangle \text{ belongs to } \mathcal{L}(V, \mathbb{F}) \text{ (is a linear functional on } V\text{).} \\[2mm]
& \qquad \text{2. } \langle 0_V, v \rangle = 0_{\mathbb{F}} \text{ for every } v \in V. \\[2mm]
& \qquad \text{3. } \langle v, 0_V \rangle = 0_{\mathbb{F}} \text{ for every } v \in V. \\[2mm]
& \qquad \text{4. \textit{Additivity in the Second Slot:}} \quad \langle u, v + w \rangle = \langle u, v \rangle + \langle u, w \rangle \text{ for all } u, v, w \in V. \\[2mm]
& \qquad \text{5. \textit{Conjugate Homogeneity in the Second Slot:}} \quad \langle u, \lambda v \rangle = \overline{\lambda}\langle u, v \rangle \text{ for all } \lambda \in \mathbb{F} \text{ and all } u, v \in V.
\end{align}
$$
(see [[Proof of Elementary Algebraic Properties of an Inner Product]])

Inner products can be transported backward across injective linear maps from a target inner product space, formed coordinatewise on finite Cartesian products ([[Chapter 5 - Products and Quotients of Vector Spaces]]), and extended canonically from a real inner product space $V$ to its complexification $V_{\mathbb{C}}$ ([[Chapter 2 - Axiomatic Vector Spaces and Elementary Properties]]):
$$
\begin{align}
& \textbf{Proposition: Pullback Inner Product under Linear Maps} \\[5mm]
& \quad \text{Let } V \text{ be a vector space over } \mathbb{F}\text{, let } W \text{ be an inner product space over } \mathbb{F} \text{ with inner product } \langle \cdot, \cdot \rangle_W\text{,} \\[2mm]
& \quad \text{and let } S \in \mathcal{L}(V, W). \text{ Define } \langle \cdot, \cdot \rangle_1 : V \times V \to \mathbb{F} \text{ by:} \\[3.5mm]
& \qquad \qquad \langle u, v \rangle_1 := \langle Su, Sv \rangle_W \qquad \text{for all } u, v \in V. \\[3.5mm]
& \quad \text{Then } \langle \cdot, \cdot \rangle_1 \text{ is an inner product on } V \text{ if and only if } S \text{ is injective.} \\[2mm]
& \quad \text{In particular, when } W = V \text{ and } S \in \mathcal{L}(V)\text{, } \langle u, v \rangle_1 := \langle Su, Sv \rangle \text{ is an inner product on } V \text{ if and only if } S \text{ is injective.}
\end{align}
$$
(see [[Proof of Pullback Inner Product under Linear Maps]])

$$
\begin{align}
& \textbf{Proposition: Product and Complexified Inner Products} \\[5mm]
& \quad \text{1. \textit{Product Inner Product:}} \quad \text{Let } V_1, \dots, V_m \text{ be inner product spaces over } \mathbb{F}\text{, where each } V_k \text{ carries an inner product} \\[2mm]
& \qquad \text{denoted } \langle \cdot, \cdot \rangle_{V_k}. \text{ Then the pairing on } V_1 \times \cdots \times V_m \text{ defined by} \\[3.5mm]
& \qquad \qquad \big\langle (u_1, \dots, u_m), (v_1, \dots, v_m) \big\rangle := \sum_{k=1}^m \langle u_k, v_k \rangle_{V_k} \\[3.5mm]
& \qquad \text{is an inner product on } V_1 \times \cdots \times V_m. \\[3.5mm]
& \quad \text{2. \textit{Complexified Inner Product:}} \quad \text{Let } V \text{ be a real inner product space with inner product } \langle \cdot, \cdot \rangle \text{ and complexification } V_{\mathbb{C}}. \\[2mm]
& \qquad \text{Define } \langle \cdot, \cdot \rangle_{\mathbb{C}} : V_{\mathbb{C}} \times V_{\mathbb{C}} \to \mathbb{C} \text{ for all } u, v, w, x \in V \text{ by:} \\[3.5mm]
& \qquad \qquad \langle u + iv, w + ix \rangle_{\mathbb{C}} := \langle u, w \rangle + \langle v, x \rangle + \big(\langle v, w \rangle - \langle u, x \rangle\big)i. \\[3.5mm]
& \qquad \text{Then } \langle \cdot, \cdot \rangle_{\mathbb{C}} \text{ makes } V_{\mathbb{C}} \text{ into a complex inner product space, restricts to the original inner product on } V \\[2mm]
& \qquad \text{in the sense that } \langle u + i0_V, w + i0_V \rangle_{\mathbb{C}} = \langle u, w \rangle \text{ for all } u, w \in V\text{, and satisfies} \\[2mm]
& \qquad \langle u + iv, u + iv \rangle_{\mathbb{C}} = \langle u, u \rangle + \langle v, v \rangle \text{ for all } u, v \in V.
\end{align}
$$
(see [[Proof of Product and Complexified Inner Products]])

>[!example]- Example: Rotational Kinetic-Energy Inner Product on Angular Velocity Space (Classical Mechanics)
>In rigid-body dynamics, the instantaneous angular velocity of an asymmetric satellite expressed in its principal-axis body frame is a vector $\omega = (\omega_1, \omega_2, \omega_3) \in \mathbb{R}^3$. Suppose the body's principal moments of inertia are $I_1 = 2$, $I_2 = 4$, and $I_3 = 6$ (in $\mathrm{kg \cdot m^2}$), forming the diagonal inertia tensor $\operatorname{diag}(2, 4, 6)$. Define the inertia-weighted pairing $\langle \cdot, \cdot \rangle_I : \mathbb{R}^3 \times \mathbb{R}^3 \to \mathbb{R}$ by:
>$$
>\begin{gather}
>\langle \omega, \eta \rangle_I := 2\omega_1 \eta_1 + 4\omega_2 \eta_2 + 6\omega_3 \eta_3, \qquad T_{\mathrm{rot}}(\omega) := \frac{1}{2}\langle \omega, \omega \rangle_I = \omega_1^2 + 2\omega_2^2 + 3\omega_3^2, \tag{1}
>\end{gather}
>$$
>where $T_{\mathrm{rot}}(\omega)$ is the rotational kinetic energy. Verify that $\langle \cdot, \cdot \rangle_I$ is an inner product via *Proposition: Pullback Inner Product under Linear Maps*, and evaluate the pairing and energy of $\omega = (3, 0, 2)$ and $\eta = (1, 1, 1)$.
>
>**Step 1 (Realize $\langle \cdot, \cdot \rangle_I$ as an Injective Pullback):**
>Define $S \in \mathcal{L}(\mathbb{R}^3)$ by $S(\omega_1, \omega_2, \omega_3) := (\sqrt{2}\,\omega_1, 2\omega_2, \sqrt{6}\,\omega_3)$. If $S(\omega_1, \omega_2, \omega_3) = (0, 0, 0)$, then $\sqrt{2}\,\omega_1 = 0$, $2\omega_2 = 0$, and $\sqrt{6}\,\omega_3 = 0$, forcing $\omega = (0, 0, 0)$; thus $S$ is injective ([[Chapter 2 - Null Spaces and Ranges]]). Pairing with the standard Euclidean inner product $\langle \cdot, \cdot \rangle$ on $\mathbb{R}^3$ yields:
>$$
>\begin{gather}
>\langle S\omega, S\eta \rangle = (\sqrt{2}\,\omega_1)(\sqrt{2}\,\eta_1) + (2\omega_2)(2\eta_2) + (\sqrt{6}\,\omega_3)(\sqrt{6}\,\eta_3) = 2\omega_1 \eta_1 + 4\omega_2 \eta_2 + 6\omega_3 \eta_3 = \langle \omega, \eta \rangle_I. \tag{2}
>\end{gather}
>$$
>By *Proposition: Pullback Inner Product under Linear Maps*, step 2 establishes that $\langle \cdot, \cdot \rangle_I$ is a genuine inner product on $\mathbb{R}^3$ (matching the weighted Euclidean construction with positive weights $c_1 = 2, c_2 = 4, c_3 = 6$).
>
>**Step 2 (Evaluate Kinetic Energy and Rotational Coupling):**
>For $\omega = (3, 0, 2)$ and $\eta = (1, 1, 1)$, step 1 yields $\langle \omega, \omega \rangle_I = 2(3)^2 + 4(0)^2 + 6(2)^2 = 18 + 24 = 42$, giving rotational kinetic energy $T_{\mathrm{rot}}(\omega) = 21\,\mathrm{J}$, and $\langle \eta, \eta \rangle_I = 2 + 4 + 6 = 12$. Furthermore, $\langle \omega, \eta \rangle_I = 2(3)(1) + 4(0)(1) + 6(2)(1) = 18$. Setting $c := \langle \omega, \eta \rangle_I / \langle \eta, \eta \rangle_I = \frac{18}{12} = \frac{3}{2}$ decomposes $\omega = \frac{3}{2}\eta + w$ where $w := (\frac{3}{2}, -\frac{3}{2}, \frac{1}{2})$ satisfies $\langle w, \eta \rangle_I = 2(\frac{3}{2}) + 4(-\frac{3}{2}) + 6(\frac{1}{2}) = 3 - 6 + 3 = 0$ and $\langle w, w \rangle_I = 15$. Thus $T_{\mathrm{rot}}(\omega) = 21 = \frac{27}{2} + \frac{15}{2} = T_{\mathrm{rot}}(\frac{3}{2}\eta) + T_{\mathrm{rot}}(w)$, illustrating an additive splitting of rotational kinetic energy along decoupled inertia-orthogonal axes.

---
# Norms, Orthogonality, and the Cauchy–Schwarz Inequality

### Induced Norms and Orthogonality
Having constructed inner products by generalizing the dot product, the direction reverses: every inner product on $V$ automatically induces a notion of vector magnitude, called its *induced norm*:
$$
\begin{align}
& \textbf{Definition: Induced Norm on an Inner Product Space} \\[5mm]
& \quad \text{Let } V \text{ be an inner product space over } \mathbb{F}. \text{ For each } v \in V\text{, the \textit{norm} of } v\text{, denoted by } \|v\|\text{, is defined by:} \\[3.5mm]
& \qquad \qquad \|v\| := \sqrt{\langle v, v \rangle}. \\[3.5mm]
& \quad \text{Equivalently, } \|v\| \text{ is the unique nonnegative real number satisfying } \|v\|^2 = \langle v, v \rangle. \\[2mm]
& \quad \text{A vector } v \in V \text{ is called a \textit{unit vector} if } \|v\| = 1.
\end{align}
$$

On $\mathbb{F}^n$ with the standard Euclidean inner product, the induced norm equals $\|(z_1, \dots, z_n)\| = \sqrt{|z_1|^2 + \cdots + |z_n|^2}$, recovering Euclidean length in $\mathbb{R}^n$ and Hermitian length in $\mathbb{C}^n$. On $C([-1, 1], \mathbb{R})$ with the inner product $\langle f, g \rangle = \int_{-1}^1 f(x)g(x)\,dx$, the induced norm is $\|f\| = \sqrt{\int_{-1}^1 (f(x))^2\,dx}$, measuring root-mean-square integral amplitude.

Working with squared norms $\|v\|^2 = \langle v, v \rangle$ avoids square roots and leverages sesquilinearity directly, yielding the elementary positivity, definiteness, and homogeneity properties of the induced norm:
$$
\begin{align}
& \textbf{Proposition: Elementary Properties of the Induced Norm} \\[5mm]
& \quad \text{Let } V \text{ be an inner product space over } \mathbb{F}. \text{ Then for every } v \in V \text{ and every } \lambda \in \mathbb{F}: \\[3.5mm]
& \qquad \text{1. \textit{Nonnegativity:}} \quad \|v\| \ge 0. \\[2mm]
& \qquad \text{2. \textit{Definiteness:}} \quad \|v\| = 0 \text{ if and only if } v = 0_V. \\[2mm]
& \qquad \text{3. \textit{Absolute Homogeneity:}} \quad \|\lambda v\| = |\lambda|\|v\|.
\end{align}
$$
(see [[Proof of Elementary Properties of the Induced Norm]])

When the Euclidean inner product of two nonzero vectors in $\mathbb{R}^2$ vanishes, their arrows meet at a right angle. Extending this condition to arbitrary inner product spaces defines *orthogonality* (from the Greek *orthogonios*, meaning "right-angled"):
$$
\begin{align}
& \textbf{Definition: Orthogonality of Vectors} \\[5mm]
& \quad \text{Let } V \text{ be an inner product space over } \mathbb{F}. \text{ Two vectors } u, v \in V \text{ are called \textit{orthogonal} (written } u \perp v\text{) if:} \\[3.5mm]
& \qquad \qquad \langle u, v \rangle = 0_{\mathbb{F}}.
\end{align}
$$

Because $\langle u, v \rangle = 0_{\mathbb{F}}$ if and only if $\langle v, u \rangle = \overline{\langle u, v \rangle} = 0_{\mathbb{F}}$, orthogonality is a symmetric relation: $u$ is orthogonal to $v$ if and only if $v$ is orthogonal to $u$. The zero vector occupies a distinguished position with respect to this relation:
$$
\begin{align}
& \textbf{Proposition: Orthogonality Properties of the Zero Vector} \\[5mm]
& \quad \text{Let } V \text{ be an inner product space over } \mathbb{F}. \text{ Then:} \\[3.5mm]
& \qquad \text{1. } 0_V \perp v \text{ for every } v \in V \text{ (the zero vector is orthogonal to every vector in } V\text{).} \\[2mm]
& \qquad \text{2. } 0_V \text{ is the unique vector in } V \text{ that is orthogonal to itself; that is, if } v \in V \text{ satisfies } v \perp v\text{, then } v = 0_V.
\end{align}
$$
(see [[Proof of Orthogonality Properties of the Zero Vector]])

Whenever two vectors are orthogonal, the mixed inner-product terms $\langle u, v \rangle$ and $\langle v, u \rangle$ in $\|u + v\|^2 = \langle u + v, u + v \rangle$ drop out completely, reproducing the classical Pythagorean theorem in arbitrary dimension and over both $\mathbb{R}$ and $\mathbb{C}$:
$$
\begin{align}
& \textbf{Theorem: Pythagorean Theorem in Inner Product Spaces} \\[5mm]
& \quad \text{Let } V \text{ be an inner product space over } \mathbb{F}\text{, and let } u, v \in V. \\[3.5mm]
& \quad \text{If } u \perp v\text{, then:} \\[3.5mm]
& \qquad \qquad \|u + v\|^2 = \|u\|^2 + \|v\|^2.
\end{align}
$$
(see [[Proof of the Pythagorean Theorem in Inner Product Spaces]])

### Orthogonal Decomposition and the Cauchy–Schwarz Inequality
Given an arbitrary vector $u \in V$ and a nonzero reference vector $v \in V \setminus \{0_V\}$, $u$ can always be resolved uniquely into a scalar multiple $cv$ parallel to $v$ plus a residual vector $w := u - cv$ orthogonal to $v$. Enforcing $\langle u - cv, v \rangle = \langle u, v \rangle - c\|v\|^2 = 0_{\mathbb{F}}$ pins down $c = \langle u, v \rangle / \|v\|^2$ uniquely:
$$
\begin{align}
& \textbf{Proposition: One-Dimensional Orthogonal Decomposition} \\[5mm]
& \quad \text{Let } V \text{ be an inner product space over } \mathbb{F}\text{, and let } u, v \in V \text{ with } v \neq 0_V. \text{ Set:} \\[3.5mm]
& \qquad \qquad c := \frac{\langle u, v \rangle}{\|v\|^2} \in \mathbb{F}, \qquad w := u - cv = u - \frac{\langle u, v \rangle}{\|v\|^2} v \in V. \\[3.5mm]
& \quad \text{Then } u = cv + w \text{ and } w \perp v.
\end{align}
$$
(see [[Proof of One-Dimensional Orthogonal Decomposition]])

```easy-tikz
title $\text{One-Dimensional Orthogonal Decomposition } u = cv + w \text{ with } w \perp v$
xlabel $x_1$
ylabel $x_2$
show x from -0.8 to 5.0 and y from -0.6 to 3.6
axes in the middle
equal scale
size 12 x 8
draw a line from (-0.6, -0.2) to (4.8, 1.6) in gray, dashed
draw an arrow from (0.0, 0.0) to (2.4, 0.8) in teal, very thick
draw an arrow from (0.0, 0.0) to (3.6, 1.2) in orange, thick
draw an arrow from (0.0, 0.0) to (3.0, 3.0) in green, very thick
draw an arrow from (3.6, 1.2) to (3.0, 3.0) in purple, very thick
draw a segment from (3.3154, 1.1051) to (3.2205, 1.3897) in purple, thick
draw a segment from (3.2205, 1.3897) to (3.5051, 1.4846) in purple, thick
mark (2.4, 0.8), in teal, large
mark (3.6, 1.2), in orange, large
mark (3.0, 3.0), in green, large
write "$v$" at (1.5, 0.25) in teal, below
write "$cv = \\frac{\\langle u, v \\rangle}{\\|v\\|^2}v$" at (3.75, 0.8) in orange, below
write "$u$" at (1.45, 1.75) in green, left
write "$w = u - cv$" at (3.45, 2.2) in purple, right
```

>[!danger]+ Intuition: Signal Projection and Residual Isolation
>Decomposing $u = cv + w$ splits $u$ into two geometrically decoupled pieces relative to the axis $\operatorname{span}(v)$: the scalar multiple $cv$ captures the entire shadow of $u$ along $v$, while the residual $w = u - cv$ carries zero component along $v$ ($\langle w, v \rangle = 0_{\mathbb{F}}$). Because $cv \perp w$, *Theorem: Pythagorean Theorem in Inner Product Spaces* gives $\|u\|^2 = \|cv\|^2 + \|w\|^2 \ge \|cv\|^2$, showing immediately that the projected energy cannot exceed the total energy of $u$.

That single energy inequality $\|cv\|^2 \le \|u\|^2$ is the geometric engine behind the *Cauchy–Schwarz inequality*, one of the central estimates in linear and functional analysis:
$$
\begin{align}
& \textbf{Theorem: Cauchy–Schwarz Inequality} \\[5mm]
& \quad \text{Let } V \text{ be an inner product space over } \mathbb{F}. \text{ Then for all } u, v \in V: \\[3.5mm]
& \qquad \qquad |\langle u, v \rangle| \le \|u\|\,\|v\|. \\[3.5mm]
& \quad \text{Moreover, equality } |\langle u, v \rangle| = \|u\|\,\|v\| \text{ holds if and only if one of } u, v \text{ is a scalar multiple of the other} \\[2mm]
& \quad \text{(that is, } u = \lambda v \text{ for some } \lambda \in \mathbb{F} \text{ or } v = \lambda u \text{ for some } \lambda \in \mathbb{F}\text{).}
\end{align}
$$
(see [[Proof of the Cauchy-Schwarz Inequality]])

Applying *Theorem: Cauchy–Schwarz Inequality* to concrete inner product spaces yields two classical analytic estimates immediately:
- **Discrete Coordinate Inequality (Cauchy, 1821):** Taking $V = \mathbb{R}^n$ with the Euclidean inner product gives $(x_1 y_1 + \cdots + x_n y_n)^2 \le (x_1^2 + \cdots + x_n^2)(y_1^2 + \cdots + y_n^2)$ for all $x_1, \dots, x_n, y_1, \dots, y_n \in \mathbb{R}$.
- **Integral Inequality (Bunyakovsky, 1859; Schwarz, 1885):** Taking $V = C([-1, 1], \mathbb{R})$ with the $L^2$-type inner product gives $\big(\int_{-1}^1 f(x)g(x)\,dx\big)^2 \le \big(\int_{-1}^1 (f(x))^2\,dx\big)\big(\int_{-1}^1 (g(x))^2\,dx\big)$ for all continuous functions $f, g$ on $[-1, 1]$.

>[!info]+ Remark: Euclidean Angles and Well-Definedness of $\arccos$ via Cauchy–Schwarz
>In plane geometry ($\mathbb{R}^2$ with the Euclidean inner product), applying the law of cosines to the triangle with sides $u$, $v$, and $u - v$ yields $\|u - v\|^2 = \|u\|^2 + \|v\|^2 - 2\|u\|\|v\|\cos\theta$, where $\theta \in [0, \pi]$ is the geometric angle between nonzero vectors $u$ and $v$. Expanding $\|u - v\|^2 = \|u\|^2 + \|v\|^2 - 2\langle u, v \rangle$ cancels the squared norms and forces $\langle u, v \rangle = \|u\|\|v\|\cos\theta$.
>
>Beyond $\mathbb{R}^3$, visual geometry is unavailable, so the *angle* between two nonzero vectors $x, y \in \mathbb{R}^n$ is defined analytically by:
>$$\theta := \arccos\!\left(\frac{\langle x, y \rangle}{\|x\|\,\|y\|}\right).$$
>Because the domain of $\arccos$ is $[-1, 1]$, this definition would be meaningless unless the ratio $\langle x, y \rangle / (\|x\|\|y\|)$ always lay inside $[-1, 1]$. *Theorem: Cauchy–Schwarz Inequality* guarantees $|\langle x, y \rangle| \le \|x\|\|y\|$ for every dimension $n \ge 1$, ensuring $-1 \le \langle x, y \rangle / (\|x\|\|y\|) \le 1$ and certifying that $\theta \in [0, \pi]$ is rigorously well-defined in arbitrary finite dimensions.

Orthogonality can also be characterized purely variationally without mentioning the inner product pairing on the right-hand side: $u$ is orthogonal to $v$ if and only if adding any scalar multiple of $v$ to $u$ never decreases the norm of $u$:
$$
\begin{align}
& \textbf{Proposition: Norm-Minimization Characterization of Orthogonality} \\[5mm]
& \quad \text{Let } V \text{ be an inner product space over } \mathbb{F}\text{, and let } u, v \in V. \text{ Then:} \\[3.5mm]
& \qquad \qquad \langle u, v \rangle = 0_{\mathbb{F}} \quad \Longleftrightarrow \quad \|u\| \le \|u + av\| \text{ for all } a \in \mathbb{F}.
\end{align}
$$
(see [[Proof of Norm-Minimization Characterization of Orthogonality]])

>[!example]- Example: Complex $L^2$ Inner Product of Particle-in-a-Box Stationary Superpositions (Quantum Mechanics)
>Consider a quantum particle confined to a one-dimensional infinite potential well $[0, L]$ ($L > 0$). Wavefunctions belong to the complex vector space $V := C([0, L], \mathbb{C})$ equipped with the mathematical complex $L^2$ inner product:
>$$
>\begin{gather}
>\langle \psi, \phi \rangle := \int_0^L \psi(x)\overline{\phi(x)} \, dx. \tag{3}
>\end{gather}
>$$
>The first two stationary energy eigenstates $\psi_1(x) := \sqrt{\frac{2}{L}}\sin\big(\frac{\pi x}{L}\big)$ and $\psi_2(x) := \sqrt{\frac{2}{L}}\sin\big(\frac{2\pi x}{L}\big)$ satisfy $\|\psi_1\| = \|\psi_2\| = 1$ and $\langle \psi_1, \psi_2 \rangle = 0$ (since $\int_0^L \sin(\frac{\pi x}{L})\sin(\frac{2\pi x}{L})\,dx = \frac{1}{2}\int_0^L [\cos(\frac{\pi x}{L}) - \cos(\frac{3\pi x}{L})]\,dx = 0$). Form the two complex superpositions:
>$$
>\begin{gather}
>\Psi := \frac{3}{5}\psi_1 + \frac{4i}{5}\psi_2, \qquad \Phi := \frac{4}{5}\psi_1 + \frac{3}{5}\psi_2. \tag{4}
>\end{gather}
>$$
>Compute $\|\Psi\|$, $\|\Phi\|$, $\langle \Psi, \Phi \rangle$, and $\langle \Phi, \Psi \rangle$, and verify *Theorem: Pythagorean Theorem in Inner Product Spaces* and *Theorem: Cauchy–Schwarz Inequality*.
>
>**Step 1 (Verify Normalization via the Pythagorean Theorem):**
>Because $\psi_1 \perp \psi_2$, sesquilinearity (*Proposition: Elementary Algebraic Properties of an Inner Product*) yields $\langle \frac{3}{5}\psi_1, \frac{4i}{5}\psi_2 \rangle = \frac{3}{5}\overline{(\frac{4i}{5})}\langle \psi_1, \psi_2 \rangle = 0$, so the two terms of $\Psi$ in step 4 are orthogonal. Applying *Theorem: Pythagorean Theorem in Inner Product Spaces* and *Proposition: Elementary Properties of the Induced Norm* gives:
>$$
>\begin{gather}
>\|\Psi\|^2 = \left\|\frac{3}{5}\psi_1\right\|^2 + \left\|\frac{4i}{5}\psi_2\right\|^2 = \left|\frac{3}{5}\right|^2 \|\psi_1\|^2 + \left|\frac{4i}{5}\right|^2 \|\psi_2\|^2 = \frac{9}{25} + \frac{16}{25} = 1, \tag{5}
>\end{gather}
>$$
>so $\|\Psi\| = 1$. An identical computation on $\Phi$ in step 4 gives $\|\Phi\|^2 = \frac{16}{25} + \frac{9}{25} = 1$, hence $\|\Phi\| = 1$.
>
>**Step 2 (Compute Transition Amplitude $\langle \Psi, \Phi \rangle$ and Check Conjugate Symmetry):**
>Expanding step 4 via *Proposition: Elementary Algebraic Properties of an Inner Product* (linearity in the first slot, conjugate-linearity in the second slot) and using $\langle \psi_1, \psi_2 \rangle = \langle \psi_2, \psi_1 \rangle = 0$ yields:
>$$
>\begin{gather}
>\langle \Psi, \Phi \rangle = \frac{3}{5}\cdot \overline{\left(\frac{4}{5}\right)}\langle \psi_1, \psi_1 \rangle + \frac{4i}{5}\cdot \overline{\left(\frac{3}{5}\right)}\langle \psi_2, \psi_2 \rangle = \frac{12 + 12i}{25}. \tag{6}
>\end{gather}
>$$
>Reversing the arguments gives $\langle \Phi, \Psi \rangle = \frac{4}{5}\cdot\frac{3}{5} + \frac{3}{5}\cdot\overline{(\frac{4i}{5})} = \frac{12 - 12i}{25} = \overline{\langle \Psi, \Phi \rangle}$, confirming conjugate symmetry.
>
>**Step 3 (Verify the Cauchy–Schwarz Inequality):**
>From step 6, the modulus of the inner product is $|\langle \Psi, \Phi \rangle| = \frac{\sqrt{12^2 + 12^2}}{25} = \frac{12\sqrt{2}}{25} \approx 0.6788 < 1 = \|\Psi\|\,\|\Phi\|$. The inequality in *Theorem: Cauchy–Schwarz Inequality* is strict, reflecting the fact that $\Psi$ and $\Phi$ are not scalar multiples of each other in $C([0, L], \mathbb{C})$.

>[!example]- Example: Energy Inner Product, Matched-Filter Bounds, and Noisy Pulse Perturbations (Electrical Engineering / Signal Processing)
>In radar and baseband digital communications over the pulse window $[0, 3]$, finite-energy real waveforms belong to $V := C([0, 3], \mathbb{R})$ equipped with the signal-energy inner product $\langle f, g \rangle := \int_0^3 f(t) g(t)\,dt$ and root-energy norm $\|f\| = \sqrt{\int_0^3 (f(t))^2\,dt}$. Suppose the transmitted template pulse is $s(t) := t$, a candidate receiver filter impulse response is $h(t) := 3 - t$, and additive channel interference is modeled by $n(t) := \frac{1}{6}(3 - t)$, producing the received signal $r := s + n$.
>
>**Step 1 (Compute Signal Energies and Matched-Filter Cauchy–Schwarz Efficiency):**
>Direct integration on $[0, 3]$ yields:
>$$
>\begin{gather}
>\|s\|^2 = \int_0^3 t^2\,dt = \left[\frac{t^3}{3}\right]_0^3 = 9 \implies \|s\| = 3, \qquad \|h\|^2 = \int_0^3 (3 - t)^2\,dt = \left[-\frac{(3-t)^3}{3}\right]_0^3 = 9 \implies \|h\| = 3. \tag{7}
>\end{gather}
>$$
>The filter correlation output for the clean pulse $s$ is:
>$$
>\begin{gather}
>\langle s, h \rangle = \int_0^3 t(3 - t)\,dt = \left[\frac{3}{2}t^2 - \frac{1}{3}t^3\right]_0^3 = \frac{27}{2} - 9 = \frac{9}{2}. \tag{8}
>\end{gather}
>$$
>By *Theorem: Cauchy–Schwarz Inequality*, $|\langle s, h \rangle| \le \|s\|\,\|h\| = 9$. From step 8, the filter $h$ achieves $|\langle s, h \rangle| = \frac{9}{2} = \frac{1}{2}\|s\|\,\|h\|$, capturing $50\%$ of the maximum possible correlation amplitude; equality $|\langle s, h \rangle| = \|s\|\,\|h\| = 9$ occurs if and only if $h$ is a scalar multiple of $s$ (the matched filter $h = s$).
>
>**Step 2 (Bound Received Energy and Correlator Drift under Interference):**
>Because $n = \frac{1}{6}h$, *Proposition: Elementary Properties of the Induced Norm* and step 7 give $\|n\| = \frac{1}{6}\|h\| = \frac{1}{2}$. For the noisy waveform $r(t) = s(t) + n(t) = \frac{5}{6}t + \frac{1}{2}$, exact integration yields:
>$$
>\begin{gather}
>\|r\|^2 = \int_0^3 \left(\frac{5}{6}t + \frac{1}{2}\right)^2 dt = \left[\frac{2}{5}\left(\frac{5}{6}t + \frac{1}{2}\right)^3\right]_0^3 = \frac{2}{5}\left(27 - \frac{1}{8}\right) = \frac{43}{4}, \qquad \|r\| = \frac{\sqrt{43}}{2} \approx 3.2787. \tag{9}
>\end{gather}
>$$
>Consistent with *Theorem: Triangle Inequality and Reverse Triangle Inequality* (established in the next section), step 9 satisfies $|\|r\| - \|s\|| = \left|\frac{\sqrt{43}}{2} - 3\right| \approx 0.2787 \le \frac{1}{2} = \|n\|$. Moreover, the interference-induced perturbation in the correlator output satisfies $|\langle r, h \rangle - \langle s, h \rangle| = |\langle n, h \rangle| = \frac{1}{6}\|h\|^2 = \frac{3}{2}$, saturating the Cauchy–Schwarz worst-case drift bound $\|n\|\,\|h\| = \frac{1}{2}\cdot 3 = \frac{3}{2}$.

---
# Triangle Inequality, Parallelogram Law, Polarization, and Closest Points

### Triangle Inequality, Parallelogram Equality, and Apollonius Identity
Converting *Theorem: Cauchy–Schwarz Inequality* into an additive bound on norms yields the *triangle inequality* and its lower-bound companion, the *reverse triangle inequality*:
$$
\begin{align}
& \textbf{Theorem: Triangle Inequality and Reverse Triangle Inequality} \\[5mm]
& \quad \text{Let } V \text{ be an inner product space over } \mathbb{F}\text{, and let } u, v \in V. \text{ Then:} \\[3.5mm]
& \qquad \text{1. \textit{Triangle Inequality:}} \quad \|u + v\| \le \|u\| + \|v\|, \text{ with equality if and only if one of } u, v \text{ is a nonnegative} \\[2mm]
& \qquad \quad \text{real multiple of the other (that is, } u = tv \text{ for some } t \ge 0 \text{ or } v = tu \text{ for some } t \ge 0\text{).} \\[2mm]
& \qquad \text{2. \textit{Reverse Triangle Inequality:}} \quad \big|\|u\| - \|v\|\big| \le \|u - v\|.
\end{align}
$$
(see [[Proof of the Triangle Inequality and Reverse Triangle Inequality]])

While the triangle inequality governs sums along a single triangle, evaluating both diagonals $u + v$ and $u - v$ of the parallelogram spanned by $u$ and $v$ eliminates cross terms entirely, establishing the *parallelogram equality* and the midpoint *Apollonius identity*:
$$
\begin{align}
& \textbf{Theorem: Parallelogram Equality and Apollonius Identity} \\[5mm]
& \quad \text{Let } V \text{ be an inner product space over } \mathbb{F}. \text{ Then:} \\[3.5mm]
& \qquad \text{1. \textit{Parallelogram Equality:}} \quad \text{For all } u, v \in V, \\[3.5mm]
& \qquad \qquad \|u + v\|^2 + \|u - v\|^2 = 2\big(\|u\|^2 + \|v\|^2\big). \\[3.5mm]
& \qquad \text{2. \textit{Midpoint and Apollonius Identity:}} \quad \text{For all } u, v, w \in V, \\[3.5mm]
& \qquad \qquad \left\|w - \frac{1}{2}(u + v)\right\|^2 = \frac{1}{2}\big(\|w - u\|^2 + \|w - v\|^2\big) - \frac{1}{4}\|u - v\|^2. \\[3.5mm]
& \qquad \quad \text{In particular, in any triangle with side lengths } a, b, c \text{ and median length } d \text{ from the midpoint} \\[2mm]
& \qquad \quad \text{of the side of length } c \text{ to the opposite vertex, } a^2 + b^2 = \frac{1}{2}c^2 + 2d^2.
\end{align}
$$
(see [[Proof of the Parallelogram Equality and Apollonius Identity]])

```easy-tikz
title $\text{Triangle Inequality and Parallelogram Equality: } \|u + v\|^2 + \|u - v\|^2 = 2(\|u\|^2 + \|v\|^2)$
xlabel $x_1$
ylabel $x_2$
show x from -0.6 to 5.0 and y from -0.6 to 3.6
axes in the middle
equal scale
size 12 x 8
draw an arrow from (0.0, 0.0) to (3.2, 0.8) in teal, very thick
draw an arrow from (0.0, 0.0) to (1.2, 2.2) in orange, very thick
draw a segment from (3.2, 0.8) to (4.4, 3.0) in orange, dashed
draw a segment from (1.2, 2.2) to (4.4, 3.0) in teal, dashed
draw an arrow from (0.0, 0.0) to (4.4, 3.0) in green, very thick
draw an arrow from (1.2, 2.2) to (3.2, 0.8) in red, very thick
mark (3.2, 0.8), in teal, large
mark (1.2, 2.2), in orange, large
mark (4.4, 3.0), in green, large
write "$u$" at (1.7, 0.3) in teal, below
write "$v$" at (0.45, 1.25) in orange, left
write "$u + v$" at (2.8, 2.0) in green, above
write "$u - v$" at (2.35, 1.65) in red, above
```

>[!danger]+ Intuition: Shortest Paths and Diagonal Conservation
>Geometrically, the triangle inequality asserts that no detour through an intermediate vertex $u$ can be shorter than the direct segment $u + v$, while equality requires the two steps to point along the exact same nonnegative ray. The parallelogram equality encodes a quadratic conservation law: adding the squared lengths of the two diagonals $u + v$ and $u - v$ cancels directional interference and returns the exact sum of the squared lengths of all four sides ($2\|u\|^2 + 2\|v\|^2$).

### Polarization, Abstract Norms, and the Jordan–von Neumann Characterization
Every inner product induces a norm via $\|v\| = \sqrt{\langle v, v \rangle}$. Remarkably, the converse reconstruction is explicit: whenever a norm comes from an inner product, the full inner product $\langle u, v \rangle$ can be recovered solely from norm evaluations via the *polarization identities*:
$$
\begin{align}
& \textbf{Proposition: Polarization Identities (Real and Complex)} \\[5mm]
& \quad \text{Let } V \text{ be an inner product space over } \mathbb{F}. \text{ Then for all } u, v \in V: \\[3.5mm]
& \qquad \text{1. \textit{Real Polarization Identity } (} \mathbb{F} = \mathbb{R}\text{):} \quad \langle u, v \rangle = \frac{1}{4}\big(\|u + v\|^2 - \|u - v\|^2\big). \\[3.5mm]
& \qquad \text{2. \textit{Complex Polarization Identity } (} \mathbb{F} = \mathbb{C}\text{):} \quad \langle u, v \rangle = \frac{1}{4}\big(\|u + v\|^2 - \|u - v\|^2 + i\|u + iv\|^2 - i\|u - iv\|^2\big).
\end{align}
$$
(see [[Proof of the Polarization Identities]])

Not every vector-space notion of length originates from an inner product. Abstracting the three fundamental metric properties established in *Proposition: Elementary Properties of the Induced Norm* and *Theorem: Triangle Inequality and Reverse Triangle Inequality* yields the general concept of an *abstract norm*:
$$
\begin{align}
& \textbf{Definition: Abstract Norm on a Vector Space} \\[5mm]
& \quad \text{Let } U \text{ be a vector space over } \mathbb{F}. \text{ A \textit{norm} on } U \text{ is a function } \|\cdot\| : U \to [0, \infty) \\[2mm]
& \quad \text{satisfying the following three axioms for all } u, v \in U \text{ and all } \alpha \in \mathbb{F}: \\[3.5mm]
& \qquad \text{1. \textit{Positive Definiteness:}} \quad \|u\| = 0 \text{ if and only if } u = 0_U. \\[2mm]
& \qquad \text{2. \textit{Absolute Homogeneity:}} \quad \|\alpha u\| = |\alpha|\,\|u\|. \\[2mm]
& \qquad \text{3. \textit{Triangle Inequality:}} \quad \|u + v\| \le \|u\| + \|v\|.
\end{align}
$$

Among all abstract norms on a vector space $V$, those that arise from an inner product are singled out completely by a single geometric equation—the parallelogram equality—as discovered by Pascual Jordan and John von Neumann in 1935:
$$
\begin{align}
& \textbf{Theorem: Jordan–von Neumann Characterization of Inner Product Norms} \\[5mm]
& \quad \text{Let } V \text{ be a vector space over } \mathbb{F}\text{, and let } \|\cdot\| : V \to [0, \infty) \text{ be a norm on } V. \\[3.5mm]
& \qquad \text{1. There exists an inner product } \langle \cdot, \cdot \rangle \text{ on } V \text{ such that } \|v\| = \sqrt{\langle v, v \rangle} \text{ for all } v \in V \\[2mm]
& \qquad \quad \text{if and only if } \|\cdot\| \text{ satisfies the parallelogram equality:} \\[3.5mm]
& \qquad \qquad \|u + v\|^2 + \|u - v\|^2 = 2\big(\|u\|^2 + \|v\|^2\big) \qquad \text{for all } u, v \in V. \\[3.5mm]
& \qquad \text{2. In particular, for } p > 0\text{, the } \ell^p \text{ functional } \|(x, y)\|_p := \big(|x|^p + |y|^p\big)^{1/p} \text{ on } \mathbb{R}^2 \\[2mm]
& \qquad \quad \text{is induced by an inner product on } \mathbb{R}^2 \text{ if and only if } p = 2.
\end{align}
$$
(see [[Proof of the Jordan-von Neumann Characterization of Inner Product Norms]])

```easy-tikz
title $\text{Unit Spheres in } \mathbb{R}^2\text{: } \ell^2 \text{ Euclidean Circle vs. } \ell^1 \text{ Diamond and } \ell^\infty \text{ Square}$
xlabel $x_1$
ylabel $x_2$
show x from -1.8 to 1.8 and y from -1.4 to 1.4
axes in the middle
equal scale
size 12 x 8
draw a segment from (-1.0, -1.0) to (1.0, -1.0) in red, thick
draw a segment from (1.0, -1.0) to (1.0, 1.0) in red, thick
draw a segment from (1.0, 1.0) to (-1.0, 1.0) in red, thick
draw a segment from (-1.0, 1.0) to (-1.0, -1.0) in red, thick
plot elltwo(t) = (cos(t), sin(t)), from t = 0 to 6.283185, in teal, very thick
draw a segment from (1.0, 0.0) to (0.0, 1.0) in orange, very thick
draw a segment from (0.0, 1.0) to (-1.0, 0.0) in orange, very thick
draw a segment from (-1.0, 0.0) to (0.0, -1.0) in orange, very thick
draw a segment from (0.0, -1.0) to (1.0, 0.0) in orange, very thick
mark (1.0, 0.0), in black, large
mark (0.0, 1.0), in black, large
mark (1.0, 1.0), in red, large
write "$\\ell^\\infty \\text{ unit sphere } (\\max\\{|x_1|, |x_2|\\} = 1)$" at (0.05, 1.13) in red, right
write "$\\ell^2 \\text{ unit sphere } (x_1^2 + x_2^2 = 1)$" at (-0.75, 1.15) in teal, left
write "$\\ell^1 \\text{ unit sphere } (|x_1| + |x_2| = 1)$" at (0.22, -1.15) in orange, right
```

>[!example]- Example: Failure of the Parallelogram Law for the Tresca ($\ell^\infty$) Yield Norm versus the von Mises ($\ell^2$) Distortion-Energy Norm (Materials Science / Elasticity)
>In isotropic solid mechanics, stress failure criteria define convex yield envelopes on reduced two-component stress states $\sigma = (\sigma_1, \sigma_2) \in \mathbb{R}^2$. Modeling a simplified biaxial maximum-stress (Tresca-type $\ell^\infty$) failure envelope alongside the quadratic distortion-energy (Euclidean $\ell^2$) norm compares two competing norms on $\mathbb{R}^2$:
>$$
>\begin{gather}
>\|\sigma\|_\infty := \max\{|\sigma_1|, |\sigma_2|\}, \qquad \|\sigma\|_2 := \sqrt{\sigma_1^2 + \sigma_2^2}. \tag{10}
>\end{gather}
>$$
>Verify that $\|\cdot\|_\infty$ satisfies every axiom of *Definition: Abstract Norm on a Vector Space*, then apply *Theorem: Jordan–von Neumann Characterization of Inner Product Norms* to prove that $\|\cdot\|_\infty$ cannot arise from any inner product on $\mathbb{R}^2$.
>
>**Step 1 (Verify Abstract Norm Axioms for $\|\cdot\|_\infty$):**
>For $\sigma = (\sigma_1, \sigma_2), \tau = (\tau_1, \tau_2) \in \mathbb{R}^2$ and $\alpha \in \mathbb{R}$:
>1. *Positive Definiteness:* $\|\sigma\|_\infty = \max\{|\sigma_1|, |\sigma_2|\} \ge 0$, and $\max\{|\sigma_1|, |\sigma_2|\} = 0 \iff |\sigma_1| = |\sigma_2| = 0 \iff \sigma = (0, 0)$.
>2. *Absolute Homogeneity:* $\|\alpha \sigma\|_\infty = \max\{|\alpha \sigma_1|, |\alpha \sigma_2|\} = |\alpha| \max\{|\sigma_1|, |\sigma_2|\} = |\alpha|\,\|\sigma\|_\infty$.
>3. *Triangle Inequality:* For each $k \in \{1, 2\}$, $|\sigma_k + \tau_k| \le |\sigma_k| + |\tau_k| \le \|\sigma\|_\infty + \|\tau\|_\infty$; taking the maximum over $k \in \{1, 2\}$ yields $\|\sigma + \tau\|_\infty \le \|\sigma\|_\infty + \|\tau\|_\infty$.
>
>**Step 2 (Test the Parallelogram Equality on Orthogonal Uniaxial Stress States):**
>Select the orthogonal uniaxial states $u := (1, 0)$ and $v := (0, 1)$, so $u + v = (1, 1)$ (equibiaxial tension) and $u - v = (1, -1)$ (pure shear). Evaluating the two norms from step 10 gives:
>$$
>\begin{gather}
>\|u\|_\infty = \|v\|_\infty = \|u + v\|_\infty = \|u - v\|_\infty = 1, \qquad \|u\|_2 = \|v\|_2 = 1, \quad \|u + v\|_2 = \|u - v\|_2 = \sqrt{2}. \tag{11}
>\end{gather}
>$$
>Substituting step 11 into the parallelogram expression reveals a strict discrepancy for $\|\cdot\|_\infty$, whereas $\|\cdot\|_2$ satisfies the identity exactly:
>$$
>\begin{gather}
>\|u + v\|_\infty^2 + \|u - v\|_\infty^2 = 1^2 + 1^2 = 2 \neq 4 = 2(1^2 + 1^2) = 2\big(\|u\|_\infty^2 + \|v\|_\infty^2\big), \\[2mm]
>\|u + v\|_2^2 + \|u - v\|_2^2 = (\sqrt{2})^2 + (\sqrt{2})^2 = 4 = 2(1^2 + 1^2) = 2\big(\|u\|_2^2 + \|v\|_2^2\big). \tag{12}
>\end{gather}
>$$
>By *Theorem: Jordan–von Neumann Characterization of Inner Product Norms*, step 12 proves that no inner product on $\mathbb{R}^2$ can induce $\|\cdot\|_\infty$: the Tresca-type polygonal yield box lacks an associated angle or orthogonal-projection structure, whereas the smooth quadratic distortion-energy norm $\|\cdot\|_2$ inherits full inner-product geometry.

### Uniqueness of Closest Points on Midpoint-Convex Sets and the Unit Sphere
Combining *Theorem: Parallelogram Equality and Apollonius Identity* with the strict positivity of $\|u - v\|^2$ for distinct points $u \neq v$ resolves a foundational variational question: whenever a subset $E \subseteq V$ is closed under midpoints, no target vector $w \in V$ can have two distinct closest points inside $E$. Applying the same quadratic geometry to the unit sphere $\{u \in V : \|u\| = 1\}$ (which is not midpoint-convex) still singles out $v/\|v\|$ as the unique closest unit vector to every nonzero $v \in V$:
$$
\begin{align}
& \textbf{Proposition: Uniqueness of Closest Points on Midpoint-Convex Sets and the Unit Sphere} \\[5mm]
& \quad \text{Let } V \text{ be an inner product space over } \mathbb{F}. \\[3.5mm]
& \qquad \text{1. \textit{Midpoint-Convex Uniqueness:}} \quad \text{Suppose } E \subseteq V \text{ is \textit{midpoint-convex} (meaning } u, v \in E \implies \tfrac{1}{2}(u + v) \in E\text{),} \\[2mm]
& \qquad \quad \text{and let } w \in V. \text{ Then there exists at most one } u \in E \text{ minimizing distance to } w \text{ (that is, satisfying} \\[2mm]
& \qquad \quad \|w - u\| \le \|w - x\| \text{ for all } x \in E\text{).} \\[3.5mm]
& \qquad \text{2. \textit{Closest Point on the Unit Sphere:}} \quad \text{Suppose } v \in V \text{ with } v \neq 0_V. \text{ Then } v/\|v\| \text{ is the unique closest} \\[2mm]
& \qquad \quad \text{vector to } v \text{ on the unit sphere } \{u \in V : \|u\| = 1\}\text{; precisely, for every } u \in V \text{ with } \|u\| = 1, \\[3.5mm]
& \qquad \qquad \left\|v - \frac{v}{\|v\|}\right\| \le \|v - u\|, \qquad \text{with equality if and only if } u = \frac{v}{\|v\|}.
\end{align}
$$
(see [[Proof of Uniqueness of Closest Points on Midpoint-Convex Sets and the Unit Sphere]])

>[!example]- Example: Covariance-Induced Inner Product on Factor Exposures and Minimum-Variance Hedging (Quantitative Finance)
>Consider a two-factor equity-and-rates risk model over $\mathbb{R}^2$, where a vector $w = (w_1, w_2) \in \mathbb{R}^2$ specifies portfolio exposures to an equity market factor and a duration factor. Suppose the factor-return covariance matrix $\Sigma \in \mathbb{R}^{2, 2}$ (expressed in squared percentage units $(\%)^2$) factors as $\Sigma = B^{\mathrm{t}} B$ with upper-triangular Cholesky factor $B \in \mathbb{R}^{2, 2}$:
>$$
>\begin{gather}
>B := \begin{pmatrix} 12 & 4 \\ 0 & 3 \end{pmatrix}, \qquad \Sigma = B^{\mathrm{t}} B = \begin{pmatrix} 144 & 48 \\ 48 & 25 \end{pmatrix}. \tag{13}
>\end{gather}
>$$
>Construct the covariance inner product on $\mathbb{R}^2$, verify subadditivity of portfolio volatility via *Theorem: Triangle Inequality and Reverse Triangle Inequality*, compute the factor return correlation via *Theorem: Cauchy–Schwarz Inequality*, and determine the unique minimum-variance hedge ratio via *Proposition: Norm-Minimization Characterization of Orthogonality* and *Proposition: Uniqueness of Closest Points on Midpoint-Convex Sets and the Unit Sphere*.
>
>**Step 1 (Verify the Covariance Inner Product via Pullback):**
>Viewing $B$ as the linear operator $B(w_1, w_2) := (12w_1 + 4w_2, 3w_2)$ in $\mathcal{L}(\mathbb{R}^2)$, $B(w_1, w_2) = (0, 0)$ forces $3w_2 = 0$ and then $12w_1 = 0$, so $B$ is injective. By *Proposition: Pullback Inner Product under Linear Maps*, defining
>$$
>\begin{gather}
>\langle u, v \rangle_\Sigma := \langle Bu, Bv \rangle = 144 u_1 v_1 + 48(u_1 v_2 + u_2 v_1) + 25 u_2 v_2 \tag{14}
>\end{gather}
>$$
>endows $\mathbb{R}^2$ with an inner product whose induced norm $\|w\|_\Sigma = \sqrt{\langle w, w \rangle_\Sigma} = \|Bw\|$ equals the portfolio's annualized return volatility (in $\%$).
>
>**Step 2 (Verify Volatility Subadditivity and Factor Correlation Bound):**
>Take the unit equity exposure $p := (1, 0)$ and unit duration exposure $q := (0, 1)$. From step 13 and step 14:
>$$
>\begin{gather}
>\|p\|_\Sigma = \|(12, 0)\| = 12\%, \qquad \|q\|_\Sigma = \|(4, 3)\| = 5\%, \qquad \langle p, q \rangle_\Sigma = 48. \tag{15}
>\end{gather}
>$$
>The return correlation between $p$ and $q$ is $\rho_{p, q} := \frac{\langle p, q \rangle_\Sigma}{\|p\|_\Sigma \|q\|_\Sigma} = \frac{48}{12 \cdot 5} = 0.80 \in [-1, 1]$, guaranteed to have absolute value at most $1$ by *Theorem: Cauchy–Schwarz Inequality*. Combining both positions produces $p + q = (1, 1)$ with $B(p + q) = (16, 3)$ and combined volatility $\|p + q\|_\Sigma = \sqrt{16^2 + 3^2} = \sqrt{265}\% \approx 16.28\%$. Consistent with *Theorem: Triangle Inequality and Reverse Triangle Inequality*, diversification subadditivity holds strictly:
>$$
>\begin{gather}
>7\% = \big|\|p\|_\Sigma - \|q\|_\Sigma\big| \le \|p + q\|_\Sigma = \sqrt{265}\% \le \|p\|_\Sigma + \|q\|_\Sigma = 17\%. \tag{16}
>\end{gather}
>$$
>
>**Step 3 (Compute the Unique Minimum-Variance Hedge Ratio):**
>To hedge the duration position $q$ using $a p$ ($a \in \mathbb{R}$), minimizing portfolio volatility $\|q + a p\|_\Sigma$ seeks the closest point to $q$ inside the midpoint-convex subspace $E := \operatorname{span}(p)$ (unique by *Proposition: Uniqueness of Closest Points on Midpoint-Convex Sets and the Unit Sphere*). By *Proposition: Norm-Minimization Characterization of Orthogonality* and *Proposition: One-Dimensional Orthogonal Decomposition*, $\|q + a^* p\|_\Sigma \le \|q + a p\|_\Sigma$ for all $a \in \mathbb{R}$ holds if and only if $q + a^* p \perp_\Sigma p$, yielding:
>$$
>\begin{gather}
>\langle q + a^* p, p \rangle_\Sigma = 0 \implies a^* = -\frac{\langle q, p \rangle_\Sigma}{\|p\|_\Sigma^2} = -\frac{48}{144} = -\frac{1}{3}. \tag{17}
>\end{gather}
>$$
>With the optimal hedge $a^* = -\frac{1}{3}$ from step 17, the hedged exposure $q - \frac{1}{3}p = (-\frac{1}{3}, 1)$ maps under $B$ to $(0, 3)$, achieving the minimal residual volatility $\|q - \frac{1}{3}p\|_\Sigma = 3\%$ (and satisfying $\|q\|_\Sigma^2 = 5^2 = 4^2 + 3^2 = \|\frac{1}{3}p\|_\Sigma^2 + \|q - \frac{1}{3}p\|_\Sigma^2$ by *Theorem: Pythagorean Theorem in Inner Product Spaces*).
