---
dg-publish: true
---
# Orthonormal Bases
[[Chapter 1 - Inner Products and Norms]] established the geometric foundations of inner product spaces: inner products $\langle \cdot, \cdot \rangle$, induced norms $\|v\| = \sqrt{\langle v, v \rangle}$, orthogonality $u \perp v$, the Pythagorean theorem, one-dimensional orthogonal decomposition, the Cauchy–Schwarz inequality, and the parallelogram equality. Yet arbitrary bases of a finite-dimensional inner product space fail to respect this geometry: expanding a vector in a skewed basis generally requires solving a coupled linear system, and cross terms $\langle v_j, v_k \rangle \neq 0_{\mathbb{F}}$ obstruct direct computation of norms and inner products from coordinates. *Orthonormal bases* eliminate every cross term simultaneously, turning any $n$-dimensional inner product space into an isometric coordinate model of $\mathbb{F}^n$.

Throughout this chapter, $\mathbb{F}$ denotes either $\mathbb{R}$ or $\mathbb{C}$ in the sense of [[Chapter 1 - Scalar Fields and Coordinate Spaces]], $V$ denotes an inner product space over $\mathbb{F}$ (not necessarily finite-dimensional unless explicitly stated), and $\langle \cdot, \cdot \rangle$ and $\|\cdot\|$ denote its inner product and induced norm as defined in [[Chapter 1 - Inner Products and Norms]]. Building upon [[Chapter 1 - Span and Linear Independence]], [[Chapter 2 - Bases]], [[Chapter 3 - Dimension]], [[Chapter 1 - Vector Space of Linear Maps]], [[Chapter 3 - Matrices]], [[Chapter 6 - Duality]], [[Chapter 1 - Polynomials and Factorization]], [[Chapter 1 - Invariant Subspaces]], [[Chapter 2 - The Minimal Polynomial]], [[Chapter 3 - Upper-Triangular Matrices]], and [[Chapter 5 - Commuting Operators]], this chapter develops orthonormal lists, Bessel's inequality, Fourier expansion and Parseval's identity, the Gram–Schmidt procedure together with its uniqueness and dependence-detection properties, orthonormal upper-triangularization and Schur's theorem (including commuting complex families), the finite-dimensional Riesz representation theorem and its infinite-dimensional obstruction, and norm equivalence and metric completeness in finite dimensions.

---
# Orthonormal Lists, Bessel's Inequality, and Orthonormal Bases

### Orthonormal Lists and Norm Characterization
In a general inner product space, a list of vectors becomes maximally decoupled when every vector carries unit norm and every pair of distinct vectors is orthogonal:
$$
\begin{align}
& \textbf{Definition: Orthonormal List} \\[5mm]
& \quad \text{Let } V \text{ be an inner product space over } \mathbb{F}\text{, and let } e_1, \dots, e_m \text{ be a list of vectors in } V. \\[2mm]
& \quad \text{The list } e_1, \dots, e_m \text{ is called \textit{orthonormal} if each vector in the list has norm } 1 \text{ and is orthogonal to all} \\[2mm]
& \quad \text{other vectors in the list; equivalently, using the Kronecker delta } \delta_{jk}\text{,} \\[3.5mm]
& \qquad \qquad \langle e_j, e_k \rangle = \delta_{jk} := \begin{cases} 1, & \text{if } j = k, \\ 0, & \text{if } j \neq k, \end{cases} \qquad \text{for all } j, k \in \{1, \dots, m\}.
\end{align}
$$

>[!danger]+ Intuition: Mutually Decoupled Unit Measurement Axes
>An orthonormal list behaves like a calibrated array of mutually perpendicular unit sensors inside $V$. Because $\langle e_j, e_k \rangle = 0$ for $j \neq k$, a component along $e_j$ registers zero response on sensor $e_k$, and because $\|e_j\| = 1$, each sensor operates at unit gain without distorting amplitude. As a consequence, total squared intensity decomposes additively across the axes with zero interference terms.

Orthonormal lists arise naturally across coordinate spaces, trigonometric function spaces, and polynomial spaces:
- **Standard Basis of $\mathbb{F}^n$:** The standard basis vectors $(1, 0, \dots, 0), \dots, (0, \dots, 0, 1)$ form an orthonormal list in $\mathbb{F}^n$ under the Euclidean inner product (Axler 6.23(a)).
- **Tilted Orthonormal Lists in $\mathbb{F}^3$:** The two-vector list $\big(\frac{1}{\sqrt{3}}, \frac{1}{\sqrt{3}}, \frac{1}{\sqrt{3}}\big), \big(-\frac{1}{\sqrt{2}}, \frac{1}{\sqrt{2}}, 0\big)$ is orthonormal in $\mathbb{F}^3$, and appending $\big(\frac{1}{\sqrt{6}}, \frac{1}{\sqrt{6}}, -\frac{2}{\sqrt{6}}\big)$ yields a three-vector orthonormal list in $\mathbb{F}^3$ (Axler 6.23(b)–(c)).
- **Trigonometric System on $[-\pi, \pi]$:** For every positive integer $n$, the list
  $$
  \begin{gather}
  \frac{1}{\sqrt{2\pi}}, \; \frac{\cos x}{\sqrt{\pi}}, \; \frac{\cos(2x)}{\sqrt{\pi}}, \; \dots, \; \frac{\cos(nx)}{\sqrt{\pi}}, \; \frac{\sin x}{\sqrt{\pi}}, \; \frac{\sin(2x)}{\sqrt{\pi}}, \; \dots, \; \frac{\sin(nx)}{\sqrt{\pi}} \tag{1}
  \end{gather}
  $$
  is an orthonormal list in $C([-\pi, \pi], \mathbb{R})$ under the $L^2$-type inner product $\langle f, g \rangle := \int_{-\pi}^{\pi} f(x)g(x)\,dx$ (Axler 6.23(d)), forming the classical basis for harmonic modeling of periodic signals and tides.
- **Unit Norm Alone Does Not Imply Orthonormality:** On $\mathcal{P}_2(\mathbb{R})$ equipped with $\langle p, q \rangle := \int_{-1}^1 p(x)q(x)\,dx$, normalizing the standard monomials $1, x, x^2$ produces $1/\sqrt{2}$, $\sqrt{3/2}\,x$, and $\sqrt{5/2}\,x^2$. Although each polynomial has norm $1$ and the second is orthogonal to the first and third, $\langle 1/\sqrt{2}, \sqrt{5/2}\,x^2 \rangle = \frac{\sqrt{5}}{2}\int_{-1}^1 x^2\,dx = \frac{\sqrt{5}}{3} \neq 0$, so the normalized monomials do not form an orthonormal list (Axler 6.23(e)).

Applying *Theorem: Pythagorean Theorem in Inner Product Spaces* from [[Chapter 1 - Inner Products and Norms]] inductively turns orthonormality into an exact quadratic norm identity—and conversely, holding that quadratic identity for all scalar tuples forces the list to be orthonormal:
$$
\begin{align}
& \textbf{Theorem: Norm Characterization of Orthonormal Lists} \\[5mm]
& \quad \text{Let } V \text{ be an inner product space over } \mathbb{F}\text{, and let } e_1, \dots, e_m \text{ be a list of vectors in } V. \\[2mm]
& \quad \text{Then } e_1, \dots, e_m \text{ is orthonormal if and only if:} \\[3.5mm]
& \qquad \qquad \|a_1 e_1 + \cdots + a_m e_m\|^2 = |a_1|^2 + \cdots + |a_m|^2 \qquad \text{for all } a_1, \dots, a_m \in \mathbb{F}.
\end{align}
$$
(see [[Proof of Norm Characterization of Orthonormal Lists]])

Setting a linear combination $a_1 e_1 + \cdots + a_m e_m$ equal to $0_V$ in *Theorem: Norm Characterization of Orthonormal Lists* forces $|a_1|^2 + \cdots + |a_m|^2 = 0$, immediately ruling out nontrivial linear relations:
$$
\begin{align}
& \textbf{Corollary: Linear Independence of Orthonormal Lists} \\[5mm]
& \quad \text{Let } V \text{ be an inner product space over } \mathbb{F}. \\[2mm]
& \quad \text{Every orthonormal list of vectors } e_1, \dots, e_m \text{ in } V \text{ is linearly independent.}
\end{align}
$$
(see [[Proof of Linear Independence of Orthonormal Lists]])

Given any vector $v \in V$ and any orthonormal list $e_1, \dots, e_m$, subtracting the linear combination $\sum_{k=1}^m \langle v, e_k \rangle e_k$ leaves a residual $w := v - \sum_{k=1}^m \langle v, e_k \rangle e_k$ that is orthogonal to every $e_k$ and hence to $\sum_{k=1}^m \langle v, e_k \rangle e_k$. Applying the Pythagorean theorem yields *Bessel's inequality*, whose equality case holds precisely when $v$ lies in $\operatorname{span}(e_1, \dots, e_m)$:
$$
\begin{align}
& \textbf{Theorem: Bessel's Inequality and Span Equality Criterion} \\[5mm]
& \quad \text{Let } V \text{ be an inner product space over } \mathbb{F}\text{, let } e_1, \dots, e_m \text{ be an orthonormal list in } V\text{, and let } v \in V. \\[3.5mm]
& \qquad \text{1. \textit{Bessel's Inequality:}} \quad \sum_{k=1}^m |\langle v, e_k \rangle|^2 \le \|v\|^2. \\[3.5mm]
& \qquad \text{2. \textit{Span Equality Criterion:}} \quad \sum_{k=1}^m |\langle v, e_k \rangle|^2 = \|v\|^2 \quad \Longleftrightarrow \quad v \in \operatorname{span}(e_1, \dots, e_m).
\end{align}
$$
(see [[Proof of Bessel's Inequality and Span Equality Criterion]])

>[!example]- Example: Harmonic Energy Truncation and Bessel Residual for a Sawtooth Pulse (Telecommunications / Digital Modulation)
>In baseband pulse-shaping over the symbol period $[-\pi, \pi]$, continuous real waveforms belong to $V := C([-\pi, \pi], \mathbb{R})$ with signal-energy inner product $\langle f, g \rangle := \int_{-\pi}^{\pi} f(x)g(x)\,dx$. Consider a linear ramp (sawtooth core) pulse $f(x) := x$ on $[-\pi, \pi]$, approximated by the five-element orthonormal trigonometric list from step 1 with $n = 2$:
>$$
>\begin{gather}
>e_0(x) := \frac{1}{\sqrt{2\pi}}, \qquad c_k(x) := \frac{\cos(kx)}{\sqrt{\pi}}, \qquad s_k(x) := \frac{\sin(kx)}{\sqrt{\pi}} \qquad (k \in \{1, 2\}). \tag{2}
>\end{gather}
>$$
>Compute the inner-product coefficients of $f$ against the five orthonormal waveforms in step 2, verify *Theorem: Bessel's Inequality and Span Equality Criterion*, and evaluate the exact residual energy outside $\operatorname{span}(e_0, c_1, c_2, s_1, s_2)$.
>
>**Step 1 (Evaluate Even-Symmetry and Sine Harmonic Coefficients):**
>Because $f(x) = x$ is an odd function on the symmetric interval $[-\pi, \pi]$ while $e_0$, $c_1$, and $c_2$ are even, parity immediately gives:
>$$
>\begin{gather}
>\langle f, e_0 \rangle = \frac{1}{\sqrt{2\pi}}\int_{-\pi}^{\pi} x\,dx = 0, \qquad \langle f, c_k \rangle = \frac{1}{\sqrt{\pi}}\int_{-\pi}^{\pi} x\cos(kx)\,dx = 0 \qquad (k \in \{1, 2\}). \tag{3}
>\end{gather}
>$$
>For the odd sine modes $s_k(x) = \sin(kx)/\sqrt{\pi}$ ($k \in \{1, 2\}$), integration by parts ([[Chapter 2 - Linearity, Additivity, and Monotonicity of the Integral]]) yields:
>$$
>\begin{gather}
>\langle f, s_k \rangle = \frac{1}{\sqrt{\pi}}\int_{-\pi}^{\pi} x\sin(kx)\,dx = \frac{1}{\sqrt{\pi}}\left[-\frac{x\cos(kx)}{k} + \frac{\sin(kx)}{k^2}\right]_{-\pi}^{\pi} = \frac{(-1)^{k+1}\,2\sqrt{\pi}}{k}. \tag{4}
>\end{gather}
>$$
>Thus $\langle f, s_1 \rangle = 2\sqrt{\pi}$ and $\langle f, s_2 \rangle = -\sqrt{\pi}$.
>
>**Step 2 (Verify Bessel's Inequality and Compute Residual Energy):**
>The total pulse energy on $[-\pi, \pi]$ is:
>$$
>\begin{gather}
>\|f\|^2 = \int_{-\pi}^{\pi} x^2\,dx = \left[\frac{x^3}{3}\right]_{-\pi}^{\pi} = \frac{2\pi^3}{3} \approx 20.6709. \tag{5}
>\end{gather}
>$$
>Summing the squared inner-product magnitudes from step 3 and step 4 gives the captured harmonic energy:
>$$
>\begin{gather}
>|\langle f, e_0 \rangle|^2 + \sum_{k=1}^2 \big(|\langle f, c_k \rangle|^2 + |\langle f, s_k \rangle|^2\big) = (2\sqrt{\pi})^2 + (-\sqrt{\pi})^2 = 4\pi + \pi = 5\pi \approx 15.7080. \tag{6}
>\end{gather}
>$$
>Consistent with *Theorem: Bessel's Inequality and Span Equality Criterion*, step 6 satisfies $5\pi < \frac{2\pi^3}{3}$ (since $\frac{2\pi^2}{3} \approx 6.5797 > 5$), confirming $f \notin \operatorname{span}(e_0, c_1, c_2, s_1, s_2)$ with uncaptured high-frequency residual energy $\|f - u\|^2 = \|f\|^2 - \|u\|^2 = \frac{2\pi^3}{3} - 5\pi \approx 4.9629$, where $u(x) := 2\sin x - \sin(2x)$.

### Orthonormal Bases, Fourier Expansion, and Parseval's Identity
Combining orthonormality with the basis property from [[Chapter 2 - Bases]] yields an *orthonormal basis*:
$$
\begin{align}
& \textbf{Definition: Orthonormal Basis} \\[5mm]
& \quad \text{Let } V \text{ be an inner product space over } \mathbb{F}. \text{ An \textit{orthonormal basis} of } V \text{ is an orthonormal list} \\[2mm]
& \quad \text{of vectors in } V \text{ that is also a basis of } V.
\end{align}
$$

Because *Corollary: Linear Independence of Orthonormal Lists* guarantees that every orthonormal list is linearly independent, the dimension-counting theorem from [[Chapter 3 - Dimension]] implies that no spanning verification is needed once an orthonormal list reaches length $\dim V$:
$$
\begin{align}
& \textbf{Proposition: Full-Length Orthonormal Lists Are Orthonormal Bases} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional inner product space over } \mathbb{F} \text{ with } n := \dim V. \\[2mm]
& \quad \text{Every orthonormal list of vectors in } V \text{ of length } n \text{ is an orthonormal basis of } V.
\end{align}
$$
(see [[Proof of Full-Length Orthonormal Lists Are Orthonormal Bases]])

For example, in $\mathbb{F}^4$ with the standard Euclidean inner product, the four Walsh–Hadamard vectors (Axler 6.29)
$$
\begin{gather}
e_1 := \Big(\frac{1}{2}, \frac{1}{2}, \frac{1}{2}, \frac{1}{2}\Big), \quad e_2 := \Big(\frac{1}{2}, \frac{1}{2}, -\frac{1}{2}, -\frac{1}{2}\Big), \quad e_3 := \Big(\frac{1}{2}, -\frac{1}{2}, -\frac{1}{2}, \frac{1}{2}\Big), \quad e_4 := \Big(-\frac{1}{2}, \frac{1}{2}, -\frac{1}{2}, \frac{1}{2}\Big) \tag{7}
\end{gather}
$$
each have norm $\sqrt{\frac{1}{4} + \frac{1}{4} + \frac{1}{4} + \frac{1}{4}} = 1$ and pairwise inner products equal to $0$. Because $\dim \mathbb{F}^4 = 4$, *Proposition: Full-Length Orthonormal Lists Are Orthonormal Bases* certifies immediately that $e_1, e_2, e_3, e_4$ is an orthonormal basis of $\mathbb{F}^4$.

With an orthonormal basis $e_1, \dots, e_n$, solving for expansion coefficients collapses to direct inner-product evaluation, turning Bessel's inequality into *Parseval's identity* (published by Marc-Antoine Parseval in 1799) and expressing every inner product in $V$ as the Euclidean inner product of coordinate tuples in $\mathbb{F}^n$:
$$
\begin{align}
& \textbf{Theorem: Fourier Expansion, Parseval's Identity, and Inner-Product Coordinates} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional inner product space over } \mathbb{F}\text{, let } e_1, \dots, e_n \text{ be an orthonormal basis of } V\text{,} \\[2mm]
& \quad \text{and let } u, v \in V. \text{ Then:} \\[3.5mm]
& \qquad \text{(a) \textit{Fourier Expansion:}} \quad v = \sum_{k=1}^n \langle v, e_k \rangle e_k. \\[3.5mm]
& \qquad \text{(b) \textit{Parseval's Identity:}} \quad \|v\|^2 = \sum_{k=1}^n |\langle v, e_k \rangle|^2. \\[3.5mm]
& \qquad \text{(c) \textit{Inner-Product Coordinates:}} \quad \langle u, v \rangle = \sum_{k=1}^n \langle u, e_k \rangle \overline{\langle v, e_k \rangle}.
\end{align}
$$
(see [[Proof of Fourier Expansion, Parseval's Identity, and Inner-Product Coordinates]])

>[!danger]+ Intuition: Isometric Coordinate Transport to $\mathbb{F}^n$
>An orthonormal basis $e_1, \dots, e_n$ acts as a rigid coordinate isomorphism from $V$ onto $\mathbb{F}^n$: assigning to each vector $v \in V$ its Fourier coordinate vector $\big(\langle v, e_1 \rangle, \dots, \langle v, e_n \rangle\big) \in \mathbb{F}^n$ preserves vector norms by Parseval's identity (part (b)) and preserves all inner products by part (c). Geometric calculations in any $n$-dimensional inner product space—whether on polynomials, functions, or weighted vectors—therefore become algebraically identical to Euclidean geometry on $\mathbb{F}^n$.

To expand $v = (1, 2, 4, 7) \in \mathbb{F}^4$ in the Walsh–Hadamard orthonormal basis of step 7 (Axler 6.31), evaluating four inner products instead of solving a $4$-by-$4$ linear system gives $\langle v, e_1 \rangle = 7$, $\langle v, e_2 \rangle = -4$, $\langle v, e_3 \rangle = 1$, and $\langle v, e_4 \rangle = 2$, yielding $(1, 2, 4, 7) = 7e_1 - 4e_2 + e_3 + 2e_4$ directly by *Theorem: Fourier Expansion, Parseval's Identity, and Inner-Product Coordinates*.

---
# The Gram–Schmidt Procedure and Orthonormal Triangularization

### The Gram–Schmidt Orthogonalization Algorithm
To construct orthonormal bases systematically from arbitrary linearly independent lists—named after Jørgen Gram (1850–1916) and Erhard Schmidt (1876–1959)—each new vector has its components along all previously constructed orthogonal directions subtracted before normalization:
$$
\begin{align}
& \textbf{Theorem: Gram–Schmidt Procedure} \\[5mm]
& \quad \text{Let } V \text{ be an inner product space over } \mathbb{F}\text{, and let } v_1, \dots, v_m \text{ be a linearly independent list of vectors in } V. \\[2mm]
& \quad \text{Set } f_1 := v_1 \text{, and for } k = 2, \dots, m \text{ define } f_k \text{ inductively by:} \\[3.5mm]
& \qquad \qquad f_k := v_k - \sum_{j=1}^{k-1} \frac{\langle v_k, f_j \rangle}{\|f_j\|^2} f_j. \\[3.5mm]
& \quad \text{For each } k \in \{1, \dots, m\}\text{, set } e_k := \frac{f_k}{\|f_k\|}. \text{ Then } e_1, \dots, e_m \text{ is an orthonormal list of vectors in } V \text{ satisfying:} \\[3.5mm]
& \qquad \qquad \operatorname{span}(v_1, \dots, v_k) = \operatorname{span}(e_1, \dots, e_k) \qquad \text{for every } k \in \{1, \dots, m\}.
\end{align}
$$
(see [[Proof of the Gram-Schmidt Procedure]])

```easy-tikz
title $\text{Two-Step Gram–Schmidt Orthogonalization in } \mathbb{R}^2$
xlabel $x_1$
ylabel $x_2$
show x from -1.4 to 3.2 and y from -0.4 to 3.2
axes in the middle
equal scale
size 12 x 8
draw a line from (-0.8, -0.6) to (2.8, 2.1) in gray, dashed
draw an arrow from (0.0, 0.0) to (2.4, 1.8) in teal, very thick
draw an arrow from (0.0, 0.0) to (0.8, 0.6) in blue, very thick
draw an arrow from (0.0, 0.0) to (0.4, 2.8) in orange, very thick
draw an arrow from (0.0, 0.0) to (1.6, 1.2) in gray, thick
draw a segment from (1.6, 1.2) to (0.4, 2.8) in purple, dashed
draw an arrow from (0.0, 0.0) to (-1.2, 1.6) in purple, very thick
draw an arrow from (0.0, 0.0) to (-0.6, 0.8) in green, very thick
draw a segment from (1.4, 1.05) to (1.25, 1.25) in purple, thick
draw a segment from (1.25, 1.25) to (1.45, 1.4) in purple, thick
mark (2.4, 1.8), in teal, large
mark (0.8, 0.6), in blue, large
mark (0.4, 2.8), in orange, large
mark (1.6, 1.2), in gray, large
mark (-1.2, 1.6), in purple, large
mark (-0.6, 0.8), in green, large
write "$v_1 = f_1$" at (2.45, 1.75) in teal, right
write "$e_1 = \\frac{f_1}{\\|f_1\\|}$" at (0.85, 0.45) in blue, below
write "$v_2$" at (0.45, 2.85) in orange, right
write "$\\langle v_2, e_1 \\rangle e_1$" at (1.7, 1.05) in gray, right
write "$f_2 = v_2 - \\langle v_2, e_1 \\rangle e_1$" at (-1.2, 1.72) in purple, above
write "$e_2 = \\frac{f_2}{\\|f_2\\|}$" at (-0.68, 0.78) in green, left
```

>[!danger]+ Intuition: Sequential Projection Stripping and Renormalization
>At step $k$, the already-constructed orthonormal vectors $e_1, \dots, e_{k-1}$ span the same subspace as $v_1, \dots, v_{k-1}$. Subtracting the sum of one-dimensional components $\sum_{j=1}^{k-1} \frac{\langle v_k, f_j \rangle}{\|f_j\|^2} f_j$ strips away the entire shadow of $v_k$ inside $\operatorname{span}(v_1, \dots, v_{k-1})$, isolating the residual $f_k$ that is strictly orthogonal to every earlier direction. Linear independence ensures $f_k \neq 0_V$, so dividing by $\|f_k\|$ rescales $f_k$ to unit length without altering any prefix span.

>[!info]+ Remark: Normalized-Vector Formulation of Gram–Schmidt and Classical Legendre Polynomials
>1. **Normalized-Vector Formula:** Since $e_j = f_j / \|f_j\|$ for each $j < k$, sesquilinearity of the inner product gives
>   $$\frac{\langle v_k, f_j \rangle}{\|f_j\|^2} f_j = \left\langle v_k, \frac{f_j}{\|f_j\|} \right\rangle \frac{f_j}{\|f_j\|} = \langle v_k, e_j \rangle e_j.$$
>   When orthonormalizing incrementally by normalizing each vector immediately upon construction, the recursion in *Theorem: Gram–Schmidt Procedure* takes the equivalent normalized-vector form:
>   $$f_k = v_k - \sum_{j=1}^{k-1} \langle v_k, e_j \rangle e_j, \qquad e_k = \frac{f_k}{\|f_k\|}.$$
>2. **Classical Legendre Orthonormal Basis of $\mathcal{P}_2(\mathbb{R})$ on $[-1, 1]$ (Axler 6.34):** Applying *Theorem: Gram–Schmidt Procedure* to the standard monomial basis $1, x, x^2$ on $\mathcal{P}_2(\mathbb{R})$ under $\langle p, q \rangle := \int_{-1}^1 p(t)q(t)\,dt$ yields $f_1 = 1$ ($\|f_1\|^2 = 2$), $f_2 = x$ ($\|f_2\|^2 = \frac{2}{3}$), and $f_3 = x^2 - \frac{1}{3}$ ($\|f_3\|^2 = \frac{8}{45}$). Normalizing produces the classical Legendre orthonormal basis $\sqrt{\frac{1}{2}}, \sqrt{\frac{3}{2}}\,x, \sqrt{\frac{45}{8}}\big(x^2 - \frac{1}{3}\big)$ of $\mathcal{P}_2(\mathbb{R})$.

Every step of the Gram–Schmidt recursion leaves a positive inner product $\langle v_k, e_k \rangle = \|f_k\| > 0$, and that positivity requirement pins down the orthonormalized list uniquely; moreover, applying the recursion to an arbitrary (not necessarily linearly independent) list detects linear dependence automatically whenever $f_k = 0_V$ occurs:
$$
\begin{align}
& \textbf{Proposition: Uniqueness, Positivity, and Linear-Dependence Detection of Gram–Schmidt} \\[5mm]
& \quad \text{Let } V \text{ be an inner product space over } \mathbb{F}\text{, and let } v_1, \dots, v_m \text{ be a list of vectors in } V. \\[3.5mm]
& \qquad \text{1. \textit{Positivity:}} \quad \text{If } v_1, \dots, v_m \text{ is linearly independent and } e_1, \dots, e_m \text{ is produced by *Theorem: Gram–Schmidt Procedure*,} \\[2mm]
& \qquad \quad \text{then } \langle v_k, e_k \rangle > 0 \text{ (is real and strictly positive) for every } k \in \{1, \dots, m\}. \\[3.5mm]
& \qquad \text{2. \textit{Uniqueness:}} \quad \text{If } v_1, \dots, v_m \text{ is linearly independent, then the Gram–Schmidt output } e_1, \dots, e_m \text{ is the unique} \\[2mm]
& \qquad \quad \text{orthonormal list in } V \text{ satisfying } \operatorname{span}(v_1, \dots, v_k) = \operatorname{span}(e_1, \dots, e_k) \text{ and } \langle v_k, e_k \rangle > 0 \text{ for all } k \in \{1, \dots, m\}. \\[3.5mm]
& \qquad \text{3. \textit{Linear-Dependence Detection:}} \quad \text{An arbitrary list } v_1, \dots, v_m \text{ in } V \text{ is linearly dependent if and only if} \\[2mm]
& \qquad \quad \text{computing } f_1 := v_1 \text{ and } f_k := v_k - \sum_{\substack{1 \le j < k \\ f_j \neq 0_V}} \frac{\langle v_k, f_j \rangle}{\|f_j\|^2} f_j \text{ produces } f_k = 0_V \text{ for some } k \in \{1, \dots, m\}.
\end{align}
$$
(see [[Proof of Uniqueness, Positivity, and Linear-Dependence Detection of Gram-Schmidt]])

Applying *Theorem: Gram–Schmidt Procedure* to any basis of a finite-dimensional inner product space guarantees that orthonormal bases always exist, and applying it after extending an orthonormal list to a basis (via [[Chapter 2 - Bases]]) preserves the initial orthonormal vectors unchanged:
$$
\begin{align}
& \textbf{Corollary: Existence of an Orthonormal Basis in Finite-Dimensional Spaces} \\[5mm]
& \quad \text{Every finite-dimensional inner product space } V \text{ over } \mathbb{F} \text{ has an orthonormal basis.}
\end{align}
$$
(see [[Proof of Existence of an Orthonormal Basis in Finite-Dimensional Spaces]])

$$
\begin{align}
& \textbf{Corollary: Extension of an Orthonormal List to an Orthonormal Basis} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional inner product space over } \mathbb{F}. \\[2mm]
& \quad \text{Every orthonormal list of vectors in } V \text{ can be extended to an orthonormal basis of } V.
\end{align}
$$
(see [[Proof of Extension of an Orthonormal List to an Orthonormal Basis]])

>[!example]- Example: Orthogonalizing Coupled-Oscillator Mode Shapes and Perturbation Expansion in $\mathbb{R}^3$ (Acoustics / Vibrational Physics)
>In a symmetric three-mass acoustic resonator ring, pairwise displacement couplings span $\mathbb{R}^3$ via the linearly independent mode-shape list $v_1 := (1, 1, 0)$, $v_2 := (1, 0, 1)$, and $v_3 := (0, 1, 1)$ under the Euclidean inner product. Apply *Theorem: Gram–Schmidt Procedure* to construct an orthonormal basis $e_1, e_2, e_3$ of $\mathbb{R}^3$, verify *Proposition: Uniqueness, Positivity, and Linear-Dependence Detection of Gram–Schmidt*, and expand an initial displacement perturbation $u := (2, -1, 5)$ using *Theorem: Fourier Expansion, Parseval's Identity, and Inner-Product Coordinates*.
>
>**Step 1 (Execute the Gram–Schmidt Procedure):**
>Starting with $f_1 := v_1 = (1, 1, 0)$ gives $\|f_1\|^2 = 1^2 + 1^2 + 0^2 = 2$ and $e_1 := \frac{1}{\sqrt{2}}(1, 1, 0)$. For $k = 2$, $\langle v_2, e_1 \rangle = \frac{1}{\sqrt{2}}(1 + 0 + 0) = \frac{1}{\sqrt{2}}$, so the normalized-vector Gram–Schmidt formula gives:
>$$
>\begin{gather}
>f_2 = v_2 - \langle v_2, e_1 \rangle e_1 = (1, 0, 1) - \frac{1}{2}(1, 1, 0) = \left(\frac{1}{2}, -\frac{1}{2}, 1\right), \qquad \|f_2\|^2 = \frac{1}{4} + \frac{1}{4} + 1 = \frac{3}{2}, \tag{8}
>\end{gather}
>$$
>yielding $e_2 := \sqrt{\frac{2}{3}} f_2 = \frac{1}{\sqrt{6}}(1, -1, 2)$. For $k = 3$, $\langle v_3, e_1 \rangle = \frac{1}{\sqrt{2}}$ and $\langle v_3, e_2 \rangle = \frac{1}{\sqrt{6}}(0 - 1 + 2) = \frac{1}{\sqrt{6}}$, so:
>$$
>\begin{gather}
>f_3 = (0, 1, 1) - \frac{1}{2}(1, 1, 0) - \frac{1}{6}(1, -1, 2) = \left(-\frac{2}{3}, \frac{2}{3}, \frac{2}{3}\right), \qquad \|f_3\|^2 = \frac{4}{9} + \frac{4}{9} + \frac{4}{9} = \frac{4}{3}, \tag{9}
>\end{gather}
>$$
>yielding $e_3 := \frac{\sqrt{3}}{2} f_3 = \frac{1}{\sqrt{3}}(-1, 1, 1)$. Direct inspection confirms $\langle e_j, e_k \rangle = \delta_{jk}$, and *Proposition: Uniqueness, Positivity, and Linear-Dependence Detection of Gram–Schmidt* holds explicitly since $\langle v_1, e_1 \rangle = \sqrt{2} > 0$, $\langle v_2, e_2 \rangle = \frac{3}{\sqrt{6}} > 0$, and $\langle v_3, e_3 \rangle = \frac{2}{\sqrt{3}} > 0$.
>
>**Step 2 (Compute Fourier Coordinates and Verify Parseval's Identity for $u = (2, -1, 5)$):**
>By *Proposition: Full-Length Orthonormal Lists Are Orthonormal Bases*, $e_1, e_2, e_3$ is an orthonormal basis of $\mathbb{R}^3$. Pairing $u = (2, -1, 5)$ with each basis vector yields:
>$$
>\begin{gather}
>\langle u, e_1 \rangle = \frac{2 - 1 + 0}{\sqrt{2}} = \frac{1}{\sqrt{2}}, \qquad \langle u, e_2 \rangle = \frac{2 + 1 + 10}{\sqrt{6}} = \frac{13}{\sqrt{6}}, \qquad \langle u, e_3 \rangle = \frac{-2 - 1 + 5}{\sqrt{3}} = \frac{2}{\sqrt{3}}. \tag{10}
>\end{gather}
>$$
>By *Theorem: Fourier Expansion, Parseval's Identity, and Inner-Product Coordinates*, step 10 gives the modal decomposition $u = \frac{1}{\sqrt{2}}e_1 + \frac{13}{\sqrt{6}}e_2 + \frac{2}{\sqrt{3}}e_3$, and summing squared modal amplitudes recovers total perturbation energy exactly:
>$$
>\begin{gather}
>|\langle u, e_1 \rangle|^2 + |\langle u, e_2 \rangle|^2 + |\langle u, e_3 \rangle|^2 = \frac{1}{2} + \frac{169}{6} + \frac{4}{3} = \frac{3 + 169 + 8}{6} = 30 = 2^2 + (-1)^2 + 5^2 = \|u\|^2. \tag{11}
>\end{gather}
>$$

>[!example]- Example: Shifted Legendre Orthonormal Polynomials on $[0, 1]$ and Wavefront Parseval Verification (Astrophysics / Optical Engineering)
>In adaptive-optics aperture modeling over a normalized radial coordinate $x \in [0, 1]$, wavefront phase aberrations belong to $\mathcal{P}_3(\mathbb{R})$ with inner product $\langle p, q \rangle := \int_0^1 p(x)q(x)\,dx$. Construct the shifted Legendre orthonormal basis $e_1, e_2, e_3$ of the piston–tilt–defocus subspace $\mathcal{P}_2(\mathbb{R})$ via *Theorem: Gram–Schmidt Procedure* on $1, x, x^2$, extend to an orthonormal basis $e_1, e_2, e_3, e_4$ of $\mathcal{P}_3(\mathbb{R})$ using $x^3$, and verify Parseval's identity for the cubic coma phase profile $w(x) := 20x^3$.
>
>**Step 1 (Construct the Shifted Legendre Orthonormal Basis of $\mathcal{P}_2(\mathbb{R})$):**
>Using $\int_0^1 x^m\,dx = \frac{1}{m+1}$:
>- For $v_1(x) = 1$, $f_1(x) = 1$ and $\|f_1\|^2 = \int_0^1 1\,dx = 1$, so $e_1(x) := 1$.
>- For $v_2(x) = x$, $\langle x, e_1 \rangle = \int_0^1 x\,dx = \frac{1}{2}$, so $f_2(x) = x - \frac{1}{2}$ and $\|f_2\|^2 = \int_0^1 \big(x - \frac{1}{2}\big)^2 dx = \frac{1}{12}$, giving $e_2(x) := \sqrt{12}\big(x - \frac{1}{2}\big) = \sqrt{3}(2x - 1)$.
>- For $v_3(x) = x^2$, $\langle x^2, e_1 \rangle = \frac{1}{3}$ and $\langle x^2, e_2 \rangle = \sqrt{3}\int_0^1 (2x^3 - x^2)\,dx = \frac{\sqrt{3}}{6}$, so:
>  $$
>  \begin{gather}
>  f_3(x) = x^2 - \frac{1}{3} - \frac{\sqrt{3}}{6}\cdot\sqrt{3}(2x - 1) = x^2 - x + \frac{1}{6}, \qquad \|f_3\|^2 = \int_0^1 \left(x^2 - x + \frac{1}{6}\right)^2 dx = \frac{1}{180}, \tag{12}
>  \end{gather}
>  $$
>  giving $e_3(x) := \sqrt{180}\big(x^2 - x + \frac{1}{6}\big) = \sqrt{5}(6x^2 - 6x + 1)$.
>
>**Step 2 (Extend to $\mathcal{P}_3(\mathbb{R})$ by Gram–Schmidt on $v_4(x) = x^3$):**
>By *Corollary: Extension of an Orthonormal List to an Orthonormal Basis* applied with $v_4(x) = x^3$, the projections onto $e_1, e_2, e_3$ are $\langle x^3, e_1 \rangle = \frac{1}{4}$, $\langle x^3, e_2 \rangle = \sqrt{3}\big(\frac{2}{5} - \frac{1}{4}\big) = \frac{3\sqrt{3}}{20}$, and $\langle x^3, e_3 \rangle = \sqrt{5}\big(\frac{6}{6} - \frac{6}{5} + \frac{1}{4}\big) = \frac{\sqrt{5}}{20}$. Subtracting these terms yields:
>$$
>\begin{gather}
>f_4(x) = x^3 - \frac{1}{4} - \frac{9}{20}(2x - 1) - \frac{1}{4}(6x^2 - 6x + 1) = x^3 - \frac{3}{2}x^2 + \frac{3}{5}x - \frac{1}{20}. \tag{13}
>\end{gather}
>$$
>Direct integration of $(f_4(x))^2$ on $[0, 1]$ gives $\|f_4\|^2 = \frac{1}{2800}$, so $e_4(x) := 20\sqrt{7}\,f_4(x) = \sqrt{7}(20x^3 - 30x^2 + 12x - 1)$.
>
>**Step 3 (Expand $w(x) = 20x^3$ and Verify Parseval's Identity):**
>From step 2 and step 13, multiplying $x^3 = \frac{1}{4}e_1 + \frac{3\sqrt{3}}{20}e_2 + \frac{\sqrt{5}}{20}e_3 + \frac{1}{20\sqrt{7}}e_4$ by $20$ gives the exact Fourier expansion of $w(x) = 20x^3$ in $\mathcal{P}_3(\mathbb{R})$:
>$$
>\begin{gather}
>w = 5e_1 + 3\sqrt{3}\,e_2 + \sqrt{5}\,e_3 + \frac{1}{\sqrt{7}}e_4. \tag{14}
>\end{gather}
>$$
>Evaluating the wavefront variance directly gives $\|w\|^2 = \int_0^1 (20x^3)^2\,dx = 400\int_0^1 x^6\,dx = \frac{400}{7}$. Summing the squared modal coordinates from step 14 yields:
>$$
>\begin{gather}
>\sum_{k=1}^4 |\langle w, e_k \rangle|^2 = 5^2 + (3\sqrt{3})^2 + (\sqrt{5})^2 + \left(\frac{1}{\sqrt{7}}\right)^2 = 25 + 27 + 5 + \frac{1}{7} = \frac{400}{7} = \|w\|^2, \tag{15}
>\end{gather}
>$$
>verifying Parseval's identity in *Theorem: Fourier Expansion, Parseval's Identity, and Inner-Product Coordinates* (and showing that truncating $w$ to $\mathcal{P}_2(\mathbb{R})$ captures $57$ units of variance while leaving residual energy $\frac{1}{7}$ in $e_4$).

### Orthonormal Upper-Triangularization and Schur's Theorem
In [[Chapter 3 - Upper-Triangular Matrices]], an operator $T \in \mathcal{L}(V)$ on a finite-dimensional space $V$ was shown to admit an upper-triangular matrix with respect to a basis $v_1, \dots, v_n$ if and only if every prefix span $\operatorname{span}(v_1, \dots, v_k)$ is $T$-invariant, and to admit *some* upper-triangularizing basis if and only if its minimal polynomial $p_T$ ([[Chapter 2 - The Minimal Polynomial]]) factors into linear factors over $\mathbb{F}$. Because *Theorem: Gram–Schmidt Procedure* preserves every prefix span $\operatorname{span}(e_1, \dots, e_k) = \operatorname{span}(v_1, \dots, v_k)$, any upper-triangularizing basis can be upgraded directly to an *orthonormal* upper-triangularizing basis without losing triangularity:
$$
\begin{align}
& \textbf{Theorem: Upper-Triangular Matrix with Respect to an Orthonormal Basis} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional inner product space over } \mathbb{F}\text{, and let } T \in \mathcal{L}(V). \\[2mm]
& \quad \text{Then } T \text{ has an upper-triangular matrix with respect to some orthonormal basis of } V \text{ if and only if} \\[2mm]
& \quad \text{the minimal polynomial } p_T \text{ equals } (z - \lambda_1)\cdots(z - \lambda_m) \text{ for some } \lambda_1, \dots, \lambda_m \in \mathbb{F}.
\end{align}
$$
(see [[Proof of Upper-Triangular Matrix with Respect to an Orthonormal Basis]])

Over $\mathbb{F} = \mathbb{C}$, the Fundamental Theorem of Algebra ([[Chapter 1 - Polynomials and Factorization]]) forces every polynomial—including $p_T$—to split completely into linear factors, yielding Issai Schur's 1909 triangularization theorem:
$$
\begin{align}
& \textbf{Theorem: Schur's Theorem (Complex Orthonormal Triangularization)} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional complex inner product space (}\mathbb{F} = \mathbb{C}\text{), and let } T \in \mathcal{L}(V). \\[2mm]
& \quad \text{Then } T \text{ has an upper-triangular matrix with respect to some orthonormal basis of } V.
\end{align}
$$
(see [[Proof of Schur's Theorem]])

Just as [[Chapter 5 - Commuting Operators]] lifted single-operator triangularizability over $\mathbb{C}$ to arbitrary commuting families via a shared complete invariant flag, applying *Theorem: Gram–Schmidt Procedure* to that shared flag orthonormalizes all operators in the family simultaneously:
$$
\begin{align}
& \textbf{Theorem: Simultaneous Orthonormal Triangularization of Commuting Complex Families} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional complex inner product space (}\mathbb{F} = \mathbb{C}\text{), and let } \mathcal{E} \subseteq \mathcal{L}(V) \\[2mm]
& \quad \text{be a commuting family of operators (meaning } ST = TS \text{ for all } S, T \in \mathcal{E}\text{).} \\[2mm]
& \quad \text{Then there exists an orthonormal basis of } V \text{ with respect to which every } T \in \mathcal{E} \text{ has an upper-triangular matrix.}
\end{align}
$$
(see [[Proof of Simultaneous Orthonormal Triangularization of Commuting Complex Families]])

>[!danger]+ Intuition: Rigidly Rotated Invariant Flags
>In [[Chapter 3 - Upper-Triangular Matrices]], upper-triangularizability depended only on finding a nested chain of $T$-invariant subspaces $\{0_V\} = V_0 \subsetneq V_1 \subsetneq \cdots \subsetneq V_n = V$. Because Gram–Schmidt replaces any basis adapted to that flag by an orthonormal basis generating the exact same nested subspaces $V_k = \operatorname{span}(e_1, \dots, e_k)$, triangularity is preserved while the coordinate frame becomes isometric.

>[!example]- Example: Schur Orthonormal Triangularization of a Coupled Pitch–Roll Rate Operator on $\mathbb{C}^2$ (Control Theory / Aerospace Dynamics)
>Consider the linearized coupled pitch–roll rate operator $T \in \mathcal{L}(\mathbb{C}^2)$ defined on the standard Euclidean space $\mathbb{C}^2$ by $T(z_1, z_2) := (z_1 - 2z_2, z_1 + 3z_2)$, whose standard-basis matrix is
>$$
>\begin{gather}
>\mathcal{M}(T) = \begin{pmatrix} 1 & -2 \\ 1 & 3 \end{pmatrix}. \tag{16}
>\end{gather}
>$$
>Because the eigenvalues of $T$ are nonreal, $T$ admits no real upper-triangularization over $\mathbb{R}^2$; over $\mathbb{C}^2$, construct an explicit orthonormal basis $(e_1, e_2)$ satisfying *Theorem: Schur's Theorem (Complex Orthonormal Triangularization)* and verify the resulting upper-triangular matrix $\mathcal{M}\big(T, (e_1, e_2)\big)$.
>
>**Step 1 (Identify an Eigenpair and Normalize the First Flag Vector):**
>By [[Chapter 3 - Matrices]] and [[Chapter 2 - The Minimal Polynomial]], the minimal polynomial of $T$ satisfies $(z - 1)(z - 3) + 2 = z^2 - 4z + 5 = (z - (2 + i))(z - (2 - i))$, giving distinct complex eigenvalues $\lambda_1 = 2 + i$ and $\lambda_2 = 2 - i$. Solving $(T - (2 + i)I_{\mathbb{C}^2})v_1 = 0_{\mathbb{C}^2}$ requires $(-1 - i)z_1 - 2z_2 = 0$, satisfied by the eigenvector $v_1 := (1 - i, -1)$. Its norm satisfies $\|v_1\|^2 = |1 - i|^2 + |-1|^2 = 2 + 1 = 3$, so normalizing produces the unit eigenvector:
>$$
>\begin{gather}
>e_1 := \frac{1}{\sqrt{3}}(1 - i, -1), \qquad T e_1 = (2 + i)e_1. \tag{17}
>\end{gather}
>$$
>
>**Step 2 (Extend to an Orthonormal Basis of $\mathbb{C}^2$ via Gram–Schmidt):**
>Append $v_2 := (1, 0)$ (not a scalar multiple of $e_1$) and apply the normalized-vector Gram–Schmidt formula (*Theorem: Gram–Schmidt Procedure* and *Corollary: Extension of an Orthonormal List to an Orthonormal Basis*), remembering conjugate-linearity in the second slot:
>$$
>\begin{gather}
>\langle v_2, e_1 \rangle = \left\langle (1, 0), \frac{1}{\sqrt{3}}(1 - i, -1) \right\rangle = \frac{1}{\sqrt{3}}(1 \cdot \overline{1 - i} + 0 \cdot (-1)) = \frac{1 + i}{\sqrt{3}}. \tag{18}
>\end{gather}
>$$
>Subtracting $\langle v_2, e_1 \rangle e_1$ from $v_2$ gives:
>$$
>\begin{gather}
>f_2 = (1, 0) - \frac{1 + i}{3}(1 - i, -1) = (1, 0) - \frac{1}{3}(2, -1 - i) = \frac{1}{3}(1, 1 + i), \tag{19}
>\end{gather}
>$$
>with $\|f_2\|^2 = \frac{1}{9}\big(1^2 + |1 + i|^2\big) = \frac{1}{9}(1 + 2) = \frac{1}{3}$, hence $\|f_2\| = \frac{1}{\sqrt{3}}$ and $e_2 := \sqrt{3}\,f_2 = \frac{1}{\sqrt{3}}(1, 1 + i)$. Checking orthogonality confirms $\langle e_2, e_1 \rangle = \frac{1}{3}\big(1\cdot(1+i) + (1+i)(-1)\big) = 0$.
>
>**Step 3 (Compute the Schur Upper-Triangular Matrix $\mathcal{M}\big(T, (e_1, e_2)\big)$):**
>Applying $T$ to $e_2$ gives $T e_2 = \frac{1}{\sqrt{3}}T(1, 1 + i) = \frac{1}{\sqrt{3}}(-1 - 2i, 4 + 3i)$. Expanding $T e_2$ in the orthonormal basis $(e_1, e_2)$ via *Theorem: Fourier Expansion, Parseval's Identity, and Inner-Product Coordinates* yields:
>$$
>\begin{gather}
>\langle T e_2, e_1 \rangle = \frac{1}{3}\big((-1 - 2i)\overline{(1 - i)} + (4 + 3i)(-1)\big) = \frac{1}{3}\big((-1 - 2i)(1 + i) - 4 - 3i\big) = \frac{-3 - 6i}{3} = -1 - 2i, \\[2mm]
>\langle T e_2, e_2 \rangle = \frac{1}{3}\big((-1 - 2i)\cdot 1 + (4 + 3i)\overline{(1 + i)}\big) = \frac{1}{3}\big((-1 - 2i) + (4 + 3i)(1 - i)\big) = \frac{6 - 3i}{3} = 2 - i. \tag{20}
>\end{gather}
>$$
>Combining step 17 and step 20 produces the Schur upper-triangular representation displaying both eigenvalues $\lambda_1 = 2 + i$ and $\lambda_2 = 2 - i$ on the diagonal:
>$$
>\begin{gather}
>\mathcal{M}\big(T, (e_1, e_2)\big) = \begin{pmatrix} 2 + i & -1 - 2i \\ 0 & 2 - i \end{pmatrix}. \tag{21}
>\end{gather}
>$$

---
# Riesz Representation, Dual Functionals, and Metric Completeness

### Linear Functionals and the Riesz Representation Theorem
In [[Chapter 6 - Duality]], a *linear functional* on $V$ was defined as a linear map $\varphi \in \mathcal{L}(V, \mathbb{F})$, and the *dual space* of $V$ was defined as $V' := \mathcal{L}(V, \mathbb{F})$ (Axler 6.39). Whenever $V$ is equipped with an inner product, every fixed vector $v \in V$ automatically induces a linear functional $\varphi_v \in V'$ via $\varphi_v(u) := \langle u, v \rangle$ (*Proposition: Elementary Algebraic Properties of an Inner Product* in [[Chapter 1 - Inner Products and Norms]]). For instance:
- **Coordinate Functional on $\mathbb{F}^3$ (Axler 6.40):** The linear functional $\varphi(z_1, z_2, z_3) := 2z_1 - 5z_2 + z_3$ on $\mathbb{F}^3$ has the exact inner-product form $\varphi(z) = \langle z, w \rangle$ with $w = (2, -5, 1)$ (since all entries of $w$ are real).
- **Trigonometric Sampling Functional on $\mathcal{P}_5(\mathbb{R})$ (Axler 6.41):** On $\mathcal{P}_5(\mathbb{R})$ equipped with $\langle p, q \rangle := \int_{-1}^1 p(t)q(t)\,dt$, the map $\varphi(p) := \int_{-1}^1 p(t)\cos(\pi t)\,dt$ is a linear functional even though $t \mapsto \cos(\pi t)$ does not lie in $\mathcal{P}_5(\mathbb{R})$.

Frigyes Riesz (1880–1956) established that on every finite-dimensional inner product space, *every* linear functional $\varphi \in V'$ arises in this exact way from a unique representing vector $v \in V$:
$$
\begin{align}
& \textbf{Theorem: Riesz Representation Theorem (Finite-Dimensional)} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional inner product space over } \mathbb{F}\text{, and let } \varphi \in V' \text{ be a linear functional on } V. \\[2mm]
& \quad \text{Then there exists a unique vector } v \in V \text{ such that:} \\[3.5mm]
& \qquad \qquad \varphi(u) = \langle u, v \rangle \qquad \text{for every } u \in V. \\[3.5mm]
& \quad \text{Explicitly, for any orthonormal basis } e_1, \dots, e_n \text{ of } V\text{, the unique representing vector is given by:} \\[3.5mm]
& \qquad \qquad v = \sum_{k=1}^n \overline{\varphi(e_k)}\,e_k.
\end{align}
$$
(see [[Proof of the Riesz Representation Theorem]])

```easy-tikz
title $\text{Riesz Representation Dual Pairing: } V \ni v \longleftrightarrow \varphi_v = \langle \cdot, v \rangle \in V'$
xlabel $x_1$
ylabel $x_2$
show x from 0.0 to 12.0 and y from 0.0 to 6.5
axes on the edges
equal scale
size 12 x 8
draw a segment from (0.6, 1.0) to (4.4, 1.0) in teal, very thick
draw a segment from (4.4, 1.0) to (4.4, 5.4) in teal, very thick
draw a segment from (4.4, 5.4) to (0.6, 5.4) in teal, very thick
draw a segment from (0.6, 5.4) to (0.6, 1.0) in teal, very thick
draw a segment from (7.6, 1.0) to (11.4, 1.0) in purple, very thick
draw a segment from (11.4, 1.0) to (11.4, 5.4) in purple, very thick
draw a segment from (11.4, 5.4) to (7.6, 5.4) in purple, very thick
draw a segment from (7.6, 5.4) to (7.6, 1.0) in purple, very thick
write "$V \\text{ (Inner Product Space)}$" at (2.5, 5.75) in teal, above
write "$V' = \\mathcal{L}(V, \\mathbb{F}) \\text{ (Dual Space)}$" at (9.5, 5.75) in purple, above
mark (2.5, 4.1), in teal, large
mark (2.5, 2.2), in orange, large
mark (9.5, 4.1), in purple, large
mark (9.5, 2.2), in red, large
write "$v$" at (2.25, 4.1) in teal, left
write "$\\lambda v$" at (2.25, 2.2) in orange, left
write "$\\varphi_v = \\langle \\cdot, v \\rangle$" at (9.75, 4.1) in purple, right
write "$\\varphi_{\\lambda v} = \\overline{\\lambda}\\,\\varphi_v$" at (9.75, 2.2) in red, right
draw an arrow from (2.7, 4.1) to (9.3, 4.1) in blue, very thick
draw an arrow from (9.3, 3.85) to (2.7, 3.85) in blue, dashed
draw an arrow from (2.7, 2.2) to (9.3, 2.2) in orange, very thick
draw an arrow from (2.5, 3.9) to (2.5, 2.4) in orange, thick
draw an arrow from (9.5, 3.9) to (9.5, 2.4) in red, thick
write "$v \\mapsto \\langle \\cdot, v \\rangle$" at (6.0, 4.35) in blue, above
write "$\\varphi \\mapsto \\sum_{k=1}^n \\overline{\\varphi(e_k)}\\,e_k$" at (6.0, 3.25) in blue, below
write "$\\text{Scale by } \\lambda$" at (2.25, 3.15) in orange, left
write "$\\text{Scale by } \\overline{\\lambda}$" at (9.75, 3.15) in red, right
write "$\\mathbb{F} = \\mathbb{R}: \\; \\overline{\\lambda} = \\lambda \\text{ (Linear)} \\qquad | \\qquad \\mathbb{F} = \\mathbb{C}: \\; \\overline{\\lambda} \\neq \\lambda \\text{ (Conjugate-Linear)}$" at (6.0, 0.35) in black, above
```

>[!danger]+ Intuition: Rebuilding an Abstract Measurement Functional as a Single Probe Vector
>Any linear functional $\varphi \in V'$ is completely determined by the $n$ scalar readings $\varphi(e_1), \dots, \varphi(e_n)$ it outputs on an orthonormal basis $e_1, \dots, e_n$. Assembling the single vector $v := \sum_{k=1}^n \overline{\varphi(e_k)}\,e_k$ inside $V$ encodes all $n$ readings into one inner-product probe $\langle \cdot, v \rangle$ (the complex conjugate cancels the conjugation in the second slot of $\langle e_k, v \rangle$), and although the formula uses a chosen orthonormal basis, uniqueness guarantees that the resulting vector $v$ is completely independent of that basis choice.

>[!warning]+ Warning: Linearity over $\mathbb{R}$ versus Conjugate-Linearity over $\mathbb{C}$ of the Riesz Map
>Let $\Phi : V \to V'$ denote the Riesz bijection sending each vector $v \in V$ to $\Phi(v) := \varphi_v := \langle \cdot, v \rangle \in V'$. Because $\langle u, v_1 + v_2 \rangle = \langle u, v_1 \rangle + \langle u, v_2 \rangle$, $\Phi$ is always additive: $\varphi_{v_1 + v_2} = \varphi_{v_1} + \varphi_{v_2}$. However, for any scalar $\lambda \in \mathbb{F}$ and $u \in V$:
>
>$$
>\begin{gather}
>\varphi_{\lambda v}(u) = \langle u, \lambda v \rangle = \overline{\lambda}\langle u, v \rangle = \big(\overline{\lambda}\varphi_v\big)(u). \tag{22}
>\end{gather}
>$$
>
>Over $\mathbb{F} = \mathbb{R}$, $\overline{\lambda} = \lambda$, so $\Phi : V \to V'$ is a linear isomorphism onto the dual space ([[Chapter 6 - Duality]]). Over $\mathbb{F} = \mathbb{C}$, $\Phi$ is *conjugate-linear* (*antilinear*), meaning $\Phi(\lambda v) = \overline{\lambda}\Phi(v)$ rather than $\lambda \Phi(v)$. Dropping the complex conjugate on $\varphi(e_k)$ in the Riesz formula $v = \sum_{k=1}^n \overline{\varphi(e_k)}\,e_k$ is a standard error over $\mathbb{C}$.

Applying *Theorem: Riesz Representation Theorem (Finite-Dimensional)* to Axler Example 6.44 illustrates how an integral against a non-polynomial weight collapses to a polynomial inside $\mathcal{P}_m(\mathbb{R})$: for $\varphi(p) = \int_{-1}^1 p(t)\cos(\pi t)\,dt$ on $\mathcal{P}_2(\mathbb{R})$ with the Legendre orthonormal basis $\sqrt{\frac{1}{2}}, \sqrt{\frac{3}{2}}\,x, \sqrt{\frac{45}{8}}\big(x^2 - \frac{1}{3}\big)$, evaluating $q = \varphi(e_1)e_1 + \varphi(e_2)e_2 + \varphi(e_3)e_3$ produces $q(x) = \frac{15}{2\pi^2}(1 - 3x^2)$, while on $\mathcal{P}_5(\mathbb{R})$ the exact representing polynomial is $q(x) = \frac{105}{8\pi^4}\big((27 - 2\pi^2) + (24\pi^2 - 270)x^2 + (315 - 30\pi^2)x^4\big)$.

>[!example]- Example: Riesz Representation of a Discounted Cash-Flow Intensity Functional on $\mathcal{P}_2(\mathbb{R})$ (Quantitative Finance / Fixed-Income Yield-Curve Functionals)
>In fixed-income term-structure modeling over maturity $t \in [0, 1]$, quadratic forward-curve perturbations belong to $\mathcal{P}_2(\mathbb{R})$ equipped with the $L^2$ inner product $\langle p, q \rangle := \int_0^1 p(t)q(t)\,dt$. Under a constant continuous discount rate of $100\%$ ($r = 1$), the present value of a quadratic cash-flow profile $p \in \mathcal{P}_2(\mathbb{R})$ defines the linear functional:
>$$
>\begin{gather}
>\varphi(p) := \int_0^1 p(t)e^{-t}\,dt. \tag{23}
>\end{gather}
>$$
>Because $t \mapsto e^{-t}$ is not a polynomial, it does not lie in $\mathcal{P}_2(\mathbb{R})$. Use *Theorem: Riesz Representation Theorem (Finite-Dimensional)* and the shifted Legendre orthonormal basis $e_1, e_2, e_3$ of $\mathcal{P}_2(\mathbb{R})$ from the earlier optics example to find the unique polynomial $q \in \mathcal{P}_2(\mathbb{R})$ satisfying $\varphi(p) = \langle p, q \rangle$ for every $p \in \mathcal{P}_2(\mathbb{R})$, and verify the identity on $1, t, t^2$.
>
>**Step 1 (Evaluate Monomial Discount Integrals):**
>Integrating by parts ([[Chapter 2 - Linearity, Additivity, and Monotonicity of the Integral]]) gives the moments $I_m := \int_0^1 t^m e^{-t}\,dt$:
>$$
>\begin{gather}
>I_0 = \big[-e^{-t}\big]_0^1 = 1 - e^{-1}, \qquad I_1 = \big[-te^{-t}\big]_0^1 + I_0 = 1 - 2e^{-1}, \qquad I_2 = \big[-t^2 e^{-t}\big]_0^1 + 2I_1 = 2 - 5e^{-1}. \tag{24}
>\end{gather}
>$$
>
>**Step 2 (Evaluate $\varphi$ on the Shifted Legendre Orthonormal Basis):**
>Recall from step 12 that the shifted Legendre orthonormal basis of $\mathcal{P}_2(\mathbb{R})$ is $e_1(t) = 1$, $e_2(t) = \sqrt{3}(2t - 1)$, and $e_3(t) = \sqrt{5}(6t^2 - 6t + 1)$. Using step 24 and linearity of $\varphi$ yields:
>$$
>\begin{gather}
>\varphi(e_1) = I_0 = 1 - e^{-1}, \\[2mm]
>\varphi(e_2) = \sqrt{3}(2I_1 - I_0) = \sqrt{3}(1 - 3e^{-1}), \\[2mm]
>\varphi(e_3) = \sqrt{5}(6I_2 - 6I_1 + I_0) = \sqrt{5}\big(6(2 - 5e^{-1}) - 6(1 - 2e^{-1}) + (1 - e^{-1})\big) = \sqrt{5}(7 - 19e^{-1}). \tag{25}
>\end{gather}
>$$
>
>**Step 3 (Assemble the Riesz Polynomial $q$ and Verify Moment Matching):**
>Because $\mathbb{F} = \mathbb{R}$, $\overline{\varphi(e_k)} = \varphi(e_k)$, so *Theorem: Riesz Representation Theorem (Finite-Dimensional)* gives:
>$$
>\begin{gather}
>q(t) = \varphi(e_1)e_1(t) + \varphi(e_2)e_2(t) + \varphi(e_3)e_3(t) = (1 - e^{-1}) + 3(1 - 3e^{-1})(2t - 1) + 5(7 - 19e^{-1})(6t^2 - 6t + 1). \tag{26}
>\end{gather}
>$$
>Collecting powers of $t$ in step 26 produces the unique representing polynomial in $\mathcal{P}_2(\mathbb{R})$:
>$$
>\begin{gather}
>q(t) = (33 - 87e^{-1}) + (-204 + 552e^{-1})t + (210 - 570e^{-1})t^2. \tag{27}
>\end{gather}
>$$
>Checking against the basis $1, t, t^2$ confirms exact agreement with step 24:
>- $\langle 1, q \rangle = (33 - 87e^{-1}) + \frac{1}{2}(-204 + 552e^{-1}) + \frac{1}{3}(210 - 570e^{-1}) = 1 - e^{-1} = \varphi(1)$,
>- $\langle t, q \rangle = \frac{1}{2}(33 - 87e^{-1}) + \frac{1}{3}(-204 + 552e^{-1}) + \frac{1}{4}(210 - 570e^{-1}) = 1 - 2e^{-1} = \varphi(t)$,
>- $\langle t^2, q \rangle = \frac{1}{3}(33 - 87e^{-1}) + \frac{1}{4}(-204 + 552e^{-1}) + \frac{1}{5}(210 - 570e^{-1}) = 2 - 5e^{-1} = \varphi(t^2)$.

Finite-dimensionality is indispensable in *Theorem: Riesz Representation Theorem (Finite-Dimensional)*: on infinite-dimensional inner product spaces, concrete linear functionals such as pointwise evaluation on $C([-1, 1], \mathbb{R})$ fail to be represented by any vector in the space:
$$
\begin{align}
& \textbf{Proposition: Failure of Riesz Representation in Infinite-Dimensional Spaces} \\[5mm]
& \quad \text{Let } V := C([-1, 1], \mathbb{R}) \text{ be equipped with the } L^2 \text{ inner product } \langle f, g \rangle := \int_{-1}^1 f(x)g(x)\,dx, \\[2mm]
& \quad \text{and let } \varphi : V \to \mathbb{R} \text{ be the point-evaluation map } \varphi(f) := f(0). \\[2mm]
& \quad \text{Then } \varphi \text{ is a linear functional on } V\text{, yet there does not exist any } g \in C([-1, 1], \mathbb{R}) \text{ such that} \\[3.5mm]
& \qquad \qquad \varphi(f) = \langle f, g \rangle \qquad \text{for every } f \in C([-1, 1], \mathbb{R}).
\end{align}
$$
(see [[Proof of Failure of Riesz Representation in Infinite-Dimensional Spaces]])

### Norm Equivalence and Metric Completeness
Orthonormal bases also govern the analytic topology of finite-dimensional inner product spaces. Because *Theorem: Fourier Expansion, Parseval's Identity, and Inner-Product Coordinates* identifies any $n$-dimensional inner product space isometrically with $\mathbb{F}^n$, any two inner-product norms on a finite-dimensional space are mutually bounded up to positive scalar constants, and the induced distance $d(u, v) := \|u - v\|$ turns every finite-dimensional inner product space into a complete metric space (in the sense of Cauchy sequences from [[Chapter 1 - Limits of Sequences]]), forcing every finite-dimensional subspace of an arbitrary (possibly infinite-dimensional) inner product space to be closed:
$$
\begin{align}
& \textbf{Proposition: Norm Equivalence and Metric Completeness of Finite-Dimensional Inner Product Spaces} \\[5mm]
& \quad \text{Let } V \text{ be an inner product space over } \mathbb{F} \text{ with induced norm } \|\cdot\|. \text{ Then:} \\[3.5mm]
& \qquad \text{1. \textit{Inner-Product Norm Dominance:}} \quad \text{If } V \text{ is finite-dimensional and } \|\cdot\|_1, \|\cdot\|_2 \text{ are norms induced by two} \\[2mm]
& \qquad \quad \text{inner products } \langle \cdot, \cdot \rangle_1, \langle \cdot, \cdot \rangle_2 \text{ on } V\text{, then there exists } c > 0 \text{ such that } \|v\|_1 \le c\|v\|_2 \text{ for all } v \in V. \\[3.5mm]
& \qquad \text{2. \textit{Induced Metric:}} \quad \text{The function } d : V \times V \to [0, \infty) \text{ defined by } d(u, v) := \|u - v\| \text{ is a metric on } V. \\[3.5mm]
& \qquad \text{3. \textit{Completeness in Finite Dimensions:}} \quad \text{If } V \text{ is finite-dimensional, then } (V, d) \text{ is a complete metric space} \\[2mm]
& \qquad \quad \text{(every Cauchy sequence in } V \text{ converges to a limit in } V\text{).} \\[3.5mm]
& \qquad \text{4. \textit{Closedness of Finite-Dimensional Subspaces:}} \quad \text{Every finite-dimensional subspace } U \subseteq V \text{ of an arbitrary} \\[2mm]
& \qquad \quad \text{inner product space } V \text{ is a closed subset of } (V, d).
\end{align}
$$
(see [[Proof of Norm Equivalence and Metric Completeness of Finite-Dimensional Inner Product Spaces]])

>[!danger]+ Intuition: Analytic Rigidity of Finite-Dimensional Inner Product Geometry
>Although infinite-dimensional inner product spaces such as $C([-1, 1], \mathbb{R})$ with the $L^2$ metric can contain Cauchy sequences of continuous functions converging toward discontinuous step functions outside the space, no such escape can happen inside any finite-dimensional subspace $U$. Choosing an orthonormal basis of $U$ coordinates every Cauchy sequence in $U$ into $n$ scalar Cauchy sequences in $\mathbb{F}$, each of which converges inside $\mathbb{R}$ or $\mathbb{C}$, locking the limit firmly inside $U$.
