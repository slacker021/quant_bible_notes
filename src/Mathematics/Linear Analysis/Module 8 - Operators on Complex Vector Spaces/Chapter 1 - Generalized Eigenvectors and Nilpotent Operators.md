---
dg-publish: true
---
# Generalized Eigenvectors and Nilpotent Operators
In Module 5, [[Chapter 1 - Invariant Subspaces]] through [[Chapter 5 - Commuting Operators]] established a sharp spectral dichotomy for linear operators on finite-dimensional spaces. By *Theorem: Complex Upper- and Lower-Triangularizability* in [[Chapter 3 - Upper-Triangular Matrices]], every operator $T \in \mathcal{L}(V)$ on a finite-dimensional complex vector space $V$ admits an upper-triangular matrix representation in a suitable basis. Yet by *Theorem: Minimal-Polynomial Characterization of Diagonalizability* in [[Chapter 4 - Diagonalizable Operators]], $T$ can be diagonalized—decomposing $V$ into a direct sum of ordinary eigenspaces $E(\lambda, T)$—if and only if its minimal polynomial $p_T$ factors into *distinct* linear factors. Whenever $p_T$ contains a repeated factor $(z - \lambda)^r$ with $r \ge 2$, eigenvectors alone fail to span $V$, leaving strictly off-diagonal coupling that no basis of eigenvectors can eliminate. Overcoming this defect requires enlarging each eigenspace $\operatorname{null}(T - \lambda I_V)$ to the *generalized eigenspace* $G(\lambda, T)$ formed by vectors annihilated by arbitrary powers $(T - \lambda I_V)^k$, and isolating the *nilpotent operators* that govern the residual action of $T - \lambda I_V$ on each $G(\lambda, T)$.

Throughout this chapter, $\mathbb{F}$ denotes either $\mathbb{R}$ or $\mathbb{C}$ in the sense of [[Chapter 1 - Scalar Fields and Coordinate Spaces]], $V$ denotes a vector space over $\mathbb{F}$ (assumed finite-dimensional wherever dimension bounds or matrix representations are invoked, and arbitrary when explicitly noted), and $\mathcal{L}(V)$, $I_V$, $\sigma(T)$, $p(T)$, $p_T$, $E(\lambda, T)$, and $\mathcal{M}\big(T, (v_1, \dots, v_n)\big)$ retain their meanings from [[Chapter 1 - Vector Space of Linear Maps]], [[Chapter 1 - Invariant Subspaces]], [[Chapter 2 - The Minimal Polynomial]], [[Chapter 3 - Upper-Triangular Matrices]], and [[Chapter 4 - Diagonalizable Operators]]. Building upon [[Chapter 3 - Subspaces, Sums, and Direct Sums]], [[Chapter 1 - Span and Linear Independence]], [[Chapter 2 - Bases]], [[Chapter 3 - Dimension]], [[Chapter 2 - Null Spaces and Ranges]], [[Chapter 3 - Matrices]], [[Chapter 4 - Invertibility and Isomorphisms]], [[Chapter 1 - Polynomials and Factorization]], and Module 5, this chapter establishes the stabilization of operator-power null spaces and ranges, proves the Fitting direct-sum decomposition, introduces generalized eigenvectors and generalized eigenspaces, proves the linear independence of generalized eigenvectors across distinct eigenvalues, characterizes nilpotent operators via dimension bounds, minimal polynomials, spectra, and strictly upper-triangular matrices, derives closed-form polynomial inverses for unipotent perturbations, and proves that commuting nilpotent operators form a subspace closed under products.

---
# Stabilization of Operator-Power Chains and the Fitting Decomposition

### Increasing Null-Space Chains and Stabilization at Ambient Dimension
For an arbitrary linear operator $T \in \mathcal{L}(V)$, applying $T$ repeatedly annihilates progressively larger subspaces of $V$: once a vector enters $\operatorname{null} T^k$, applying one additional power of $T$ sends $T^k v = 0_V$ to $T^{k+1} v = T(0_V) = 0_V$. Moreover, each null space $\operatorname{null} T^k$ is preserved by $T$ itself (by item 1 of *Proposition: Invariance of Null Spaces, Ranges, and Subspaces under Operator Polynomials* in [[Chapter 1 - Invariant Subspaces]]):
$$
\begin{align}
& \textbf{Proposition: Increasing Chain of Null Spaces of Operator Powers} \\[5mm]
& \quad \text{Let } V \text{ be a vector space over } \mathbb{F} \text{ and let } T \in \mathcal{L}(V). \text{ Using } T^0 := I_V\text{, the null spaces of powers of } T \\[2mm]
& \quad \text{form an increasing chain of } T\text{-invariant subspaces of } V\text{:} \\[3.5mm]
& \qquad \qquad \{0_V\} = \operatorname{null} T^0 \subseteq \operatorname{null} T^1 \subseteq \operatorname{null} T^2 \subseteq \cdots \subseteq \operatorname{null} T^k \subseteq \operatorname{null} T^{k+1} \subseteq \cdots.
\end{align}
$$
(see [[Proof of Increasing Chain of Null Spaces of Operator Powers]])

>[!danger]+ Intuition: Absorbing Traps Along Iterated Dynamics
>Think of $T$ as a discrete-time state transition acting on configurations in $V$, and of $0_V$ as an absorbing equilibrium state. The subspace $\operatorname{null} T^k$ collects every initial state that reaches equilibrium within at most $k$ transitions. A state extinguished in $k$ steps necessarily remains extinguished after $k + 1$ steps, and shifting the trajectory forward by one step via $T$ yields a state that reaches equilibrium even sooner, explaining both the nested inclusion $\operatorname{null} T^k \subseteq \operatorname{null} T^{k+1}$ and the $T$-invariance of every $\operatorname{null} T^k$.

The chain in *Proposition: Increasing Chain of Null Spaces of Operator Powers* obeys an exact rigidity principle: once two consecutive null spaces coincide, no higher power of $T$ can capture any new vector, locking the remainder of the sequence into permanent equality. Conversely, a strict gap at step $k$ forces every preceding inclusion to be strict as well:
$$
\begin{align}
& \textbf{Proposition: Strict Inclusion Until Stabilization of Null Spaces} \\[5mm]
& \quad \text{Let } V \text{ be a vector space over } \mathbb{F} \text{ and let } T \in \mathcal{L}(V). \text{ Then:} \\[3.5mm]
& \qquad \text{1. \textit{Permanent Stabilization:}} \quad \text{If } \operatorname{null} T^m = \operatorname{null} T^{m+1} \text{ for some nonnegative integer } m \ge 0\text{,} \\[2mm]
& \qquad \quad \text{then } \operatorname{null} T^k = \operatorname{null} T^m \text{ for every integer } k \ge m\text{:} \\[3.5mm]
& \qquad \qquad \operatorname{null} T^m = \operatorname{null} T^{m+1} = \operatorname{null} T^{m+2} = \cdots. \\[3.5mm]
& \qquad \text{2. \textit{Pre-Stabilization Strictness:}} \quad \text{If } \operatorname{null} T^k \neq \operatorname{null} T^{k+1} \text{ for some positive integer } k \ge 1\text{,} \\[2mm]
& \qquad \quad \text{then every preceding inclusion in the chain is strict:} \\[3.5mm]
& \qquad \qquad \{0_V\} = \operatorname{null} T^0 \subsetneq \operatorname{null} T^1 \subsetneq \operatorname{null} T^2 \subsetneq \cdots \subsetneq \operatorname{null} T^k \subsetneq \operatorname{null} T^{k+1}.
\end{align}
$$
(see [[Proof of Strict Inclusion Until Stabilization of Null Spaces]])

When $V$ is finite-dimensional with $n := \dim V$, each strict subspace inclusion $\operatorname{null} T^j \subsetneq \operatorname{null} T^{j+1}$ must increase the dimension by at least $1$ (by *Proposition: Monotonicity of Subspace Dimension* and *Corollary: Subspace of Full Dimension Equals the Ambient Space* in [[Chapter 3 - Dimension]]). Because the dimension of a subspace cannot exceed $n$, strict growth cannot persist beyond $n$ steps, forcing complete stabilization no later than $T^n$:
$$
\begin{align}
& \textbf{Theorem: Stabilization of Null Spaces at Ambient Dimension} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional vector space over } \mathbb{F} \text{ with } n := \dim V \ge 0\text{, and let } T \in \mathcal{L}(V). \text{ Then:} \\[3.5mm]
& \qquad \text{1. There exists a smallest nonnegative integer } m \in \{0, 1, \dots, n\} \text{ (called the \textit{ascent} of } T\text{) such that} \\[2mm]
& \qquad \quad \operatorname{null} T^m = \operatorname{null} T^{m+1}\text{, and } \operatorname{null} T^k = \operatorname{null} T^m \text{ for every integer } k \ge m. \\[2mm]
& \qquad \text{2. Stabilization is guaranteed at or before the ambient dimension } n = \dim V\text{:} \\[3.5mm]
& \qquad \qquad \operatorname{null} T^n = \operatorname{null} T^{n+1} = \operatorname{null} T^{n+2} = \cdots = \operatorname{null} T^k \qquad \text{for all } k \ge n.
\end{align}
$$
(see [[Proof of Stabilization of Null Spaces at Ambient Dimension]])

### Decreasing Range Chains and the Fitting Direct-Sum Splitting
Dual to the ascending chain of null spaces, the images $\operatorname{range} T^k$ form a descending chain of $T$-invariant subspaces: applying $T^{k+1} v = T^k(Tv)$ places every vector of $\operatorname{range} T^{k+1}$ inside $\operatorname{range} T^k$. On a finite-dimensional space $V$, *Theorem: The Fundamental Theorem of Linear Maps* in [[Chapter 2 - Null Spaces and Ranges]] equates $\dim \operatorname{null} T^k + \dim \operatorname{range} T^k = \dim V$ for every $k \ge 0$, locking the stabilization threshold of the range chain to the exact ascent $m$ of the null-space chain:
$$
\begin{align}
& \textbf{Proposition: Decreasing Chain and Stabilization of Ranges of Operator Powers} \\[5mm]
& \quad \text{Let } V \text{ be a vector space over } \mathbb{F} \text{ and let } T \in \mathcal{L}(V). \text{ Then:} \\[3.5mm]
& \qquad \text{1. \textit{Decreasing Invariant Chain:}} \quad \text{The ranges of powers of } T \text{ form a decreasing chain of } T\text{-invariant subspaces:} \\[3.5mm]
& \qquad \qquad V = \operatorname{range} T^0 \supseteq \operatorname{range} T^1 \supseteq \operatorname{range} T^2 \supseteq \cdots \supseteq \operatorname{range} T^k \supseteq \operatorname{range} T^{k+1} \supseteq \cdots. \\[3.5mm]
& \qquad \text{2. \textit{Stabilization After First Equality:}} \quad \text{If } \operatorname{range} T^m = \operatorname{range} T^{m+1} \text{ for some nonnegative integer } m \ge 0\text{,} \\[2mm]
& \qquad \quad \text{then } \operatorname{range} T^k = \operatorname{range} T^m \text{ for every integer } k \ge m. \\[2mm]
& \qquad \text{3. \textit{Finite-Dimensional Ascent–Descent Synchronization:}} \quad \text{If } V \text{ is finite-dimensional with } n := \dim V \ge 0\text{,} \\[2mm]
& \qquad \quad \text{then for every integer } k \ge 0\text{, } \operatorname{null} T^k = \operatorname{null} T^{k+1} \text{ if and only if } \operatorname{range} T^k = \operatorname{range} T^{k+1}. \\[2mm]
& \qquad \quad \text{Consequently, the ranges stabilize at the exact same minimal index } m \in \{0, 1, \dots, n\} \text{ as the null spaces, and:} \\[3.5mm]
& \qquad \qquad \operatorname{range} T^n = \operatorname{range} T^{n+1} = \operatorname{range} T^{n+2} = \cdots = \operatorname{range} T^k \qquad \text{for all } k \ge n.
\end{align}
$$
(see [[Proof of Decreasing Chain and Stabilization of Ranges of Operator Powers]])

While $\operatorname{null} T$ and $\operatorname{range} T$ can intersect nontrivially—for instance, when $T(x, y) := (y, 0)$ on $\mathbb{F}^2$ gives $\operatorname{null} T = \operatorname{range} T = \operatorname{span}((1, 0))$—raising $T$ to the stabilization exponent $n = \dim V$ (or to the ascent $m$) cleanly separates the annihilated core from the surviving image. Because $\operatorname{null} T^{2n} = \operatorname{null} T^n$, any vector lying in $\operatorname{null} T^n \cap \operatorname{range} T^n$ has the form $T^n u$ with $T^{2n} u = 0_V$, forcing $u \in \operatorname{null} T^{2n} = \operatorname{null} T^n$ and hence $T^n u = 0_V$. Combining trivial intersection with *Theorem: The Fundamental Theorem of Linear Maps* ([[Chapter 2 - Null Spaces and Ranges]]) and *Theorem: Intersection Criterion for Direct Sums of Two Subspaces* ([[Chapter 3 - Subspaces, Sums, and Direct Sums]]) yields the *Fitting direct-sum decomposition* of $V$:
$$
\begin{align}
& \textbf{Theorem: Fitting Direct-Sum Decomposition of a Finite-Dimensional Space} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional vector space over } \mathbb{F} \text{ with } n := \dim V \ge 0\text{, let } T \in \mathcal{L}(V)\text{,} \\[2mm]
& \quad \text{and let } m \in \{0, 1, \dots, n\} \text{ be any integer satisfying } \operatorname{null} T^m = \operatorname{null} T^{m+1} \text{ (in particular, } m = n \text{ always suffices).} \\[3.5mm]
& \quad \text{Then:} \\[2mm]
& \qquad \text{1. \textit{Direct-Sum Splitting:}} \quad V = \operatorname{null} T^n \oplus \operatorname{range} T^n = \operatorname{null} T^m \oplus \operatorname{range} T^m. \\[2mm]
& \qquad \text{2. \textit{Invariant Block Reduction:}} \quad \text{Both } \operatorname{null} T^n \text{ and } \operatorname{range} T^n \text{ are } T\text{-invariant subspaces of } V\text{, such that:} \\[2mm]
& \qquad \quad \text{(a) } (T|_{\operatorname{null} T^n})^m = 0_{\mathcal{L}(\operatorname{null} T^n)} \text{ (and } (T|_{\operatorname{null} T^n})^n = 0_{\mathcal{L}(\operatorname{null} T^n)}\text{), so } T|_{\operatorname{null} T^n} \text{ is nilpotent;} \\[2mm]
& \qquad \quad \text{(b) } T|_{\operatorname{range} T^n} \in \mathcal{L}(\operatorname{range} T^n) \text{ is invertible.}
\end{align}
$$
(see [[Proof of Fitting Direct-Sum Decomposition of a Finite-Dimensional Space]])

```easy-tikz
title $\text{Stabilization of } \operatorname{null} T^k \text{ and } \operatorname{range} T^k \text{ and Fitting Splitting } V = \operatorname{null} T^n \oplus \operatorname{range} T^n$
xlabel $k$
ylabel $d$
show x from -0.5 to 12.0 and y from -0.6 to 6.6
axes on the edges
equal scale
size 12 x 8
draw a segment from (1.0, 0.0) to (4.8, 2.0) in teal, very thick
draw a segment from (4.8, 2.0) to (10.5, 2.0) in teal, very thick
draw a segment from (1.0, 5.0) to (4.8, 3.0) in orange, very thick
draw a segment from (4.8, 3.0) to (10.5, 3.0) in orange, very thick
draw a segment from (4.8, 0.0) to (4.8, 5.0) in green, dashed
draw a segment from (8.2, 0.0) to (8.2, 5.0) in purple, dashed
draw a segment from (0.6, 5.0) to (10.8, 5.0) in red, dashed
mark (1.0, 0.0), in teal, large
mark (2.26, 0.67), in teal, large
mark (3.53, 1.33), in teal, large
mark (4.8, 2.0), in teal, large
mark (8.2, 2.0), in teal, large
mark (1.0, 5.0), in orange, large
mark (2.26, 4.33), in orange, large
mark (3.53, 3.67), in orange, large
mark (4.8, 3.0), in orange, large
mark (8.2, 3.0), in orange, large
write "$\\dim \\operatorname{null} T^k \\text{ (ascent)}$" at (7.6, 1.4) in teal, below
write "$\\dim \\operatorname{range} T^k \\text{ (descent)}$" at (7.6, 3.5) in orange, above
write "$k = m$" at (4.8, -0.15) in green, below
write "$k = n = \\dim V$" at (8.2, -0.15) in purple, below
write "$\\dim V = n$" at (10.2, 5.25) in red, above
write "$V = \\operatorname{null} T^n \\oplus \\operatorname{range} T^n$" at (6.0, 5.85) in black, above
write "$0$" at (0.65, 0.15) in teal, left
write "$n$" at (0.65, 5.0) in orange, left
```

>[!info]+ Remark: Ascent, Descent, and Failure of Stabilization in Infinite Dimensions
>On a finite-dimensional space $V$, the common minimal index $m \in \{0, 1, \dots, \dim V\}$ in *Theorem: Stabilization of Null Spaces at Ambient Dimension* and *Proposition: Decreasing Chain and Stabilization of Ranges of Operator Powers* is simultaneously the *ascent* and the *descent* of $T$. Finite dimensionality is indispensable for this synchronization: on the infinite-dimensional polynomial space $\mathcal{P}(\mathbb{F})$, the differentiation operator $D \in \mathcal{L}\big(\mathcal{P}(\mathbb{F})\big)$ satisfies $\operatorname{null} D^k = \mathcal{P}_{k-1}(\mathbb{F}) \subsetneq \mathcal{P}_k(\mathbb{F}) = \operatorname{null} D^{k+1}$ for every $k \ge 1$ (never stabilizing) while $\operatorname{range} D^k = \mathcal{P}(\mathbb{F})$ stabilizes at $k = 0$. Conversely, on the sequence space $\mathbb{F}^\infty$, the right-shift operator $S(x_1, x_2, \dots) := (0, x_1, x_2, \dots)$ has $\operatorname{null} S^k = \{0_{\mathbb{F}^\infty}\}$ stabilizing at $k = 0$ while $\operatorname{range} S^k$ shrinks strictly for every $k \ge 0$.

>[!question]+ Application: Isolating Transient Modes from Persistent Steady States
>In discrete-time linear systems governed by $x_{t+1} = T x_t$ on a finite-dimensional state space $V$, *Theorem: Fitting Direct-Sum Decomposition of a Finite-Dimensional Space* splits every initial condition $x_0 \in V$ uniquely as $x_0 = u_0 + w_0$ with $u_0 \in \operatorname{null} T^m$ and $w_0 \in \operatorname{range} T^m$. The component $u_0$ vanishes completely after at most $m \le \dim V$ transitions ($T^t u_0 = 0_V$ for all $t \ge m$), representing deadbeat transient modes, whereas the component $w_0$ evolves reversibly on the $T$-invariant persistent core $\operatorname{range} T^m$, where $T|_{\operatorname{range} T^m}$ is invertible and admits backward time reconstruction for all $t \ge 0$.

---
# Generalized Eigenvectors and Generalized Eigenspaces

### Generalized Eigenvectors and Null-Space Stabilization
In *Theorem: Fitting Direct-Sum Decomposition of a Finite-Dimensional Space*, splitting $V$ with respect to the zero eigenvalue isolates vectors annihilated by powers of $T = T - 0_{\mathbb{F}} I_V$. Replacing $T$ by the shifted operator $T - \lambda I_V$ for an arbitrary scalar $\lambda \in \mathbb{F}$ isolates the *generalized eigenvectors* and *generalized eigenspace* attached to $\lambda$:
$$
\begin{align}
& \textbf{Definition: Generalized Eigenvector and Generalized Eigenspace} \\[5mm]
& \quad \text{Let } V \text{ be a vector space over } \mathbb{F}\text{, let } T \in \mathcal{L}(V)\text{, and let } \lambda \in \mathbb{F}. \\[3.5mm]
& \qquad \text{1. \textit{Generalized Eigenvector:}} \quad \text{A nonzero vector } v \in V \setminus \{0_V\} \text{ is called a \textit{generalized eigenvector} of } T \\[2mm]
& \qquad \quad \text{corresponding to } \lambda \text{ if there exists a positive integer } k \ge 1 \text{ such that:} \\[3.5mm]
& \qquad \qquad (T - \lambda I_V)^k v = 0_V. \\[3.5mm]
& \qquad \text{2. \textit{Generalized Eigenspace:}} \quad \text{The \textit{generalized eigenspace} of } T \text{ corresponding to } \lambda\text{, denoted } G(\lambda, T)\text{,} \\[2mm]
& \qquad \quad \text{is the set of all generalized eigenvectors of } T \text{ corresponding to } \lambda \text{ together with } 0_V\text{:} \\[3.5mm]
& \qquad \qquad G(\lambda, T) := \bigcup_{k=1}^\infty \operatorname{null}(T - \lambda I_V)^k = \{v \in V : (T - \lambda I_V)^k v = 0_V \text{ for some integer } k \ge 1\}.
\end{align}
$$

>[!danger]+ Intuition: Multi-Stage Annihilation Beyond Single-Step Rescaling
>An ordinary eigenvector $v \in E(\lambda, T) \setminus \{0_V\}$ satisfies $(T - \lambda I_V)v = 0_V$: applying $T$ rescales $v$ directly by $\lambda$. A generalized eigenvector $v \in G(\lambda, T) \setminus \{0_V\}$ need not return to a scalar multiple of itself in one step; instead, the defect vector $w_1 := (T - \lambda I_V)v$ may be nonzero, yet applying $T - \lambda I_V$ repeatedly generates a finite Jordan-like cascade $v \mapsto (T - \lambda I_V)v \mapsto \cdots \mapsto (T - \lambda I_V)^{k-1} v \mapsto 0_V$. The last nonzero vector $(T - \lambda I_V)^{k-1} v$ in this cascade is necessarily an ordinary eigenvector of $T$ for $\lambda$.

Because the union defining $G(\lambda, T)$ spans all positive integers $k \ge 1$, it is not immediately obvious from the definition alone that $G(\lambda, T)$ is closed under addition, nor how to compute it in finitely many operations. Applying *Theorem: Stabilization of Null Spaces at Ambient Dimension* and *Theorem: Fitting Direct-Sum Decomposition of a Finite-Dimensional Space* to the shifted operator $T - \lambda I_V$ resolves both questions simultaneously and ties the stabilization exponent directly to the multiplicity of $\lambda$ in the minimal polynomial $p_T$:
$$
\begin{align}
& \textbf{Proposition: Invariance, Stabilization, and Maximal-Exponent Characterization of Generalized Eigenspaces} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional vector space over } \mathbb{F} \text{ with } n := \dim V \ge 0\text{, let } T \in \mathcal{L}(V)\text{, and let } \lambda \in \mathbb{F}. \\[3.5mm]
& \quad \text{Then:} \\[2mm]
& \qquad \text{1. \textit{Null-Space Stabilization Identity:}} \quad G(\lambda, T) = \operatorname{null}(T - \lambda I_V)^n = \operatorname{null}(T - \lambda I_V)^k \text{ for every integer } k \ge n. \\[2mm]
& \qquad \text{2. \textit{Subspace and } } T\text{\textit{-Invariance:}} \quad G(\lambda, T) \text{ is a } T\text{-invariant subspace of } V \text{ containing } E(\lambda, T) = \operatorname{null}(T - \lambda I_V). \\[2mm]
& \qquad \text{3. \textit{Eigenvalue Criterion:}} \quad \lambda \in \sigma(T) \text{ if and only if } G(\lambda, T) \neq \{0_V\}. \\[2mm]
& \qquad \text{4. \textit{Fitting Splitting at } } \lambda\text{:} \quad V = G(\lambda, T) \oplus \operatorname{range}(T - \lambda I_V)^n. \\[2mm]
& \qquad \text{5. \textit{Minimal-Polynomial Exponent Characterization:}} \quad \text{If } n \ge 1 \text{ and } p_T(z) = (z - \lambda)^r q(z) \text{ in } \mathcal{P}(\mathbb{F}) \\[2mm]
& \qquad \quad \text{where } r \ge 0 \text{ is the multiplicity of } \lambda \text{ as a zero of } p_T \text{ and } q \in \mathcal{P}(\mathbb{F}) \text{ satisfies } q(\lambda) \neq 0_{\mathbb{F}} \\[2mm]
& \qquad \quad \text{(with } r = 0 \text{ when } \lambda \notin \sigma(T)\text{), then } G(\lambda, T) = \operatorname{null}(T - \lambda I_V)^r\text{, and } r \le n \text{ is the ascent of } T - \lambda I_V \\[2mm]
& \qquad \quad \text{(the smallest nonnegative integer } k \text{ for which } \operatorname{null}(T - \lambda I_V)^k = \operatorname{null}(T - \lambda I_V)^{k+1}\text{).}
\end{align}
$$
(see [[Proof of Invariance, Stabilization, and Maximal-Exponent Characterization of Generalized Eigenspaces]])

>[!info]+ Remark: Exact Separation of Ordinary and Generalized Eigenspaces
>By *Proposition: Invariance, Stabilization, and Maximal-Exponent Characterization of Generalized Eigenspaces*, $E(\lambda, T) \subseteq G(\lambda, T)$ always holds, and equality $E(\lambda, T) = G(\lambda, T)$ holds for a given eigenvalue $\lambda \in \sigma(T)$ if and only if $\lambda$ is a simple zero of the minimal polynomial $p_T$ ($r = 1$). Consequently, *Theorem: Minimal-Polynomial Characterization of Diagonalizability* in [[Chapter 4 - Diagonalizable Operators]] reflects the fact that $T$ is diagonalizable over $\mathbb{C}$ precisely when $E(\lambda, T) = G(\lambda, T)$ for every $\lambda \in \sigma(T)$.

### Linear Independence and Shifted Restrictions Across Generalized Eigenspaces
In [[Chapter 1 - Invariant Subspaces]], *Theorem: Linear Independence of Eigenvectors for Distinct Eigenvalues* established that eigenvectors belonging to distinct eigenvalues are linearly independent. Remarkably, this independence extends intact to arbitrary generalized eigenvectors, regardless of the exponents $k_j \ge 1$ required to annihilate each vector under $(T - \lambda_j I_V)^{k_j}$. This guarantees that generalized eigenspaces for distinct eigenvalues intersect only at $0_V$ and assemble into a direct sum:
$$
\begin{align}
& \textbf{Theorem: Linear Independence of Generalized Eigenvectors for Distinct Eigenvalues} \\[5mm]
& \quad \text{Let } V \text{ be a vector space over } \mathbb{F}\text{, let } T \in \mathcal{L}(V)\text{, and let } \lambda_1, \dots, \lambda_m \in \mathbb{F} \text{ (}m \ge 1\text{) be distinct eigenvalues of } T. \\[3.5mm]
& \quad \text{Then:} \\[2mm]
& \qquad \text{1. If } v_j \in G(\lambda_j, T) \setminus \{0_V\} \text{ is a generalized eigenvector of } T \text{ corresponding to } \lambda_j \text{ for each } j \in \{1, \dots, m\}\text{,} \\[2mm]
& \qquad \quad \text{then the list } v_1, v_2, \dots, v_m \text{ is linearly independent in } V. \\[2mm]
& \qquad \text{2. The sum } G(\lambda_1, T) + G(\lambda_2, T) + \cdots + G(\lambda_m, T) \text{ is a direct sum in } V\text{; and when } V \text{ is finite-dimensional,} \\[3.5mm]
& \qquad \qquad \sum_{j=1}^m \dim G(\lambda_j, T) \le \dim V.
\end{align}
$$
(see [[Proof of Linear Independence of Generalized Eigenvectors for Distinct Eigenvalues]])

Because each $G(\lambda, T)$ is $T$-invariant (item 2 of *Proposition: Invariance, Stabilization, and Maximal-Exponent Characterization of Generalized Eigenspaces*), any polynomial operator $p(T)$ restricts cleanly to $G(\lambda, T)$. In particular, shifting by the matching eigenvalue $\lambda$ yields a nilpotent restriction $(T - \lambda I_V)|_{G(\lambda, T)}$, whereas shifting by any other scalar $\mu \neq \lambda$ produces an invertible restriction:
$$
\begin{align}
& \textbf{Proposition: Restriction of Shifted Operators to Generalized Eigenspaces} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional vector space over } \mathbb{F}\text{, let } T \in \mathcal{L}(V)\text{, and let } \lambda \in \mathbb{F}. \text{ Then:} \\[3.5mm]
& \qquad \text{1. The restricted shifted operator } (T - \lambda I_V)|_{G(\lambda, T)} \in \mathcal{L}\big(G(\lambda, T)\big) \text{ is nilpotent;} \\[2mm]
& \qquad \quad \text{specifically, } (T - \lambda I_V)^{\dim G(\lambda, T)}|_{G(\lambda, T)} = 0_{\mathcal{L}(G(\lambda, T))} \text{ whenever } \dim G(\lambda, T) \ge 1. \\[2mm]
& \qquad \text{2. For every scalar } \mu \in \mathbb{F} \text{ with } \mu \neq \lambda\text{, the restricted shifted operator } (T - \mu I_V)|_{G(\lambda, T)} \in \mathcal{L}\big(G(\lambda, T)\big) \text{ is invertible.}
\end{align}
$$
(see [[Proof of Restriction of Shifted Operators to Generalized Eigenspaces]])

>[!question]+ Application: Decoupling Distinct Spectral Modes Before Triangular Reduction
>*Theorem: Linear Independence of Generalized Eigenvectors for Distinct Eigenvalues* and *Proposition: Restriction of Shifted Operators to Generalized Eigenspaces* reduce the analysis of an operator $T$ with multiple eigenvalues to the study of scalar shifts of nilpotent operators: on each invariant subspace $G(\lambda, T)$, the restriction $T|_{G(\lambda, T)}$ splits canonically into $\lambda I_{G(\lambda, T)} + N_\lambda$, where $N_\lambda := (T - \lambda I_V)|_{G(\lambda, T)}$ is nilpotent and $\lambda I_{G(\lambda, T)}$ is a scalar multiple of the identity. Over $\mathbb{C}$, this decomposition lays the direct foundation for splitting the entire ambient space $V$ into the direct sum of its generalized eigenspaces.

---
# Nilpotent Operators: Structure, Triangularization, and Algebra

### Definition, Dimension Bound, and Spectral Characterizations
Having observed that $(T - \lambda I_V)|_{G(\lambda, T)}$ is always nilpotent, a systematic theory of nilpotent operators becomes the central tool for classifying defective blocks and constructing canonical bases:
$$
\begin{align}
& \textbf{Definition: Nilpotent Operator and Index of Nilpotency} \\[5mm]
& \quad \text{Let } V \text{ be a vector space over } \mathbb{F} \text{ and let } N \in \mathcal{L}(V). \\[3.5mm]
& \qquad \text{1. \textit{Nilpotent Operator:}} \quad N \text{ is called \textit{nilpotent} if there exists a positive integer } k \ge 1 \text{ such that } N^k = 0_{\mathcal{L}(V)}. \\[2mm]
& \qquad \text{2. \textit{Index of Nilpotency:}} \quad \text{When } N \text{ is nilpotent, its \textit{index of nilpotency} is the smallest positive integer } m \ge 1 \\[2mm]
& \qquad \quad \text{such that } N^m = 0_{\mathcal{L}(V)}.
\end{align}
$$

>[!danger]+ Intuition: Finite-Horizon Extinction of Iterated Transformations
>A nilpotent operator $N$ represents a strictly unidirectional cascade—such as a finite shift register, a backward difference operator on bounded-degree polynomials, or a strictly acyclic reaction pathway—whose outputs feed strictly forward without feedback loops. After at most $m$ iterations, every signal has been pushed past the end of the chain and annihilated completely, so $N^m = 0_{\mathcal{L}(V)}$ even though $N, N^2, \dots, N^{m-1}$ remain nonzero.

On a finite-dimensional space $V$, a nilpotent operator cannot postpone extinction indefinitely: *Theorem: Stabilization of Null Spaces at Ambient Dimension* forces the increasing null-space chain of $N$ to exhaust all of $V$ by step $\dim V$, bounding the index of nilpotency by $\dim V$:
$$
\begin{align}
& \textbf{Theorem: Dimension Bound on Nilpotency Index} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional vector space over } \mathbb{F} \text{ with } n := \dim V \ge 0\text{, and let } N \in \mathcal{L}(V) \text{ be nilpotent.} \\[3.5mm]
& \quad \text{Then:} \\[2mm]
& \qquad \text{1. } N^n = 0_{\mathcal{L}(V)} \quad \text{(interpreting } N^0 := I_{\{0_V\}} = 0_{\mathcal{L}(\{0_V\})} \text{ when } n = 0\text{).} \\[2mm]
& \qquad \text{2. If } n \ge 1\text{, the index of nilpotency } m \text{ of } N \text{ satisfies } 1 \le m \le \dim V \text{ and coincides with the ascent of } N\text{;} \\[2mm]
& \qquad \quad \text{that is, } m \in \{1, \dots, n\} \text{ is the unique integer for which:} \\[3.5mm]
& \qquad \qquad \{0_V\} = \operatorname{null} N^0 \subsetneq \operatorname{null} N^1 \subsetneq \cdots \subsetneq \operatorname{null} N^{m-1} \subsetneq \operatorname{null} N^m = \operatorname{null} N^{m+1} = \cdots = V.
\end{align}
$$
(see [[Proof of Dimension Bound on Nilpotency Index]])

By *Theorem: Divisibility Characterization of Annihilating Polynomials* and *Theorem: Identification of Eigenvalues with Zeros of the Minimal Polynomial* in [[Chapter 2 - The Minimal Polynomial]], nilpotence has an exact monomial signature in $p_N$ over both $\mathbb{R}$ and $\mathbb{C}$, and over $\mathbb{C}$ it is completely detected by the eigenvalue set $\sigma(N)$:
$$
\begin{align}
& \textbf{Proposition: Minimal Polynomial and Spectral Characterization of Nilpotent Operators} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional nonzero vector space over } \mathbb{F} \text{ (so } \dim V \ge 1\text{) and let } N \in \mathcal{L}(V). \text{ Then:} \\[3.5mm]
& \qquad \text{1. \textit{Minimal-Polynomial Characterization:}} \quad N \text{ is nilpotent with index of nilpotency } m \ge 1 \\[2mm]
& \qquad \quad \text{if and only if the minimal polynomial of } N \text{ is } p_N(z) = z^m. \\[2mm]
& \qquad \text{2. \textit{Complex Spectral Characterization:}} \quad \text{If } \mathbb{F} = \mathbb{C}\text{, then } N \text{ is nilpotent if and only if } \sigma(N) = \{0_{\mathbb{C}}\} \\[2mm]
& \qquad \quad \text{(that is, } 0_{\mathbb{C}} \text{ is the sole eigenvalue of } N\text{).}
\end{align}
$$
(see [[Proof of Minimal Polynomial and Spectral Characterization of Nilpotent Operators]])

>[!warning]+ Warning: Failure of the Spectral Characterization of Nilpotence Over $\mathbb{R}$
>Part 2 of *Proposition: Minimal Polynomial and Spectral Characterization of Nilpotent Operators* relies essentially on algebraic closure of $\mathbb{C}$ and fails over $\mathbb{R}$. Consider the linear operator $T \in \mathcal{L}(\mathbb{R}^3)$ defined by:
>$$
>\begin{gather}
>T(x, y, z) := (0, -z, y). \tag{1}
>\end{gather}
>$$
>Solving $T(x, y, z) = \lambda(x, y, z)$ with $\lambda \in \mathbb{R}$ gives $0 = \lambda x$, $-z = \lambda y$, and $y = \lambda z$, which combines into $(\lambda^2 + 1)z = 0$ and $(\lambda^2 + 1)y = 0$. Because $\lambda^2 + 1 \ge 1 > 0$ for every $\lambda \in \mathbb{R}$, both $y$ and $z$ must vanish, forcing $\lambda = 0_{\mathbb{R}}$ with eigenspace $E(0_{\mathbb{R}}, T) = \operatorname{span}\big((1, 0, 0)\big)$. Thus $\sigma(T) = \{0_{\mathbb{R}}\}$, yet $T$ is not nilpotent: on the $yz$-plane, $T$ acts as a $90^\circ$ rotation, satisfying $T^{2k}(0, 1, 0) = (-1)^k(0, 1, 0) \neq 0_{\mathbb{R}^3}$ for every integer $k \ge 1$. Its minimal polynomial is $p_T(z) = z(z^2 + 1)$, whose complexification $T_{\mathbb{C}}$ reveals the hidden nonreal eigenvalues $\sigma(T_{\mathbb{C}}) = \{0, i, -i\}$.

### Strictly Upper-Triangular Representations
In [[Chapter 3 - Upper-Triangular Matrices]], *Theorem: Minimal-Polynomial Splitting Criterion for Upper-Triangularizability* proved that an operator admits an upper-triangular matrix over $\mathbb{F}$ if and only if its minimal polynomial splits into linear factors over $\mathbb{F}$, with the zeros of $p_T$ populating the main diagonal (*Theorem: Determination of Eigenvalues from an Upper-Triangular Matrix*). Because the minimal polynomial of a nonzero-space nilpotent operator is $p_N(z) = z^m$, which splits over both $\mathbb{R}$ and $\mathbb{C}$ with $0_{\mathbb{F}}$ as its sole zero, every nilpotent operator admits a *strictly upper-triangular* matrix representation—and conversely, any strictly upper-triangular matrix represents a nilpotent operator:
$$
\begin{align}
& \textbf{Theorem: Strictly Upper-Triangular Matrix Representation of a Nilpotent Operator} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional nonzero vector space over } \mathbb{F} \text{ with } n := \dim V \ge 1\text{, and let } N \in \mathcal{L}(V). \\[3.5mm]
& \quad \text{Then the following three conditions are equivalent:} \\[2mm]
& \qquad \text{(a) } N \text{ is nilpotent.} \\[2mm]
& \qquad \text{(b) There exists a basis } v_1, \dots, v_n \text{ of } V \text{ such that } \mathcal{M}\big(N, (v_1, \dots, v_n)\big) \text{ is \textit{strictly upper triangular}} \\[2mm]
& \qquad \quad \text{(upper triangular with every main diagonal entry equal to } 0_{\mathbb{F}}\text{):} \\[3.5mm]
& \qquad \qquad \mathcal{M}\big(N, (v_1, \dots, v_n)\big) = \begin{pmatrix} 0_{\mathbb{F}} & & * \\ & \ddots & \\ 0_{\mathbb{F}} & & 0_{\mathbb{F}} \end{pmatrix}, \\[3.5mm]
& \qquad \quad \text{that is, } A_{j, k} = 0_{\mathbb{F}} \text{ whenever } 1 \le k \le j \le n. \\[2mm]
& \qquad \text{(c) There exists a basis } v_1, \dots, v_n \text{ of } V \text{ such that } N v_1 = 0_V \text{ and } N v_k \in \operatorname{span}(v_1, \dots, v_{k-1}) \text{ for all } k \in \{2, \dots, n\}.
\end{align}
$$
(see [[Proof of Strictly Upper-Triangular Matrix Representation of a Nilpotent Operator]])

```easy-tikz
title $\text{Nilpotent Chain } N(v_k) = v_{k-1} \text{ Mapped onto Strictly Upper-Triangular Sparsity}$
xlabel $x_1$
ylabel $x_2$
show x from -0.5 to 12.0 and y from -0.6 to 6.6
axes on the edges
equal scale
size 12 x 8
draw a segment from (0.6, 5.4) to (4.8, 5.4) in teal, very thick
draw a segment from (0.6, 4.0) to (4.8, 4.0) in orange, very thick
draw a segment from (0.6, 2.6) to (4.8, 2.6) in green, very thick
draw a segment from (0.6, 1.0) to (4.8, 1.0) in purple, very thick
mark (0.6, 5.4), in teal, large
mark (0.6, 4.0), in orange, large
mark (0.6, 2.6), in green, large
mark (0.6, 1.0), in purple, large
write "$v_1 \\in \\operatorname{null} N$" at (2.7, 5.65) in teal, above
write "$v_2 \\in \\operatorname{null} N^2$" at (2.7, 4.2) in orange, above
write "$v_k \\in \\operatorname{span}(v_1, \\dots, v_k)$" at (2.7, 2.8) in green, above
write "$v_n \\in V$" at (2.7, 1.2) in purple, above
draw an arrow from (2.7, 1.4) to (2.7, 2.35) in purple, dashed
draw an arrow from (2.7, 2.9) to (2.7, 3.75) in green, dashed
draw an arrow from (2.7, 4.3) to (2.7, 5.15) in orange, dashed
write "$N(v_1) = 0_V$" at (2.7, 6.2) in teal, above
write "$N(v_2) = v_1$" at (2.3, 4.7) in orange, left
write "$N(v_k) \\in V_{k-1}$" at (2.3, 3.3) in green, left
write "$N(v_n) \\in V_{n-1}$" at (2.3, 1.85) in purple, left
draw a segment from (6.6, 0.8) to (6.6, 5.8) in black, very thick
draw a segment from (6.6, 5.8) to (6.95, 5.8) in black, very thick
draw a segment from (6.6, 0.8) to (6.95, 0.8) in black, very thick
draw a segment from (11.6, 0.8) to (11.6, 5.8) in black, very thick
draw a segment from (11.25, 5.8) to (11.6, 5.8) in black, very thick
draw a segment from (11.25, 0.8) to (11.6, 0.8) in black, very thick
draw a segment from (7.2, 5.3) to (11.1, 1.4) in red, dashed
draw a segment from (8.1, 5.6) to (8.7, 5.6) in orange, very thick
draw a segment from (8.7, 5.6) to (8.7, 4.9) in orange, very thick
draw a segment from (8.1, 4.9) to (8.7, 4.9) in orange, very thick
draw a segment from (8.1, 5.6) to (8.1, 4.9) in orange, very thick
draw a segment from (9.1, 5.6) to (9.8, 5.6) in green, thick
draw a segment from (9.8, 5.6) to (9.8, 3.8) in green, thick
draw a segment from (9.1, 3.8) to (9.8, 3.8) in green, thick
draw a segment from (9.1, 5.6) to (9.1, 3.8) in green, thick
draw a segment from (10.5, 5.6) to (11.2, 5.6) in purple, thick
draw a segment from (11.2, 5.6) to (11.2, 2.3) in purple, thick
draw a segment from (10.5, 2.3) to (11.2, 2.3) in purple, thick
draw a segment from (10.5, 5.6) to (10.5, 2.3) in purple, thick
write "$0$" at (7.4, 5.05) in teal, above
write "$0$" at (8.3, 4.15) in red, above
write "$0$" at (9.35, 3.15) in red, above
write "$0$" at (10.75, 1.4) in red, above
write "$*$" at (8.4, 5.05) in orange, above
write "$*$" at (9.45, 4.55) in green, above
write "$*$" at (10.85, 3.8) in purple, above
write "$\\mathbf{0}$" at (8.2, 2.0) in red, above
write "$\\mathcal{M}(N) =$" at (5.3, 3.3) in black, left
```

>[!info]+ Remark: Strictly Lower-Triangular Representation via Basis Reversal
>Reversing the basis order $(v_1, \dots, v_n)$ to $(v_n, \dots, v_1)$ in *Theorem: Strictly Upper-Triangular Matrix Representation of a Nilpotent Operator* produces a *strictly lower-triangular* matrix representation $\mathcal{M}\big(N, (v_n, \dots, v_1)\big)$ in which every entry on and above the main diagonal equals $0_{\mathbb{F}}$, matching the basis-reversal duality between *Theorem: Equivalent Flag Conditions for Upper-Triangular Matrices* and *Proposition: Equivalent Flag Conditions for Lower-Triangular Matrices* in [[Chapter 3 - Upper-Triangular Matrices]].

### Unipotent Perturbations and Commuting Nilpotent Subalgebras
Because $N^m = 0_{\mathcal{L}(V)}$ for a nilpotent operator of index $m$, the formal geometric series $\sum_{k=0}^\infty N^k$ terminates after $m$ terms, yielding an exact polynomial inverse for every *unipotent perturbation* $I_V - N$ and every nonzero scalar shift $\lambda I_V + N$:
$$
\begin{align}
& \textbf{Proposition: Invertibility of Unipotent Perturbations of Nilpotent Operators} \\[5mm]
& \quad \text{Let } V \text{ be a vector space over } \mathbb{F} \text{ and let } N \in \mathcal{L}(V) \text{ be nilpotent with index of nilpotency } m \ge 1. \text{ Then:} \\[3.5mm]
& \qquad \text{1. The operator } I_V - N \text{ is invertible in } \mathcal{L}(V)\text{, with polynomial inverse:} \\[3.5mm]
& \qquad \qquad (I_V - N)^{-1} = \sum_{k=0}^{m-1} N^k = I_V + N + N^2 + \cdots + N^{m-1}. \\[3.5mm]
& \qquad \text{2. More generally, for every nonzero scalar } \lambda \in \mathbb{F} \setminus \{0_{\mathbb{F}}\}\text{, the shifted operator } \lambda I_V + N \text{ is invertible in } \mathcal{L}(V)\text{,} \\[2mm]
& \qquad \quad \text{with polynomial inverse:} \\[3.5mm]
& \qquad \qquad (\lambda I_V + N)^{-1} = \sum_{k=0}^{m-1} (-1)^k \lambda^{-k-1} N^k = \lambda^{-1} I_V - \lambda^{-2} N + \lambda^{-3} N^2 - \cdots + (-1)^{m-1} \lambda^{-m} N^{m-1}.
\end{align}
$$
(see [[Proof of Invertibility of Unipotent Perturbations of Nilpotent Operators]])

Within the full operator algebra $\mathcal{L}(V)$ ($\dim V \ge 2$), the collection of all nilpotent operators fails to form a subspace and fails to be closed under multiplication. However, once operators commute ($MN = NM$), the binomial expansion of $(M + N)^k$ holds without noncommutative cross-terms, guaranteeing that commuting nilpotent operators remain nilpotent under scalar multiplication, operator addition, and operator composition:
$$
\begin{align}
& \textbf{Proposition: Commuting Nilpotent Operators Form a Subspace Closed Under Products} \\[5mm]
& \quad \text{Let } V \text{ be a vector space over } \mathbb{F}\text{, and let } M, N \in \mathcal{L}(V) \text{ be commuting nilpotent operators (so } MN = NM\text{)} \\[2mm]
& \quad \text{with indices of nilpotency } m \ge 1 \text{ and } r \ge 1\text{, respectively. Then:} \\[3.5mm]
& \qquad \text{1. For every scalar } c \in \mathbb{F}\text{, the operator } cM \text{ is nilpotent (of index } 1 \text{ if } c = 0_{\mathbb{F}}\text{, and of index } m \text{ if } c \neq 0_{\mathbb{F}}\text{).} \\[2mm]
& \qquad \text{2. The product } MN = NM \text{ is nilpotent, satisfying } (MN)^{\min(m, r)} = 0_{\mathcal{L}(V)} \text{ (index at most } \min(m, r)\text{).} \\[2mm]
& \qquad \text{3. The sum } M + N \text{ is nilpotent, satisfying } (M + N)^{m + r - 1} = 0_{\mathcal{L}(V)} \text{ (index at most } m + r - 1\text{).} \\[2mm]
& \qquad \text{4. Consequently, the set of nilpotent operators within any commutative subalgebra of } \mathcal{L}(V) \text{ (in particular, all} \\[2mm]
& \qquad \quad \text{nilpotent operators commuting with a fixed operator } T \in \mathcal{L}(V) \text{ whose nilpotent parts commute) forms a subspace} \\[2mm]
& \qquad \quad \text{of } \mathcal{L}(V) \text{ closed under products.}
\end{align}
$$
(see [[Proof of Commuting Nilpotent Operators Form a Subspace Closed Under Products]])

>[!warning]+ Warning: Non-Commuting Nilpotent Operators Need Not Have Nilpotent Sums or Products
>Commutativity $MN = NM$ in *Proposition: Commuting Nilpotent Operators Form a Subspace Closed Under Products* cannot be relaxed. On $\mathbb{F}^2$, define $M, N \in \mathcal{L}(\mathbb{F}^2)$ via their standard-basis matrices:
>$$
>\begin{gather}
>M := \begin{pmatrix} 0_{\mathbb{F}} & 1_{\mathbb{F}} \\ 0_{\mathbb{F}} & 0_{\mathbb{F}} \end{pmatrix}, \qquad N := \begin{pmatrix} 0_{\mathbb{F}} & 0_{\mathbb{F}} \\ 1_{\mathbb{F}} & 0_{\mathbb{F}} \end{pmatrix}. \tag{2}
>\end{gather}
>$$
>Direct multiplication gives $M^2 = N^2 = 0_{\mathcal{L}(\mathbb{F}^2)}$, so both $M$ and $N$ are nilpotent of index $2$. Yet $MN$ and $NM$ fail to commute, and neither the product nor the sum of step 2 is nilpotent:
>$$
>\begin{gather}
>MN = \begin{pmatrix} 1_{\mathbb{F}} & 0_{\mathbb{F}} \\ 0_{\mathbb{F}} & 0_{\mathbb{F}} \end{pmatrix}, \qquad NM = \begin{pmatrix} 0_{\mathbb{F}} & 0_{\mathbb{F}} \\ 0_{\mathbb{F}} & 1_{\mathbb{F}} \end{pmatrix}, \qquad M + N = \begin{pmatrix} 0_{\mathbb{F}} & 1_{\mathbb{F}} \\ 1_{\mathbb{F}} & 0_{\mathbb{F}} \end{pmatrix}. \tag{3}
>\end{gather}
>$$
>In step 3, $MN$ is a nonzero idempotent satisfying $(MN)^k = MN \neq 0_{\mathcal{L}(\mathbb{F}^2)}$ for all $k \ge 1$ (with eigenvalues $\{0_{\mathbb{F}}, 1_{\mathbb{F}}\}$), while $(M + N)^2 = I_{\mathbb{F}^2}$ shows that $M + N$ is invertible and involutive rather than nilpotent.

>[!question]+ Application: Exact Polynomial Resolvents and Finite-Horizon Preconditioning
>When a linear operator takes the form $T = \lambda I_V + N$ with $\lambda \neq 0_{\mathbb{F}}$ and $N^m = 0_{\mathcal{L}(V)}$, *Proposition: Invertibility of Unipotent Perturbations of Nilpotent Operators* yields the exact resolvent $(T - zI_V)^{-1} = \big((\lambda - z)I_V + N\big)^{-1}$ for every $z \neq \lambda$ as an explicit degree-$(m-1)$ polynomial in $N$, bypassing matrix inversion completely. Furthermore, by *Proposition: Commuting Nilpotent Operators Form a Subspace Closed Under Products*, any finite-horizon perturbation built from commuting delay or difference operators remains nilpotent, guaranteeing exact finite-step preconditioning via truncated Neumann series.

---
# Worked Examples Across Science and Engineering

>[!example]- Example: Triple-Integrator Attitude-Control Cascade (Aerospace Engineering)
>In a linearized spacecraft single-axis attitude-control architecture on $\mathbb{C}^{4, 1}$, the state vector tracks angular error, rate, thruster acceleration, and a coupled propellant-slosh mode. Under a particular choice of sensor coordinates, the discrete-step transition operator $T \in \mathcal{L}(\mathbb{C}^{4, 1})$ has standard-basis matrix:
>$$
>\begin{gather}
>A := \begin{pmatrix} 0 & 1 & 0 & -3 \\ 0 & 0 & 1 & -3 \\ 0 & 0 & 0 & -2 \\ 0 & 0 & 0 & -2 \end{pmatrix}. \tag{4}
>\end{gather}
>$$
>Compute the chains $\operatorname{null} T^k$ and $\operatorname{range} T^k$ for $k = 1, 2, 3, 4$, verify stabilization at the ascent $m < 4$ (*Theorem: Stabilization of Null Spaces at Ambient Dimension* and *Proposition: Decreasing Chain and Stabilization of Ranges of Operator Powers*), construct the Fitting splitting $\mathbb{C}^{4, 1} = \operatorname{null} T^4 \oplus \operatorname{range} T^4$ (*Theorem: Fitting Direct-Sum Decomposition of a Finite-Dimensional Space*), and determine the minimal polynomial $p_T$.
>
>**Step 1 (Compute Successive Powers of $A$):**
>Evaluating $A^2$, $A^3$, and $A^4$ from step 4 gives:
>$$
>\begin{gather}
>A^2 = \begin{pmatrix} 0 & 0 & 1 & 3 \\ 0 & 0 & 0 & 4 \\ 0 & 0 & 0 & 4 \\ 0 & 0 & 0 & 4 \end{pmatrix}, \qquad A^3 = \begin{pmatrix} 0 & 0 & 0 & -8 \\ 0 & 0 & 0 & -8 \\ 0 & 0 & 0 & -8 \\ 0 & 0 & 0 & -8 \end{pmatrix}, \qquad A^4 = \begin{pmatrix} 0 & 0 & 0 & 16 \\ 0 & 0 & 0 & 16 \\ 0 & 0 & 0 & 16 \\ 0 & 0 & 0 & 16 \end{pmatrix}. \tag{5}
>\end{gather}
>$$
>
>**Step 2 (Track the Null-Space and Range Chains to Stabilization):**
>Denote the standard basis of $\mathbb{C}^{4, 1}$ by $e_1, e_2, e_3, e_4$ and set $u := (1, 1, 1, 1)^{\mathrm{t}}$. Reading columns and solving $A^k x = 0$ from steps 4 and 5:
>- For $k = 1$: $A x = (x_2 - 3x_4, x_3 - 3x_4, -2x_4, -2x_4)^{\mathrm{t}} = 0$ forces $x_4 = x_3 = x_2 = 0$, so $\operatorname{null} T = \operatorname{span}(e_1)$ ($\dim \operatorname{null} T = 1$) and $\operatorname{range} T = \operatorname{span}\big(e_1, e_2, (-3, -3, -2, -2)^{\mathrm{t}}\big)$ ($\dim \operatorname{range} T = 3$).
>- For $k = 2$: $A^2 x = (x_3 + 3x_4, 4x_4, 4x_4, 4x_4)^{\mathrm{t}} = 0$ forces $x_4 = x_3 = 0$, so $\operatorname{null} T^2 = \operatorname{span}(e_1, e_2)$ ($\dim \operatorname{null} T^2 = 2$) and $\operatorname{range} T^2 = \operatorname{span}\big(e_1, (3, 4, 4, 4)^{\mathrm{t}}\big)$ ($\dim \operatorname{range} T^2 = 2$).
>- For $k = 3$: $A^3 x = (-8x_4) u = 0$ forces $x_4 = 0$, so $\operatorname{null} T^3 = \operatorname{span}(e_1, e_2, e_3)$ ($\dim \operatorname{null} T^3 = 3$) and $\operatorname{range} T^3 = \operatorname{span}(u)$ ($\dim \operatorname{range} T^3 = 1$).
>- For $k = 4$: $A^4 x = (16x_4) u = 0$ again forces $x_4 = 0$, so $\operatorname{null} T^4 = \operatorname{span}(e_1, e_2, e_3) = \operatorname{null} T^3$ and $\operatorname{range} T^4 = \operatorname{span}(u) = \operatorname{range} T^3$.
>
>Both chains stabilize simultaneously at the ascent/descent index $m = 3 < 4 = \dim \mathbb{C}^{4, 1}$, illustrating *Theorem: Stabilization of Null Spaces at Ambient Dimension* and *Proposition: Decreasing Chain and Stabilization of Ranges of Operator Powers*.
>
>**Step 3 (Verify the Fitting Decomposition and Minimal Polynomial):**
>By *Theorem: Fitting Direct-Sum Decomposition of a Finite-Dimensional Space*, $\mathbb{C}^{4, 1} = \operatorname{null} T^3 \oplus \operatorname{range} T^3$. Explicitly, $\operatorname{null} T^3 \cap \operatorname{range} T^3 = \{0_{\mathbb{C}^{4, 1}}\}$ because the fourth coordinate of every vector in $\operatorname{null} T^3$ is $0$, whereas every nonzero multiple of $u = (1, 1, 1, 1)^{\mathrm{t}}$ has nonzero fourth coordinate; and $\dim \operatorname{null} T^3 + \dim \operatorname{range} T^3 = 3 + 1 = 4$. On $U := \operatorname{null} T^3 = G(0, T)$, $T e_1 = 0$, $T e_2 = e_1$, and $T e_3 = e_2$, so $T|_U$ is nilpotent of index $3$ with minimal polynomial $p_{T|_U}(z) = z^3$. On $W := \operatorname{range} T^3 = \operatorname{span}(u)$, direct multiplication gives $Tu = (1 - 3, 1 - 3, -2, -2)^{\mathrm{t}} = -2u$, so $T|_W = -2I_W$ is invertible (with $W = G(-2, T)$ and $p_{T|_W}(z) = z + 2$). Because $(T + 2I_{\mathbb{C}^{4, 1}}) T^3$ annihilates both $U$ and $W$, while $T^2(T + 2I_{\mathbb{C}^{4, 1}})e_3 = 2T^2 e_3 = 2e_1 \neq 0$, $T^3 e_3 = 0 \neq -2e_3$ fails to annihilate $u$, *Theorem: Divisibility Characterization of Annihilating Polynomials* ([[Chapter 2 - The Minimal Polynomial]]) identifies $p_T(z) = z^3(z + 2)$.

>[!example]- Example: $\mathcal{PT}$-Symmetric Coupled Optical Microcavity at an Exceptional Point (Photonics)
>A three-waveguide $\mathcal{PT}$-symmetric optical microcavity array operating at resonant frequency $\omega_0 = 3$ with balanced gain/loss rate $\gamma = 2$ and nearest-neighbor evanescent coupling $\kappa = \sqrt{2}$ evolves under the non-Hermitian effective Hamiltonian $H \in \mathcal{L}(\mathbb{C}^{3, 1})$ whose standard-basis matrix is:
>$$
>\begin{gather}
>H := 3 I_{\mathbb{C}^{3, 1}} + N, \qquad N := \begin{pmatrix} 2i & \sqrt{2} & 0 \\ \sqrt{2} & 0 & \sqrt{2} \\ 0 & \sqrt{2} & -2i \end{pmatrix}. \tag{6}
>\end{gather}
>$$
>Prove that the array sits at a third-order exceptional point by showing $N$ is nilpotent of index $3$, determine the spectrum $\sigma(H)$, compare the ordinary eigenspace $E(3, H)$ against the generalized eigenspace $G(3, H)$, and compute the exact optical resolvent $(H - 5I_{\mathbb{C}^{3, 1}})^{-1}$ via *Proposition: Invertibility of Unipotent Perturbations of Nilpotent Operators*.
>
>**Step 1 (Establish Nilpotence of $N$ and Compute Its Index):**
>Squaring $N$ in step 6 produces:
>$$
>\begin{gather}
>N^2 = \begin{pmatrix} -4 + 2 & 2\sqrt{2}i & 2 \\ 2\sqrt{2}i & 4 & -2\sqrt{2}i \\ 2 & -2\sqrt{2}i & -4 + 2 \end{pmatrix} = \begin{pmatrix} -2 & 2\sqrt{2}i & 2 \\ 2\sqrt{2}i & 4 & -2\sqrt{2}i \\ 2 & -2\sqrt{2}i & -2 \end{pmatrix} \neq 0_{\mathcal{L}(\mathbb{C}^{3, 1})}. \tag{7}
>\end{gather}
>$$
>Multiplying step 7 by $N$ yields:
>$$
>\begin{gather}
>N^3 = \begin{pmatrix} -2 & 2\sqrt{2}i & 2 \\ 2\sqrt{2}i & 4 & -2\sqrt{2}i \\ 2 & -2\sqrt{2}i & -2 \end{pmatrix}\begin{pmatrix} 2i & \sqrt{2} & 0 \\ \sqrt{2} & 0 & \sqrt{2} \\ 0 & \sqrt{2} & -2i \end{pmatrix} = \begin{pmatrix} 0 & 0 & 0 \\ 0 & 0 & 0 \\ 0 & 0 & 0 \end{pmatrix} = 0_{\mathcal{L}(\mathbb{C}^{3, 1})}. \tag{8}
>\end{gather}
>$$
>Because $N \neq 0$, $N^2 \neq 0$, and $N^3 = 0$, $N$ is nilpotent with index of nilpotency $m = 3 = \dim \mathbb{C}^{3, 1}$ (saturating the upper bound of *Theorem: Dimension Bound on Nilpotency Index*). By *Proposition: Minimal Polynomial and Spectral Characterization of Nilpotent Operators*, $p_N(z) = z^3$ and $\sigma(N) = \{0\}$.
>
>**Step 2 (Compare Ordinary and Generalized Eigenspaces at $\lambda = 3$):**
>Applying *Theorem: Polynomial Spectral Mapping on Complex Vector Spaces* ([[Chapter 2 - The Minimal Polynomial]]) to $H = p(N)$ with $p(z) = z + 3$ gives $\sigma(H) = p(\sigma(N)) = \{3\}$, confirming that all three resonances coalesce at $\lambda = 3$. Moreover, $(H - 3I_{\mathbb{C}^{3, 1}})^3 = N^3 = 0$, so by *Proposition: Invariance, Stabilization, and Maximal-Exponent Characterization of Generalized Eigenspaces*, $G(3, H) = \operatorname{null} N^3 = \mathbb{C}^{3, 1}$ has dimension $3$ (and $p_H(z) = (z - 3)^3$). By contrast, solving $N(x_1, x_2, x_3)^{\mathrm{t}} = 0$ gives $\sqrt{2}(x_1 + x_3) = 0$ and $2i x_1 + \sqrt{2} x_2 = 0$, forcing $x_3 = -x_1$ and $x_2 = -i\sqrt{2}x_1$. Thus the ordinary eigenspace $E(3, H) = \operatorname{null} N = \operatorname{span}\big((1, -i\sqrt{2}, -1)^{\mathrm{t}}\big)$ is only $1$-dimensional, demonstrating maximal modal coalescence at the exceptional point.
>
>**Step 3 (Compute the Optical Resolvent at Detuning $z = 5$):**
>At probe frequency $z = 5$, $H - 5I_{\mathbb{C}^{3, 1}} = -2I_{\mathbb{C}^{3, 1}} + N$. Applying item 2 of *Proposition: Invertibility of Unipotent Perturbations of Nilpotent Operators* with $\lambda = -2 \neq 0$ and $m = 3$ yields:
>$$
>\begin{gather}
>(H - 5I_{\mathbb{C}^{3, 1}})^{-1} = (-2I_{\mathbb{C}^{3, 1}} + N)^{-1} = -\frac{1}{2}I_{\mathbb{C}^{3, 1}} - \frac{1}{4}N - \frac{1}{8}N^2. \tag{9}
>\end{gather}
>$$
>Substituting steps 6 and 7 into step 9 gives the exact closed-form Green's operator:
>$$
>\begin{gather}
>(H - 5I_{\mathbb{C}^{3, 1}})^{-1} = \begin{pmatrix} -\frac{1}{4} - \frac{i}{2} & -\frac{\sqrt{2}}{4}(1 + i) & -\frac{1}{4} \\[1.5mm] -\frac{\sqrt{2}}{4}(1 + i) & -1 & -\frac{\sqrt{2}}{4}(1 - i) \\[1.5mm] -\frac{1}{4} & -\frac{\sqrt{2}}{4}(1 - i) & -\frac{1}{4} + \frac{i}{2} \end{pmatrix}. \tag{10}
>\end{gather}
>$$
>Direct multiplication of $(-2I_{\mathbb{C}^{3, 1}} + N)$ with step 10 returns $I_{\mathbb{C}^{3, 1}}$, revealing the characteristic cubic-order Green's function scaling generated by $N^2$.

>[!example]- Example: Coupled Catalytic Reaction-Mode Operator and Constructive Triangularization (Chemistry)
>In a linearized four-species surface catalytic reaction network near a zero-drift manifold, deviations from steady concentrations evolve via a nilpotent coupling operator $N \in \mathcal{L}(\mathbb{R}^{4, 1})$ whose matrix in the standard species basis is dense:
>$$
>\begin{gather}
>A := \begin{pmatrix} -1 & 1 & 0 & 0 \\ 2 & -1 & 2 & -1 \\ 3 & -2 & 2 & -1 \\ -1 & 1 & 0 & 0 \end{pmatrix}. \tag{11}
>\end{gather}
>$$
>Verify that $N$ is nilpotent of index $3$, and constructively build a reaction-coordinate basis $v_1, v_2, v_3, v_4$ satisfying condition (c) of *Theorem: Strictly Upper-Triangular Matrix Representation of a Nilpotent Operator* so that $\mathcal{M}\big(N, (v_1, v_2, v_3, v_4)\big)$ becomes strictly upper triangular.
>
>**Step 1 (Compute Powers of $A$ and Determine the Null-Space Flag):**
>Computing $A^2$ and $A^3$ directly from step 11 yields:
>$$
>\begin{gather}
>A^2 = \begin{pmatrix} 3 & -2 & 2 & -1 \\ 3 & -2 & 2 & -1 \\ 0 & 0 & 0 & 0 \\ 3 & -2 & 2 & -1 \end{pmatrix}, \qquad A^3 = \begin{pmatrix} 0 & 0 & 0 & 0 \\ 0 & 0 & 0 & 0 \\ 0 & 0 & 0 & 0 \\ 0 & 0 & 0 & 0 \end{pmatrix}. \tag{12}
>\end{gather}
>$$
>Because $A^2 \neq 0$ and $A^3 = 0$, $N$ is nilpotent with index of nilpotency $m = 3$. Solving $Ax = 0$ and $A^2 x = 0$ from steps 11 and 12 gives:
>- $Ax = 0$ requires $x_1 = x_2$ and $2x_1 - x_1 + 2x_3 - x_4 = x_1 + 2x_3 - x_4 = 0$, that is, $x_4 = x_1 + 2x_3$. Setting $(x_1, x_3) = (1, 0)$ and $(0, 1)$ produces a $2$-dimensional null space:
>$$
>\begin{gather}
>\operatorname{null} N = \operatorname{span}(v_1, v_2), \qquad v_1 := (1, 1, 0, 1)^{\mathrm{t}}, \qquad v_2 := (0, 0, 1, 2)^{\mathrm{t}}. \tag{13}
>\end{gather}
>$$
>- $A^2 x = 0$ imposes the single linear equation $3x_1 - 2x_2 + 2x_3 - x_4 = 0$, so $\dim \operatorname{null} N^2 = 3$.
>
>**Step 2 (Extend the Basis Upward Through $\operatorname{null} N \subsetneq \operatorname{null} N^2 \subsetneq \operatorname{null} N^3 = \mathbb{R}^{4, 1}$):**
>Following the constructive proof architecture of *Theorem: Strictly Upper-Triangular Matrix Representation of a Nilpotent Operator*, select a vector $v_3 \in \operatorname{null} N^2 \setminus \operatorname{null} N$. Choosing $v_3 := (0, 1, 1, 0)^{\mathrm{t}}$ satisfies $3(0) - 2(1) + 2(1) - 0 = 0$ (so $v_3 \in \operatorname{null} N^2$) while:
>$$
>\begin{gather}
>N v_3 = \begin{pmatrix} -1 & 1 & 0 & 0 \\ 2 & -1 & 2 & -1 \\ 3 & -2 & 2 & -1 \\ -1 & 1 & 0 & 0 \end{pmatrix}\begin{pmatrix} 0 \\ 1 \\ 1 \\ 0 \end{pmatrix} = \begin{pmatrix} 1 \\ 1 \\ 0 \\ 1 \end{pmatrix} = v_1 \in \operatorname{null} N = \operatorname{span}(v_1, v_2). \tag{14}
>\end{gather}
>$$
>Next, select $v_4 \in \mathbb{R}^{4, 1} \setminus \operatorname{null} N^2$. Taking $v_4 := (1, 0, 0, 0)^{\mathrm{t}}$ gives $3(1) - 0 + 0 - 0 = 3 \neq 0$ (so $v_4 \notin \operatorname{null} N^2$), and applying $N$ produces:
>$$
>\begin{gather}
>N v_4 = \begin{pmatrix} -1 \\ 2 \\ 3 \\ -1 \end{pmatrix} = -(1, 1, 0, 1)^{\mathrm{t}} + 3(0, 1, 1, 0)^{\mathrm{t}} = -v_1 + 3v_3 \in \operatorname{span}(v_1, v_2, v_3). \tag{15}
>\end{gather}
>$$
>
>**Step 3 (Verify Linear Independence and Strictly Upper-Triangular Matrix):**
>Because $v_1, v_2$ is a basis of $\operatorname{null} N$, $v_3 \notin \operatorname{null} N$ extends $(v_1, v_2)$ to a basis of $\operatorname{null} N^2$, and $v_4 \notin \operatorname{null} N^2$ extends $(v_1, v_2, v_3)$ to a basis of $\mathbb{R}^{4, 1}$ (by *Theorem: Linearly Independent List of Full Dimension Is a Basis* in [[Chapter 3 - Dimension]]). Recording steps 13, 14, and 15 column by column yields the strictly upper-triangular representation:
>$$
>\begin{gather}
>\mathcal{M}\big(N, (v_1, v_2, v_3, v_4)\big) = \begin{pmatrix} 0 & 0 & 1 & -1 \\ 0 & 0 & 0 & 0 \\ 0 & 0 & 0 & 3 \\ 0 & 0 & 0 & 0 \end{pmatrix}, \tag{16}
>\end{gather}
>$$
>whose entries vanish on and below the main diagonal, decoupling the surface-reaction cascade into non-cyclic forward transitions $v_4 \mapsto -v_1 + 3v_3$ and $v_3 \mapsto v_1 \mapsto 0$.

>[!example]- Example: FIR Tapped Delay-Line Shift Register, Commuting Nilpotent Subalgebra, and Deconvolution (Electrical Engineering)
>A digital signal processor buffers $5$-sample frames $x = (x_1, x_2, x_3, x_4, x_5)^{\mathrm{t}} \in \mathbb{C}^{5, 1}$ through the unit-delay shift operator $S \in \mathcal{L}(\mathbb{C}^{5, 1})$ defined by $S(x_1, x_2, x_3, x_4, x_5)^{\mathrm{t}} := (0, x_1, x_2, x_3, x_4)^{\mathrm{t}}$. Two causal finite impulse response (FIR) echo-cancellation stages act on $\mathbb{C}^{5, 1}$ via:
>$$
>\begin{gather}
>M := S - 2S^2, \qquad N := S^2 + S^4. \tag{17}
>\end{gather}
>$$
>Determine the nilpotency indices of $M$ and $N$, apply *Proposition: Commuting Nilpotent Operators Form a Subspace Closed Under Products* and *Theorem: Dimension Bound on Nilpotency Index* to bound and compute the exact indices of $MN$ and $M + N$, and derive the exact deconvolution operator $H^{-1}$ for the distorted transmission channel $H := 2I_{\mathbb{C}^{5, 1}} + M$ via *Proposition: Invertibility of Unipotent Perturbations of Nilpotent Operators*.
>
>**Step 1 (Verify Commutativity and Nilpotency Indices of $M$ and $N$):**
>Notice that $S^k = 0_{\mathcal{L}(\mathbb{C}^{5, 1})}$ for all $k \ge 5$, while $S^4 e_1 = e_5 \neq 0$, so $S$ is nilpotent of index $5$. Because $M$ and $N$ in step 17 are both polynomials in $S$, they commute:
>$$
>\begin{gather}
>MN = (S - 2S^2)(S^2 + S^4) = S^3 - 2S^4 = (S^2 + S^4)(S - 2S^2) = NM, \tag{18}
>\end{gather}
>$$
>where terms with $S^5$ and $S^6$ vanish identically. Evaluating powers of $M$ and $N$ using $S^5 = 0$:
>- $M^4 = S^4(I - 2S)^4 = S^4 \neq 0$, whereas $M^5 = S^5(I - 2S)^5 = 0$, so $M$ has index $m = 5$.
>- $N^2 = (S^2 + S^4)^2 = S^4 \neq 0$, whereas $N^3 = (S^2 + S^4)^3 = S^6 + \cdots = 0$, so $N$ has index $r = 3$.
>
>**Step 2 (Bound and Compute the Indices of $MN$ and $M + N$):**
>By item 2 of *Proposition: Commuting Nilpotent Operators Form a Subspace Closed Under Products*, $MN$ is nilpotent of index at most $\min(m, r) = \min(5, 3) = 3$. From step 18, $MN = S^3 - 2S^4 \neq 0$, while $(MN)^2 = (S^3 - 2S^4)^2 = S^6 - 4S^7 + 4S^8 = 0$; hence $MN$ has exact index $2 \le 3$.
>
>By item 3 of *Proposition: Commuting Nilpotent Operators Form a Subspace Closed Under Products*, $M + N$ is nilpotent with $(M + N)^{5 + 3 - 1} = (M + N)^7 = 0$, while *Theorem: Dimension Bound on Nilpotency Index* tightens the upper bound to $\dim \mathbb{C}^{5, 1} = 5$. Expanding $M + N = S - S^2 + S^4 = S(I - S + S^3)$ gives $(M + N)^4 = S^4(I - S + S^3)^4 = S^4 \neq 0$ and $(M + N)^5 = 0$, so $M + N$ achieves the maximal dimension-allowed index $5$.
>
>**Step 3 (Exact Channel Deconvolution via Truncated Neumann Polynomial):**
>Because $M$ is nilpotent of index $m = 5$, item 2 of *Proposition: Invertibility of Unipotent Perturbations of Nilpotent Operators* with $\lambda = 2 \neq 0$ guarantees that $H = 2I_{\mathbb{C}^{5, 1}} + M$ is invertible with exact polynomial inverse:
>$$
>\begin{gather}
>H^{-1} = \sum_{k=0}^4 (-1)^k 2^{-k-1} M^k = \frac{1}{2}I_{\mathbb{C}^{5, 1}} - \frac{1}{4}M + \frac{1}{8}M^2 - \frac{1}{16}M^3 + \frac{1}{32}M^4. \tag{19}
>\end{gather}
>$$
>Expanding $M = S - 2S^2$, $M^2 = S^2 - 4S^3 + 4S^4$, $M^3 = S^3 - 6S^4$, and $M^4 = S^4$ in step 19 collects the powers of $S$ into:
>$$
>\begin{gather}
>H^{-1} = \frac{1}{2}I_{\mathbb{C}^{5, 1}} - \frac{1}{4}S + \frac{5}{8}S^2 - \frac{9}{16}S^3 + \frac{29}{32}S^4 = \begin{pmatrix} \frac{1}{2} & 0 & 0 & 0 & 0 \\[1.5mm] -\frac{1}{4} & \frac{1}{2} & 0 & 0 & 0 \\[1.5mm] \frac{5}{8} & -\frac{1}{4} & \frac{1}{2} & 0 & 0 \\[1.5mm] -\frac{9}{16} & \frac{5}{8} & -\frac{1}{4} & \frac{1}{2} & 0 \\[1.5mm] \frac{29}{32} & -\frac{9}{16} & \frac{5}{8} & -\frac{1}{4} & \frac{1}{2} \end{pmatrix}. \tag{20}
>\end{gather}
>$$
>Notice that the Toeplitz lower-triangular filter in step 20 restores the transmitted signal in a single $5$-tap causal pass without iterative division.

>[!example]- Example: Coupled Critically Damped Mechanical Oscillator at Secular Resonance (Classical Mechanics)
>In a coupled two-degree-of-freedom mechanical suspension system, the generalized positions and velocities evolve according to $\dot{x} = T x$ on $\mathbb{C}^{4, 1}$, where the system operator $T \in \mathcal{L}(\mathbb{C}^{4, 1})$ has matrix:
>$$
>\begin{gather}
>A := \begin{pmatrix} 0 & 0 & 1 & -2 \\ 1 & -2 & 1 & -1 \\ 0 & -1 & -1 & 1 \\ 1 & 0 & 1 & -3 \end{pmatrix}. \tag{21}
>\end{gather}
>$$
>Given that the characteristic decay rates are $\lambda_1 = -2$ (secular critically damped resonance) and $\lambda_2 = -1$ (purely exponential decay), compute the generalized eigenspaces $G(-2, T)$ and $G(-1, T)$ via null-space stabilization (*Proposition: Invariance, Stabilization, and Maximal-Exponent Characterization of Generalized Eigenspaces*), verify linear independence across distinct generalized eigenspaces (*Theorem: Linear Independence of Generalized Eigenvectors for Distinct Eigenvalues*) to show $\mathbb{C}^{4, 1} = G(-2, T) \oplus G(-1, T)$, and verify both parts of *Proposition: Restriction of Shifted Operators to Generalized Eigenspaces* on $G(-2, T)$.
>
>**Step 1 (Determine $G(-2, T)$ via Stabilization of $\operatorname{null}(T + 2I_{\mathbb{C}^{4, 1}})^k$):**
>Shifting step 21 by $+2I_{\mathbb{C}^{4, 1}}$ gives:
>$$
>\begin{gather}
>A + 2I = \begin{pmatrix} 2 & 0 & 1 & -2 \\ 1 & 0 & 1 & -1 \\ 0 & -1 & 1 & 1 \\ 1 & 0 & 1 & -1 \end{pmatrix}, \qquad (A + 2I)^2 = \begin{pmatrix} 2 & -1 & 1 & -1 \\ 1 & -1 & 1 & 0 \\ 0 & -1 & 1 & 1 \\ 1 & -1 & 1 & 0 \end{pmatrix}. \tag{22}
>\end{gather}
>$$
>- Solving $(A + 2I)x = 0$ from step 22 gives $x_1 + x_3 - x_4 = 0$ and $2x_1 + x_3 - 2x_4 = 0$, forcing $x_3 = 0$, $x_4 = x_1$, and $-x_2 + x_3 + x_4 = 0 \implies x_2 = x_1$. Hence $E(-2, T) = \operatorname{null}(T + 2I_{\mathbb{C}^{4, 1}}) = \operatorname{span}(w_1)$ with $w_1 := (1, 1, 0, 1)^{\mathrm{t}}$.
>- Solving $(A + 2I)^2 x = 0$ from step 22: subtracting the third equation from the second yields $x_1 - x_4 = 0$ ($x_4 = x_1$), and substituting $x_4 = x_1$ into the second equation gives $x_1 - x_2 + x_3 = 0$, or $x_2 = x_1 + x_3$. Evaluating at $(x_1, x_3) = (1, 0)$ and $(0, 1)$ produces $w_1 = (1, 1, 0, 1)^{\mathrm{t}}$ and $w_2 := (0, 1, 1, 0)^{\mathrm{t}}$, giving $\operatorname{null}(T + 2I_{\mathbb{C}^{4, 1}})^2 = \operatorname{span}(w_1, w_2)$ of dimension $2$ with $(T + 2I_{\mathbb{C}^{4, 1}})w_2 = (1, 1, 0, 1)^{\mathrm{t}} = w_1 \neq 0$.
>- Direct matrix multiplication verifies $(A + 2I)^3 = (A + 2I)^2$, so $\operatorname{null}(T + 2I_{\mathbb{C}^{4, 1}})^3 = \operatorname{null}(T + 2I_{\mathbb{C}^{4, 1}})^2$. By *Proposition: Strict Inclusion Until Stabilization of Null Spaces* and *Proposition: Invariance, Stabilization, and Maximal-Exponent Characterization of Generalized Eigenspaces*, stabilization occurs at $k = 2$, yielding $G(-2, T) = \operatorname{null}(T + 2I_{\mathbb{C}^{4, 1}})^2 = \operatorname{span}(w_1, w_2)$.
>
>**Step 2 (Determine $G(-1, T)$ and Establish $\mathbb{C}^{4, 1} = G(-2, T) \oplus G(-1, T)$):**
>Shifting step 21 by $+I_{\mathbb{C}^{4, 1}}$ gives:
>$$
>\begin{gather}
>A + I = \begin{pmatrix} 1 & 0 & 1 & -2 \\ 1 & -1 & 1 & -1 \\ 0 & -1 & 0 & 1 \\ 1 & 0 & 1 & -2 \end{pmatrix}. \tag{23}
>\end{gather}
>$$
>Solving $(A + I)x = 0$ from step 23 requires $x_2 = x_4$ and $x_1 + x_3 = 2x_4$. Taking $(x_1, x_4) = (1, 1)$ and $(0, 1)$ yields two linearly independent eigenvectors in $E(-1, T) = \operatorname{null}(T + I_{\mathbb{C}^{4, 1}})$:
>$$
>\begin{gather}
>w_3 := (1, 1, 1, 1)^{\mathrm{t}}, \qquad w_4 := (0, 1, 2, 1)^{\mathrm{t}}. \tag{24}
>\end{gather}
>$$
>Any linear combination $c_1 w_1 + c_2 w_2 \in G(-2, T)$ and $c_3 w_3 + c_4 w_4 \in G(-1, T)$ satisfying $(c_1 w_1 + c_2 w_2) + (c_3 w_3 + c_4 w_4) = 0_{\mathbb{C}^{4, 1}}$ must force $c_1 w_1 + c_2 w_2 = 0$ and $c_3 w_3 + c_4 w_4 = 0$ by *Theorem: Linear Independence of Generalized Eigenvectors for Distinct Eigenvalues* (if either vector were nonzero, two generalized eigenvectors for distinct eigenvalues $-2$ and $-1$ would be linearly dependent). Since $(w_1, w_2)$ and $(w_3, w_4)$ are each linearly independent, $c_1 = c_2 = c_3 = c_4 = 0$. Therefore $(w_1, w_2, w_3, w_4)$ is a basis of $\mathbb{C}^{4, 1}$ (*Theorem: Linearly Independent List of Full Dimension Is a Basis* in [[Chapter 3 - Dimension]]), proving $\mathbb{C}^{4, 1} = G(-2, T) \oplus G(-1, T)$ with $G(-1, T) = E(-1, T) = \operatorname{span}(w_3, w_4)$. Consequently, $(T + 2I_{\mathbb{C}^{4, 1}})^2 (T + I_{\mathbb{C}^{4, 1}}) = 0$ while $(T + 2I)(T + I)w_2 = w_1 \neq 0$ and $(T + 2I)^2 w_3 = w_3 \neq 0$, yielding $p_T(z) = (z + 2)^2(z + 1)$ and confirming $G(-2, T) = \operatorname{null}(T + 2I)^2$ and $G(-1, T) = \operatorname{null}(T + I)$ by item 5 of *Proposition: Invariance, Stabilization, and Maximal-Exponent Characterization of Generalized Eigenspaces*.
>
>**Step 3 (Verify Shifted Restrictions on $G(-2, T)$):**
>With respect to the basis $(w_1, w_2)$ of the $T$-invariant subspace $U := G(-2, T)$, $(T + 2I_{\mathbb{C}^{4, 1}})w_1 = 0_V$ and $(T + 2I_{\mathbb{C}^{4, 1}})w_2 = w_1$, so the nilpotent restriction $N_{-2} := (T + 2I_{\mathbb{C}^{4, 1}})|_U$ has strictly upper-triangular matrix:
>$$
>\begin{gather}
>\mathcal{M}\big(N_{-2}, (w_1, w_2)\big) = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}, \tag{25}
>\end{gather}
>$$
>confirming item 1 of *Proposition: Restriction of Shifted Operators to Generalized Eigenspaces* ($N_{-2}^2 = 0_{\mathcal{L}(U)}$). Meanwhile, for $\mu = -1 \neq -2$, $(T + I_{\mathbb{C}^{4, 1}})|_U = -I_U + N_{-2}$ is invertible by item 2 of *Proposition: Restriction of Shifted Operators to Generalized Eigenspaces* and *Proposition: Invertibility of Unipotent Perturbations of Nilpotent Operators*, with exact polynomial inverse $(-I_U + N_{-2})^{-1} = -I_U - N_{-2}$ represented in $(w_1, w_2)$ by $\begin{pmatrix} -1 & -1 \\ 0 & -1 \end{pmatrix}$.
