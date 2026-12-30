---
dg-publish: true
---
# Consequences of Singular Value Decomposition
As established in [[Chapter 5 - Singular Value Decomposition|the previous chapter]], every linear map $T \in \mathcal{L}(V, W)$ between finite-dimensional inner product spaces admits a singular value decomposition with nonnegative singular values $s_1 \ge \dots \ge s_n \ge 0$ and orthonormal bases of singular vectors. This chapter develops the structural, analytic, and geometric consequences of that decomposition.

Specifically, the largest singular value defines the *operator norm* on $\mathcal{L}(V, W)$, turning the space of linear maps into a metric space in which invertible operators form an open and dense subset. Truncating the singular value decomposition after $k$ terms yields the *Eckart–Young–Mirsky* best rank-$k$ approximation, while restricting $T$ to subspaces of controlled dimension yields the *Courant–Fischer* min-max characterization of singular values. Factoring $T$ into a unitary operator and a positive operator produces the *polar decomposition* and the *orthogonal Procrustes* nearest unitary operator. Finally, invertible operators map balls to ellipsoids and SVD-aligned orthogonal boxes to orthogonal boxes, and the eigenvalues of a complex normal operator completely classify its operator-theoretic properties.

Throughout this chapter, $\mathbb{F}$ denotes either $\mathbb{R}$ or $\mathbb{C}$ (a [[Chapter 1 - Formal Vector Fields|scalar field]]), and $V, W$ denote nonzero finite-dimensional [[Chapter 1 - Inner Products and Norms|inner product spaces]] over $\mathbb{F}$ with inner products $\langle \cdot, \cdot \rangle$ and induced norms $\|\cdot\|$. Building upon [[Chapter 3 - Matrices|matrices]], [[Chapter 4 - Invertibility and Isomorphisms|invertible operators]], [[Chapter 2 - Orthonormal Bases|orthonormal bases]], [[Chapter 3 - Orthogonal Complements and Minimization Problems|orthogonal complements]], [[Chapter 1 - Self-Adjoint and Normal Operators|self-adjoint and normal operators]], the [[Chapter 2 - The Spectral Theorem|spectral theorem]], [[Chapter 3 - Positive Operators|positive operators]], [[Chapter 4 - Isometries, Unitary Operators, and Matrix Factorization|unitary operators]], and the [[Chapter 5 - Singular Value Decomposition|singular value decomposition]], this chapter develops the operator norm, low-rank approximation, polar decomposition, geometric image theorems for ellipsoids and parallelepipeds, and spectral classification of complex normal operators.

---
# The Operator Norm and Its Algebraic Structure

### Upper Bound and Definition of the Operator Norm
By the [[Chapter 5 - Singular Value Decomposition|singular value decomposition]], every linear map $T \in \mathcal{L}(V, W)$ stretches a vector $v \in V$ by at most its largest singular value $s_1$:
$$
\begin{align}
& \textbf{Lemma: Largest Singular Value Upper Bound} \\[5mm]
& \quad \text{Let } V \text{ and } W \text{ be finite-dimensional inner product spaces over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}, \\[2mm]
& \quad \text{let } T \in \mathcal{L}(V, W), \text{ and let } s_1 \text{ be the largest singular value of } T. \text{ Then} \\[3.5mm]
& \qquad \qquad \|Tv\| \le s_1 \|v\| \qquad \text{for all } v \in V.
\end{align}
$$
(see [[Proof of Largest Singular Value Upper Bound]])

>[!danger]+ Intuition: Worst-Case Directional Stretching
>Writing $Tv = \sum_{j=1}^m s_j \langle v, e_j \rangle f_j$ in a singular value decomposition of $T$ gives $\|Tv\|^2 = \sum_{j=1}^m s_j^2 |\langle v, e_j \rangle|^2 \le s_1^2 \sum_{j=1}^m |\langle v, e_j \rangle|^2 \le s_1^2 \|v\|^2$ by [[Chapter 2 - Orthonormal Bases|Bessel's inequality]]. Because $Te_1 = s_1 f_1$ with $\|e_1\| = \|f_1\| = 1$, the bound $s_1$ is attained on the unit sphere $\{v \in V : \|v\| \le 1\}$.

Because the maximum of $\|Tv\|$ over the closed unit ball $\{v \in V : \|v\| \le 1\}$ always exists and equals $s_1$, the norm of a linear map can be defined intrinsically without referencing singular values:
$$
\begin{align}
& \textbf{Definition: Operator Norm of a Linear Map} \\[5mm]
& \quad \text{Let } V \text{ and } W \text{ be finite-dimensional inner product spaces over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}, \text{ and let } T \in \mathcal{L}(V, W). \\[2mm]
& \quad \text{The \textit{operator norm} of } T, \text{ denoted by } \|T\|_{\mathrm{op}}, \text{ is defined by} \\[3.5mm]
& \qquad \qquad \|T\|_{\mathrm{op}} := \max\{\|Tv\| : v \in V \text{ and } \|v\| \le 1\}.
\end{align}
$$

>[!info]+ Remark: Notation for the Operator Norm
>In Axler's exposition, the operator norm of $T \in \mathcal{L}(V, W)$ is written simply as $\|T\|$ when the context distinguishes it from the vector norm $\|v\|$ on $V$ or $\|w\|$ on $W$. In this text, $\|T\|_{\mathrm{op}}$ is used systematically to separate the operator norm from vector norms and from the [[Chapter 5 - Singular Value Decomposition|Hilbert–Schmidt norm]] $\|T\|_{\mathrm{HS}}$.

The operator norm satisfies the standard norm axioms on the vector space $\mathcal{L}(V, W)$ and induces a natural metric structure:
$$
\begin{align}
& \textbf{Theorem: Norm Axioms and Metric Structure of the Operator Norm} \\[5mm]
& \quad \text{Let } V \text{ and } W \text{ be finite-dimensional inner product spaces over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}, \text{ and let } S, T \in \mathcal{L}(V, W). \\[2mm]
& \quad \text{Then the following five statements hold:} \\[3.5mm]
& \qquad \text{(a) Nonnegativity: } \|T\|_{\mathrm{op}} \ge 0. \\[2mm]
& \qquad \text{(b) Definiteness: } \|T\|_{\mathrm{op}} = 0 \text{ if and only if } T = 0. \\[2mm]
& \qquad \text{(c) Absolute homogeneity: } \|\lambda T\|_{\mathrm{op}} = |\lambda| \|T\|_{\mathrm{op}} \text{ for all } \lambda \in \mathbb{F}. \\[2mm]
& \qquad \text{(d) Triangle inequality: } \|S + T\|_{\mathrm{op}} \le \|S\|_{\mathrm{op}} + \|T\|_{\mathrm{op}}. \\[2mm]
& \qquad \text{(e) Metric structure: Defining } d(S, T) := \|S - T\|_{\mathrm{op}} \text{ makes } d \text{ a metric on } \mathcal{L}(V, W), \\[2mm]
& \qquad \phantom{\text{(e) Metric structure: }} \text{and } \big|\|S\|_{\mathrm{op}} - \|T\|_{\mathrm{op}}\big| \le \|S - T\|_{\mathrm{op}}.
\end{align}
$$
(see [[Proof of Norm Axioms and Metric Structure of the Operator Norm]])

>[!danger]+ Intuition: Measuring Proximity of Linear Maps
>The operator norm axioms mirror those of an [[Chapter 1 - Inner Products and Norms|inner product norm]]. In particular, the metric $d(S, T) = \|S - T\|_{\mathrm{op}}$ quantifies how closely two linear maps approximate one another across the entire unit ball of $V$: if $\|S - T\|_{\mathrm{op}} < \varepsilon$, then $\|Sv - Tv\| < \varepsilon \|v\|$ for every nonzero $v \in V$.

### Alternative Characterizations and Algebraic Identities
Several equivalent characterizations of $\|T\|_{\mathrm{op}}$ are indispensable for both theoretical arguments and numerical computation:
$$
\begin{align}
& \textbf{Theorem: Alternative Characterizations of the Operator Norm} \\[5mm]
& \quad \text{Let } V \text{ and } W \text{ be finite-dimensional inner product spaces over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}, \text{ and let } T \in \mathcal{L}(V, W). \\[2mm]
& \quad \text{Then the following three statements hold:} \\[3.5mm]
& \qquad \text{(a) } \|T\|_{\mathrm{op}} \text{ equals the largest singular value } s_1 \text{ of } T. \\[2mm]
& \qquad \text{(b) } \|T\|_{\mathrm{op}} = \max\{\|Tv\| : v \in V \text{ and } \|v\| = 1\}. \\[2mm]
& \qquad \text{(c) } \|T\|_{\mathrm{op}} \text{ is the smallest nonnegative number } c \text{ such that } \|Tv\| \le c\|v\| \text{ for all } v \in V.
\end{align}
$$
(see [[Proof of Alternative Characterizations of the Operator Norm]])

>[!danger]+ Intuition: Bounding, Scaling, and Computing $\|T\|_{\mathrm{op}}$
>Characterization (b) restricts the maximization to the unit sphere because scaling a nonzero vector $v$ with $0 < \|v\| \le 1$ to $v/\|v\|$ can only increase $\|Tv\|$. Characterization (c) provides the fundamental operator-norm inequality $\|Tv\| \le \|T\|_{\mathrm{op}}\|v\|$ for all $v \in V$. Characterization (a) connects the operator norm to numerical linear algebra: computing the largest eigenvalue of the positive operator $T^*T$ and taking its square root yields $\|T\|_{\mathrm{op}}$.

##### Illustrative Example: Operator Norms of Standard Maps (Axler 7.90)
- **Identity operator**: If $I \in \mathcal{L}(V)$ is the identity operator on a nonzero inner product space $V$, then $\|Iv\| = \|v\|$ for all $v \in V$, so $\|I\|_{\mathrm{op}} = 1$.
- **All-ones matrix**: If $T \in \mathcal{L}(\mathbb{F}^n)$ has matrix with respect to the standard basis consisting entirely of $1$'s, then for any $v = (z_1, \dots, z_n) \in \mathbb{F}^n$, the [[Chapter 1 - Inner Products and Norms|Cauchy–Schwarz inequality]] gives $\|Tv\|^2 = n |z_1 + \dots + z_n|^2 \le n^2 \|v\|^2$, with equality at $v = (1/\sqrt{n}, \dots, 1/\sqrt{n})$; hence $\|T\|_{\mathrm{op}} = n$.
- **Unitarily diagonalizable operator**: If $T \in \mathcal{L}(V)$ has an orthonormal basis of eigenvectors with corresponding eigenvalues $\lambda_1, \dots, \lambda_n$, then by the [[Chapter 5 - Singular Value Decomposition|singular value decomposition]] the singular values of $T$ are $|\lambda_1|, \dots, |\lambda_n|$ sorted in decreasing order, so $\|T\|_{\mathrm{op}} = \max\{|\lambda_1|, \dots, |\lambda_n|\}$.
- **Ill-conditioned Hilbert-type operator**: Let $T \in \mathcal{L}(\mathbb{R}^5)$ be the operator whose standard matrix has $(j, k)$-entry $1/(j^2 + k)$ for $1 \le j, k \le 5$. Numerical computation of the singular values of $T$ gives $s_1 \approx 0.8$ and $s_5 \approx 10^{-6}$, so $\|T\|_{\mathrm{op}} \approx 0.8$ and $\|T^{-1}\|_{\mathrm{op}} = 1/s_5 \approx 10^6$; no closed-form radical expression exists for these norms.

Taking the adjoint preserves the operator norm, composition is submultiplicative, and the operator norm satisfies the $C^*$-identity linking $\|T^*T\|_{\mathrm{op}}$ to $\|T\|_{\mathrm{op}}^2$:
$$
\begin{align}
& \textbf{Theorem: Adjoint Isometry, Submultiplicativity, and the } C^*\textbf{-Identity} \\[5mm]
& \quad \text{Let } U, V, \text{ and } W \text{ be finite-dimensional inner product spaces over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}. \\[2mm]
& \quad \text{Then the following three statements hold:} \\[3.5mm]
& \qquad \text{(a) Adjoint isometry: } \|T^*\|_{\mathrm{op}} = \|T\|_{\mathrm{op}} \text{ for all } T \in \mathcal{L}(V, W). \\[2mm]
& \qquad \text{(b) Submultiplicativity: } \|ST\|_{\mathrm{op}} \le \|S\|_{\mathrm{op}} \|T\|_{\mathrm{op}} \text{ for all } T \in \mathcal{L}(V, U) \text{ and } S \in \mathcal{L}(U, W). \\[2mm]
& \qquad \text{(c) } C^*\text{-identity: } \|T^*T\|_{\mathrm{op}} = \|T\|_{\mathrm{op}}^2 \text{ for all } T \in \mathcal{L}(V, W).
\end{align}
$$
(see [[Proof of Adjoint Isometry, Submultiplicativity, and the C-Star Identity]])

>[!danger]+ Intuition: Algebraic Compatibility with Adjoints and Composition
>Applying $\|S(Tv)\| \le \|S\|_{\mathrm{op}} \|Tv\| \le \|S\|_{\mathrm{op}} \|T\|_{\mathrm{op}} \|v\|$ yields submultiplicativity immediately. Combining submultiplicativity with $\|T^*\|_{\mathrm{op}} = \|T\|_{\mathrm{op}}$ gives $\|T^*T\|_{\mathrm{op}} \le \|T\|_{\mathrm{op}}^2$, while evaluating $\langle T^*Tv, v \rangle = \|Tv\|^2$ at a unit vector $v$ maximizing $\|Tv\|$ forces equality. The identity $\|T^*T\|_{\mathrm{op}} = \|T\|_{\mathrm{op}}^2$ is the defining axiom of $C^*$-algebras.

Unlike the [[Chapter 5 - Singular Value Decomposition|Hilbert–Schmidt norm]] $\|T\|_{\mathrm{HS}}$, the operator norm does not arise from an inner product on $\mathcal{L}(V, W)$ whenever both spaces have dimension at least $2$:
$$
\begin{align}
& \textbf{Proposition: Non-Euclidean Nature of the Operator Norm} \\[5mm]
& \quad \text{Let } V \text{ and } W \text{ be finite-dimensional inner product spaces over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\} \\[2mm]
& \quad \text{with } \dim V > 1 \text{ and } \dim W > 1. \text{ Then there does not exist an inner product } \langle \cdot, \cdot \rangle_{\mathcal{L}} \\[2mm]
& \quad \text{on } \mathcal{L}(V, W) \text{ such that } \|T\|_{\mathrm{op}} = \sqrt{\langle T, T \rangle_{\mathcal{L}}} \text{ for all } T \in \mathcal{L}(V, W).
\end{align}
$$
(see [[Proof of Non-Euclidean Nature of the Operator Norm]])

>[!danger]+ Intuition: Failure of the Parallelogram Equality
>A norm arises from an [[Chapter 1 - Inner Products and Norms|inner product]] if and only if it satisfies the parallelogram equality $\|S + T\|_{\mathrm{op}}^2 + \|S - T\|_{\mathrm{op}}^2 = 2(\|S\|_{\mathrm{op}}^2 + \|T\|_{\mathrm{op}}^2)$. Choosing rank-$1$ maps $S$ and $T$ sending orthonormal vectors $e_1, e_2 \in V$ to orthonormal vectors $f_1, f_2 \in W$ gives $\|S\|_{\mathrm{op}} = \|T\|_{\mathrm{op}} = \|S+T\|_{\mathrm{op}} = \|S-T\|_{\mathrm{op}} = 1$, so the left side is $2$ while the right side is $4$.

### Openness and Density of Invertible Operators
The operator norm metric makes it possible to analyze the topological structure of invertible operators inside $\mathcal{L}(V)$. Every invertible operator $S \in \mathcal{L}(V)$ is surrounded by an open ball of invertible operators of radius $1/\|S^{-1}\|_{\mathrm{op}}$, and every operator in $\mathcal{L}(V)$ can be approximated arbitrarily closely by invertible operators:
$$
\begin{align}
& \textbf{Theorem: Openness and Density of Invertible Operators} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional inner product space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}. \\[2mm]
& \quad \text{Then the following three statements hold:} \\[3.5mm]
& \qquad \text{(a) If } T \in \mathcal{L}(V) \text{ satisfies } \|I - T\|_{\mathrm{op}} < 1, \text{ then } T \text{ is invertible.} \\[2mm]
& \qquad \text{(b) Openness: If } S \in \mathcal{L}(V) \text{ is invertible and } T \in \mathcal{L}(V) \text{ satisfies } \|S - T\|_{\mathrm{op}} < \frac{1}{\|S^{-1}\|_{\mathrm{op}}}, \\[2mm]
& \qquad \phantom{\text{(b) Openness: }} \text{then } T \text{ is invertible. Thus the set of invertible operators is open in } \mathcal{L}(V). \\[2mm]
& \qquad \text{(c) Density: For every } T \in \mathcal{L}(V) \text{ and every } \varepsilon > 0, \text{ there exists an invertible operator} \\[2mm]
& \qquad \phantom{\text{(c) Density: }} S \in \mathcal{L}(V) \text{ such that } 0 < \|T - S\|_{\mathrm{op}} < \varepsilon.
\end{align}
$$
(see [[Proof of Openness and Density of Invertible Operators]])

>[!danger]+ Intuition: Stability of Invertibility Under Perturbations
>If $\|I - T\|_{\mathrm{op}} < 1$, then for every nonzero $v \in V$, the reverse triangle inequality gives $\|Tv\| = \|v - (I - T)v\| \ge (1 - \|I - T\|_{\mathrm{op}})\|v\| > 0$, forcing $\operatorname{null} T = \{0\}$ and hence invertibility. Factoring $T = S(I - S^{-1}(S - T))$ reduces (b) to (a) because $\|S^{-1}(S - T)\|_{\mathrm{op}} \le \|S^{-1}\|_{\mathrm{op}} \|S - T\|_{\mathrm{op}} < 1$. For density (c), perturbing any zero singular values of $T$ by $\varepsilon/2$ in its SVD produces an invertible operator within $\varepsilon$ of $T$.

>[!example]- Example: Control Theory — Stability Radius via Openness of Invertible Operators
>In a linear time-invariant feedback control system on $\mathbb{R}^2$, the nominal closed-loop return-difference operator is modeled by $S \in \mathcal{L}(\mathbb{R}^2)$ with standard matrix
>$$
>\begin{gather}
>\mathcal{M}(S) = \begin{pmatrix} 3 & 4 \\ 0 & 5 \end{pmatrix}.
>\end{gather}
>$$
>The goal is to compute the exact guaranteed perturbation radius $r = 1/\|S^{-1}\|_{\mathrm{op}}$ within which every perturbed operator $T = S + \Delta$ remains invertible, verify invertibility for a specific perturbation $\Delta_1$, and construct a boundary perturbation $\Delta_0$ of norm $r$ that destroys invertibility.
>
>**Step 1: Compute the singular values of $S$.**
>The Gram matrix is
>$$
>\begin{gather}
>\mathcal{M}(S^*S) = \mathcal{M}(S)^T \mathcal{M}(S) = \begin{pmatrix} 3 & 0 \\ 4 & 5 \end{pmatrix} \begin{pmatrix} 3 & 4 \\ 0 & 5 \end{pmatrix} = \begin{pmatrix} 9 & 12 \\ 12 & 41 \end{pmatrix}.
>\end{gather}
>$$
>An eigenvalue $\lambda$ of $S^*S$ exists if and only if the system $(S^*S - \lambda I)v = 0$ has a nonzero solution, which holds when $(9 - \lambda)(41 - \lambda) - 144 = 0$, or
>$$
>\begin{gather}
>\lambda^2 - 50\lambda + 225 = (\lambda - 45)(\lambda - 5) = 0.
>\end{gather}
>$$
>The eigenvalues of $S^*S$ are $\lambda_1 = 45$ and $\lambda_2 = 5$, so the singular values of $S$ are $s_1 = 3\sqrt{5}$ and $s_2 = \sqrt{5}$.
>
>**Step 2: Compute $\|S^{-1}\|_{\mathrm{op}}$ and the invertibility radius $r$.**
>Because $S$ is invertible with positive singular values $s_1, s_2$, the [[Chapter 5 - Singular Value Decomposition|singular values]] of $S^{-1}$ are $1/s_2 = 1/\sqrt{5}$ and $1/s_1 = 1/(3\sqrt{5})$. Hence
>$$
>\begin{gather}
>\|S^{-1}\|_{\mathrm{op}} = \frac{1}{\sqrt{5}}, \qquad r = \frac{1}{\|S^{-1}\|_{\mathrm{op}}} = \sqrt{5} \approx 2.236.
>\end{gather}
>$$
>By the Theorem on Openness and Density of Invertible Operators, every operator $T \in \mathcal{L}(\mathbb{R}^2)$ with $\|S - T\|_{\mathrm{op}} < \sqrt{5}$ is invertible.
>
>**Step 3: Test a safe perturbation $\Delta_1$.**
>Consider the perturbation $\Delta_1 \in \mathcal{L}(\mathbb{R}^2)$ with matrix $\mathcal{M}(\Delta_1) = \begin{pmatrix} 1 & -1 \\ 1 & 1 \end{pmatrix}$. Since $\mathcal{M}(\Delta_1)^T \mathcal{M}(\Delta_1) = 2 I_2$, both singular values of $\Delta_1$ equal $\sqrt{2}$, so
>$$
>\begin{gather}
>\|S - (S + \Delta_1)\|_{\mathrm{op}} = \|\Delta_1\|_{\mathrm{op}} = \sqrt{2} < \sqrt{5}.
>\end{gather}
>$$
>Thus $T_1 = S + \Delta_1$ is guaranteed to be invertible without solving the linear system for $T_1$.
>
>**Step 4: Verify sharpness on the boundary $\|\Delta_0\|_{\mathrm{op}} = \sqrt{5}$.**
>Solving $(S^*S - 5I)v = 0$ gives $4v_1 + 12v_2 = 0$, yielding the unit singular vector $e_2 = \frac{1}{\sqrt{10}}(3, -1)^T$. Its image is $S e_2 = \frac{1}{\sqrt{10}}(5, -5)^T = \sqrt{5} f_2$, where $f_2 = \frac{1}{\sqrt{2}}(1, -1)^T$. Defining $\Delta_0 \in \mathcal{L}(\mathbb{R}^2)$ by $\Delta_0 v = -\sqrt{5}\langle v, e_2 \rangle f_2$ gives $\|\Delta_0\|_{\mathrm{op}} = \sqrt{5}$ and
>$$
>\begin{gather}
>(S + \Delta_0)e_2 = \sqrt{5} f_2 - \sqrt{5} f_2 = 0,
>\end{gather}
>$$
>showing that $S + \Delta_0$ fails to be invertible on the boundary of the open ball.

---
# Low-Rank Approximation and Variational Characterization

### Eckart–Young–Mirsky Best Low-Rank Approximation
In data compression, signal processing, and reduced-order modeling, a high-rank linear map $T \in \mathcal{L}(V, W)$ is approximated by a map $S$ whose range has dimension at most $k$. Truncating the singular value decomposition of $T$ after $k$ terms yields the exact minimizer in the operator norm, with minimum error equal to the $(k+1)$-st singular value $s_{k+1}$:
$$
\begin{align}
& \textbf{Theorem: Eckart–Young–Mirsky Best Low-Rank Approximation} \\[5mm]
& \quad \text{Let } V \text{ and } W \text{ be finite-dimensional inner product spaces over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}, \\[2mm]
& \quad \text{let } T \in \mathcal{L}(V, W) \text{ have positive singular values } s_1 \ge \dots \ge s_m > 0, \text{ and let } 1 \le k < m. \\[2mm]
& \quad \text{Then} \\[3.5mm]
& \qquad \qquad \min\big\{\|T - S\|_{\mathrm{op}} : S \in \mathcal{L}(V, W) \text{ and } \dim \operatorname{range} S \le k\big\} = s_{k+1}. \\[3.5mm]
& \quad \text{Furthermore, if } Tv = \sum_{j=1}^m s_j \langle v, e_j \rangle f_j \text{ is a singular value decomposition of } T \\[2mm]
& \quad \text{and } T_k \in \mathcal{L}(V, W) \text{ is defined by} \\[3.5mm]
& \qquad \qquad T_k v := s_1 \langle v, e_1 \rangle f_1 + \dots + s_k \langle v, e_k \rangle f_k \qquad \text{for each } v \in V, \\[3.5mm]
& \quad \text{then } \dim \operatorname{range} T_k = k \text{ and } \|T - T_k\|_{\mathrm{op}} = s_{k+1}.
\end{align}
$$
(see [[Proof of Eckart-Young-Mirsky Best Low-Rank Approximation]])

>[!danger]+ Intuition: Competing Against Any Rank-$k$ Map
>For the truncated map $T_k$, the residual $(T - T_k)v = \sum_{j=k+1}^m s_j \langle v, e_j \rangle f_j$ has largest singular value $s_{k+1}$, so $\|T - T_k\|_{\mathrm{op}} = s_{k+1}$. Conversely, if $S \in \mathcal{L}(V, W)$ satisfies $\dim \operatorname{range} S \le k$, then the $k+1$ vectors $Se_1, \dots, Se_{k+1}$ cannot be linearly independent, so some nonzero unit vector $v \in \operatorname{span}(e_1, \dots, e_{k+1})$ lies in $\operatorname{null} S$. On that vector, $\|(T - S)v\| = \|Tv\| \ge s_{k+1}$.

>[!example]- Example: Computer Vision — Eckart–Young–Mirsky Rank-1 Approximation of a $3 \times 3$ Luminance Patch
>Consider a mean-centered $3 \times 3$ image luminance patch represented by the linear map $T \in \mathcal{L}(\mathbb{R}^3)$ with standard matrix
>$$
>\begin{gather}
>A = \mathcal{M}(T) = \begin{pmatrix} 4 & 22 & 1 \\ 16 & 13 & -2 \\ 14 & 2 & 2 \end{pmatrix}.
>\end{gather}
>$$
>The objective is to compute the SVD of $T$, construct the optimal rank-$1$ approximation $T_1$, and verify that $\|T - T_1\|_{\mathrm{op}} = s_2$.
>
>**Step 1: Diagonalize the Gram operator $T^*T$.**
>Computing $A^T A$ yields
>$$
>\begin{gather}
>A^T A = \begin{pmatrix} 4 & 16 & 14 \\ 22 & 13 & 2 \\ 1 & -2 & 2 \end{pmatrix} \begin{pmatrix} 4 & 22 & 1 \\ 16 & 13 & -2 \\ 14 & 2 & 2 \end{pmatrix} = \begin{pmatrix} 468 & 324 & 0 \\ 324 & 657 & 0 \\ 0 & 0 & 9 \end{pmatrix}.
>\end{gather}
>$$
>Test the orthonormal vectors $e_1 = \frac{1}{5}(3, 4, 0)^T$, $e_2 = \frac{1}{5}(-4, 3, 0)^T$, and $e_3 = (0, 0, 1)^T$:
>$$
>\begin{gather}
>A^T A e_1 = \frac{1}{5}\begin{pmatrix} 1404 + 1296 \\ 972 + 2628 \\ 0 \end{pmatrix} = \frac{1}{5}\begin{pmatrix} 2700 \\ 3600 \\ 0 \end{pmatrix} = 900 e_1, \\[2mm]
>A^T A e_2 = \frac{1}{5}\begin{pmatrix} -1872 + 972 \\ -1296 + 1971 \\ 0 \end{pmatrix} = \frac{1}{5}\begin{pmatrix} -900 \\ 675 \\ 0 \end{pmatrix} = 225 e_2, \\[2mm]
>A^T A e_3 = 9 e_3.
>\end{gather}
>$$
>Thus the singular values of $T$ are $s_1 = \sqrt{900} = 30$, $s_2 = \sqrt{225} = 15$, and $s_3 = \sqrt{9} = 3$.
>
>**Step 2: Compute the left singular vectors $f_1, f_2, f_3$.**
>Using $f_j = \frac{1}{s_j} A e_j$:
>$$
>\begin{gather}
>f_1 = \frac{1}{30 \cdot 5} \begin{pmatrix} 12 + 88 \\ 48 + 52 \\ 42 + 8 \end{pmatrix} = \frac{1}{150}\begin{pmatrix} 100 \\ 100 \\ 50 \end{pmatrix} = \frac{1}{3}\begin{pmatrix} 2 \\ 2 \\ 1 \end{pmatrix}, \\[2mm]
>f_2 = \frac{1}{15 \cdot 5} \begin{pmatrix} -16 + 66 \\ -64 + 39 \\ -56 + 6 \end{pmatrix} = \frac{1}{75}\begin{pmatrix} 50 \\ -25 \\ -50 \end{pmatrix} = \frac{1}{3}\begin{pmatrix} 2 \\ -1 \\ -2 \end{pmatrix}, \\[2mm]
>f_3 = \frac{1}{3} A e_3 = \frac{1}{3}\begin{pmatrix} 1 \\ -2 \\ 2 \end{pmatrix}.
>\end{gather}
>$$
>
>**Step 3: Form the Eckart–Young–Mirsky rank-$1$ approximation $T_1$.**
>By the Eckart–Young–Mirsky theorem, $T_1 v = 30 \langle v, e_1 \rangle f_1$ has matrix
>$$
>\begin{gather}
>A_1 = \mathcal{M}(T_1) = 30 f_1 e_1^T = 30 \cdot \frac{1}{3}\begin{pmatrix} 2 \\ 2 \\ 1 \end{pmatrix} \cdot \frac{1}{5}(3, 4, 0) = 2 \begin{pmatrix} 6 & 8 & 0 \\ 6 & 8 & 0 \\ 3 & 4 & 0 \end{pmatrix} = \begin{pmatrix} 12 & 16 & 0 \\ 12 & 16 & 0 \\ 6 & 8 & 0 \end{pmatrix}.
>\end{gather}
>$$
>
>**Step 4: Verify the approximation error.**
>The residual matrix is
>$$
>\begin{gather}
>A - A_1 = \begin{pmatrix} -8 & 6 & 1 \\ 4 & -3 & -2 \\ 8 & -6 & 2 \end{pmatrix} = 15 f_2 e_2^T + 3 f_3 e_3^T.
>\end{gather}
>$$
>Its singular values are $15, 3, 0$, so $\|T - T_1\|_{\mathrm{op}} = 15 = s_2$, which is the minimum operator-norm error achievable by any map of rank at most $1$.

### Courant–Fischer Min-Max Characterization
Dual to approximating $T$ globally by low-rank maps is restricting $T$ to subspaces $U \subseteq V$ of a fixed dimension $k$. The minimum operator norm of the restriction $T|_U$ over all $k$-dimensional subspaces $U$ recovers the $(n - k + 1)$-st singular value:
$$
\begin{align}
& \textbf{Proposition: Courant–Fischer Min-Max Characterization of Singular Values} \\[5mm]
& \quad \text{Let } V \text{ and } W \text{ be finite-dimensional inner product spaces over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\} \text{ with } n = \dim V, \\[2mm]
& \quad \text{and let } T \in \mathcal{L}(V, W) \text{ have singular values } s_1 \ge \dots \ge s_n \ge 0. \text{ Then for every } 1 \le k \le n, \\[3.5mm]
& \qquad \qquad \min\big\{\|T|_U\|_{\mathrm{op}} : U \text{ is a subspace of } V \text{ with } \dim U = k\big\} = s_{n - k + 1}.
\end{align}
$$
(see [[Proof of Courant-Fischer Min-Max Characterization of Singular Values]])

>[!danger]+ Intuition: Dimensional Pigeonhole Intersection
>Taking $U = \operatorname{span}(e_{n-k+1}, \dots, e_n)$ spanned by the last $k$ right singular vectors gives $\|T|_U\|_{\mathrm{op}} = s_{n-k+1}$. Conversely, any $k$-dimensional subspace $U \subseteq V$ must intersect the $(n - k + 1)$-dimensional subspace $\operatorname{span}(e_1, \dots, e_{n-k+1})$ nontrivially by [[Chapter 2 - Orthonormal Bases|dimension counting]], and on any unit vector in that intersection, $\|Tv\| \ge s_{n-k+1}$.

---
# Polar Decomposition and Orthogonal Procrustes Alignment

### Polar Decomposition
Every nonzero complex number $z \in \mathbb{C}$ factors in polar form as $z = (z/|z|)\sqrt{\bar{z}z}$, the product of a complex number of modulus $1$ and a nonnegative real number. Because [[Chapter 4 - Isometries, Unitary Operators, and Matrix Factorization|unitary operators]] generalize complex numbers of modulus $1$ and [[Chapter 3 - Positive Operators|positive operators]] generalize nonnegative real numbers, every operator $T \in \mathcal{L}(V)$ admits an analogous factorization:
$$
\begin{align}
& \textbf{Theorem: Polar Decomposition} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional inner product space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}, \text{ and let } T \in \mathcal{L}(V). \\[2mm]
& \quad \text{Then there exists a unitary operator } S \in \mathcal{L}(V) \text{ such that} \\[3.5mm]
& \qquad \qquad T = S \sqrt{T^*T}.
\end{align}
$$
(see [[Proof of Polar Decomposition]])

>[!danger]+ Intuition: Stretching Followed by Rotation
>If $Tv = \sum_{j=1}^m s_j \langle v, e_j \rangle f_j$ is an SVD of $T$, extending $e_1, \dots, e_m$ and $f_1, \dots, f_m$ to orthonormal bases $e_1, \dots, e_n$ and $f_1, \dots, f_n$ of $V$ allows defining $S \in \mathcal{L}(V)$ by $Se_j = f_j$. Then $S$ is unitary, while $\sqrt{T^*T}v = \sum_{j=1}^m s_j \langle v, e_j \rangle e_j$ stretches along the $e_j$ axes by $s_j$ (annihilating $e_{m+1}, \dots, e_n$). Composing them gives $S\sqrt{T^*T} = T$. When $T$ is invertible, $m = n$ and the unitary factor $S = T(\sqrt{T^*T})^{-1}$ is unique.

>[!warning]+ Warning: Simultaneous Diagonalization Fails for Non-Normal Operators
>When $\mathbb{F} = \mathbb{C}$ and $T = S\sqrt{T^*T}$ is a polar decomposition of $T \in \mathcal{L}(V)$, the [[Chapter 2 - The Spectral Theorem|spectral theorem]] and [[Chapter 4 - Isometries, Unitary Operators, and Matrix Factorization|unitary operator theory]] guarantee that $S$ has a diagonal matrix with respect to some orthonormal basis of $V$ and $\sqrt{T^*T}$ has a diagonal matrix with respect to some orthonormal basis of $V$. However, there need not exist a *single* orthonormal basis of $V$ that simultaneously diagonalizes both $S$ and $\sqrt{T^*T}$.
>
>Simultaneous unitary diagonalizability holds if and only if $T$ is normal: if $T$ is normal, an orthonormal basis of $V$ can be chosen so that both $S$ and $\sqrt{T^*T}$ have diagonal matrices with respect to that basis; conversely, if both have diagonal matrices with respect to the same orthonormal basis, then their product $T = S\sqrt{T^*T}$ has a diagonal matrix with respect to that basis and is therefore [[Chapter 2 - The Spectral Theorem|normal]].

>[!example]- Example: Continuum Mechanics — Polar Decomposition of a 2D Simple-Shear Deformation Gradient
>In finite-strain elasticity, a two-dimensional simple-shear deformation of a continuum body is governed by the deformation gradient $F \in \mathcal{L}(\mathbb{R}^2)$ with standard matrix
>$$
>\begin{gather}
>\mathcal{M}(F) = \begin{pmatrix} 1 & \frac{3}{2} \\ 0 & 1 \end{pmatrix}.
>\end{gather}
>$$
>The goal is to compute the right polar decomposition $F = R U$, where $U = \sqrt{F^*F}$ is the positive right stretch tensor and $R$ is the unitary rotation tensor.
>
>**Step 1: Compute the right Cauchy–Green strain operator $F^*F$ and its eigenvalues.**
>Multiplying $\mathcal{M}(F)^T \mathcal{M}(F)$ gives
>$$
>\begin{gather}
>\mathcal{M}(F^*F) = \begin{pmatrix} 1 & 0 \\ \frac{3}{2} & 1 \end{pmatrix} \begin{pmatrix} 1 & \frac{3}{2} \\ 0 & 1 \end{pmatrix} = \begin{pmatrix} 1 & \frac{3}{2} \\ \frac{3}{2} & \frac{13}{4} \end{pmatrix}.
>\end{gather}
>$$
>Requiring $(F^*F - \lambda I)v = 0$ to have a nonzero solution yields $(1 - \lambda)(\frac{13}{4} - \lambda) - \frac{9}{4} = 0$, which simplifies to
>$$
>\begin{gather}
>\lambda^2 - \frac{17}{4}\lambda + 1 = (\lambda - 4)\left(\lambda - \frac{1}{4}\right) = 0.
>\end{gather}
>$$
>Thus the eigenvalues of $F^*F$ are $\lambda_1 = 4$ and $\lambda_2 = \frac{1}{4}$, and the principal stretches (singular values of $F$) are $s_1 = 2$ and $s_2 = \frac{1}{2}$.
>
>**Step 2: Find the orthonormal principal stretch directions.**
>For $\lambda_1 = 4$, $(F^*F - 4I)v = \begin{pmatrix} -3 & \frac{3}{2} \\ \frac{3}{2} & -\frac{3}{4} \end{pmatrix} v = 0$ gives the unit eigenvector $e_1 = \frac{1}{\sqrt{5}}(1, 2)^T$.
>For $\lambda_2 = \frac{1}{4}$, $(F^*F - \frac{1}{4}I)v = \begin{pmatrix} \frac{3}{4} & \frac{3}{2} \\ \frac{3}{2} & 3 \end{pmatrix} v = 0$ gives the unit eigenvector $e_2 = \frac{1}{\sqrt{5}}(-2, 1)^T$.
>
>**Step 3: Construct the right stretch operator $U = \sqrt{F^*F}$ and its inverse.**
>By the [[Chapter 3 - Positive Operators|square root of a positive operator]], $U v = 2\langle v, e_1 \rangle e_1 + \frac{1}{2}\langle v, e_2 \rangle e_2$, so
>$$
>\begin{gather}
>\mathcal{M}(U) = \frac{2}{5}\begin{pmatrix} 1 & 2 \\ 2 & 4 \end{pmatrix} + \frac{1}{10}\begin{pmatrix} 4 & -2 \\ -2 & 1 \end{pmatrix} = \frac{1}{10}\begin{pmatrix} 8 & 6 \\ 6 & 17 \end{pmatrix}.
>\end{gather}
>$$
>Similarly, $U^{-1}v = \frac{1}{2}\langle v, e_1 \rangle e_1 + 2\langle v, e_2 \rangle e_2$ has matrix
>$$
>\begin{gather}
>\mathcal{M}(U^{-1}) = \frac{1}{10}\begin{pmatrix} 1 & 2 \\ 2 & 4 \end{pmatrix} + \frac{2}{5}\begin{pmatrix} 4 & -2 \\ -2 & 1 \end{pmatrix} = \frac{1}{10}\begin{pmatrix} 17 & -6 \\ -6 & 8 \end{pmatrix}.
>\end{gather}
>$$
>
>**Step 4: Compute the unitary rotation operator $R = F U^{-1}$.**
>Multiplying $\mathcal{M}(F)\mathcal{M}(U^{-1})$ yields
>$$
>\begin{gather}
>\mathcal{M}(R) = \frac{1}{10}\begin{pmatrix} 1 & \frac{3}{2} \\ 0 & 1 \end{pmatrix}\begin{pmatrix} 17 & -6 \\ -6 & 8 \end{pmatrix} = \frac{1}{10}\begin{pmatrix} 8 & 6 \\ -6 & 8 \end{pmatrix} = \frac{1}{5}\begin{pmatrix} 4 & 3 \\ -3 & 4 \end{pmatrix}.
>\end{gather}
>$$
>Direct multiplication confirms $\mathcal{M}(R)^T \mathcal{M}(R) = I_2$ and $\mathcal{M}(R)\mathcal{M}(U) = \begin{pmatrix} 1 & \frac{3}{2} \\ 0 & 1 \end{pmatrix} = \mathcal{M}(F)$. Physically, the simple shear decomposes into pure stretching by factors $2$ and $\frac{1}{2}$ along the orthogonal axes $e_1, e_2$, followed by a clockwise rotation by $\arccos(4/5)$.

### Nearest Unitary Operator (Orthogonal Procrustes Solution)
Given any operator $T \in \mathcal{L}(V)$, the unitary factor $S$ produced in the proof of the Polar Decomposition is not merely a geometric factor—it is also a best approximation to $T$ in the operator norm among all unitary operators on $V$:
$$
\begin{align}
& \textbf{Proposition: Nearest Unitary Operator (Orthogonal Procrustes Solution)} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional inner product space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}, \\[2mm]
& \quad \text{and let } T \in \mathcal{L}(V) \text{ have singular values } s_1 \ge \dots \ge s_n \ge 0 \text{ with SVD} \\[3.5mm]
& \qquad \qquad Tv = s_1 \langle v, e_1 \rangle f_1 + \dots + s_n \langle v, e_n \rangle f_n \qquad \text{for all } v \in V, \\[3.5mm]
& \quad \text{where } e_1, \dots, e_n \text{ and } f_1, \dots, f_n \text{ are orthonormal bases of } V. \\[2mm]
& \quad \text{Define the unitary operator } S \in \mathcal{L}(V) \text{ by } Sv := \sum_{j=1}^n \langle v, e_j \rangle f_j. \text{ Then:} \\[3.5mm]
& \qquad \text{(a) } \|T - S\|_{\mathrm{op}} = \max\{|s_1 - 1|, \dots, |s_n - 1|\}. \\[2mm]
& \qquad \text{(b) For every unitary operator } E \in \mathcal{L}(V), \quad \|T - E\|_{\mathrm{op}} \ge \|T - S\|_{\mathrm{op}}.
\end{align}
$$
(see [[Proof of Nearest Unitary Operator]])

>[!danger]+ Intuition: Projecting Singular Values to $1$
>Because $(T - S)v = \sum_{j=1}^n (s_j - 1)\langle v, e_j \rangle f_j$, the singular values of $T - S$ are $|s_1 - 1|, \dots, |s_n - 1|$ sorted in decreasing order, so $\|T - S\|_{\mathrm{op}} = \max_j |s_j - 1|$. For any unitary operator $E$, $\|Ev\| = \|v\| = 1$ on unit vectors, so by the triangle inequality $\|(T - E)e_j\| \ge \big|\|Te_j\| - \|Ee_j\|\big| = |s_j - 1|$ for every $j$.

>[!example]- Example: Structural Biology — Orthogonal Procrustes Alignment on $\mathbb{R}^3$
>In structural biology, comparing a distorted three-atom protein motif to a reference conformation produces a linear transformation $T \in \mathcal{L}(\mathbb{R}^3)$ with standard matrix
>$$
>\begin{gather}
>\mathcal{M}(T) = \begin{pmatrix} \frac{1}{4} & -\frac{1}{2} & \frac{1}{2} \\ 2 & 2 & 1 \\ 1 & -\frac{1}{2} & -1 \end{pmatrix}.
>\end{gather}
>$$
>The goal is to find the nearest unitary operator $S \in \mathcal{L}(\mathbb{R}^3)$ to $T$ in the operator norm and compute the minimum alignment distance $\|T - S\|_{\mathrm{op}}$.
>
>**Step 1: Identify the singular values and right singular vectors of $T$.**
>Consider the orthonormal basis of $\mathbb{R}^3$:
>$$
>\begin{gather}
>e_1 = \frac{1}{3}\begin{pmatrix} 2 \\ 2 \\ 1 \end{pmatrix}, \qquad e_2 = \frac{1}{3}\begin{pmatrix} 2 \\ -1 \\ -2 \end{pmatrix}, \qquad e_3 = \frac{1}{3}\begin{pmatrix} 1 \\ -2 \\ 2 \end{pmatrix}.
>\end{gather}
>$$
>Applying $\mathcal{M}(T)$ to each basis vector gives
>$$
>\begin{gather}
>\mathcal{M}(T)e_1 = \begin{pmatrix} 0 \\ 3 \\ 0 \end{pmatrix} = 3 f_1, \qquad \mathcal{M}(T)e_2 = \begin{pmatrix} 0 \\ 0 \\ \frac{3}{2} \end{pmatrix} = \frac{3}{2} f_2, \qquad \mathcal{M}(T)e_3 = \begin{pmatrix} \frac{3}{4} \\ 0 \\ 0 \end{pmatrix} = \frac{3}{4} f_3,
>\end{gather}
>$$
>where $f_1 = (0, 1, 0)^T$, $f_2 = (0, 0, 1)^T$, and $f_3 = (1, 0, 0)^T$ form an orthonormal basis of $\mathbb{R}^3$. Because $e_1, e_2, e_3$ and $f_1, f_2, f_3$ are both orthonormal bases, $T$ has singular values $s_1 = 3$, $s_2 = \frac{3}{2}$, and $s_3 = \frac{3}{4}$.
>
>**Step 2: Construct the nearest unitary operator $S$.**
>By the Nearest Unitary Operator Proposition, $S \in \mathcal{L}(\mathbb{R}^3)$ is defined by $Se_j = f_j$ for $j = 1, 2, 3$. Since $f_1, f_2, f_3$ are the permuted standard basis vectors, the rows of $\mathcal{M}(S)$ are $e_3^T, e_1^T, e_2^T$:
>$$
>\begin{gather}
>\mathcal{M}(S) = \sum_{j=1}^3 f_j e_j^T = \frac{1}{3}\begin{pmatrix} 1 & -2 & 2 \\ 2 & 2 & 1 \\ 2 & -1 & -2 \end{pmatrix}.
>\end{gather}
>$$
>Direct multiplication verifies $\mathcal{M}(S)^T \mathcal{M}(S) = I_3$, confirming that $S$ is unitary.
>
>**Step 3: Compute the minimum operator-norm alignment distance.**
>Using part (a) of the proposition,
>$$
>\begin{gather}
>\|T - S\|_{\mathrm{op}} = \max\left\{|3 - 1|, \left|\frac{3}{2} - 1\right|, \left|\frac{3}{4} - 1\right|\right\} = \max\left\{2, \frac{1}{2}, \frac{1}{4}\right\} = 2.
>\end{gather}
>$$
>No unitary operator $E \in \mathcal{L}(\mathbb{R}^3)$ satisfies $\|T - E\|_{\mathrm{op}} < 2$.

---
# Geometric Action on Ellipsoids and Parallelepipeds

### Open Unit Balls and Ellipsoids
The singular value decomposition describes the exact geometric distortion produced by an invertible operator $T \in \mathcal{L}(V)$ on the open unit ball and on general ellipsoids. To avoid notation clashes with eigenspaces $E(\lambda, T)$, ellipsoids are denoted using calligraphic $\mathcal{E}$:
$$
\begin{align}
& \textbf{Definition: Open Unit Ball and Ellipsoid} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional inner product space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}. \\[2mm]
& \quad \text{The \textit{open unit ball} in } V \text{ centered at } 0, \text{ denoted by } B, \text{ is defined by} \\[3.5mm]
& \qquad \qquad B := \{v \in V : \|v\| < 1\}. \\[3.5mm]
& \quad \text{If } f_1, \dots, f_n \text{ is an orthonormal basis of } V \text{ and } s_1, \dots, s_n \text{ are positive numbers,} \\[2mm]
& \quad \text{the \textit{ellipsoid} } \mathcal{E}(s_1 f_1, \dots, s_n f_n) \text{ with \textit{principal axes} } s_1 f_1, \dots, s_n f_n \text{ is defined by} \\[3.5mm]
& \qquad \qquad \mathcal{E}(s_1 f_1, \dots, s_n f_n) := \left\{v \in V : \frac{|\langle v, f_1 \rangle|^2}{s_1^2} + \dots + \frac{|\langle v, f_n \rangle|^2}{s_n^2} < 1\right\}.
\end{align}
$$

##### Illustrative Example: Ellipsoids in $\mathbb{R}^2$ and $\mathbb{R}^3$ (Axler 7.97)
- When $s_1 = \dots = s_n = 1$, [[Chapter 2 - Orthonormal Bases|Parseval's identity]] gives $\sum_{j=1}^n |\langle v, f_j \rangle|^2 = \|v\|^2$, so $\mathcal{E}(f_1, \dots, f_n) = B$ for every orthonormal basis $f_1, \dots, f_n$ of $V$.
- In $\mathbb{R}^2$ with standard basis $f_1, f_2$, the ellipsoid $\mathcal{E}(2f_1, f_2)$ is the open interior of the ellipse $\frac{x_1^2}{4} + x_2^2 < 1$ aligned with the coordinate axes.
- In $\mathbb{R}^2$ with rotated orthonormal basis $f_1 = \left(\frac{1}{\sqrt{2}}, \frac{1}{\sqrt{2}}\right)$ and $f_2 = \left(-\frac{1}{\sqrt{2}}, \frac{1}{\sqrt{2}}\right)$, the ellipsoid $\mathcal{E}(2f_1, f_2)$ has semi-major axis of length $2$ along $f_1$ and semi-minor axis of length $1$ along $f_2$.
- In $\mathbb{R}^3$ with standard basis $f_1, f_2, f_3$, the ellipsoid $\mathcal{E}(4f_1, 3f_2, 2f_3)$ is the open region $\frac{x_1^2}{16} + \frac{x_2^2}{9} + \frac{x_3^2}{4} < 1$.

For any function $T$ on $V$ and subset $\Omega \subseteq V$, write $T(\Omega) := \{Tv : v \in \Omega\}$. An invertible operator maps the open unit ball onto an ellipsoid whose principal axes are precisely the scaled left singular vectors $s_1 f_1, \dots, s_n f_n$, and consequently maps every ellipsoid to an ellipsoid:
$$
\begin{align}
& \textbf{Theorem: Ellipsoidal Image of Balls and Ellipsoids under Invertible Operators} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional inner product space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}, \text{ and let } T \in \mathcal{L}(V) \text{ be invertible.} \\[2mm]
& \quad \text{Then the following two statements hold:} \\[3.5mm]
& \qquad \text{(a) If } Tv = \sum_{j=1}^n s_j \langle v, e_j \rangle f_j \text{ is a singular value decomposition of } T, \\[2mm]
& \qquad \phantom{\text{(a) }} \text{then } T(B) = \mathcal{E}(s_1 f_1, \dots, s_n f_n). \\[2mm]
& \qquad \text{(b) If } \mathcal{E} \text{ is any ellipsoid in } V, \text{ then } T(\mathcal{E}) \text{ is an ellipsoid in } V.
\end{align}
$$
(see [[Proof of Ellipsoidal Image of Balls and Ellipsoids under Invertible Operators]])

>[!danger]+ Intuition: Principal Axes as SVD Output Directions
>Every vector $v \in B$ has coordinates $\langle v, e_j \rangle$ satisfying $\sum_{j=1}^n |\langle v, e_j \rangle|^2 < 1$. Applying $T$ scales the $j$-th coordinate by $s_j$ along $f_j$, so $\langle Tv, f_j \rangle = s_j \langle v, e_j \rangle$, which turns the unit-ball condition into $\sum_{j=1}^n |\langle Tv, f_j \rangle|^2 / s_j^2 < 1$. Any general ellipsoid $\mathcal{E}$ is itself the image $S(B)$ of $B$ under a positive invertible operator $S$, so $T(\mathcal{E}) = (TS)(B)$ is again an ellipsoid by (a) applied to $TS$.

```easy-tikz
title $\text{Image of the Open Unit Ball Under an Invertible Operator}$
show x from 0.0 to 12.2 and y from 0.0 to 5.0
no axes
equal scale
size 12 x 6
draw an arrow from (0.4, 2.6) to (4.0, 2.6) in gray, thin
draw an arrow from (2.2, 0.8) to (2.2, 4.4) in gray, thin
plot unitball(t) = (2.2 + 1.2*cos(t), 2.6 + 1.2*sin(t)), from t = 0 to 6.283185, in teal, thick, dashed
draw an arrow from (2.2, 2.6) to (3.0485, 3.4485) in teal, very thick
draw an arrow from (2.2, 2.6) to (1.3515, 3.4485) in orange, very thick
mark (3.0485, 3.4485), in teal, large
mark (1.3515, 3.4485), in orange, large
write "$e_1$" at (3.1, 3.5) in teal, right
write "$e_2$" at (1.3, 3.5) in orange, left
write "$B \\subset V$" at (2.2, 0.55) in teal, below
draw an arrow from (4.1, 3.3) to (6.2, 3.3) in purple, very thick
write "$T$" at (5.15, 3.45) in purple, above
draw an arrow from (6.4, 2.6) to (11.6, 2.6) in gray, thin
draw an arrow from (9.0, 0.6) to (9.0, 4.6) in gray, thin
plot ellipsoid(t) = (9.0 + 1.903246*cos(t) - 0.401487*sin(t), 2.6 + 0.887498*cos(t) + 0.860992*sin(t)), from t = 0 to 6.283185, in purple, thick, dashed
draw an arrow from (9.0, 2.6) to (10.9032, 3.4875) in teal, very thick
draw an arrow from (9.0, 2.6) to (8.5985, 3.4610) in orange, very thick
mark (10.9032, 3.4875), in teal, large
mark (8.5985, 3.4610), in orange, large
write "$s_1 f_1$" at (10.98, 3.52) in teal, right
write "$s_2 f_2$" at (8.52, 3.55) in orange, above
write "$T(B) = \\mathcal{E}(s_1 f_1, s_2 f_2)$" at (9.0, 0.55) in purple, below
```

### Parallelepipeds and SVD-Aligned Boxes
Just as ellipsoids generalize open balls, parallelepipeds and orthogonal boxes generalize rectangles to arbitrary finite-dimensional inner product spaces. To avoid notation clashes with orthogonal projections $P_U$ and polynomial spaces $\mathcal{P}_m$, parallelepipeds are denoted using $\Pi$:
$$
\begin{align}
& \textbf{Definition: Parallelepiped and Orthogonal Box} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional inner product space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}. \\[2mm]
& \quad \text{For any basis } v_1, \dots, v_n \text{ of } V, \text{ define} \\[3.5mm]
& \qquad \qquad \Pi(v_1, \dots, v_n) := \{a_1 v_1 + \dots + a_n v_n : a_1, \dots, a_n \in (0, 1)\}. \\[3.5mm]
& \quad \text{A \textit{parallelepiped} in } V \text{ is a translated set } u + \Pi(v_1, \dots, v_n) \text{ for some } u \in V, \\[2mm]
& \quad \text{with \textit{edges} } v_1, \dots, v_n. \\[2mm]
& \quad \text{An \textit{orthogonal box} in } V \text{ is a parallelepiped of the form } u + \Pi(r_1 e_1, \dots, r_n e_n), \\[2mm]
& \quad \text{where } u \in V, \text{ } r_1, \dots, r_n \text{ are positive numbers, and } e_1, \dots, e_n \text{ is an orthonormal basis of } V.
\end{align}
$$

##### Illustrative Examples: Parallelepipeds and Orthogonal Boxes (Axler 7.103 & 7.106)
- **Parallelepiped (Axler 7.103)**: In $\mathbb{R}^2$, the set $(0.3, 0.5) + \Pi((1, 0), (1, 1))$ is an open parallelogram anchored at $(0.3, 0.5)$ with edges $(1, 0)$ and $(1, 1)$. In $\mathbb{R}^3$, any three linearly independent vectors $v_1, v_2, v_3$ generate a tilted parallelepiped $u + \Pi(v_1, v_2, v_3)$.
- **Orthogonal Box (Axler 7.106)**: In $\mathbb{R}^2$, using the orthonormal basis $e_1 = \left(\frac{1}{\sqrt{2}}, \frac{1}{\sqrt{2}}\right)$ and $e_2 = \left(-\frac{1}{\sqrt{2}}, \frac{1}{\sqrt{2}}\right)$, the set $(1, 0) + \Pi(\sqrt{2} e_1, \sqrt{2} e_2)$ is a rotated square of side length $\sqrt{2}$ anchored at $(1, 0)$. In $\mathbb{R}^3$ with standard basis $e_1, e_2, e_3$, the set $\Pi(e_1, 2e_2, e_3)$ is an axis-aligned rectangular box of side lengths $1, 2, 1$.

An arbitrary invertible operator $T \in \mathcal{L}(V)$ maps every parallelepiped to a parallelepiped; however, it generally shears an orthogonal box into a skewed parallelepiped. Choosing the box edges along the right singular vectors $e_1, \dots, e_n$ of $T$ resolves this: $T$ maps every SVD-aligned orthogonal box onto an orthogonal box aligned with the left singular vectors $f_1, \dots, f_n$:
$$
\begin{align}
& \textbf{Theorem: Image of Parallelepipeds and SVD-Aligned Boxes under Invertible Operators} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional inner product space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}, \text{ and let } T \in \mathcal{L}(V) \text{ be invertible.} \\[2mm]
& \quad \text{Then the following two statements hold:} \\[3.5mm]
& \qquad \text{(a) For every } u \in V \text{ and every basis } v_1, \dots, v_n \text{ of } V, \\[2mm]
& \qquad \qquad \qquad T\big(u + \Pi(v_1, \dots, v_n)\big) = Tu + \Pi(Tv_1, \dots, Tv_n). \\[2mm]
& \qquad \text{(b) If } Tv = \sum_{j=1}^n s_j \langle v, e_j \rangle f_j \text{ is a singular value decomposition of } T, \text{ then for all } u \in V \\[2mm]
& \qquad \phantom{\text{(b) }} \text{and all positive numbers } r_1, \dots, r_n, \\[2mm]
& \qquad \qquad \qquad T\big(u + \Pi(r_1 e_1, \dots, r_n e_n)\big) = Tu + \Pi(r_1 s_1 f_1, \dots, r_n s_n f_n).
\end{align}
$$
(see [[Proof of Image of Parallelepipeds and SVD-Aligned Boxes under Invertible Operators]])

>[!danger]+ Intuition: Preserving Orthogonality Along Singular Bases
>Linearity of $T$ distributes across the affine sum $u + \sum_{j=1}^n a_j v_j$, immediately establishing (a). When the edges are chosen as $r_j e_j$ along the right singular basis of $T$, $T(r_j e_j) = r_j s_j f_j$ preserves mutual orthogonality because $f_1, \dots, f_n$ is orthonormal, turning an orthogonal box in the domain into an orthogonal box in the codomain with edge lengths scaled by $s_1, \dots, s_n$.

```easy-tikz
title $\text{SVD-Aligned Orthogonal Box Mapping}$
show x from 0.0 to 11.2 and y from 0.0 to 4.2
no axes
equal scale
size 12 x 5
draw an arrow from (0.3, 1.0) to (4.0, 1.0) in gray, thin
draw an arrow from (0.8, 0.5) to (0.8, 3.8) in gray, thin
draw an arrow from (0.8, 1.0) to (1.8, 1.7) in brown, very thick
draw an arrow from (1.8, 1.7) to (2.9, 2.25) in teal, very thick
draw an arrow from (1.8, 1.7) to (1.4, 2.5) in orange, very thick
draw a segment from (2.9, 2.25) to (2.5, 3.05) in teal, dashed
draw a segment from (1.4, 2.5) to (2.5, 3.05) in orange, dashed
mark (1.8, 1.7), in brown, large
mark (2.9, 2.25), in teal, large
mark (1.4, 2.5), in orange, large
write "$u$" at (1.35, 1.3) in brown, below
write "$r_1 e_1$" at (2.95, 2.15) in teal, right
write "$r_2 e_2$" at (1.4, 2.7) in orange, above
write "$u + \\Pi(r_1 e_1, r_2 e_2)$" at (2.2, 0.45) in teal, below
draw an arrow from (3.9, 2.7) to (5.6, 2.7) in purple, very thick
write "$T$" at (4.75, 2.85) in purple, above
draw an arrow from (5.7, 1.0) to (10.7, 1.0) in gray, thin
draw an arrow from (6.2, 0.5) to (6.2, 3.8) in gray, thin
draw an arrow from (6.2, 1.0) to (7.3, 1.5) in brown, very thick
draw an arrow from (7.3, 1.5) to (9.3, 2.1) in teal, very thick
draw an arrow from (7.3, 1.5) to (6.94, 2.7) in orange, very thick
draw a segment from (9.3, 2.1) to (8.94, 3.3) in teal, dashed
draw a segment from (6.94, 2.7) to (8.94, 3.3) in orange, dashed
mark (7.3, 1.5), in brown, large
mark (9.3, 2.1), in teal, large
mark (6.94, 2.7), in orange, large
write "$Tu$" at (6.85, 1.2) in brown, below
write "$r_1 s_1 f_1$" at (9.35, 2.0) in teal, right
write "$r_2 s_2 f_2$" at (7.05, 3.0) in orange, above
write "$Tu + \\Pi(r_1 s_1 f_1, r_2 s_2 f_2)$" at (8.4, 0.45) in purple, below
```

>[!example]- Example: Astrophysics — Phase-Space Ellipsoid and SVD-Aligned Box Mapping under a State-Transition Operator
>In linearized orbital mechanics, an invertible state-transition operator $T \in \mathcal{L}(\mathbb{R}^3)$ propagates initial position-velocity perturbations over one orbital arc according to the matrix
>$$
>\begin{gather}
>\mathcal{M}(T) = \begin{pmatrix} -\sqrt{2} & \sqrt{2} & 0 \\ 2 & 2 & -\frac{1}{2\sqrt{2}} \\ 2 & 2 & \frac{1}{2\sqrt{2}} \end{pmatrix}.
>\end{gather}
>$$
>The goal is to determine the ellipsoidal image $T(B)$ of the initial unit uncertainty ball $B \subset \mathbb{R}^3$ and the image of the SVD-aligned uncertainty box $u + \Pi(0.1 e_1, 0.2 e_2, 0.4 e_3)$ centered at $u = (1, 0, 2)^T$.
>
>**Step 1: Identify the SVD of $T$.**
>Test the orthonormal input basis $e_1 = \frac{1}{\sqrt{2}}(1, 1, 0)^T$, $e_2 = \frac{1}{\sqrt{2}}(-1, 1, 0)^T$, and $e_3 = (0, 0, 1)^T$:
>$$
>\begin{gather}
>\mathcal{M}(T)e_1 = \begin{pmatrix} 0 \\ 2\sqrt{2} \\ 2\sqrt{2} \end{pmatrix} = 4 f_1, \qquad \mathcal{M}(T)e_2 = \begin{pmatrix} 2 \\ 0 \\ 0 \end{pmatrix} = 2 f_2, \qquad \mathcal{M}(T)e_3 = \begin{pmatrix} 0 \\ -\frac{1}{2\sqrt{2}} \\ \frac{1}{2\sqrt{2}} \end{pmatrix} = \frac{1}{2} f_3,
>\end{gather}
>$$
>where $f_1 = \frac{1}{\sqrt{2}}(0, 1, 1)^T$, $f_2 = (1, 0, 0)^T$, and $f_3 = \frac{1}{\sqrt{2}}(0, -1, 1)^T$ form an orthonormal basis of $\mathbb{R}^3$. Hence $T$ is invertible with singular values $s_1 = 4$, $s_2 = 2$, and $s_3 = \frac{1}{2}$.
>
>**Step 2: Describe the ellipsoidal image $T(B)$.**
>By the Theorem on Ellipsoidal Image of Balls and Ellipsoids under Invertible Operators,
>$$
>\begin{gather}
>T(B) = \mathcal{E}\left(4 f_1, 2 f_2, \frac{1}{2} f_3\right) = \left\{w \in \mathbb{R}^3 : \frac{\langle w, f_1 \rangle^2}{16} + \frac{\langle w, f_2 \rangle^2}{4} + 4 \langle w, f_3 \rangle^2 < 1\right\}.
>\end{gather}
>$$
>Initial isotropic unit-ball errors stretch by a factor of $4$ along $f_1$, stretch by a factor of $2$ along $f_2$, and compress by a factor of $\frac{1}{2}$ along $f_3$.
>
>**Step 3: Map the SVD-aligned orthogonal box.**
>For $u = (1, 0, 2)^T$, compute the shifted anchor
>$$
>\begin{gather}
>Tu = \mathcal{M}(T)\begin{pmatrix} 1 \\ 0 \\ 2 \end{pmatrix} = \begin{pmatrix} -\sqrt{2} \\ 2 - \frac{1}{\sqrt{2}} \\ 2 + \frac{1}{\sqrt{2}} \end{pmatrix}.
>\end{gather}
>$$
>By the Theorem on Image of Parallelepipeds and SVD-Aligned Boxes under Invertible Operators,
>$$
>\begin{gather}
>T\big(u + \Pi(0.1 e_1, 0.2 e_2, 0.4 e_3)\big) = Tu + \Pi(0.4 f_1, 0.4 f_2, 0.2 f_3),
>\end{gather}
>$$
>which is an orthogonal box in $\mathbb{R}^3$ anchored at $Tu$ with mutually perpendicular edge vectors $0.4 f_1, 0.4 f_2, 0.2 f_3$.

---
# Spectral Classification of Complex Normal Operators

On a finite-dimensional complex inner product space $V$, every normal operator $T \in \mathcal{L}(V)$ is unitarily diagonalizable by the [[Chapter 2 - The Spectral Theorem|spectral theorem]], and its [[Chapter 5 - Singular Value Decomposition|singular values]] equal the absolute values of its eigenvalues. Consequently, seven fundamental operator-theoretic properties of $T$ are completely characterized by the subset of $\mathbb{C}$ containing its eigenvalues:
$$
\begin{align}
& \textbf{Theorem: Spectral Classification of Complex Normal Operators} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional complex inner product space, and let } T \in \mathcal{L}(V) \text{ be a normal operator.} \\[2mm]
& \quad \text{Then each property of } T \text{ listed below holds if and only if all eigenvalues of } T \\[2mm]
& \quad \text{are contained in the corresponding subset of } \mathbb{C}\text{:} \\[3.5mm]
& \qquad \text{(a) } T \text{ is invertible} \iff \text{all eigenvalues of } T \text{ lie in } \mathbb{C} \setminus \{0\} \text{ (valid for all } T \in \mathcal{L}(V)\text{)}. \\[2mm]
& \qquad \text{(b) } T \text{ is self-adjoint} \iff \text{all eigenvalues of } T \text{ lie in } \mathbb{R}. \\[2mm]
& \qquad \text{(c) } T \text{ is skew (i.e., } T^* = -T\text{)} \iff \text{all eigenvalues of } T \text{ lie in } \{\lambda \in \mathbb{C} : \operatorname{Re} \lambda = 0\}. \\[2mm]
& \qquad \text{(d) } T \text{ is an orthogonal projection} \iff \text{all eigenvalues of } T \text{ lie in } \{0, 1\}. \\[2mm]
& \qquad \text{(e) } T \text{ is positive} \iff \text{all eigenvalues of } T \text{ lie in } [0, \infty). \\[2mm]
& \qquad \text{(f) } T \text{ is unitary} \iff \text{all eigenvalues of } T \text{ lie in } \{\lambda \in \mathbb{C} : |\lambda| = 1\}. \\[2mm]
& \qquad \text{(g) } \|T\|_{\mathrm{op}} < 1 \iff \text{all eigenvalues of } T \text{ lie in } \{\lambda \in \mathbb{C} : |\lambda| < 1\}.
\end{align}
$$
(see [[Proof of Spectral Classification of Complex Normal Operators]])

| Property of Normal Operator $T \in \mathcal{L}(V)$ | Spectral Containment Subset in $\mathbb{C}$ |
| :--- | :--- |
| **Invertible** (holds for any $T \in \mathcal{L}(V)$) | $\mathbb{C} \setminus \{0\}$ |
| **Self-adjoint** ($T^* = T$) | $\mathbb{R}$ |
| **Skew** ($T^* = -T$) | $\{\lambda \in \mathbb{C} : \operatorname{Re} \lambda = 0\}$ |
| **Orthogonal projection** ($T^2 = T = T^*$) | $\{0, 1\}$ |
| **Positive** ($T^* = T$ and $\langle Tv, v \rangle \ge 0$) | $[0, \infty)$ |
| **Unitary** ($T^*T = TT^* = I$) | $\{\lambda \in \mathbb{C} : |\lambda| = 1\}$ |
| **Strict contraction** ($\|T\|_{\mathrm{op}} < 1$) | $\{\lambda \in \mathbb{C} : |\lambda| < 1\}$ |

>[!danger]+ Intuition: Diagonal Reduction on an Orthonormal Eigenbasis
>Because $T$ is normal on a complex inner product space, $T$ is represented by a diagonal matrix $\operatorname{diag}(\lambda_1, \dots, \lambda_n)$ with respect to an orthonormal eigenbasis, and $T^*$ is represented by $\operatorname{diag}(\overline{\lambda_1}, \dots, \overline{\lambda_n})$. Every algebraic relation between $T$ and $T^*$—such as $T^* = T$, $T^* = -T$, $T^2 = T$, or $T^*T = I$—reduces entrywise to the corresponding scalar equation $\overline{\lambda_j} = \lambda_j$, $\overline{\lambda_j} = -\lambda_j$, $\lambda_j^2 = \lambda_j$, or $|\lambda_j|^2 = 1$. For (g), $\|T\|_{\mathrm{op}}$ equals the largest singular value of $T$, which for a complex normal operator is $\max_j |\lambda_j|$.

```easy-tikz
title $\text{Spectral Regions in } \mathbb{C} \text{ for Normal Operators}$
show x from 0.0 to 15.0 and y from 0.0 to 7.2
no axes
equal scale
size 14 x 7
draw a segment from (0.6, 4.0) to (3.0, 4.0) in teal, dashed
draw a segment from (3.0, 4.0) to (3.0, 6.4) in teal, dashed
draw a segment from (3.0, 6.4) to (0.6, 6.4) in teal, dashed
draw a segment from (0.6, 6.4) to (0.6, 4.0) in teal, dashed
draw an arrow from (0.6, 5.2) to (3.0, 5.2) in gray, thin
draw an arrow from (1.8, 4.0) to (1.8, 6.4) in gray, thin
plot hole(t) = (1.8 + 0.12*cos(t), 5.2 + 0.12*sin(t)), from t = 0 to 6.283185, in teal, thick
write "$\\text{Invertible: } \\mathbb{C}\\setminus\\{0\\}$" at (1.8, 3.85) in teal, below
draw an arrow from (4.2, 5.2) to (6.6, 5.2) in gray, thin
draw an arrow from (5.4, 4.0) to (5.4, 6.4) in gray, thin
draw a segment from (4.25, 5.2) to (6.55, 5.2) in orange, very thick
write "$\\text{Self-adjoint: } \\mathbb{R}$" at (5.4, 3.85) in orange, below
draw an arrow from (7.8, 5.2) to (10.2, 5.2) in gray, thin
draw an arrow from (9.0, 4.0) to (9.0, 6.4) in gray, thin
draw a segment from (9.0, 4.05) to (9.0, 6.35) in purple, very thick
write "$\\text{Skew: } \\operatorname{Re}\\lambda = 0$" at (9.0, 3.85) in purple, below
draw an arrow from (11.4, 5.2) to (13.8, 5.2) in gray, thin
draw an arrow from (12.6, 4.0) to (12.6, 6.4) in gray, thin
mark (12.6, 5.2), in red, large
mark (13.45, 5.2), in red, large
write "$0$" at (12.35, 5.32) in red, above
write "$1$" at (13.45, 5.32) in red, above
write "$\\text{Projection: } \\{0, 1\\}$" at (12.6, 3.85) in red, below
draw an arrow from (2.4, 1.9) to (4.8, 1.9) in gray, thin
draw an arrow from (3.6, 0.7) to (3.6, 3.1) in gray, thin
draw a segment from (3.6, 1.9) to (4.75, 1.9) in green, very thick
mark (3.6, 1.9), in green, large
write "$\\text{Positive: } [0, \\infty)$" at (3.6, 0.55) in green, below
draw an arrow from (6.0, 1.9) to (8.4, 1.9) in gray, thin
draw an arrow from (7.2, 0.7) to (7.2, 3.1) in gray, thin
plot unitary(t) = (7.2 + 0.85*cos(t), 1.9 + 0.85*sin(t)), from t = 0 to 6.283185, in magenta, very thick
write "$\\text{Unitary: } |\\lambda| = 1$" at (7.2, 0.55) in magenta, below
draw an arrow from (9.6, 1.9) to (12.0, 1.9) in gray, thin
draw an arrow from (10.8, 0.7) to (10.8, 3.1) in gray, thin
plot contraction(t) = (10.8 + 0.85*cos(t), 1.9 + 0.85*sin(t)), from t = 0 to 6.283185, in brown, thick, dashed
write "$\\|T\\|_{\\mathrm{op}} < 1\\text{: } |\\lambda| < 1$" at (10.8, 0.55) in brown, below
```
