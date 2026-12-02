---
dg-publish: true
---
# Generalized Eigenspace Decomposition
In [[Chapter 1 - Generalized Eigenvectors and Nilpotent Operators]], operator-power null spaces and ranges were shown to stabilize at or before the ambient dimension, splitting any finite-dimensional space into the Fitting direct sum $V = \operatorname{null} T^n \oplus \operatorname{range} T^n$ and replacing ordinary eigenspaces $E(\lambda, T)$ with the stabilized generalized eigenspaces $G(\lambda, T) = \operatorname{null}(T - \lambda I_V)^{\dim V}$. Furthermore, generalized eigenvectors belonging to distinct eigenvalues were proven linearly independent, ensuring that $\sum_{j=1}^m G(\lambda_j, T)$ is always a direct sum inside $V$, while each restricted shifted operator $(T - \lambda_j I_V)|_{G(\lambda_j, T)}$ is nilpotent and admits a strictly upper-triangular matrix representation. What remained unresolved in [[Chapter 1 - Generalized Eigenvectors and Nilpotent Operators]] was whether the direct sum of all generalized eigenspaces exhausts the entire ambient space $V$ whenever $\mathbb{F} = \mathbb{C}$, how to count the dimensions of those generalized eigenspaces directly from upper-triangular matrices without introducing determinants, and how the resulting canonical splitting governs polynomial annihilation, block reduction, and operator decomposition.

Throughout this chapter, $\mathbb{F}$ denotes either $\mathbb{R}$ or $\mathbb{C}$ in the sense of [[Chapter 1 - Scalar Fields and Coordinate Spaces]], $V$ denotes a vector space over $\mathbb{F}$ (assumed finite-dimensional throughout the complex spectral theory unless explicitly stated otherwise), and $\mathcal{L}(V)$, $I_V$, $\sigma(T)$, $p(T)$, $p_T$, $E(\lambda, T)$, $G(\lambda, T)$, and $\mathcal{M}\big(T, (v_1, \dots, v_n)\big)$ retain their meanings from [[Chapter 1 - Vector Space of Linear Maps]], [[Chapter 1 - Invariant Subspaces]], [[Chapter 2 - The Minimal Polynomial]], [[Chapter 3 - Upper-Triangular Matrices]], [[Chapter 4 - Diagonalizable Operators]], and [[Chapter 1 - Generalized Eigenvectors and Nilpotent Operators]]. Building upon [[Chapter 3 - Subspaces, Sums, and Direct Sums]], [[Chapter 2 - Bases]], [[Chapter 3 - Dimension]], [[Chapter 2 - Null Spaces and Ranges]], [[Chapter 1 - Polynomials and Factorization]], and Module 5, this chapter establishes the global generalized eigenspace decomposition over $\mathbb{C}$, proves the existence of a basis of generalized eigenvectors, defines algebraic multiplicity and the determinant-free characteristic polynomial $\chi_T$, relates algebraic multiplicity to diagonal entry counts in upper-triangular matrices, proves the Cayley–Hamilton Theorem and the divisibility of $\chi_T$ by $p_T$, refines complex upper-triangularization into block diagonal upper-triangular form, derives the unique Jordan–Chevalley additive decomposition $T = D + N$, and unifies complex and real decompositions under the Primary Decomposition Theorem via coprime polynomial factorization.

---
# Complex Generalized Eigenspace Decomposition and Basis Existence

### Splitting the Ambient Space into Generalized Eigenspaces
By *Theorem: Linear Independence of Generalized Eigenvectors for Distinct Eigenvalues* in [[Chapter 1 - Generalized Eigenvectors and Nilpotent Operators]], the sum $\bigoplus_{j=1}^m G(\lambda_j, T)$ of the generalized eigenspaces corresponding to the distinct eigenvalues $\lambda_1, \dots, \lambda_m$ of $T \in \mathcal{L}(V)$ is always a direct sum inside $V$. Over an algebraically closed scalar field such as $\mathbb{C}$, every nonconstant annihilating polynomial factors completely into linear factors (*Theorem: Fundamental Theorem of Algebra, Second Version (Unique Linear Factorization over C)* in [[Chapter 1 - Polynomials and Factorization]]), and every nontrivial invariant subspace or quotient inherits at least one eigenvalue (*Theorem: Existence of Eigenvalues on Finite-Dimensional Complex Vector Spaces* in [[Chapter 2 - The Minimal Polynomial]]). Coupling this spectral guarantee with the Fitting splitting from [[Chapter 1 - Generalized Eigenvectors and Nilpotent Operators]] forces the direct sum of the generalized eigenspaces to exhaust the entire complex space $V$:
$$
\begin{align}
& \textbf{Theorem: Generalized Eigenspace Decomposition on Complex Vector Spaces} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional complex vector space with } n := \dim V \ge 0\text{, let } T \in \mathcal{L}(V)\text{,} \\[2mm]
& \quad \text{and let } \lambda_1, \dots, \lambda_m \in \mathbb{C} \text{ (}m \ge 0\text{) be the distinct eigenvalues of } T \text{ (with } m = 0 \text{ when } V = \{0_V\}\text{).} \\[3.5mm]
& \quad \text{Then:} \\[2mm]
& \qquad \text{1. \textit{Global Direct-Sum Splitting:}} \quad V \text{ decomposes as the direct sum of its generalized eigenspaces:} \\[3.5mm]
& \qquad \qquad V = G(\lambda_1, T) \oplus G(\lambda_2, T) \oplus \cdots \oplus G(\lambda_m, T) \\[3.5mm]
& \qquad \quad \text{(interpreted as the empty direct sum } \{0_V\} \text{ when } n = 0\text{).} \\[2mm]
& \qquad \text{2. \textit{Invariant Nilpotent-Shifted Chambers:}} \quad \text{For each } j \in \{1, \dots, m\}\text{, } G(\lambda_j, T) = \operatorname{null}(T - \lambda_j I_V)^n \\[2mm]
& \qquad \quad \text{is a nonzero } T\text{-invariant subspace of } V \text{ on which } (T - \lambda_j I_V)|_{G(\lambda_j, T)} \text{ is nilpotent,} \\[2mm]
& \qquad \quad \text{and } (T - \mu I_V)|_{G(\lambda_j, T)} \text{ is invertible for every } \mu \in \mathbb{C} \setminus \{\lambda_j\}. \\[2mm]
& \qquad \text{3. \textit{Dimension Partition:}} \quad \dim V = \sum_{j=1}^m \dim G(\lambda_j, T).
\end{align}
$$
(see [[Proof of Generalized Eigenspace Decomposition on Complex Vector Spaces]])

>[!danger]+ Intuition: Spectral Partitioning into Independent Nilpotent-Shifted Chambers
>Over $\mathbb{C}$, *Theorem: Equivalent Geometric Characterizations of Diagonalizability* in [[Chapter 4 - Diagonalizable Operators]] fails whenever an operator $T$ possesses defective eigenvalues whose geometric eigenspaces $E(\lambda_j, T)$ are too small to span $V$. *Theorem: Generalized Eigenspace Decomposition on Complex Vector Spaces* repairs this deficit completely: enlarging each $E(\lambda_j, T)$ to the stabilized kernel $G(\lambda_j, T) = \operatorname{null}(T - \lambda_j I_V)^n$ recovers all missing dimensions without sacrificing direct-sum independence. Geometrically, $V$ splits into $m$ non-overlapping $T$-invariant chambers $G(\lambda_1, T), \dots, G(\lambda_m, T)$, and inside the $j$-th chamber $T$ acts solely as the scalar dilation $\lambda_j I$ perturbed by a finite-horizon nilpotent drift.

Because a direct sum of subspaces admits a basis obtained by concatenating bases of its individual summands (*Theorem: Dimension of a Direct Sum* in [[Chapter 3 - Dimension]] and *Theorem: Direct-Sum Basis and Coordinate Uniqueness* in [[Chapter 2 - Bases]]), *Theorem: Generalized Eigenspace Decomposition on Complex Vector Spaces* immediately resolves the basis-existence problem for arbitrary operators on finite-dimensional complex spaces:
$$
\begin{align}
& \textbf{Corollary: Existence of a Basis of Generalized Eigenvectors over } \mathbb{C} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional complex vector space and let } T \in \mathcal{L}(V). \\[3.5mm]
& \quad \text{Then } V \text{ admits a basis consisting entirely of generalized eigenvectors of } T. \text{ Specifically, if } \lambda_1, \dots, \lambda_m \\[2mm]
& \quad \text{are the distinct eigenvalues of } T \text{ and } \mathcal{B}_j \text{ is any basis of } G(\lambda_j, T) \text{ for each } j \in \{1, \dots, m\}\text{,} \\[2mm]
& \quad \text{then the concatenated list } (\mathcal{B}_1, \mathcal{B}_2, \dots, \mathcal{B}_m) \text{ is a basis of } V.
\end{align}
$$
(see [[Proof of Existence of a Basis of Generalized Eigenvectors over C]])

>[!warning]+ Warning: Failure of Generalized Eigenspace Decomposition Over $\mathbb{R}$
>*Theorem: Generalized Eigenspace Decomposition on Complex Vector Spaces* and *Corollary: Existence of a Basis of Generalized Eigenvectors over $\mathbb{C}$* depend essentially on the algebraic closure of $\mathbb{C}$ and fail over $\mathbb{R}$. Consider the rotation operator $R_\theta \in \mathcal{L}(\mathbb{R}^2)$ defined for $\theta \in (0, \pi)$ by:
>$$
>\begin{gather}
>R_\theta(x, y) := (x \cos \theta - y \sin \theta, \, x \sin \theta + y \cos \theta). \tag{1}
>\end{gather}
>$$
>The operator of step 1 satisfies $(R_\theta - (\cos \theta) I_{\mathbb{R}^2})^2 + (\sin^2 \theta) I_{\mathbb{R}^2} = 0_{\mathcal{L}(\mathbb{R}^2)}$ with $\sin \theta \neq 0$, so $p_{R_\theta}(z) = z^2 - 2(\cos \theta)z + 1$ has no real zeros ($\sigma(R_\theta) = \emptyset$). Consequently, $G(\lambda, R_\theta) = \{0_{\mathbb{R}^2}\}$ for every $\lambda \in \mathbb{R}$, leaving $\bigoplus_{\lambda \in \sigma(R_\theta)} G(\lambda, R_\theta) = \{0_{\mathbb{R}^2}\} \neq \mathbb{R}^2$. Over $\mathbb{R}$, non-splitting quadratic modes can only be isolated by passing to *Theorem: Primary Decomposition via Coprime Polynomial Factorization* below or by complexifying the space to $\mathbb{C}^2$.

---
# Algebraic Multiplicity and the Determinant-Free Characteristic Polynomial

### Algebraic vs. Geometric Multiplicity and Upper-Triangular Diagonal Counts
In [[Chapter 4 - Diagonalizable Operators]], the dimension $\dim E(\lambda, T)$ of the ordinary eigenspace was introduced as the geometric multiplicity of $\lambda$. With generalized eigenspaces established, each scalar $\lambda \in \mathbb{F}$ also carries an *algebraic multiplicity* measuring the full dimension of the generalized eigenspace attached to $\lambda$:
$$
\begin{align}
& \textbf{Definition: Algebraic and Geometric Multiplicity of an Eigenvalue} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional vector space over } \mathbb{F}\text{, let } T \in \mathcal{L}(V)\text{, and let } \lambda \in \mathbb{F}. \\[3.5mm]
& \qquad \text{1. \textit{Algebraic Multiplicity:}} \quad \text{The \textit{algebraic multiplicity} of } \lambda \text{ with respect to } T\text{, denoted } m_a(\lambda, T)\text{,} \\[2mm]
& \qquad \quad \text{is the dimension of the corresponding generalized eigenspace:} \\[3.5mm]
& \qquad \qquad m_a(\lambda, T) := \dim G(\lambda, T). \\[3.5mm]
& \qquad \text{2. \textit{Geometric Multiplicity:}} \quad \text{The \textit{geometric multiplicity} of } \lambda \text{ with respect to } T\text{, denoted } m_g(\lambda, T)\text{,} \\[2mm]
& \qquad \quad \text{is the dimension of the corresponding ordinary eigenspace:} \\[3.5mm]
& \qquad \qquad m_g(\lambda, T) := \dim E(\lambda, T). \\[3.5mm]
& \quad \text{By } E(\lambda, T) \subseteq G(\lambda, T) \text{ and item 3 of Proposition: Invariance, Stabilization, and Maximal-Exponent Characterization} \\[2mm]
& \quad \text{of Generalized Eigenspaces ([[Chapter 1 - Generalized Eigenvectors and Nilpotent Operators]]), } \lambda \in \sigma(T) \text{ if and only if } \\[2mm]
& \quad m_g(\lambda, T) \ge 1\text{, and every } \lambda \in \sigma(T) \text{ satisfies } 1 \le m_g(\lambda, T) \le m_a(\lambda, T)\text{, whereas } m_g(\lambda, T) = m_a(\lambda, T) = 0 \text{ for } \lambda \notin \sigma(T).
\end{align}
$$

>[!danger]+ Intuition: Full Cluster Capacity Versus Surviving Eigenvector Directions
>The geometric multiplicity $m_g(\lambda, T) = \dim E(\lambda, T)$ counts only the linearly independent directions that experience pure scalar scaling $Tv = \lambda v$ in a single step. The algebraic multiplicity $m_a(\lambda, T) = \dim G(\lambda, T)$ counts the total dimension of the invariant cluster absorbed into $\lambda$—including all generalized eigenvectors that require multiple applications of $T - \lambda I_V$ before vanishing. Whenever $m_g(\lambda, T) < m_a(\lambda, T)$, the difference $m_a(\lambda, T) - m_g(\lambda, T)$ quantifies the defect of eigenvectors at $\lambda$ caused by nontrivial nilpotent coupling inside $G(\lambda, T)$.

As an immediate quantitative consequence of *Theorem: Generalized Eigenspace Decomposition on Complex Vector Spaces* and *Definition: Algebraic and Geometric Multiplicity of an Eigenvalue*, the algebraic multiplicities of all complex eigenvalues always sum to the full ambient dimension $\dim V$, with equality of geometric and algebraic multiplicities at every eigenvalue characterizing diagonalizability:
$$
\begin{align}
& \textbf{Proposition: Sum of Algebraic Multiplicities Equals Ambient Dimension} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional complex vector space and let } T \in \mathcal{L}(V). \\[2mm]
& \quad \text{Let } \lambda_1, \dots, \lambda_m \in \mathbb{C} \text{ (}m \ge 0\text{) be the distinct eigenvalues of } T. \text{ Then:} \\[3.5mm]
& \qquad \text{1. } \sum_{j=1}^m m_a(\lambda_j, T) = \sum_{j=1}^m \dim G(\lambda_j, T) = \dim V. \\[3.5mm]
& \qquad \text{2. } T \text{ is diagonalizable if and only if } m_g(\lambda_j, T) = m_a(\lambda_j, T) \text{ for every } j \in \{1, \dots, m\}.
\end{align}
$$
(see [[Proof of Sum of Algebraic Multiplicities Equals Ambient Dimension]])

In [[Chapter 3 - Upper-Triangular Matrices]], *Theorem: Determination of Eigenvalues from an Upper-Triangular Matrix* proved that the *set* of entries appearing on the main diagonal of any upper-triangular matrix representation of $T$ coincides with $\sigma(T)$. Over $\mathbb{C}$, a far stronger invariance law holds: regardless of which upper-triangularizing basis of $V$ is chosen, the *exact number of times* each scalar $\lambda \in \mathbb{C}$ appears along the main diagonal is invariant and equals its algebraic multiplicity $m_a(\lambda, T) = \dim G(\lambda, T)$:
$$
\begin{align}
& \textbf{Theorem: Diagonal Entry Count in Upper-Triangular Matrices Equals Algebraic Multiplicity} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional nonzero complex vector space with } n := \dim V \ge 1\text{, let } T \in \mathcal{L}(V)\text{,} \\[2mm]
& \quad \text{and let } v_1, \dots, v_n \text{ be any basis of } V \text{ with respect to which } A := \mathcal{M}\big(T, (v_1, \dots, v_n)\big) \text{ is upper triangular.} \\[3.5mm]
& \quad \text{Then for every scalar } \lambda \in \mathbb{C}\text{, the number of indices } k \in \{1, \dots, n\} \text{ satisfying } A_{k, k} = \lambda \\[2mm]
& \quad \text{equals the algebraic multiplicity } m_a(\lambda, T) = \dim G(\lambda, T).
\end{align}
$$
(see [[Proof of Diagonal Entry Count in Upper-Triangular Matrices Equals Algebraic Multiplicity]])

>[!question]+ Application: Reading Algebraic Multiplicities Directly from Upper-Triangular Forms
>By *Theorem: Complex Upper- and Lower-Triangularizability* in [[Chapter 3 - Upper-Triangular Matrices]], every operator $T \in \mathcal{L}(V)$ on a finite-dimensional complex space admits an upper-triangular matrix representation. *Theorem: Diagonal Entry Count in Upper-Triangular Matrices Equals Algebraic Multiplicity* guarantees that once $T$ is brought to *any* upper-triangular matrix $A$, the algebraic multiplicity $m_a(\lambda, T)$ of every eigenvalue $\lambda \in \sigma(T)$ can be read off instantaneously by counting the occurrences of $\lambda$ on the main diagonal of $A$, without computing generalized eigenspace chains or performing basis-invariant multilinear expansions.

### The Characteristic Polynomial Without Determinants
With algebraic multiplicities established as intrinsic spectral invariants of $T$, the *characteristic polynomial* $\chi_T$ of a complex operator $T \in \mathcal{L}(V)$ can be defined directly and coordinate-free from the generalized eigenspace dimensions of $T$:
$$
\begin{align}
& \textbf{Definition: Characteristic Polynomial of a Complex Linear Operator} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional complex vector space and let } T \in \mathcal{L}(V). \\[2mm]
& \quad \text{Let } \lambda_1, \dots, \lambda_m \in \mathbb{C} \text{ (}m \ge 0\text{) be the distinct eigenvalues of } T\text{, with algebraic multiplicities} \\[2mm]
& \quad d_j := m_a(\lambda_j, T) = \dim G(\lambda_j, T) \ge 1 \text{ for } j \in \{1, \dots, m\}. \\[3.5mm]
& \quad \text{The \textit{characteristic polynomial} of } T \text{ is the polynomial } \chi_T \in \mathcal{P}(\mathbb{C}) \text{ defined by:} \\[3.5mm]
& \qquad \qquad \chi_T(z) := \prod_{j=1}^m (z - \lambda_j)^{d_j} = (z - \lambda_1)^{\dim G(\lambda_1, T)} \cdots (z - \lambda_m)^{\dim G(\lambda_m, T)} \\[3.5mm]
& \quad \text{(with the empty product } \chi_T(z) := 1_{\mathbb{C}} \text{ when } V = \{0_V\} \text{ and } m = 0\text{).}
\end{align}
$$

>[!danger]+ Intuition: Encoding Full Generalized-Eigenspace Dimensions in a Monic Polynomial
>Whereas the minimal polynomial $p_T$ records only the *smallest* exponent $r_j$ needed for $(T - \lambda_j I_V)^{r_j}$ to annihilate $G(\lambda_j, T)$ (its ascent), the characteristic polynomial $\chi_T$ records the *total dimension* $d_j = \dim G(\lambda_j, T)$ of each generalized eigenspace as the exponent of $(z - \lambda_j)$. Consequently, $\chi_T$ always preserves the full ambient dimension $\sum_{j=1}^m d_j = \dim V$ in its degree, while keeping the exact same zero set $\sigma(T)$ as $p_T$.

Combining *Definition: Characteristic Polynomial of a Complex Linear Operator* with *Proposition: Sum of Algebraic Multiplicities Equals Ambient Dimension* and *Theorem: Diagonal Entry Count in Upper-Triangular Matrices Equals Algebraic Multiplicity* immediately establishes the degree, monicity, spectral zero-set, and upper-triangular product formula for $\chi_T$:
$$
\begin{align}
& \textbf{Proposition: Degree, Monicity, and Spectral Zero-Set of the Characteristic Polynomial} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional complex vector space with } n := \dim V \ge 0\text{, and let } T \in \mathcal{L}(V). \\[3.5mm]
& \quad \text{Then:} \\[2mm]
& \qquad \text{1. \textit{Degree and Monicity:}} \quad \chi_T \text{ is a monic polynomial in } \mathcal{P}(\mathbb{C}) \text{ of degree } \deg \chi_T = \dim V = n. \\[2mm]
& \qquad \text{2. \textit{Spectral Zero-Set and Multiplicity:}} \quad \text{For any scalar } \lambda \in \mathbb{C}\text{, } \chi_T(\lambda) = 0_{\mathbb{C}} \text{ if and only if } \lambda \in \sigma(T)\text{;} \\[2mm]
& \qquad \quad \text{moreover, the multiplicity of } \lambda \text{ as a zero of } \chi_T \text{ equals } m_a(\lambda, T) = \dim G(\lambda, T). \\[2mm]
& \qquad \text{3. \textit{Upper-Triangular Product Representation:}} \quad \text{If } n \ge 1 \text{ and } A := \mathcal{M}\big(T, (v_1, \dots, v_n)\big) \text{ is upper triangular} \\[2mm]
& \qquad \quad \text{with respect to any basis } v_1, \dots, v_n \text{ of } V\text{, then:} \\[3.5mm]
& \qquad \qquad \chi_T(z) = \prod_{k=1}^n (z - A_{k, k}). \\[3.5mm]
& \qquad \text{4. \textit{Similarity and Invariant-Quotient Factorization:}} \quad \text{For every invertible } S \in \mathcal{L}(V)\text{, } \chi_{S T S^{-1}} = \chi_T\text{,} \\[2mm]
& \qquad \quad \text{and for every } T\text{-invariant subspace } U \subseteq V\text{, } \chi_T = \chi_{T|_U} \, \chi_{T/U}.
\end{align}
$$
(see [[Proof of Degree, Monicity, and Spectral Zero-Set of the Characteristic Polynomial]])

>[!info]+ Remark: Coordinate-Free Spectral Construction Versus Classical Matrix Formulations
>In classical treatments of finite-dimensional linear operators, $\chi_T(z)$ is introduced first in coordinates through alternating multilinear forms or cofactor expansions applied to $z I - A$, requiring separate verification that the resulting polynomial is basis-independent and that its roots coincide with the eigenvalues of $T$. Defining $\chi_T$ directly via *Definition: Characteristic Polynomial of a Complex Linear Operator* reverses that dependency: basis independence is immediate from the intrinsic definition of $G(\lambda, T)$, the zero set $\sigma(T)$ and algebraic multiplicities are transparent by inspection, and *Proposition: Degree, Monicity, and Spectral Zero-Set of the Characteristic Polynomial* derives the upper-triangular product formula $\prod_{k=1}^n (z - A_{k, k})$ cleanly from flag invariance without multilinear machinery.

---
# The Cayley–Hamilton Theorem and Minimal-Polynomial Divisibility

### Annihilation by the Characteristic Polynomial
On each generalized eigenspace $G(\lambda_j, T)$ of dimension $d_j = \dim G(\lambda_j, T)$, item 1 of *Proposition: Restriction of Shifted Operators to Generalized Eigenspaces* and *Theorem: Dimension Bound on Nilpotency Index* in [[Chapter 1 - Generalized Eigenvectors and Nilpotent Operators]] guarantee that $(T - \lambda_j I_V)^{d_j}$ annihilates $G(\lambda_j, T)$ completely. Because the factors $(T - \lambda_1 I_V)^{d_1}, \dots, (T - \lambda_m I_V)^{d_m}$ commute in $\mathcal{L}(V)$ and $V$ decomposes as $\bigoplus_{j=1}^m G(\lambda_j, T)$, evaluating $\chi_T$ at $T$ annihilates every summand $G(\lambda_j, T)$ and hence annihilates all of $V$:
$$
\begin{align}
& \textbf{Theorem: The Cayley–Hamilton Theorem} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional complex vector space and let } T \in \mathcal{L}(V). \\[3.5mm]
& \quad \text{Then the characteristic polynomial of } T \text{ annihilates } T \text{ in } \mathcal{L}(V)\text{:} \\[3.5mm]
& \qquad \qquad \chi_T(T) = 0_{\mathcal{L}(V)}.
\end{align}
$$
(see [[Proof of The Cayley-Hamilton Theorem]])

>[!danger]+ Intuition: Sequential Collapse Along Generalized Eigenspace Factors
>Think of a vector $v \in V$ split across the invariant spectral chambers as $v = v_1 + v_2 + \cdots + v_m$ with $v_j \in G(\lambda_j, T)$. Applying the operator $\chi_T(T) = \prod_{j=1}^m (T - \lambda_j I_V)^{d_j}$ passes each component $v_j$ through a sequence of commuting filters. The single factor $(T - \lambda_j I_V)^{d_j}$ acts on a nilpotent operator on the $d_j$-dimensional chamber $G(\lambda_j, T)$, which guarantees extinction after at most $d_j$ steps; because all factors commute, $(T - \lambda_j I_V)^{d_j}$ can be moved to the rightmost position for each $j$, extinguishing every component $v_j$ independently.

Because *Theorem: The Cayley–Hamilton Theorem* identifies $\chi_T$ as an explicit monic annihilating polynomial of $T$, *Theorem: Divisibility Characterization of Annihilating Polynomials* and *Theorem: Identification of Eigenvalues with Zeros of the Minimal Polynomial* in [[Chapter 2 - The Minimal Polynomial]] immediately lock the minimal polynomial $p_T$ inside $\chi_T$ as a divisor sharing the exact same spectral zero-set:
$$
\begin{align}
& \textbf{Corollary: Minimal Polynomial Divides Characteristic Polynomial and Shares Identical Zeros} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional nonzero complex vector space with } n := \dim V \ge 1\text{, and let } T \in \mathcal{L}(V). \\[2mm]
& \quad \text{Let } \lambda_1, \dots, \lambda_m \in \mathbb{C} \text{ (}m \ge 1\text{) be the distinct eigenvalues of } T \text{ with } d_j := m_a(\lambda_j, T) = \dim G(\lambda_j, T). \\[3.5mm]
& \quad \text{Then:} \\[2mm]
& \qquad \text{1. \textit{Divisibility and Degree Bound:}} \quad \text{The minimal polynomial } p_T \text{ divides } \chi_T \text{ in } \mathcal{P}(\mathbb{C})\text{;} \\[2mm]
& \qquad \quad \text{in particular, } \deg p_T \le \deg \chi_T = \dim V. \\[2mm]
& \qquad \text{2. \textit{Identical Spectral Zero-Set and Exponent Ordering:}} \quad p_T \text{ and } \chi_T \text{ have the exact same zeros in } \mathbb{C} \\[2mm]
& \qquad \quad \text{(namely } \sigma(T)\text{), factoring uniquely as:} \\[3.5mm]
& \qquad \qquad p_T(z) = \prod_{j=1}^m (z - \lambda_j)^{r_j}, \qquad \chi_T(z) = \prod_{j=1}^m (z - \lambda_j)^{d_j}, \\[3.5mm]
& \qquad \quad \text{where, for each } j \in \{1, \dots, m\}\text{, } r_j \text{ is the index of nilpotency (ascent) of } (T - \lambda_j I_V)|_{G(\lambda_j, T)} \\[2mm]
& \qquad \quad \text{and satisfies } 1 \le r_j \le d_j = \dim G(\lambda_j, T).
\end{align}
$$
(see [[Proof of Minimal Polynomial Divides Characteristic Polynomial and Shares Identical Zeros]])

>[!info]+ Remark: Spectral Gap Between $\deg p_T$ and $\dim V$ and Extension to Real Operators
>By *Corollary: Minimal Polynomial Divides Characteristic Polynomial and Shares Identical Zeros*, equality $p_T = \chi_T$ holds if and only if $r_j = d_j$ for every eigenvalue $\lambda_j \in \sigma(T)$—that is, if and only if the nilpotent restriction $(T - \lambda_j I_V)|_{G(\lambda_j, T)}$ achieves its maximal possible index of nilpotency $\dim G(\lambda_j, T)$, which occurs precisely when $m_g(\lambda_j, T) = 1$ for every $j$. At the opposite extreme, $T$ is diagonalizable precisely when $r_j = 1$ for every $j$. Furthermore, for any operator $T \in \mathcal{L}(V)$ on a finite-dimensional *real* vector space $V$, its complexification $T_{\mathbb{C}} \in \mathcal{L}(V_{\mathbb{C}})$ satisfies $\chi_{T_{\mathbb{C}}} \in \mathcal{P}(\mathbb{R})$ (by conjugate-pair symmetry of nonreal eigenvalues in *Proposition: Eigenvalue Correspondence under Complexification and Conjugate Symmetry* in [[Chapter 1 - Invariant Subspaces]]) and $\chi_{T_{\mathbb{C}}}(T) = 0_{\mathcal{L}(V)}$, extending the Cayley–Hamilton identity seamlessly to real vector spaces.

>[!question]+ Application: Exact Power Reduction and Polynomial Inversion of Operators
>When evaluating high operator powers $T^k$ ($k \ge n$) or solving linear operator equations $Tv = b$ for an invertible $T \in \mathcal{L}(V)$, *Theorem: The Cayley–Hamilton Theorem* and *Corollary: Minimal Polynomial Divides Characteristic Polynomial and Shares Identical Zeros* eliminate repeated matrix multiplications and elimination procedures. Dividing $z^k$ by $\chi_T(z)$ (or by the lower-degree $p_T(z)$) via *Theorem: Division Algorithm for Polynomials* in [[Chapter 1 - Polynomials and Factorization]] expresses $T^k$ as a polynomial in $T$ of degree strictly less than $\dim V$ (or $\deg p_T$). Similarly, whenever $0_{\mathbb{C}} \notin \sigma(T)$, isolating the nonzero constant term $c_0 \neq 0_{\mathbb{C}}$ in $\chi_T(T) = 0_{\mathcal{L}(V)}$ or $p_T(T) = 0_{\mathcal{L}(V)}$ yields $T^{-1}$ explicitly as a polynomial in $T$ (matching *Proposition: Invertibility and Polynomial Inverse Formula via the Minimal Polynomial* in [[Chapter 2 - The Minimal Polynomial]]).

---
# Block Upper-Triangular Form, Jordan–Chevalley Splitting, and Primary Decomposition

### Block Upper-Triangular Diagonalization
In [[Chapter 3 - Upper-Triangular Matrices]], *Theorem: Complex Upper- and Lower-Triangularizability* guaranteed a single global upper-triangular matrix for any complex operator $T \in \mathcal{L}(V)$, potentially coupling distinct eigenvalues in the strictly upper-triangular entries above the diagonal. Eliminating that cross-eigenvalue coupling requires partitioning a square matrix into independent square submatrices along the main diagonal:
$$
\begin{align}
& \textbf{Definition: Block Diagonal Matrix} \\[5mm]
& \quad \text{Let } n \ge 1 \text{ and } m \ge 1 \text{ be positive integers, and let } d_1, \dots, d_m \ge 1 \text{ be positive integers} \\[2mm]
& \quad \text{satisfying } d_1 + d_2 + \cdots + d_m = n. \text{ A square matrix } A \in \mathbb{F}^{n, n} \text{ is called a \textit{block diagonal matrix}} \\[2mm]
& \quad \text{with square diagonal blocks } A_1 \in \mathbb{F}^{d_1, d_1}, \dots, A_m \in \mathbb{F}^{d_m, d_m} \text{ if } A \text{ has the partitioned form:} \\[3.5mm]
& \qquad \qquad A = \begin{pmatrix} A_1 & & 0 \\ & \ddots & \\ 0 & & A_m \end{pmatrix}, \\[3.5mm]
& \quad \text{where each } A_j \text{ occupies rows and columns } s_{j-1} + 1, \dots, s_j \text{ (with } s_0 := 0 \text{ and } s_j := d_1 + \cdots + d_j\text{)} \\[2mm]
& \quad \text{along the main diagonal, and all entries of } A \text{ outside the blocks } A_1, \dots, A_m \text{ equal } 0_{\mathbb{F}} \\[2mm]
& \quad \text{(in the boundary case } n = 0\text{, the empty } 0\text{-by-}0 \text{ matrix is vacuously block diagonal).}
\end{align}
$$

Combining *Theorem: Generalized Eigenspace Decomposition on Complex Vector Spaces* with *Theorem: Strictly Upper-Triangular Matrix Representation of a Nilpotent Operator* from [[Chapter 1 - Generalized Eigenvectors and Nilpotent Operators]] reduces $\mathcal{M}(T)$ simultaneously to a *block diagonal* matrix whose diagonal blocks are upper triangular with constant diagonals:
$$
\begin{align}
& \textbf{Theorem: Block Upper-Triangular Diagonalization via Generalized Eigenspaces} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional nonzero complex vector space and let } T \in \mathcal{L}(V). \\[2mm]
& \quad \text{Let } \lambda_1, \dots, \lambda_m \in \mathbb{C} \text{ (}m \ge 1\text{) be the distinct eigenvalues of } T \text{ with } d_j := \dim G(\lambda_j, T) \ge 1. \\[3.5mm]
& \quad \text{Then:} \\[2mm]
& \qquad \text{1. For each } j \in \{1, \dots, m\}\text{, there exists a basis } \mathcal{B}_j = (v_{j, 1}, \dots, v_{j, d_j}) \text{ of } G(\lambda_j, T) \text{ such that} \\[2mm]
& \qquad \quad A_j := \mathcal{M}\big(T|_{G(\lambda_j, T)}, \mathcal{B}_j\big) \text{ is an upper-triangular } d_j \times d_j \text{ matrix with every diagonal entry equal to } \lambda_j\text{:} \\[3.5mm]
& \qquad \qquad A_j = \begin{pmatrix} \lambda_j & & * \\ & \ddots & \\ 0_{\mathbb{C}} & & \lambda_j \end{pmatrix}. \\[3.5mm]
& \qquad \text{2. Concatenating these bases into } \mathcal{B} := (\mathcal{B}_1, \mathcal{B}_2, \dots, \mathcal{B}_m) \text{ produces a basis of } V \text{ with respect to which} \\[2mm]
& \qquad \quad \mathcal{M}(T, \mathcal{B}) \text{ is block diagonal with the upper-triangular blocks } A_1, \dots, A_m \text{ along its block diagonal:} \\[3.5mm]
& \qquad \qquad \mathcal{M}(T, \mathcal{B}) = \begin{pmatrix} A_1 & & 0 \\ & \ddots & \\ 0 & & A_m \end{pmatrix}.
\end{align}
$$
(see [[Proof of Block Upper-Triangular Diagonalization via Generalized Eigenspaces]])

```easy-tikz
title $\text{Generalized Eigenspace Splitting } V = \bigoplus_{j=1}^m G(\lambda_j, T) \text{ and Block Upper-Triangular Matrix}$
xlabel $x_1$
ylabel $x_2$
show x from -0.5 to 12.5 and y from -0.6 to 6.6
axes on the edges
equal scale
size 12 x 8
draw a segment from (0.6, 5.1) to (4.7, 5.1) in teal, very thick
draw a segment from (0.6, 3.3) to (4.7, 3.3) in orange, very thick
draw a segment from (0.6, 1.5) to (4.7, 1.5) in green, very thick
mark (0.6, 5.1), in teal, large
mark (0.6, 3.3), in orange, large
mark (0.6, 1.5), in green, large
write "$G(\\lambda_1, T) \\; (\\dim = d_1)$" at (2.65, 5.35) in teal, above
write "$G(\\lambda_2, T) \\; (\\dim = d_2)$" at (2.65, 3.55) in orange, above
write "$G(\\lambda_m, T) \\; (\\dim = d_m)$" at (2.65, 1.75) in green, above
write "$\\vdots$" at (2.65, 2.55) in black, above
write "$\\oplus$" at (2.65, 4.15) in black, above
draw an arrow from (4.9, 5.1) to (6.2, 5.1) in teal, dashed
draw an arrow from (4.9, 3.3) to (7.9, 3.3) in orange, dashed
draw an arrow from (4.9, 1.5) to (9.8, 1.5) in green, dashed
draw a segment from (6.3, 0.8) to (6.3, 5.9) in black, very thick
draw a segment from (6.3, 5.9) to (6.65, 5.9) in black, very thick
draw a segment from (6.3, 0.8) to (6.65, 0.8) in black, very thick
draw a segment from (11.8, 0.8) to (11.8, 5.9) in black, very thick
draw a segment from (11.45, 5.9) to (11.8, 5.9) in black, very thick
draw a segment from (11.45, 0.8) to (11.8, 0.8) in black, very thick
draw a segment from (6.7, 5.6) to (8.1, 5.6) in teal, very thick
draw a segment from (8.1, 5.6) to (8.1, 4.2) in teal, very thick
draw a segment from (6.7, 4.2) to (8.1, 4.2) in teal, very thick
draw a segment from (6.7, 5.6) to (6.7, 4.2) in teal, very thick
draw a segment from (6.7, 5.6) to (8.1, 4.2) in teal, dashed
draw a segment from (8.2, 4.1) to (9.7, 4.1) in orange, very thick
draw a segment from (9.7, 4.1) to (9.7, 2.6) in orange, very thick
draw a segment from (8.2, 2.6) to (9.7, 2.6) in orange, very thick
draw a segment from (8.2, 4.1) to (8.2, 2.6) in orange, very thick
draw a segment from (8.2, 4.1) to (9.7, 2.6) in orange, dashed
draw a segment from (10.1, 2.2) to (11.4, 2.2) in green, very thick
draw a segment from (11.4, 2.2) to (11.4, 0.9) in green, very thick
draw a segment from (10.1, 0.9) to (11.4, 0.9) in green, very thick
draw a segment from (10.1, 2.2) to (10.1, 0.9) in green, very thick
draw a segment from (10.1, 2.2) to (11.4, 0.9) in green, dashed
write "$A_1$" at (7.55, 4.95) in teal, above
write "$\\mathbf{0}$" at (7.05, 4.25) in teal, above
write "$A_2$" at (9.15, 3.45) in orange, above
write "$\\mathbf{0}$" at (8.55, 2.65) in orange, above
write "$A_m$" at (10.95, 1.55) in green, above
write "$\\mathbf{0}$" at (10.4, 0.95) in green, above
write "$\\mathbf{0}$" at (10.3, 4.7) in red, above
write "$\\mathbf{0}$" at (7.4, 2.2) in red, above
write "$\\mathcal{M}(T, \\mathcal{B})$" at (9.05, 6.05) in black, above
```

### Jordan–Chevalley Additive Decomposition
In *Theorem: Block Upper-Triangular Diagonalization via Generalized Eigenspaces*, each diagonal block $A_j$ decomposes naturally into $\lambda_j I_{d_j} + N_j$, where $\lambda_j I_{d_j}$ is purely diagonal and $N_j$ is strictly upper triangular (nilpotent). Lifting this blockwise splitting back to coordinate-free operator space isolates the *Jordan–Chevalley decomposition* of $T$ into commuting diagonalizable and nilpotent components:
$$
\begin{align}
& \textbf{Definition: Jordan–Chevalley (Semisimple–Nilpotent) Decomposition of an Operator} \\[5mm]
& \quad \text{Let } V \text{ be a vector space over } \mathbb{F} \text{ and let } T \in \mathcal{L}(V). \\[3.5mm]
& \quad \text{A \textit{Jordan–Chevalley decomposition} (or \textit{semisimple–nilpotent additive decomposition}) of } T \\[2mm]
& \quad \text{is a pair } (D, N) \text{ of operators in } \mathcal{L}(V) \text{ satisfying all four conditions:} \\[3.5mm]
& \qquad \text{1. } T = D + N; \\[2mm]
& \qquad \text{2. } D \text{ is diagonalizable in } \mathcal{L}(V)\text{;} \\[2mm]
& \qquad \text{3. } N \text{ is nilpotent in } \mathcal{L}(V)\text{;} \\[2mm]
& \qquad \text{4. } DN = ND \quad \text{(} D \text{ and } N \text{ commute).}
\end{align}
$$

>[!danger]+ Intuition: Separating Persistent Modal Scaling from Transient Shear Coupling
>Every complex operator $T$ combines two qualitatively distinct dynamical behaviors: pure exponential scaling along independent eigenmodes and polynomial-secular shear coupling within defective clusters. The Jordan–Chevalley decomposition $T = D + N$ isolates the diagonalizable core $D$—which acts by exact scalar multiplication $\lambda_j I$ on each generalized eigenspace $G(\lambda_j, T)$—from the commuting nilpotent defect $N = T - D$. Because $D$ and $N$ commute, analytic functions of $T$ such as powers $T^k$ or operator exponentials $e^{tT}$ factor cleanly across $D$ and $N$, with the nilpotent part contributing only finite-order polynomial corrections.

Over $\mathbb{C}$, not only does every operator on a finite-dimensional space admit a Jordan–Chevalley decomposition, but the commuting pair $(D, N)$ is completely unique and arises directly as polynomials in $T$ with zero constant term:
$$
\begin{align}
& \textbf{Theorem: Jordan–Chevalley Additive Decomposition} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional complex vector space and let } T \in \mathcal{L}(V). \\[3.5mm]
& \quad \text{Then:} \\[2mm]
& \qquad \text{1. \textit{Existence:}} \quad \text{There exist a diagonalizable operator } D \in \mathcal{L}(V) \text{ and a nilpotent operator } N \in \mathcal{L}(V) \\[2mm]
& \qquad \quad \text{such that } T = D + N \text{ and } DN = ND. \text{ Specifically, relative to } V = \bigoplus_{j=1}^m G(\lambda_j, T)\text{,} \\[2mm]
& \qquad \quad D \text{ and } N \text{ are given on each summand } G(\lambda_j, T) \text{ by:} \\[3.5mm]
& \qquad \qquad D|_{G(\lambda_j, T)} = \lambda_j I_{G(\lambda_j, T)}, \qquad N|_{G(\lambda_j, T)} = (T - \lambda_j I_V)|_{G(\lambda_j, T)}. \\[3.5mm]
& \qquad \text{2. \textit{Uniqueness:}} \quad \text{If } T = D' + N' \text{ for any diagonalizable } D' \in \mathcal{L}(V) \text{ and nilpotent } N' \in \mathcal{L}(V) \\[2mm]
& \qquad \quad \text{satisfying } D' N' = N' D'\text{, then } D' = D \text{ and } N' = N. \\[2mm]
& \qquad \text{3. \textit{Polynomial Realization and Spectral Preservation:}} \quad \text{There exist polynomials } q_D, q_N \in \mathcal{P}(\mathbb{C}) \\[2mm]
& \qquad \quad \text{with } q_D(0_{\mathbb{C}}) = q_N(0_{\mathbb{C}}) = 0_{\mathbb{C}} \text{ such that } D = q_D(T) \text{ and } N = q_N(T). \text{ Consequently, every } T\text{-invariant} \\[2mm]
& \qquad \quad \text{subspace of } V \text{ is both } D\text{-invariant and } N\text{-invariant, every operator } S \in \mathcal{L}(V) \text{ commuting with } T \\[2mm]
& \qquad \quad \text{commutes with both } D \text{ and } N\text{, } \sigma(D) = \sigma(T)\text{, and } E(\lambda, D) = G(\lambda, T) \text{ for every } \lambda \in \mathbb{C}.
\end{align}
$$
(see [[Proof of Jordan-Chevalley Additive Decomposition]])

```easy-tikz
title $\text{Jordan–Chevalley Splitting } T = D + N \text{ on } G(\lambda, T)$
xlabel $x_1$
ylabel $x_2$
show x from -0.8 to 11.2 and y from -0.6 to 6.6
axes in the middle
equal scale
size 12 x 8
draw a line from (-0.6, 0.0) to (10.8, 0.0) in teal, dashed
draw an arrow from (0.0, 0.0) to (4.2, 1.8) in orange, very thick
draw an arrow from (0.0, 0.0) to (6.3, 2.7) in teal, very thick
draw an arrow from (6.3, 2.7) to (6.3, 5.1) in green, very thick
draw an arrow from (0.0, 0.0) to (6.3, 5.1) in red, very thick
draw an arrow from (6.3, 5.1) to (8.2, 5.1) in purple, dashed
draw an arrow from (8.2, 5.1) to (9.8, 5.1) in purple, dashed
mark (4.2, 1.8), in orange, large
mark (6.3, 2.7), in teal, large
mark (6.3, 5.1), in red, large
mark (8.2, 5.1), in purple, large
mark (9.8, 5.1), in purple, large
write "$v \\in G(\\lambda, T)$" at (3.6, 1.95) in orange, above
write "$Dv = \\lambda v$" at (6.5, 2.55) in teal, below
write "$Nv \\in G(\\lambda, T)$" at (6.55, 3.9) in green, right
write "$Tv = Dv + Nv$" at (3.1, 3.05) in red, above
write "$N^2 v$" at (7.3, 5.3) in purple, above
write "$\\cdots \\to 0_V$" at (9.9, 5.3) in purple, above
write "$E(\\lambda, D) = G(\\lambda, T)$" at (8.7, 0.25) in teal, above
```

>[!warning]+ Warning: Commutativity Is Essential for Uniqueness of the Additive Splitting
>Without the commutativity condition $DN = ND$ in *Definition: Jordan–Chevalley (Semisimple–Nilpotent) Decomposition of an Operator*, the decomposition $T = D + N$ fails to be unique. Consider $T \in \mathcal{L}(\mathbb{C}^{2, 1})$ represented in the standard basis by:
>$$
>\begin{gather}
>T := \begin{pmatrix} 2 & 1 \\ 0 & 2 \end{pmatrix} = D + N, \qquad D := \begin{pmatrix} 2 & 0 \\ 0 & 2 \end{pmatrix}, \qquad N := \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}. \tag{2}
>\end{gather}
>$$
>The canonical Jordan–Chevalley splitting in step 2 satisfies $DN = ND$. Yet defining the alternative pair:
>$$
>\begin{gather}
>D' := \begin{pmatrix} 1 & 0 \\ 1 & 3 \end{pmatrix}, \qquad N' := \begin{pmatrix} 1 & 1 \\ -1 & -1 \end{pmatrix}, \tag{3}
>\end{gather}
>$$
>still satisfies $D' + N' = T$, where $D'$ is diagonalizable (being lower triangular with distinct eigenvalues $1$ and $3$ by *Corollary: Distinct-Eigenvalue Sufficiency for Diagonalizability* in [[Chapter 4 - Diagonalizable Operators]]) and $N'$ is nilpotent ($(N')^2 = 0_{\mathcal{L}(\mathbb{C}^{2, 1})}$). However, in step 3:
>$$
>D' N' = \begin{pmatrix} 1 & 1 \\ -2 & -2 \end{pmatrix} \neq \begin{pmatrix} 2 & 3 \\ -2 & -3 \end{pmatrix} = N' D',
>$$
>demonstrating that dropping $DN = ND$ admits infinitely many spurious non-canonical splittings.

>[!question]+ Application: Exponential Propagators via Commuting Semisimple and Nilpotent Factors
>In continuous-time linear systems $\dot{x}(t) = T x(t)$ governed by an operator $T \in \mathcal{L}(\mathbb{C}^{n, 1})$, the Jordan–Chevalley splitting $T = D + N$ with $DN = ND$ factorizes the propagator exactly as $e^{tT} = e^{tD} e^{tN}$. Because $D$ is diagonalizable with spectral projections $P_j$ onto $G(\lambda_j, T)$, $e^{tD} = \sum_{j=1}^m e^{\lambda_j t} P_j$, while nilpotency $N^r = 0$ truncates the exponential series $e^{tN} = \sum_{k=0}^{r-1} \frac{t^k}{k!} N^k$ to a finite polynomial in $t$, separating exponential decay or oscillation directly from polynomial-secular factors.

### Primary Decomposition Over Arbitrary Scalar Fields
Both *Theorem: Generalized Eigenspace Decomposition on Complex Vector Spaces* and *Theorem: Jordan–Chevalley Additive Decomposition* specialize a deeper algebraic principle that holds over *any* scalar field $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$—even on infinite-dimensional spaces whenever $T$ is annihilated by a polynomial. Whenever an annihilating polynomial $p(z)$ factors into pairwise coprime nonconstant polynomials $q_1, \dots, q_k$, Bézout's identity (*Theorem: Bézout's Identity for Coprime Complex Polynomials* and its real counterpart in [[Chapter 1 - Polynomials and Factorization]]) splits $V$ canonically into the $T$-invariant primary subspaces $\operatorname{null} q_j(T)$, with each projection realized as an explicit polynomial in $T$:
$$
\begin{align}
& \textbf{Theorem: Primary Decomposition via Coprime Polynomial Factorization} \\[5mm]
& \quad \text{Let } V \text{ be a vector space over } \mathbb{F}\text{, let } T \in \mathcal{L}(V)\text{, and suppose } p \in \mathcal{P}(\mathbb{F}) \text{ is a nonconstant} \\[2mm]
& \quad \text{annihilating polynomial of } T \text{ (so } p(T) = 0_{\mathcal{L}(V)}\text{) factoring as } p = q_1 q_2 \cdots q_k \text{ (} k \ge 1\text{),} \\[2mm]
& \quad \text{where } q_1, \dots, q_k \in \mathcal{P}(\mathbb{F}) \text{ are pairwise coprime nonconstant polynomials} \\[2mm]
& \quad \text{(meaning } q_i \text{ and } q_j \text{ share no common nonconstant polynomial divisor whenever } i \neq j\text{).} \\[3.5mm]
& \quad \text{Then:} \\[2mm]
& \qquad \text{1. \textit{Direct-Sum Decomposition:}} \quad \text{Setting } W_j := \operatorname{null} q_j(T) \text{ for } j \in \{1, \dots, k\}\text{,} \\[3.5mm]
& \qquad \qquad V = W_1 \oplus W_2 \oplus \cdots \oplus W_k = \operatorname{null} q_1(T) \oplus \operatorname{null} q_2(T) \oplus \cdots \oplus \operatorname{null} q_k(T). \\[3.5mm]
& \qquad \text{2. \textit{Invariance and Minimal-Polynomial Alignment:}} \quad \text{Each } W_j \text{ is a } T\text{-invariant subspace of } V. \\[2mm]
& \qquad \quad \text{Moreover, if } V \text{ is finite-dimensional nonzero and } p = p_T \text{ is the minimal polynomial of } T\text{,} \\[2mm]
& \qquad \quad \text{then every } W_j \text{ is nonzero and } p_{T|_{W_j}} = q_j \text{ whenever } q_1, \dots, q_k \text{ are monic.} \\[2mm]
& \qquad \text{3. \textit{Polynomial Spectral Projections:}} \quad \text{Let } P_j \in \mathcal{L}(V) \text{ denote the projection onto } W_j \text{ along } \bigoplus_{i \neq j} W_i. \\[2mm]
& \qquad \quad \text{Then } P_1 + P_2 + \cdots + P_k = I_V\text{, } P_j^2 = P_j\text{, } P_i P_j = 0_{\mathcal{L}(V)} \text{ for } i \neq j\text{, and each } P_j \text{ is a polynomial in } T\text{:} \\[2mm]
& \qquad \quad \text{specifically, writing } \widehat{q}_j := \prod_{i \neq j} q_i \text{ and choosing } u_j \in \mathcal{P}(\mathbb{F}) \text{ via Bézout's identity with} \\[2mm]
& \qquad \quad u_j \widehat{q}_j \equiv 1_{\mathbb{F}} \pmod{q_j}\text{, one has } P_j = (u_j \widehat{q}_j)(T).
\end{align}
$$
(see [[Proof of Primary Decomposition via Coprime Polynomial Factorization]])

>[!info]+ Remark: Unifying Complex Generalized Eigenspaces and Real Irreducible Modes
>Applying *Theorem: Primary Decomposition via Coprime Polynomial Factorization* to $p_T(z) = \prod_{j=1}^m (z - \lambda_j)^{r_j}$ over $\mathbb{C}$ recovers *Theorem: Generalized Eigenspace Decomposition on Complex Vector Spaces* directly, since $\operatorname{null}(T - \lambda_j I_V)^{r_j} = G(\lambda_j, T)$ by item 5 of *Proposition: Invariance, Stabilization, and Maximal-Exponent Characterization of Generalized Eigenspaces* in [[Chapter 1 - Generalized Eigenvectors and Nilpotent Operators]]. Over $\mathbb{R}$, factoring $p_T$ via *Theorem: Unique Irreducible Factorization of Polynomials over $\mathbb{R}$* in [[Chapter 1 - Polynomials and Factorization]] into powers of linear factors $(z - \lambda_j)^{r_j}$ and powers of monic irreducible quadratics $(z^2 + b_\ell z + c_\ell)^{s_\ell}$ ($b_\ell^2 - 4c_\ell < 0$) yields an exact real direct-sum decomposition into generalized eigenspaces and invariant oscillatory subspaces $\operatorname{null}(T^2 + b_\ell T + c_\ell I_V)^{s_\ell}$, resolving the rotation failure highlighted earlier.

---
# Worked Examples Across Science and Engineering

>[!example]- Example: Four-Compartment Pharmacokinetic Disposition Model (Biomedical Engineering)
>In a four-compartment physiological pharmacokinetic model on $\mathbb{C}^{4, 1}$, drug mass $x(t) = (x_1, x_2, x_3, x_4)^{\mathrm{t}}$ moves between arterial plasma ($x_1$), a rapidly perfused organ ($x_2$), peripheral tissue ($x_3$), and a deep depot ($x_4$) according to $\dot{x} = T x$, where $T \in \mathcal{L}(\mathbb{C}^{4, 1})$ has standard-basis matrix:
>$$
>\begin{gather}
>A := \begin{pmatrix} -3 & 1 & 0 & 0 \\ 1 & -3 & 0 & 0 \\ 0 & 1 & -2 & 0 \\ 0 & 0 & 1 & -2 \end{pmatrix}. \tag{4}
>\end{gather}
>$$
>Upper-triangularize $T$ without computing multilinear expansions to identify $\sigma(T)$ and algebraic multiplicities via *Theorem: Diagonal Entry Count in Upper-Triangular Matrices Equals Algebraic Multiplicity*, construct an explicit basis of generalized eigenvectors (*Corollary: Existence of a Basis of Generalized Eigenvectors over $\mathbb{C}$*), verify *Theorem: Generalized Eigenspace Decomposition on Complex Vector Spaces* and *Proposition: Sum of Algebraic Multiplicities Equals Ambient Dimension*, and write the block upper-triangular representation guaranteed by *Theorem: Block Upper-Triangular Diagonalization via Generalized Eigenspaces*.
>
>**Step 1 (Upper-Triangularize $A$ via Elementary Symmetry Coordinates):**
>Denote the standard basis of $\mathbb{C}^{4, 1}$ by $e_1, e_2, e_3, e_4$. Observing the symmetric $2 \times 2$ upper-left coupling in step 4, evaluate $A$ on the ordered basis $\mathcal{U} := (u_1, u_2, u_3, u_4) := (e_4, e_3, e_1 + e_2, e_1 - e_2)$:
>$$
>\begin{align}
>A u_1 &= A e_4 = -2 e_4 = -2 u_1, \\[2mm]
>A u_2 &= A e_3 = -2 e_3 + e_4 = u_1 - 2 u_2, \\[2mm]
>A u_3 &= A(e_1 + e_2) = (-2, -2, 1, 0)^{\mathrm{t}} = u_2 - 2 u_3, \\[2mm]
>A u_4 &= A(e_1 - e_2) = (-4, 4, -1, 0)^{\mathrm{t}} = -u_2 - 4 u_4. \tag{5}
>\end{align}
>$$
>Recording the coordinate columns of step 5 produces the upper-triangular matrix:
>$$
>\begin{gather}
>\mathcal{M}(T, \mathcal{U}) = \begin{pmatrix} -2 & 1 & 0 & 0 \\ 0 & -2 & 1 & 0 \\ 0 & 0 & -2 & -1 \\ 0 & 0 & 0 & -4 \end{pmatrix}. \tag{6}
>\end{gather}
>$$
>By *Theorem: Determination of Eigenvalues from an Upper-Triangular Matrix* ([[Chapter 3 - Upper-Triangular Matrices]]), $\sigma(T) = \{-2, -4\}$. By *Theorem: Diagonal Entry Count in Upper-Triangular Matrices Equals Algebraic Multiplicity*, counting the main diagonal entries of step 6 immediately gives $m_a(-2, T) = \dim G(-2, T) = 3$ and $m_a(-4, T) = \dim G(-4, T) = 1$, satisfying $m_a(-2, T) + m_a(-4, T) = 3 + 1 = 4 = \dim \mathbb{C}^{4, 1}$ (*Proposition: Sum of Algebraic Multiplicities Equals Ambient Dimension*).
>
>**Step 2 (Compute $G(-2, T)$ and $G(-4, T)$ Explicitly):**
>From step 5, $(A + 2I)u_1 = 0$, $(A + 2I)u_2 = u_1$, and $(A + 2I)u_3 = u_2$, so $(A + 2I)^3$ annihilates $u_1, u_2, u_3$. Because $\dim \operatorname{span}(u_1, u_2, u_3) = 3 = \dim G(-2, T)$ and $\operatorname{span}(u_1, u_2, u_3) \subseteq G(-2, T)$, *Corollary: Subspace of Full Dimension Equals the Ambient Space* ([[Chapter 3 - Dimension]]) gives $G(-2, T) = \operatorname{span}(u_1, u_2, u_3)$. Meanwhile, solving $(A + 4I)x = 0$ from step 4 yields $x_1 + x_2 = 0$ and $x_2 + 2x_3 = 0$ and $x_3 + 2x_4 = 0$. Setting $x_4 = 1$ gives $v_4 := (-4, 4, -2, 1)^{\mathrm{t}}$, so $G(-4, T) = E(-4, T) = \operatorname{span}(v_4)$ (and $m_g(-2, T) = 1 < 3$, $m_g(-4, T) = 1$).
>
>**Step 3 (Verify the Generalized Eigenspace Basis and Block Diagonal Form):**
>With $\mathcal{B} := (u_1, u_2, u_3, v_4)$, step 5 and $T v_4 = -4 v_4$ show that $\mathcal{B}$ is a basis of generalized eigenvectors of $T$ (*Corollary: Existence of a Basis of Generalized Eigenvectors over $\mathbb{C}$*) realizing $\mathbb{C}^{4, 1} = G(-2, T) \oplus G(-4, T)$ (*Theorem: Generalized Eigenspace Decomposition on Complex Vector Spaces*) and producing the decoupled block upper-triangular matrix (*Theorem: Block Upper-Triangular Diagonalization via Generalized Eigenspaces*):
>$$
>\begin{gather}
>\mathcal{M}(T, \mathcal{B}) = \begin{pmatrix} -2 & 1 & 0 & 0 \\ 0 & -2 & 1 & 0 \\ 0 & 0 & -2 & 0 \\ 0 & 0 & 0 & -4 \end{pmatrix}. \tag{7}
>\end{gather}
>$$
>Notice that the off-diagonal coupling $-1$ in step 6 between the $-2$ and $-4$ modes has vanished completely in step 7, isolating the third-order peripheral cascade $G(-2, T)$ from the fast central clearance mode $G(-4, T)$.

>[!example]- Example: Non-Hermitian Three-Site Hatano–Nelson Tight-Binding Hamiltonian and Cayley–Hamilton Power Reduction (Condensed Matter Physics)
>A three-site non-Hermitian Hatano–Nelson tight-binding lattice on $\mathbb{C}^{3, 1}$ with asymmetric nearest-neighbor hoppings $t_R = 2$, $t_L = -1$ and site potentials $(3, -1, 3)$ evolves under the discrete propagator generated by the Hamiltonian $H \in \mathcal{L}(\mathbb{C}^{3, 1})$:
>$$
>\begin{gather}
>H := \begin{pmatrix} 3 & 2 & 0 \\ -1 & -1 & 2 \\ 0 & -1 & 3 \end{pmatrix}. \tag{8}
>\end{gather}
>$$
>Determine $\sigma(H)$, $\chi_H(z)$, and $p_H(z)$ via Krylov stabilization without multilinear expansions, verify *Theorem: The Cayley–Hamilton Theorem* and *Corollary: Minimal Polynomial Divides Characteristic Polynomial and Shares Identical Zeros*, and reduce the fifth-order lattice propagator $H^5$ to a quadratic polynomial in $H$.
>
>**Step 1 (Compute the Minimal Polynomial via Krylov Stabilization):**
>Starting from $e_1 = (1, 0, 0)^{\mathrm{t}}$, repeated multiplication by $H$ in step 8 gives:
>$$
>\begin{gather}
>H e_1 = \begin{pmatrix} 3 \\ -1 \\ 0 \end{pmatrix}, \qquad H^2 e_1 = \begin{pmatrix} 7 \\ -2 \\ 1 \end{pmatrix}, \qquad H^3 e_1 = \begin{pmatrix} 17 \\ -3 \\ 5 \end{pmatrix}. \tag{9}
>\end{gather}
>$$
>From step 9, the matrix with columns $(e_1, H e_1, H^2 e_1)$ is lower triangular with nonzero diagonal entries $(1, -1, 1)$, so $(e_1, H e_1, H^2 e_1)$ is linearly independent and forms a basis of $\mathbb{C}^{3, 1}$ (*Theorem: Linearly Independent List of Full Dimension Is a Basis* in [[Chapter 3 - Dimension]]). Expressing $H^3 e_1$ in this basis by matching the third, second, and first rows sequentially yields:
>$$
>H^3 e_1 = 5 H^2 e_1 - 7 H e_1 + 3 e_1 \implies (H^3 - 5H^2 + 7H - 3I_{\mathbb{C}^{3, 1}}) e_1 = 0_{\mathbb{C}^{3, 1}}.
>$$
>By *Proposition: Krylov Subspace Stabilization and Minimal Polynomial Computation* ([[Chapter 2 - The Minimal Polynomial]]), the minimal polynomial of $H$ is:
>$$
>\begin{gather}
>p_H(z) = z^3 - 5z^2 + 7z - 3 = (z - 1)^2 (z - 3). \tag{10}
>\end{gather}
>$$
>
>**Step 2 (Identify $\sigma(H)$, $\chi_H$, and Verify Cayley–Hamilton):**
>By *Theorem: Identification of Eigenvalues with Zeros of the Minimal Polynomial* ([[Chapter 2 - The Minimal Polynomial]]), step 10 implies $\sigma(H) = \{1, 3\}$. Because $\deg p_H = 3 = \dim \mathbb{C}^{3, 1}$ and $p_H$ divides $\chi_H$ with $\deg \chi_H = 3$ (*Proposition: Degree, Monicity, and Spectral Zero-Set of the Characteristic Polynomial* and *Corollary: Minimal Polynomial Divides Characteristic Polynomial and Shares Identical Zeros*), both polynomials are monic of degree $3$, forcing $\chi_H(z) = p_H(z) = (z - 1)^2(z - 3)$ with $m_a(1, H) = 2$ and $m_a(3, H) = 1$. Evaluating $\chi_H(H)$ directly using $H^2 = \begin{pmatrix} 7 & 4 & 4 \\ -2 & -3 & 4 \\ 1 & -2 & 7 \end{pmatrix}$ confirms *Theorem: The Cayley–Hamilton Theorem*:
>$$
>\chi_H(H) = (H - I)^2(H - 3I) = \begin{pmatrix} 2 & 0 & 4 \\ 0 & 0 & 0 \\ 1 & 0 & 2 \end{pmatrix}\begin{pmatrix} 0 & 2 & 0 \\ -1 & -4 & 2 \\ 0 & -1 & 0 \end{pmatrix} = 0_{\mathcal{L}(\mathbb{C}^{3, 1})}.
>$$
>
>**Step 3 (Polynomial Power Reduction of $H^5$):**
>By *Theorem: The Cayley–Hamilton Theorem*, $H^3 = 5H^2 - 7H + 3I$ from step 10. Multiplying iteratively by $H$ and substituting $H^3$ reduces $H^4$ and $H^5$ modulo $\chi_H(H) = 0$:
>$$
>\begin{align}
>H^4 &= 5H^3 - 7H^2 + 3H = 5(5H^2 - 7H + 3I) - 7H^2 + 3H = 18H^2 - 32H + 15I, \\[2mm]
>H^5 &= 18H^3 - 32H^2 + 15H = 18(5H^2 - 7H + 3I) - 32H^2 + 15H = 58H^2 - 111H + 54I. \tag{11}
>\end{align}
>$$
>Substituting $H$ and $H^2$ into step 11 evaluates the fifth-order propagator in closed form without performing four matrix multiplications:
>$$
>H^5 = 58 \begin{pmatrix} 7 & 4 & 4 \\ -2 & -3 & 4 \\ 1 & -2 & 7 \end{pmatrix} - 111 \begin{pmatrix} 3 & 2 & 0 \\ -1 & -1 & 2 \\ 0 & -1 & 3 \end{pmatrix} + 54 \begin{pmatrix} 1 & 0 & 0 \\ 0 & 1 & 0 \\ 0 & 0 & 1 \end{pmatrix} = \begin{pmatrix} 127 & 10 & 232 \\ -5 & -9 & 10 \\ 58 & -5 & 127 \end{pmatrix}.
>$$

>[!example]- Example: Clohessy–Wiltshire Orbital Relative-Motion Primary Decomposition (Aerospace Engineering)
>In normalized orbital units (mean motion $1$), the planar Clohessy–Wiltshire equations governing relative rendezvous motion $(x, y, \dot{x}, \dot{y})^{\mathrm{t}} \in \mathbb{R}^{4, 1}$ of a chaser spacecraft near a circular reference orbit take the form $\dot{z} = T z$, where $T \in \mathcal{L}(\mathbb{R}^{4, 1})$ has matrix:
>$$
>\begin{gather}
>A := \begin{pmatrix} 0 & 0 & 1 & 0 \\ 0 & 0 & 0 & 1 \\ 3 & 0 & 0 & 2 \\ 0 & 0 & -2 & 0 \end{pmatrix}. \tag{12}
>\end{gather}
>$$
>Compute $A^2$ and an annihilating polynomial factoring into coprime real factors, apply *Theorem: Primary Decomposition via Coprime Polynomial Factorization* over $\mathbb{R}$ to split $\mathbb{R}^{4, 1}$ into its secular-drift and bounded-epicyclic invariant subspaces, compute the polynomial spectral projections $P_1, P_2$ explicitly, and relate this real splitting to the complex generalized eigenspaces of $T_{\mathbb{C}}$.
>
>**Step 1 (Determine the Coprime Factorization of $p_T$ over $\mathbb{R}$):**
>Squaring $A$ in step 12 gives:
>$$
>\begin{gather}
>A^2 = \begin{pmatrix} 3 & 0 & 0 & 2 \\ 0 & 0 & -2 & 0 \\ 0 & 0 & -1 & 0 \\ -6 & 0 & 0 & -4 \end{pmatrix}, \qquad A^2 + I_{\mathbb{R}^{4, 1}} = \begin{pmatrix} 4 & 0 & 0 & 2 \\ 0 & 1 & -2 & 0 \\ 0 & 0 & 0 & 0 \\ -6 & 0 & 0 & -3 \end{pmatrix}. \tag{13}
>\end{gather}
>$$
>Multiplying the matrices in step 13 yields $A^2(A^2 + I_{\mathbb{R}^{4, 1}}) = 0_{\mathcal{L}(\mathbb{R}^{4, 1})}$, so $p(z) := q_1(z) q_2(z)$ annihilates $T$, where $q_1(z) := z^2$ and $q_2(z) := z^2 + 1$. Because $q_2(z) - q_1(z) = (z^2 + 1) - z^2 = 1_{\mathbb{R}}$, the polynomials $q_1$ and $q_2$ are coprime in $\mathcal{P}(\mathbb{R})$ with an explicit Bézout identity.
>
>**Step 2 (Compute the Primary Subspaces and Polynomial Projections):**
>Applying *Theorem: Primary Decomposition via Coprime Polynomial Factorization* gives:
>$$
>\begin{gather}
>\mathbb{R}^{4, 1} = W_1 \oplus W_2, \qquad W_1 := \operatorname{null} T^2, \qquad W_2 := \operatorname{null}(T^2 + I_{\mathbb{R}^{4, 1}}). \tag{14}
>\end{gather}
>$$
>From step 13:
>- Solving $A^2 z = 0$ imposes $3x + 2\dot{y} = 0$ and $\dot{x} = 0$, leaving $y$ and $x$ free. Choosing $(x, y) = (0, 1)$ and $(2, 0)$ yields $W_1 = \operatorname{span}(w_1, w_2)$ with $w_1 := (0, 1, 0, 0)^{\mathrm{t}}$ ($A w_1 = 0$) and $w_2 := (2, 0, 0, -3)^{\mathrm{t}}$ ($A w_2 = -3 w_1$). Thus $W_1$ is the $2$-dimensional secular-drift chamber on which $T|_{W_1}$ is nilpotent of index $2$.
>- Solving $(A^2 + I)z = 0$ imposes $2x + \dot{y} = 0$ and $y - 2\dot{x} = 0$. Choosing $(x, \dot{x}) = (1, 0)$ and $(0, 1)$ yields $W_2 = \operatorname{span}(u_1, u_2)$ with $u_1 := (1, 0, 0, -2)^{\mathrm{t}}$ and $u_2 := (0, 2, 1, 0)^{\mathrm{t}}$, satisfying $A u_1 = -u_2$ and $A u_2 = u_1$ (pure $2:1$ elliptical orbital oscillation with $T^2|_{W_2} = -I_{W_2}$).
>
>Because $\dim W_1 = 2$ and $\dim W_2 = 2$, $p_{T|_{W_1}}(z) = z^2$ and $p_{T|_{W_2}}(z) = z^2 + 1$, confirming $p_T(z) = z^2(z^2 + 1)$. Using the Bézout relation $(1)q_2(z) + (-1)q_1(z) = 1$, item 3 of *Theorem: Primary Decomposition via Coprime Polynomial Factorization* supplies the projections onto $W_1$ and $W_2$ directly as polynomials in $T$:
>$$
>\begin{gather}
>P_1 = q_2(T) = T^2 + I_{\mathbb{R}^{4, 1}} = \begin{pmatrix} 4 & 0 & 0 & 2 \\ 0 & 1 & -2 & 0 \\ 0 & 0 & 0 & 0 \\ -6 & 0 & 0 & -3 \end{pmatrix}, \qquad P_2 = -q_1(T) = -T^2 = \begin{pmatrix} -3 & 0 & 0 & -2 \\ 0 & 0 & 2 & 0 \\ 0 & 0 & 1 & 0 \\ 6 & 0 & 0 & 4 \end{pmatrix}. \tag{15}
>\end{gather}
>$$
>Direct multiplication verifies $P_1 + P_2 = I_{\mathbb{R}^{4, 1}}$, $P_1^2 = P_1$, $P_2^2 = P_2$, and $P_1 P_2 = P_2 P_1 = 0$.
>
>**Step 3 (Complex Refinement into Generalized Eigenspaces):**
>Over $\mathbb{C}$, $q_2(z) = z^2 + 1$ splits further into coprime linear factors $(z - i)(z + i)$, so applying *Theorem: Primary Decomposition via Coprime Polynomial Factorization* again splits $(W_2)_{\mathbb{C}}$ into $G(i, T_{\mathbb{C}}) = \operatorname{span}(u_1 + i u_2)$ and $G(-i, T_{\mathbb{C}}) = \operatorname{span}(u_1 - i u_2)$, matching $\mathbb{C}^{4, 1} = G(0, T_{\mathbb{C}}) \oplus G(i, T_{\mathbb{C}}) \oplus G(-i, T_{\mathbb{C}})$ from *Theorem: Generalized Eigenspace Decomposition on Complex Vector Spaces*.

>[!example]- Example: Absorbing Continuous-Time Markov Degradation Cascade and Jordan–Chevalley Splitting (Reliability Engineering)
>A four-state industrial component degrades through three operational phases (states $1, 2, 3$) toward irreversible failure (absorbing state $4$). The state probability distribution $p(t) \in \mathbb{C}^{4, 1}$ satisfies $\dot{p} = Q p$, where the transition-rate operator $Q \in \mathcal{L}(\mathbb{C}^{4, 1})$ has matrix:
>$$
>\begin{gather}
>Q := \begin{pmatrix} -2 & 0 & 0 & 0 \\ 1 & -2 & 0 & 0 \\ 1 & 2 & -2 & 0 \\ 0 & 0 & 2 & 0 \end{pmatrix}. \tag{16}
>\end{gather}
>$$
>Compute the generalized eigenspace decomposition of $Q$, construct the unique Jordan–Chevalley splitting $Q = D + N$ via *Theorem: Jordan–Chevalley Additive Decomposition* together with its zero-constant-term polynomial realizations $D = q_D(Q)$ and $N = q_N(Q)$, and evaluate the exact closed-form transient transition matrix $e^{tQ} = e^{tD} e^{tN}$.
>
>**Step 1 (Spectrum, Generalized Eigenspaces, and Spectral Projections):**
>In the reversed standard basis $(e_4, e_3, e_2, e_1)$, $Q$ in step 16 is upper triangular with main diagonal entries $0, -2, -2, -2$. By *Theorem: Determination of Eigenvalues from an Upper-Triangular Matrix* ([[Chapter 3 - Upper-Triangular Matrices]]) and *Theorem: Diagonal Entry Count in Upper-Triangular Matrices Equals Algebraic Multiplicity*, $\sigma(Q) = \{0, -2\}$ with $m_a(0, Q) = 1$ and $m_a(-2, Q) = 3$.
>- For $\lambda_1 = 0$: $Q e_4 = 0$, so $G(0, Q) = \operatorname{span}(e_4)$.
>- For $\lambda_2 = -2$: computing powers of $Q + 2I$ from step 16 yields:
>$$
>\begin{gather}
>Q + 2I = \begin{pmatrix} 0 & 0 & 0 & 0 \\ 1 & 0 & 0 & 0 \\ 1 & 2 & 0 & 0 \\ 0 & 0 & 2 & 2 \end{pmatrix}, \qquad (Q + 2I)^2 = \begin{pmatrix} 0 & 0 & 0 & 0 \\ 0 & 0 & 0 & 0 \\ 2 & 0 & 0 & 0 \\ 2 & 4 & 4 & 4 \end{pmatrix}, \qquad (Q + 2I)^3 = \begin{pmatrix} 0 & 0 & 0 & 0 \\ 0 & 0 & 0 & 0 \\ 0 & 0 & 0 & 0 \\ 8 & 8 & 8 & 8 \end{pmatrix}. \tag{17}
>\end{gather}
>$$
>From step 17, $G(-2, Q) = \operatorname{null}(Q + 2I)^3 = \{x \in \mathbb{C}^{4, 1} : x_1 + x_2 + x_3 + x_4 = 0\}$, which has dimension $3$ and basis $(e_1 - e_4, e_2 - e_4, e_3 - e_4)$, while $Q(Q + 2I)^3 = 0$ gives $p_Q(z) = \chi_Q(z) = z(z + 2)^3$. Moreover, noting that $\frac{1}{8}(z + 2)^3 \equiv 1 \pmod{z}$ and vanishes modulo $(z + 2)^3$, *Theorem: Primary Decomposition via Coprime Polynomial Factorization* yields the spectral projections onto $G(0, Q)$ and $G(-2, Q)$:
>$$
>\begin{gather}
>P_0 := \frac{1}{8}(Q + 2I)^3 = \begin{pmatrix} 0 & 0 & 0 & 0 \\ 0 & 0 & 0 & 0 \\ 0 & 0 & 0 & 0 \\ 1 & 1 & 1 & 1 \end{pmatrix}, \qquad P_{-2} := I - P_0 = \begin{pmatrix} 1 & 0 & 0 & 0 \\ 0 & 1 & 0 & 0 \\ 0 & 0 & 1 & 0 \\ -1 & -1 & -1 & 0 \end{pmatrix}. \tag{18}
>\end{gather}
>$$
>
>**Step 2 (Construct $D$, $N$, and Their Polynomial Realizations):**
>By *Theorem: Jordan–Chevalley Additive Decomposition*, $D$ acts as $0$ on $G(0, Q)$ and as $-2I$ on $G(-2, Q)$, so $D = 0 \cdot P_0 - 2 P_{-2} = -2(I - P_0)$. Substituting step 18 produces the exact polynomials $q_D(z)$ and $q_N(z) = z - q_D(z)$ with $q_D(0) = q_N(0) = 0$:
>$$
>\begin{align}
>q_D(z) &= \frac{1}{4}(z + 2)^3 - 2 = \frac{1}{4}z^3 + \frac{3}{2}z^2 + 3z, \\[2mm]
>q_N(z) &= z - q_D(z) = -\frac{1}{4}z^3 - \frac{3}{2}z^2 - 2z. \tag{19}
>\end{align}
>$$
>Evaluating step 19 at $Q$ (equivalently $D = -2P_{-2}$ and $N = Q - D$) gives integer-entry operators:
>$$
>\begin{gather}
>D = \begin{pmatrix} -2 & 0 & 0 & 0 \\ 0 & -2 & 0 & 0 \\ 0 & 0 & -2 & 0 \\ 2 & 2 & 2 & 0 \end{pmatrix}, \qquad N = \begin{pmatrix} 0 & 0 & 0 & 0 \\ 1 & 0 & 0 & 0 \\ 1 & 2 & 0 & 0 \\ -2 & -2 & 0 & 0 \end{pmatrix}. \tag{20}
>\end{gather}
>$$
>Direct calculation on step 20 verifies $D + N = Q$, $D(D + 2I) = 0$ (so $D$ is diagonalizable with $p_D(z) = z(z + 2)$), $N^2 = \begin{pmatrix} 0 & 0 & 0 & 0 \\ 0 & 0 & 0 & 0 \\ 2 & 0 & 0 & 0 \\ -2 & 0 & 0 & 0 \end{pmatrix} \neq 0$, $N^3 = 0$ (nilpotent of index $3$), and $DN = ND = -2N$.
>
>**Step 3 (Exact Closed-Form Propagator $e^{tQ}$):**
>Because $DN = ND$ and $P_0 N = 0$ (every column of $N$ in step 20 sums to $0$), $e^{tD} = P_0 + e^{-2t} P_{-2}$ commutes with $e^{tN} = I + t N + \frac{t^2}{2} N^2$, yielding the exact reliability transition matrix for all $t \ge 0$:
>$$
>e^{tQ} = e^{tD} e^{tN} = P_0 + e^{-2t}\left(P_{-2} + t N + \frac{t^2}{2} N^2\right) = \begin{pmatrix} e^{-2t} & 0 & 0 & 0 \\ t e^{-2t} & e^{-2t} & 0 & 0 \\ (t + t^2)e^{-2t} & 2t e^{-2t} & e^{-2t} & 0 \\ 1 - (1 + 2t + t^2)e^{-2t} & 1 - (1 + 2t)e^{-2t} & 1 - e^{-2t} & 1 \end{pmatrix}.
>$$
>Thus the failure probability starting in state $1$ is $1 - (1 + 2t + t^2)e^{-2t}$, displaying the exact quadratic secular term generated by $N^2$.

>[!example]- Example: Determinant-Free Inversion of a $4 \times 4$ Defective Control Operator via Cayley–Hamilton and $p_T$ (Control Engineering)
>In a four-state multivariable feedback control system, the closed-loop state-feedback operator $T \in \mathcal{L}(\mathbb{C}^{4, 1})$ has standard-basis matrix:
>$$
>\begin{gather}
>A := \begin{pmatrix} -1 & -2 & 3 & 2 \\ 0 & 2 & 0 & -3 \\ 0 & 1 & 2 & -1 \\ 0 & 0 & 0 & -1 \end{pmatrix}. \tag{21}
>\end{gather}
>$$
>Upper-triangularize $T$ to find $\chi_T(z)$ without multilinear expansions, determine whether $p_T$ has strictly smaller degree than $\chi_T$ (*Corollary: Minimal Polynomial Divides Characteristic Polynomial and Shares Identical Zeros*), verify $\chi_T(T) = 0$ (*Theorem: The Cayley–Hamilton Theorem*), and compute $T^{-1}$ both as a degree-$3$ polynomial from $\chi_T$ and as a reduced degree-$2$ polynomial from $p_T$.
>
>**Step 1 (Upper-Triangularize $A$ and Determine $\chi_T$):**
>Notice from step 21 that $A e_1 = -e_1$ and $A(1, 0, 1, 0)^{\mathrm{t}} = (2, 0, 2, 0)^{\mathrm{t}}$. Set $v_1 := (1, 0, 1, 0)^{\mathrm{t}}$ and form the ordered basis $\mathcal{U} := (e_1, v_1, e_2, e_4)$ of $\mathbb{C}^{4, 1}$ (linearly independent since $e_1, v_1, e_2$ span $\mathbb{C}^{3, 1} \times \{0\}$ and $e_4$ supplies the fourth coordinate). Applying $A$ to $\mathcal{U}$ gives:
>$$
>\begin{align}
>A e_1 &= -1 e_1, \\[2mm]
>A v_1 &= 2 v_1, \\[2mm]
>A e_2 &= (-2, 2, 1, 0)^{\mathrm{t}} = -3 e_1 + v_1 + 2 e_2, \\[2mm]
>A e_4 &= (2, -3, -1, -1)^{\mathrm{t}} = 3 e_1 - v_1 - 3 e_2 - e_4. \tag{22}
>\end{align}
>$$
>Hence $\mathcal{M}(T, \mathcal{U})$ is upper triangular with main diagonal entries $-1, 2, 2, -1$. By *Proposition: Degree, Monicity, and Spectral Zero-Set of the Characteristic Polynomial*, $\sigma(T) = \{2, -1\}$ and:
>$$
>\begin{gather}
>\chi_T(z) = (z - 2)^2 (z + 1)^2 = z^4 - 2z^3 - 3z^2 + 4z + 4. \tag{23}
>\end{gather}
>$$
>
>**Step 2 (Compare $p_T$ with $\chi_T$ and Verify Cayley–Hamilton):**
>From step 23 and *Corollary: Minimal Polynomial Divides Characteristic Polynomial and Shares Identical Zeros*, $p_T$ divides $(z - 2)^2(z + 1)^2$ and must be divisible by $(z - 2)(z + 1)$. Computing $A^2$ and $A^3$ from step 21 gives:
>$$
>A^2 = \begin{pmatrix} 1 & 1 & 3 & -1 \\ 0 & 4 & 0 & -3 \\ 0 & 4 & 4 & -4 \\ 0 & 0 & 0 & 1 \end{pmatrix}, \qquad A^3 = \begin{pmatrix} -1 & 3 & 9 & -3 \\ 0 & 8 & 0 & -9 \\ 0 & 12 & 8 & -12 \\ 0 & 0 & 0 & -1 \end{pmatrix}.
>$$
>Testing the degree-$2$ candidate $(A - 2I)(A + I) = A^2 - A - 2I$ on $e_2$ gives $(1 - (-2), 4 - 2 - 2, 4 - 1, 0)^{\mathrm{t}} = (3, 0, 3, 0)^{\mathrm{t}} \neq 0$, so $z - 2$ must appear with exponent $r_1 = 2$ in $p_T$. Testing the degree-$3$ candidate $(z - 2)^2(z + 1) = z^3 - 3z^2 + 4$ directly gives:
>$$
>\begin{gather}
>A^3 - 3A^2 + 4I_{\mathbb{C}^{4, 1}} = \begin{pmatrix} -1 & 3 & 9 & -3 \\ 0 & 8 & 0 & -9 \\ 0 & 12 & 8 & -12 \\ 0 & 0 & 0 & -1 \end{pmatrix} - \begin{pmatrix} 3 & 3 & 9 & -3 \\ 0 & 12 & 0 & -9 \\ 0 & 12 & 12 & -12 \\ 0 & 0 & 0 & 3 \end{pmatrix} + \begin{pmatrix} 4 & 0 & 0 & 0 \\ 0 & 4 & 0 & 0 \\ 0 & 0 & 4 & 0 \\ 0 & 0 & 0 & 4 \end{pmatrix} = 0_{\mathcal{L}(\mathbb{C}^{4, 1})}. \tag{24}
>\end{gather}
>$$
>Thus $p_T(z) = (z - 2)^2(z + 1) = z^3 - 3z^2 + 4$ has degree $3 < 4 = \deg \chi_T$ (reflecting $m_g(-1, T) = 2 = m_a(-1, T)$ while $m_g(2, T) = 1 < 2 = m_a(2, T)$). Multiplying step 24 by $(A + I_{\mathbb{C}^{4, 1}})$ immediately confirms $\chi_T(A) = (A + I)(A^3 - 3A^2 + 4I) = 0_{\mathcal{L}(\mathbb{C}^{4, 1})}$ (*Theorem: The Cayley–Hamilton Theorem*).
>
>**Step 3 (Compute $A^{-1}$ from $\chi_T$ and from $p_T$):**
>Because $0_{\mathbb{C}} \notin \sigma(T)$, $T$ is invertible. Isolating $4I$ in $\chi_T(A) = 0$ from step 23 gives $A(A^3 - 2A^2 - 3A + 4I) = -4I$, so:
>$$
>A^{-1} = -\frac{1}{4}\big(A^3 - 2A^2 - 3A + 4I_{\mathbb{C}^{4, 1}}\big).
>$$
>Even more efficiently, isolating $4I$ in the minimal-polynomial identity $A^3 - 3A^2 + 4I = 0$ of step 24 eliminates $A^3$ altogether, yielding $A(A^2 - 3A) = -4I$ and hence the degree-$2$ polynomial inverse:
>$$
>A^{-1} = -\frac{1}{4}A^2 + \frac{3}{4}A = -\frac{1}{4}\begin{pmatrix} 1 & 1 & 3 & -1 \\ 0 & 4 & 0 & -3 \\ 0 & 4 & 4 & -4 \\ 0 & 0 & 0 & 1 \end{pmatrix} + \frac{3}{4}\begin{pmatrix} -1 & -2 & 3 & 2 \\ 0 & 2 & 0 & -3 \\ 0 & 1 & 2 & -1 \\ 0 & 0 & 0 & -1 \end{pmatrix} = \begin{pmatrix} -1 & -\frac{7}{4} & \frac{3}{2} & \frac{7}{4} \\[1.5mm] 0 & \frac{1}{2} & 0 & -\frac{3}{2} \\[1.5mm] 0 & -\frac{1}{4} & \frac{1}{2} & \frac{1}{4} \\[1.5mm] 0 & 0 & 0 & -1 \end{pmatrix}.
>$$
>Both formulas agree identically and verify $A A^{-1} = I_{\mathbb{C}^{4, 1}}$ without a single coordinate elimination or multilinear expansion.
