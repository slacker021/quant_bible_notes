---
dg-publish: true
---
# Consequences of Generalized Eigenspace Decomposition
In [[Chapter 2 - Generalized Eigenspace Decomposition]], every operator $T \in \mathcal{L}(V)$ on a finite-dimensional complex vector space $V$ was shown to split $V$ canonically into the direct sum $V = \bigoplus_{j=1}^s G(\lambda_j, T)$ of its generalized eigenspaces, yielding the basis-independent characteristic polynomial $\chi_T$, the Cayley–Hamilton annihilation identity $\chi_T(T) = 0_{\mathcal{L}(V)}$, block upper-triangularization along generalized eigenspaces, and the unique Jordan–Chevalley additive decomposition $T = D + N$. Yet two foundational problems remained open after [[Chapter 2 - Generalized Eigenspace Decomposition]]. First, while $T$ can be factored and inverted by polynomial methods whenever $0_{\mathbb{C}} \notin \sigma(T)$, it remained unclear how to extract fractional operator powers—such as square roots $R^2 = T$ and arbitrary $m$-th roots $R^m = T$—directly from generalized eigenspace geometry without diagonalizability. Second, inside each chamber $G(\lambda_j, T)$, the nilpotent shift $(T - \lambda_j I_V)|_{G(\lambda_j, T)}$ was brought only to an unrefined strictly upper-triangular matrix whose off-diagonal couplings still obscured the canonical indecomposable structure and failed to resolve when two operators are similar.

Throughout this chapter, $\mathbb{F}$ denotes either $\mathbb{R}$ or $\mathbb{C}$ in the sense of [[Chapter 1 - Scalar Fields and Coordinate Spaces]], $V$ denotes a vector space over $\mathbb{F}$ (assumed finite-dimensional wherever dimension bounds, generalized eigenspace decompositions, or matrix representations are invoked), and $\mathcal{L}(V)$, $I_V$, $\sigma(T)$, $p(T)$, $p_T$, $\chi_T$, $E(\lambda, T)$, $G(\lambda, T)$, $m_a(\lambda, T)$, $m_g(\lambda, T)$, and $\mathcal{M}\big(T, (v_1, \dots, v_n)\big)$ retain their meanings from [[Chapter 1 - Vector Space of Linear Maps]], [[Chapter 1 - Invariant Subspaces]], [[Chapter 2 - The Minimal Polynomial]], [[Chapter 3 - Upper-Triangular Matrices]], [[Chapter 4 - Diagonalizable Operators]], [[Chapter 1 - Generalized Eigenvectors and Nilpotent Operators]], and [[Chapter 2 - Generalized Eigenspace Decomposition]]. Building upon [[Chapter 3 - Subspaces, Sums, and Direct Sums]], [[Chapter 1 - Span and Linear Independence]], [[Chapter 2 - Bases]], [[Chapter 3 - Dimension]], [[Chapter 2 - Null Spaces and Ranges]], [[Chapter 3 - Matrices]], [[Chapter 4 - Invertibility and Isomorphisms]], [[Chapter 1 - Polynomials and Factorization]], and [[Chapter 5 - Commuting Operators]], this chapter constructs square roots and $m$-th roots of invertible complex operators via truncated binomial series on unipotent perturbations, proves polynomial expressibility and commutativity of constructed roots, decomposes nilpotent operators into cyclic Jordan chains, establishes the existence and Weyr–Ferrers uniqueness of the Jordan canonical form over $\mathbb{C}$, and completes the similarity classification of complex operators and matrices without multilinear forms.

---
# Operator Roots and Binomial Perturbations

### Operator Square Roots, $m$-th Roots, and Unipotent Binomial Series
An operator root reverses integer-power iteration in $\mathcal{L}(V)$: rather than evaluating $T^2$ or $T^m$, one seeks an operator $R \in \mathcal{L}(V)$ whose $m$-fold composition reconstructs $T$:
$$
\begin{align}
& \textbf{Definition: Operator Square Root and Operator } m\textbf{-th Root} \\[5mm]
& \quad \text{Let } V \text{ be a vector space over } \mathbb{F} \text{ and let } T \in \mathcal{L}(V). \\[3.5mm]
& \qquad \text{1. \textit{Operator Square Root:}} \quad \text{A linear operator } R \in \mathcal{L}(V) \text{ is called a \textit{square root} of } T \text{ if:} \\[3.5mm]
& \qquad \qquad R^2 = T. \\[3.5mm]
& \qquad \text{2. \textit{Operator } } m\text{\textit{-th Root:}} \quad \text{For an integer } m \ge 2\text{, a linear operator } R \in \mathcal{L}(V) \text{ is called an } m\text{\textit{-th root} of } T \text{ if:} \\[3.5mm]
& \qquad \qquad R^m = T. \\[3.5mm]
& \quad \text{Analogously, for an integer } n \ge 0 \text{ and a square matrix } A \in \mathbb{F}^{n, n}\text{, a matrix } B \in \mathbb{F}^{n, n} \text{ is a square root} \\[2mm]
& \quad \text{(respectively, an } m\text{-th root) of } A \text{ if } B^2 = A \text{ (respectively, } B^m = A\text{).}
\end{align}
$$

>[!danger]+ Intuition: Sub-Step Propagators in Discrete-Time Dynamics
>Think of an operator $T$ as the one-period state transition advancing a physical system across a single time interval $\Delta t$. Finding a square root $R$ with $R^2 = T$—or more generally an $m$-th root $R$ with $R^m = T$—corresponds to interpolating a refined sub-step propagator over $\Delta t / 2$ or $\Delta t / m$ such that executing $m$ consecutive sub-steps reproduces the full-step evolution $T$ exactly. When $T$ exhibits purely diagonalizable scaling along independent eigenmodes, taking roots reduces to taking scalar roots of each eigenvalue; when $T$ mixes modes through nilpotent coupling, the sub-step operator must also adjust its off-diagonal couplings via a finite binomial correction.

When $T$ takes the *unipotent* form $I_V + N$ for a nilpotent operator $N$ of index $r \ge 1$ ($N^r = 0_{\mathcal{L}(V)}$), the formal Maclaurin series $(1 + z)^{1/2} = \sum_{k=0}^\infty \binom{1/2}{k} z^k$ truncates automatically at degree $r - 1$ upon substitution $z \mapsto N$. Because algebraic polynomial identities hold identically in the commutative polynomial algebra $\mathbb{F}[z]$ modulo $z^r$, evaluating the truncated binomial polynomial at $N$ produces an exact, invertible square root of $I_V + N$:
$$
\begin{align}
& \textbf{Lemma: Existence of Square Roots of Unipotent Operators via Binomial Expansion} \\[5mm]
& \quad \text{Let } V \text{ be a vector space over } \mathbb{F}\text{, let } N \in \mathcal{L}(V) \text{ be nilpotent with index of nilpotency } r \ge 1 \\[2mm]
& \quad \text{(so } N^r = 0_{\mathcal{L}(V)}\text{), and define the generalized binomial coefficients for } k \ge 0 \text{ by:} \\[3.5mm]
& \qquad \qquad \binom{1/2}{0} := 1_{\mathbb{F}}, \qquad \binom{1/2}{k} := \frac{\frac{1}{2}\left(\frac{1}{2} - 1\right)\cdots\left(\frac{1}{2} - k + 1\right)}{k!} \quad (k \ge 1). \\[3.5mm]
& \quad \text{Define the truncated binomial polynomial } q_{1/2} \in \mathcal{P}(\mathbb{F}) \text{ by } q_{1/2}(z) := \sum_{k=0}^{r-1} \binom{1/2}{k} z^k\text{, and set:} \\[3.5mm]
& \qquad \qquad R := q_{1/2}(N) = I_V + \frac{1}{2}N - \frac{1}{8}N^2 + \cdots + \binom{1/2}{r-1} N^{r-1} \in \mathcal{L}(V). \\[3.5mm]
& \quad \text{Then } R^2 = I_V + N\text{, so } R \text{ is a square root of the unipotent operator } I_V + N. \text{ Furthermore, } R \text{ is invertible} \\[2mm]
& \quad \text{in } \mathcal{L}(V) \text{ and commutes with every operator in } \mathcal{L}(V) \text{ that commutes with } N.
\end{align}
$$
(see [[Proof of Existence of Square Roots of Unipotent Operators via Binomial Expansion]])

>[!info]+ Remark: Formal Power-Series Truncation and General $m$-th Unipotent Roots
>The truncation mechanism in *Lemma: Existence of Square Roots of Unipotent Operators via Binomial Expansion* extends unchanged from $1/2$ to $1/m$ for any integer $m \ge 2$. Defining $\binom{1/m}{0} := 1_{\mathbb{F}}$ and $\binom{1/m}{k} := \frac{1}{k!} \prod_{j=0}^{k-1}\left(\frac{1}{m} - j\right)$ for $k \ge 1$, the formal power series $(1 + z)^{1/m} = \sum_{k=0}^\infty \binom{1/m}{k} z^k$ satisfies $\big((1 + z)^{1/m}\big)^m = 1 + z$ in the ring of formal power series over $\mathbb{F}$. Truncating at degree $r - 1$ defines $q_{1/m}(z) := \sum_{k=0}^{r-1} \binom{1/m}{k} z^k$, whose $m$-th power satisfies $\big(q_{1/m}(z)\big)^m \equiv 1 + z \pmod{z^r}$; because $N^r = 0_{\mathcal{L}(V)}$, evaluating at $N$ yields $\big(q_{1/m}(N)\big)^m = I_V + N$ with zero infinite-series convergence requirements.

### Existence, Arbitrary Integer Roots, and Polynomial Commutativity
To extract a square root of an arbitrary invertible operator $T \in \mathcal{L}(V)$ on a finite-dimensional complex space $V$, *Theorem: Generalized Eigenspace Decomposition on Complex Vector Spaces* ([[Chapter 2 - Generalized Eigenspace Decomposition]]) splits $V = \bigoplus_{j=1}^s G(\lambda_j, T)$. Because $T$ is invertible, $0_{\mathbb{C}} \notin \sigma(T)$ (*Theorem: Equivalent Conditions for Eigenvalues on Finite-Dimensional Spaces* in [[Chapter 1 - Invariant Subspaces]]), so every eigenvalue $\lambda_j$ is nonzero. Rescaling each invariant chamber by $\lambda_j^{-1}$ turns the restriction $T|_{G(\lambda_j, T)} = \lambda_j I_{G(\lambda_j, T)} + N_j$ into $\lambda_j\big(I_{G(\lambda_j, T)} + \lambda_j^{-1} N_j\big)$, a nonzero scalar multiple of a unipotent operator to which *Lemma: Existence of Square Roots of Unipotent Operators via Binomial Expansion* applies directly:
$$
\begin{align}
& \textbf{Theorem: Existence of Square Roots of Invertible Complex Operators} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional complex vector space and let } T \in \mathcal{L}(V) \text{ be invertible} \\[2mm]
& \quad \text{(equivalently, } 0_{\mathbb{C}} \notin \sigma(T)\text{). Then } T \text{ has a square root in } \mathcal{L}(V)\text{; that is, there exists an invertible} \\[2mm]
& \quad \text{operator } R \in \mathcal{L}(V) \text{ such that } R^2 = T. \\[3.5mm]
& \quad \text{Specifically, letting } \lambda_1, \dots, \lambda_s \in \mathbb{C} \setminus \{0_{\mathbb{C}}\} \text{ be the distinct eigenvalues of } T \text{ and setting} \\[2mm]
& \quad N_j := (T - \lambda_j I_V)|_{G(\lambda_j, T)} \text{ (nilpotent of index } r_j \ge 1\text{), choosing any scalars } \omega_1, \dots, \omega_s \in \mathbb{C} \\[2mm]
& \quad \text{with } \omega_j^2 = \lambda_j \text{ and defining } R \text{ blockwise on } V = \bigoplus_{j=1}^s G(\lambda_j, T) \text{ by:} \\[3.5mm]
& \qquad \qquad R|_{G(\lambda_j, T)} := \omega_j \sum_{k=0}^{r_j - 1} \binom{1/2}{k} \lambda_j^{-k} N_j^k \qquad (j \in \{1, \dots, s\}) \\[3.5mm]
& \quad \text{produces an operator } R \in \mathcal{L}(V) \text{ satisfying } R^2 = T.
\end{align}
$$
(see [[Proof of Existence of Square Roots of Invertible Complex Operators]])

>[!danger]+ Intuition: Branch-Selected Carrier Roots Corrected by Finite Nilpotent Series
>Inside each generalized eigenspace $G(\lambda_j, T)$, the operator $T$ behaves like a carrier oscillation or exponential gain $\lambda_j \neq 0_{\mathbb{C}}$ perturbed by a finite-horizon nilpotent drift $N_j$. Factoring out the nonzero scalar $\lambda_j$ reduces the problem to extracting a square root $\omega_j$ of $\lambda_j$ in $\mathbb{C}$ and multiplying by the unipotent square root of $I + \lambda_j^{-1} N_j$. Because the algebraic closure of $\mathbb{C}$ guarantees a complex root $\omega_j$ for every nonzero $\lambda_j$, and nilpotency terminates the binomial series after $r_j$ terms, each chamber yields its own exact square root independently, and direct-sum concatenation assembles a global operator square root on $V$.

Replacing $\binom{1/2}{k}$ with $\binom{1/m}{k}$ and choosing $\omega_j \in \mathbb{C}$ satisfying $\omega_j^m = \lambda_j$ (guaranteed to exist for every $\lambda_j \in \mathbb{C} \setminus \{0_{\mathbb{C}}\}$ by *Theorem: Fundamental Theorem of Algebra, Second Version (Unique Linear Factorization over C)* in [[Chapter 1 - Polynomials and Factorization]] applied to $z^m - \lambda_j$) generalizes *Theorem: Existence of Square Roots of Invertible Complex Operators* immediately to arbitrary positive integer roots:
$$
\begin{align}
& \textbf{Proposition: Existence of Arbitrary Positive Integer Roots of Invertible Complex Operators} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional complex vector space, let } T \in \mathcal{L}(V) \text{ be invertible, and let } m \ge 2 \\[2mm]
& \quad \text{be an integer. Then } T \text{ admits an invertible } m\text{-th root } R \in \mathcal{L}(V) \text{ satisfying } R^m = T. \\[3.5mm]
& \quad \text{Specifically, with } \lambda_1, \dots, \lambda_s \in \mathbb{C} \setminus \{0_{\mathbb{C}}\} \text{ denoting the distinct eigenvalues of } T\text{,} \\[2mm]
& \quad N_j := (T - \lambda_j I_V)|_{G(\lambda_j, T)} \text{ of index } r_j \ge 1\text{, and } \omega_j \in \mathbb{C} \text{ any scalar with } \omega_j^m = \lambda_j\text{,} \\[2mm]
& \quad \text{the operator } R \in \mathcal{L}(V) \text{ defined blockwise on } V = \bigoplus_{j=1}^s G(\lambda_j, T) \text{ by:} \\[3.5mm]
& \qquad \qquad R|_{G(\lambda_j, T)} := \omega_j \sum_{k=0}^{r_j - 1} \binom{1/m}{k} \lambda_j^{-k} N_j^k \qquad (j \in \{1, \dots, s\}) \\[3.5mm]
& \quad \text{satisfies } R^m = T.
\end{align}
$$
(see [[Proof of Existence of Arbitrary Positive Integer Roots of Invertible Complex Operators]])

By *Theorem: Primary Decomposition via Coprime Polynomial Factorization* in [[Chapter 2 - Generalized Eigenspace Decomposition]], every spectral projection $P_j$ onto $G(\lambda_j, T)$ along $\bigoplus_{i \neq j} G(\lambda_i, T)$ is an explicit polynomial in $T$. Because the blockwise action of $R$ on $G(\lambda_j, T)$ is also a polynomial in $T|_{G(\lambda_j, T)}$, summing $\sum_{j=1}^s P_j R_j(T)$ (or interpolating via the Chinese remainder / Bézout construction modulo $p_T$) realizes $R$ globally as a single polynomial $p(T)$ in $T$, locking $R$ into the double commutant of $T$:
$$
\begin{align}
& \textbf{Proposition: Polynomial Expressibility and Commutativity of Constructed Operator Roots} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional complex vector space, let } T \in \mathcal{L}(V) \text{ be invertible, let } m \ge 2 \\[2mm]
& \quad \text{be an integer, and let } R \in \mathcal{L}(V) \text{ be any } m\text{-th root of } T \text{ constructed as in Proposition: Existence of} \\[2mm]
& \quad \text{Arbitrary Positive Integer Roots of Invertible Complex Operators (in particular, any square root from} \\[2mm]
& \quad \text{Theorem: Existence of Square Roots of Invertible Complex Operators). Then:} \\[3.5mm]
& \qquad \text{1. \textit{Polynomial Realization:}} \quad \text{There exists a polynomial } p \in \mathcal{P}(\mathbb{C}) \text{ (with } p(0_{\mathbb{C}}) = 0_{\mathbb{C}} \text{ whenever } V \neq \{0_V\}\text{)} \\[2mm]
& \qquad \quad \text{such that } R = p(T). \\[2mm]
& \qquad \text{2. \textit{Commutativity and Subspace Invariance:}} \quad \text{Every operator } S \in \mathcal{L}(V) \text{ that commutes with } T \\[2mm]
& \qquad \quad \text{(}ST = TS\text{) necessarily commutes with } R \text{ (}SR = RS\text{), and every } T\text{-invariant subspace of } V \\[2mm]
& \qquad \quad \text{is also } R\text{-invariant.}
\end{align}
$$
(see [[Proof of Polynomial Expressibility and Commutativity of Constructed Operator Roots]])

>[!warning]+ Warning: Singular Square-Root Obstruction and Non-Uniqueness of Operator Roots
>Invertibility in *Theorem: Existence of Square Roots of Invertible Complex Operators* cannot be dropped, nor are operator roots unique even when they exist:
>1. **Singular Square-Root Obstruction:** Consider the non-invertible nilpotent operator $T \in \mathcal{L}(\mathbb{C}^{2, 1})$ defined in the standard basis by:
>$$
>\begin{gather}
>T := \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}. \tag{1}
>\end{gather}
>$$
>Suppose for contradiction that some $R \in \mathcal{L}(\mathbb{C}^{2, 1})$ satisfies $R^2 = T$. Because $T^2 = 0_{\mathcal{L}(\mathbb{C}^{2, 1})}$, one has $R^4 = T^2 = 0_{\mathcal{L}(\mathbb{C}^{2, 1})}$, so $R$ is nilpotent. By *Theorem: Dimension Bound on Nilpotency Index* in [[Chapter 1 - Generalized Eigenvectors and Nilpotent Operators]], the index of nilpotency of $R$ cannot exceed $\dim \mathbb{C}^{2, 1} = 2$, forcing $R^2 = 0_{\mathcal{L}(\mathbb{C}^{2, 1})}$—contradicting $R^2 = T \neq 0_{\mathcal{L}(\mathbb{C}^{2, 1})}$ in step 1. Thus $T$ admits no square root in $\mathcal{L}(\mathbb{C}^{2, 1})$ (and more generally, no $m$-th root for any $m \ge 2$).
>2. **Multiplicity of Polynomial Roots and Non-Polynomial Roots:** When $T \in \mathcal{L}(V)$ is invertible with $s \ge 1$ distinct eigenvalues $\lambda_1, \dots, \lambda_s$, each chamber $G(\lambda_j, T)$ permits $2$ distinct sign choices $\pm \omega_j$ for $\omega_j^2 = \lambda_j$ (and $m$ choices for $\omega_j^m = \lambda_j$), generating $2^s$ distinct polynomial square roots $R = p(T)$ (respectively, $m^s$ distinct polynomial $m$-th roots). Moreover, *Proposition: Polynomial Expressibility and Commutativity of Constructed Operator Roots* applies only to the polynomial roots constructed blockwise; when $T$ has an eigenvalue with geometric multiplicity at least $2$, infinitely many *non-polynomial* roots also exist. For example, $I_{\mathbb{C}^{2, 1}}$ has only $2^1 = 2$ polynomial square roots ($\pm I_{\mathbb{C}^{2, 1}}$), yet every reflection $R_\theta := \begin{pmatrix} \cos\theta & \sin\theta \\ \sin\theta & -\cos\theta \end{pmatrix}$ ($\theta \in \mathbb{R}$) satisfies $R_\theta^2 = I_{\mathbb{C}^{2, 1}}$ without commuting with all operators in $\mathcal{L}(\mathbb{C}^{2, 1})$.

>[!question]+ Application: Symmetry-Preserving Fractional Evolution
>In physical systems governed by a conserved symmetry $S \in \mathcal{L}(V)$ commuting with a discrete-time invertible propagator $T$ ($ST = TS$), *Proposition: Polynomial Expressibility and Commutativity of Constructed Operator Roots* guarantees that any blockwise polynomial $m$-th root $R = p(T)$ automatically preserves the symmetry ($SR = RS$) and leaves every $T$-invariant conservation sector invariant, whereas an arbitrary non-polynomial root can break symmetry sectors whenever $\sigma(T)$ contains degenerate eigenspaces.

---
# Nilpotent Chain Decomposition and Existence of Jordan Canonical Form

### Jordan Blocks, Jordan Bases, and Nilpotent Chains
Block upper-triangularization in [[Chapter 2 - Generalized Eigenspace Decomposition]] decoupled distinct eigenvalues into independent chambers $G(\lambda_j, T)$, but left arbitrary non-zero entries above the main diagonal inside each block $A_j$. Eliminating all extraneous superdiagonal couplings reduces each block further into a direct sum of elementary *Jordan blocks* supported on cyclic chains of generalized eigenvectors:
$$
\begin{align}
& \textbf{Definition: Jordan Block, Jordan Basis, and Jordan Form} \\[5mm]
& \quad \text{1. \textit{Jordan Block:}} \quad \text{For any scalar } \lambda \in \mathbb{F} \text{ and integer } k \ge 1\text{, the } k \times k \text{ \textit{Jordan block} associated with } \lambda\text{,} \\[2mm]
& \qquad \text{denoted } J_k(\lambda) \in \mathbb{F}^{k, k}\text{, is defined by } J_1(\lambda) := (\lambda) \text{ for } k = 1\text{, and for } k \ge 2 \text{ by:} \\[3.5mm]
& \qquad \qquad J_k(\lambda) := \begin{pmatrix} \lambda & 1_{\mathbb{F}} & 0_{\mathbb{F}} & \cdots & 0_{\mathbb{F}} \\ 0_{\mathbb{F}} & \lambda & 1_{\mathbb{F}} & \ddots & \vdots \\ \vdots & \ddots & \ddots & \ddots & 0_{\mathbb{F}} \\ 0_{\mathbb{F}} & \cdots & 0_{\mathbb{F}} & \lambda & 1_{\mathbb{F}} \\ 0_{\mathbb{F}} & \cdots & 0_{\mathbb{F}} & 0_{\mathbb{F}} & \lambda \end{pmatrix}, \\[3.5mm]
& \qquad \text{so that } \big(J_k(\lambda)\big)_{i, i} = \lambda \text{ for } 1 \le i \le k\text{, } \big(J_k(\lambda)\big)_{i, i+1} = 1_{\mathbb{F}} \text{ for } 1 \le i \le k - 1\text{, and all other entries equal } 0_{\mathbb{F}}. \\[3.5mm]
& \quad \text{2. \textit{Jordan Matrix (Jordan Form):}} \quad \text{A matrix } J \in \mathbb{F}^{n, n} \text{ (}n \ge 1\text{) is said to be in \textit{Jordan form} (or is a} \\[2mm]
& \qquad \text{\textit{Jordan matrix}) if } J \text{ is a block diagonal matrix whose diagonal blocks are Jordan blocks:} \\[3.5mm]
& \qquad \qquad J = \begin{pmatrix} J_{k_1}(\mu_1) & & 0 \\ & \ddots & \\ 0 & & J_{k_t}(\mu_t) \end{pmatrix} \qquad \left(k_1 + \cdots + k_t = n,\;\; k_i \ge 1,\;\; \mu_i \in \mathbb{F}\right) \\[3.5mm]
& \qquad \text{(with the empty } 0 \times 0 \text{ matrix vacuously in Jordan form when } n = 0\text{).} \\[3.5mm]
& \quad \text{3. \textit{Jordan Basis:}} \quad \text{Let } V \text{ be a finite-dimensional vector space over } \mathbb{F} \text{ and let } T \in \mathcal{L}(V). \text{ A basis } \mathcal{B} \text{ of } V \\[2mm]
& \qquad \text{is called a \textit{Jordan basis} for } T \text{ if } \mathcal{M}(T, \mathcal{B}) \text{ is a Jordan matrix.}
\end{align}
$$

>[!danger]+ Intuition: Unidirectional Conveyor Belts of Coupled Modes
>A single Jordan block $J_k(\lambda)$ represents a minimal $k$-stage unidirectional cascade—analogous to $k$ identical first-order chemical reactors or damped resonators connected strictly in series. The first state vector in the chain is a genuine eigenvector satisfying $T v_1 = \lambda v_1$, while each subsequent vector $v_j$ ($2 \le j \le k$) decays at rate $\lambda$ while feeding unit flux directly into the preceding stage via $T v_j = v_{j-1} + \lambda v_j$. Decomposing a vector space into a Jordan basis amounts to untangling an arbitrarily coupled network into parallel, non-interacting conveyor belts of pure chains.

To prove that every complex operator admits a Jordan basis, *Theorem: Generalized Eigenspace Decomposition on Complex Vector Spaces* ([[Chapter 2 - Generalized Eigenspace Decomposition]]) reduces the problem entirely to a single nilpotent operator $N = (T - \lambda_j I_V)|_{G(\lambda_j, T)}$ acting on $G(\lambda_j, T)$. Every nilpotent operator on a finite-dimensional space over $\mathbb{F}$ splits into a direct sum of cyclic nilpotent chains whose terminal eigenvectors span $\operatorname{null} N$:
$$
\begin{align}
& \textbf{Lemma: Nilpotent Chain Basis Decomposition} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional nonzero vector space over } \mathbb{F} \text{ and let } N \in \mathcal{L}(V) \text{ be a nilpotent operator.} \\[3.5mm]
& \quad \text{Then there exist positive integers } k_1 \ge k_2 \ge \cdots \ge k_q \ge 1 \text{ satisfying } \sum_{i=1}^q k_i = \dim V \text{ and nonzero} \\[2mm]
& \quad \text{vectors } w_1, \dots, w_q \in V \text{ such that:} \\[3.5mm]
& \qquad \text{1. \textit{Nilpotent Chains:}} \quad \text{For each } i \in \{1, \dots, q\}\text{, } N^{k_i} w_i = 0_V \text{ while } N^{k_i - 1} w_i \neq 0_V\text{, and the list} \\[3.5mm]
& \qquad \qquad \mathcal{C}_i := \big(N^{k_i - 1} w_i,\, N^{k_i - 2} w_i,\, \dots,\, N w_i,\, w_i\big) \\[3.5mm]
& \qquad \quad \text{is a basis of a } k_i\text{-dimensional } N\text{-invariant subspace } W_i := \operatorname{span}(\mathcal{C}_i) \text{ satisfying} \\[2mm]
& \qquad \quad \mathcal{M}\big(N|_{W_i}, \mathcal{C}_i\big) = J_{k_i}(0_{\mathbb{F}}). \\[3.5mm]
& \qquad \text{2. \textit{Direct-Sum Jordan Basis:}} \quad V = W_1 \oplus W_2 \oplus \cdots \oplus W_q\text{, and the concatenated list} \\[2mm]
& \qquad \quad \mathcal{B} := (\mathcal{C}_1, \mathcal{C}_2, \dots, \mathcal{C}_q) \text{ is a Jordan basis of } V \text{ for } N \text{ with:} \\[3.5mm]
& \qquad \qquad \mathcal{M}(N, \mathcal{B}) = \begin{pmatrix} J_{k_1}(0_{\mathbb{F}}) & & 0 \\ & \ddots & \\ 0 & & J_{k_q}(0_{\mathbb{F}}) \end{pmatrix}. \\[3.5mm]
& \qquad \text{3. \textit{Kernel Saturation:}} \quad \text{The terminal chain vectors } N^{k_1 - 1} w_1,\, \dots,\, N^{k_q - 1} w_q \text{ form a basis of } \operatorname{null} N\text{;} \\[2mm]
& \qquad \quad \text{in particular, the number of Jordan blocks equals } q = \dim \operatorname{null} N.
\end{align}
$$
(see [[Proof of Nilpotent Chain Basis Decomposition]])

```easy-tikz
title $\text{Nilpotent Jordan Chain Basis } \mathcal{B} \text{ and Resulting Block-Diagonal Jordan Matrix}$
xlabel $x_1$
ylabel $x_2$
show x from -0.5 to 12.6 and y from -0.6 to 6.8
axes on the edges
equal scale
size 12 x 8
write "$\\mathcal{C}_1:$" at (0.35, 5.25) in teal, left
draw an arrow from (4.25, 5.3) to (3.15, 5.3) in teal, very thick
draw an arrow from (2.85, 5.3) to (1.75, 5.3) in teal, very thick
draw an arrow from (1.45, 5.3) to (0.55, 5.3) in teal, dashed
mark (4.4, 5.3), in teal, large
mark (3.0, 5.3), in teal, large
mark (1.6, 5.3), in teal, large
write "$w_1$" at (4.4, 5.5) in teal, above
write "$Nw_1$" at (3.0, 5.5) in teal, above
write "$N^{k_1-1}w_1$" at (1.6, 5.5) in teal, above
write "$0_V$" at (0.5, 5.5) in teal, above
write "$N$" at (3.7, 5.05) in teal, below
write "$N$" at (2.3, 5.05) in teal, below
write "$\\mathcal{C}_2:$" at (0.35, 3.55) in orange, left
draw an arrow from (3.35, 3.6) to (2.15, 3.6) in orange, very thick
draw an arrow from (1.85, 3.6) to (0.65, 3.6) in orange, dashed
mark (3.5, 3.6), in orange, large
mark (2.0, 3.6), in orange, large
write "$w_2$" at (3.5, 3.8) in orange, above
write "$Nw_2$" at (2.0, 3.8) in orange, above
write "$0_V$" at (0.6, 3.8) in orange, above
write "$N$" at (2.75, 3.35) in orange, below
write "$\\vdots$" at (2.3, 2.5) in black, above
write "$\\mathcal{C}_q:$" at (0.35, 1.55) in green, left
draw an arrow from (2.45, 1.6) to (1.15, 1.6) in green, dashed
mark (2.6, 1.6), in green, large
write "$w_q$" at (2.6, 1.8) in green, above
write "$0_V$" at (1.1, 1.8) in green, above
write "$N$" at (1.85, 1.35) in green, below
draw an arrow from (4.85, 5.3) to (6.25, 5.3) in teal, dashed
draw an arrow from (4.05, 3.6) to (7.95, 3.6) in orange, dashed
draw an arrow from (3.15, 1.6) to (9.9, 1.6) in green, dashed
draw a segment from (6.35, 0.7) to (6.35, 6.0) in black, very thick
draw a segment from (6.35, 6.0) to (6.7, 6.0) in black, very thick
draw a segment from (6.35, 0.7) to (6.7, 0.7) in black, very thick
draw a segment from (12.0, 0.7) to (12.0, 6.0) in black, very thick
draw a segment from (11.65, 6.0) to (12.0, 6.0) in black, very thick
draw a segment from (11.65, 0.7) to (12.0, 0.7) in black, very thick
draw a segment from (6.75, 5.7) to (8.45, 5.7) in teal, very thick
draw a segment from (8.45, 5.7) to (8.45, 4.0) in teal, very thick
draw a segment from (6.75, 4.0) to (8.45, 4.0) in teal, very thick
draw a segment from (6.75, 5.7) to (6.75, 4.0) in teal, very thick
draw a segment from (8.55, 3.9) to (9.85, 3.9) in orange, very thick
draw a segment from (9.85, 3.9) to (9.85, 2.6) in orange, very thick
draw a segment from (8.55, 2.6) to (9.85, 2.6) in orange, very thick
draw a segment from (8.55, 3.9) to (8.55, 2.6) in orange, very thick
draw a segment from (10.3, 2.15) to (11.55, 2.15) in green, very thick
draw a segment from (11.55, 2.15) to (11.55, 0.9) in green, very thick
draw a segment from (10.3, 0.9) to (11.55, 0.9) in green, very thick
draw a segment from (10.3, 2.15) to (10.3, 0.9) in green, very thick
write "$J_{k_1}(0)$" at (7.6, 4.6) in teal, above
write "$J_{k_2}(0)$" at (9.2, 3.0) in orange, above
write "$J_{k_q}(0)$" at (10.92, 1.25) in green, above
write "$\\mathbf{0}$" at (10.5, 4.7) in red, above
write "$\\mathbf{0}$" at (7.4, 1.8) in red, above
write "$\\mathcal{M}(N, \\mathcal{B})$" at (9.15, 6.1) in black, above
```

### Existence of a Jordan Basis and Canonical Form over $\mathbb{C}$
Because $T|_{G(\lambda_j, T)} = \lambda_j I_{G(\lambda_j, T)} + N_j$ shifts the nilpotent operator $N_j := (T - \lambda_j I_V)|_{G(\lambda_j, T)}$ by a scalar multiple of the identity, any Jordan basis $\mathcal{B}_j$ of $G(\lambda_j, T)$ for $N_j$ automatically transforms $T|_{G(\lambda_j, T)}$ into block-diagonal Jordan form with eigenvalues $\lambda_j$ on the main diagonal. Concatenating these bases across all generalized eigenspaces $G(\lambda_1, T), \dots, G(\lambda_s, T)$ establishes the existence of the Jordan canonical form for every finite-dimensional complex operator:
$$
\begin{align}
& \textbf{Theorem: Existence of a Jordan Basis and Jordan Canonical Form over } \mathbb{C} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional complex vector space and let } T \in \mathcal{L}(V). \\[3.5mm]
& \quad \text{Then there exists a Jordan basis } \mathcal{B} \text{ of } V \text{ for } T\text{; that is, a basis } \mathcal{B} \text{ with respect to which} \\[2mm]
& \quad \mathcal{M}(T, \mathcal{B}) \text{ is in Jordan form:} \\[3.5mm]
& \qquad \qquad \mathcal{M}(T, \mathcal{B}) = \begin{pmatrix} J_{k_1}(\mu_1) & & 0 \\ & \ddots & \\ 0 & & J_{k_t}(\mu_t) \end{pmatrix}. \\[3.5mm]
& \quad \text{Specifically, if } \lambda_1, \dots, \lambda_s \in \mathbb{C} \text{ (}s \ge 0\text{) are the distinct eigenvalues of } T\text{, then concatenating} \\[2mm]
& \quad \text{nilpotent chain bases } \mathcal{B}_j \text{ of } G(\lambda_j, T) \text{ for } N_j := (T - \lambda_j I_V)|_{G(\lambda_j, T)} \text{ produces a Jordan basis} \\[2mm]
& \quad \mathcal{B} = (\mathcal{B}_1, \dots, \mathcal{B}_s) \text{ in which every block eigenvalue } \mu_r \text{ belongs to } \sigma(T)\text{, the sizes of the blocks} \\[2mm]
& \quad \text{with eigenvalue } \lambda_j \text{ sum to } m_a(\lambda_j, T) = \dim G(\lambda_j, T)\text{, and the number of blocks with eigenvalue } \lambda_j \\[2mm]
& \quad \text{equals } m_g(\lambda_j, T) = \dim E(\lambda_j, T).
\end{align}
$$
(see [[Proof of Existence of a Jordan Basis and Jordan Canonical Form over C]])

>[!info]+ Remark: Real Splitting Condition and Superdiagonal Versus Subdiagonal Conventions
>Two structural variations of *Theorem: Existence of a Jordan Basis and Jordan Canonical Form over C* merit attention:
>1. **Real Vector Spaces:** Over $\mathbb{R}$, an operator $T \in \mathcal{L}(V)$ admits a real Jordan basis if and only if its minimal polynomial $p_T$ splits completely into linear factors over $\mathbb{R}$ (equivalently, $T$ is upper-triangularizable over $\mathbb{R}$ by *Theorem: Minimal-Polynomial Splitting Criterion for Upper-Triangularizability* in [[Chapter 3 - Upper-Triangular Matrices]]). When $p_T$ possesses irreducible quadratic factors over $\mathbb{R}$, the real canonical form pairs conjugate complex Jordan blocks into $2 \times 2$ real rotation-scaling blocks.
>2. **Chain Ordering Convention:** Reversing each chain $\mathcal{C}_i = (N^{k_i - 1} w_i, \dots, N w_i, w_i)$ to $(w_i, N w_i, \dots, N^{k_i - 1} w_i)$ places $1_{\mathbb{C}}$ on the first *subdiagonal* of each block (forming $J_k(\lambda)^{\mathrm{t}}$) instead of the first *superdiagonal*. Because both conventions arise from the same direct-sum decomposition into cyclic chains, every structural invariant is identical under basis reversal.

---
# Uniqueness, Weyr–Ferrers Invariants, and Similarity Classification

### The Weyr–Ferrers Counting Formula
*Theorem: Existence of a Jordan Basis and Jordan Canonical Form over C* does not by itself rule out the possibility that two different bases $\mathcal{B}$ and $\mathcal{B}'$ might partition the same generalized eigenspace $G(\lambda, T)$ into Jordan blocks of different sizes. Resolving uniqueness requires an intrinsic formula that recovers the exact block-size counts directly from the operator powers $(T - \lambda I_V)^k$ without referring to any basis. Because applying $J_k(0_{\mathbb{C}})$ shifts basis vectors one index to the left and annihilates the leading vector, the dimension increments of $\operatorname{null}(T - \lambda I_V)^k$ count the columns—and their second differences count the rows—of the Ferrers diagram formed by the Jordan blocks attached to $\lambda$:
$$
\begin{align}
& \textbf{Proposition: Weyr–Ferrers Counting Formula for Jordan Block Sizes} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional complex vector space, let } T \in \mathcal{L}(V)\text{, let } \lambda \in \mathbb{C}\text{, and let } \mathcal{B} \text{ be any} \\[2mm]
& \quad \text{Jordan basis of } V \text{ for } T. \text{ For each integer } k \ge 1\text{, let } c_k(\lambda, T) \text{ denote the number of Jordan blocks} \\[2mm]
& \quad \text{in } \mathcal{M}(T, \mathcal{B}) \text{ with eigenvalue } \lambda \text{ and size at least } k\text{, and let } b_k(\lambda, T) \text{ denote the number of Jordan} \\[2mm]
& \quad \text{blocks in } \mathcal{M}(T, \mathcal{B}) \text{ with eigenvalue } \lambda \text{ and exact size } k. \text{ Then for every integer } k \ge 1\text{:} \\[3.5mm]
& \qquad \text{1. \textit{Cumulative Block Count (Weyr Characteristic):}} \\[3.5mm]
& \qquad \qquad c_k(\lambda, T) = \dim \operatorname{null}(T - \lambda I_V)^k - \dim \operatorname{null}(T - \lambda I_V)^{k-1} = \operatorname{rank}(T - \lambda I_V)^{k-1} - \operatorname{rank}(T - \lambda I_V)^k. \\[3.5mm]
& \qquad \text{2. \textit{Exact Block-Size Count (Second-Difference Formula):}} \\[3.5mm]
& \qquad \qquad b_k(\lambda, T) = c_k(\lambda, T) - c_{k+1}(\lambda, T) = 2\dim \operatorname{null}(T - \lambda I_V)^k - \dim \operatorname{null}(T - \lambda I_V)^{k-1} - \dim \operatorname{null}(T - \lambda I_V)^{k+1}. \\[3.5mm]
& \qquad \text{3. \textit{Basis Independence:}} \quad \text{Both } c_k(\lambda, T) \text{ and } b_k(\lambda, T) \text{ depend solely on } T \text{ and } \lambda\text{, and are} \\[2mm]
& \qquad \quad \text{independent of the choice of Jordan basis } \mathcal{B}.
\end{align}
$$
(see [[Proof of Weyr-Ferrers Counting Formula for Jordan Block Sizes]])

>[!danger]+ Intuition: Column Stripping on a Ferrers Diagram of Jordan Chains
>Represent each Jordan block $J_{k_i}(\lambda)$ attached to $\lambda$ as a horizontal row of $k_i$ boxes ordered from top to bottom by non-increasing length $k_1 \ge k_2 \ge \cdots \ge k_q$. Each box corresponds to a basis vector in the chain $\mathcal{C}_i = (N^{k_i-1}w_i, \dots, w_i)$ from left to right. Applying $N = T - \lambda I_V$ pushes every vector one box to the left, annihilating the leftmost box of every surviving row. Consequently, $\operatorname{null}(T - \lambda I_V)^k$ captures exactly the first $k$ columns of the diagram, so the column height $c_k(\lambda, T)$ equals the dimension increment $\dim \operatorname{null}(T - \lambda I_V)^k - \dim \operatorname{null}(T - \lambda I_V)^{k-1}$. Subtracting the height of column $k + 1$ from column $k$ isolates $b_k(\lambda, T)$, the exact count of rows that terminate at length $k$.

```easy-tikz
title $\text{Ferrers Diagram of Jordan Partition } (4, 3, 2) \text{ and Weyr–Ferrers Column Counting}$
xlabel $x_1$
ylabel $x_2$
show x from -0.8 to 11.4 and y from -1.0 to 6.8
axes on the edges
equal scale
size 12 x 8
draw a segment from (1.0, 5.2) to (6.2, 5.2) in teal, very thick
draw a segment from (1.0, 4.1) to (6.2, 4.1) in teal, very thick
draw a segment from (1.0, 5.2) to (1.0, 4.1) in teal, very thick
draw a segment from (2.3, 5.2) to (2.3, 4.1) in teal, thick
draw a segment from (3.6, 5.2) to (3.6, 4.1) in teal, thick
draw a segment from (4.9, 5.2) to (4.9, 4.1) in teal, thick
draw a segment from (6.2, 5.2) to (6.2, 4.1) in teal, very thick
write "$N^3 w_1$" at (1.65, 4.4) in teal, above
write "$N^2 w_1$" at (2.95, 4.4) in teal, above
write "$Nw_1$" at (4.25, 4.4) in teal, above
write "$w_1$" at (5.55, 4.4) in teal, above
write "$J_4(\\lambda)$" at (0.75, 4.4) in teal, left
draw a segment from (1.0, 3.85) to (4.9, 3.85) in orange, very thick
draw a segment from (1.0, 2.75) to (4.9, 2.75) in orange, very thick
draw a segment from (1.0, 3.85) to (1.0, 2.75) in orange, very thick
draw a segment from (2.3, 3.85) to (2.3, 2.75) in orange, thick
draw a segment from (3.6, 3.85) to (3.6, 2.75) in orange, thick
draw a segment from (4.9, 3.85) to (4.9, 2.75) in orange, very thick
write "$N^2 w_2$" at (1.65, 3.05) in orange, above
write "$Nw_2$" at (2.95, 3.05) in orange, above
write "$w_2$" at (4.25, 3.05) in orange, above
write "$J_3(\\lambda)$" at (0.75, 3.05) in orange, left
draw a segment from (1.0, 2.5) to (3.6, 2.5) in green, very thick
draw a segment from (1.0, 1.4) to (3.6, 1.4) in green, very thick
draw a segment from (1.0, 2.5) to (1.0, 1.4) in green, very thick
draw a segment from (2.3, 2.5) to (2.3, 1.4) in green, thick
draw a segment from (3.6, 2.5) to (3.6, 1.4) in green, very thick
write "$Nw_3$" at (1.65, 1.7) in green, above
write "$w_3$" at (2.95, 1.7) in green, above
write "$J_2(\\lambda)$" at (0.75, 1.7) in green, left
draw an arrow from (1.65, 0.85) to (1.65, 1.3) in red, thick
draw an arrow from (2.95, 0.85) to (2.95, 1.3) in red, thick
draw an arrow from (4.25, 0.85) to (4.25, 2.65) in red, thick
draw an arrow from (5.55, 0.85) to (5.55, 4.0) in red, thick
write "$c_1 = 3$" at (1.65, 0.35) in red, below
write "$c_2 = 3$" at (2.95, 0.35) in red, below
write "$c_3 = 2$" at (4.25, 0.35) in red, below
write "$c_4 = 1$" at (5.55, 0.35) in red, below
write "$\\text{Weyr Column Counts } c_k = \\dim \\operatorname{null} N^k - \\dim \\operatorname{null} N^{k-1}$" at (3.6, -0.45) in red, below
write "$\\text{Exact Block Counts } b_k = c_k - c_{k+1}:$" at (8.7, 5.2) in purple, above
write "$b_1 = c_1 - c_2 = 0$" at (8.7, 4.35) in purple, above
write "$b_2 = c_2 - c_3 = 1$" at (8.7, 3.6) in purple, above
write "$b_3 = c_3 - c_4 = 1$" at (8.7, 2.85) in purple, above
write "$b_4 = c_4 - c_5 = 1$" at (8.7, 2.1) in purple, above
write "$m_g = c_1 = 3,\\quad r = 4$" at (8.7, 1.15) in black, above
write "$m_a = \\sum c_k = 9$" at (8.7, 0.4) in black, above
```

### Uniqueness of Jordan Form and Complete Similarity Classification
Because *Proposition: Weyr–Ferrers Counting Formula for Jordan Block Sizes* expresses every block multiplicity $b_k(\lambda, T)$ solely in terms of the basis-independent integers $\dim \operatorname{null}(T - \lambda I_V)^k$, every Jordan representation of $T$ must contain the exact same multiset of Jordan blocks:
$$
\begin{align}
& \textbf{Theorem: Uniqueness of the Jordan Canonical Form up to Block Permutation} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional complex vector space and let } T \in \mathcal{L}(V). \\[3.5mm]
& \quad \text{Then any two Jordan matrix representations } \mathcal{M}(T, \mathcal{B}) \text{ and } \mathcal{M}(T, \mathcal{B}') \text{ of } T \text{ are identical up to} \\[2mm]
& \quad \text{a permutation of their diagonal Jordan blocks. Equivalently, for every } \lambda \in \mathbb{C} \text{ and every integer } k \ge 1\text{,} \\[2mm]
& \quad \text{the number } b_k(\lambda, T) \text{ of occurrences of } J_k(\lambda) \text{ in any Jordan form of } T \text{ is uniquely determined by } T. \\[3.5mm]
& \quad \text{In particular, for every eigenvalue } \lambda \in \sigma(T)\text{:} \\[2mm]
& \qquad \text{1. The total number of Jordan blocks with eigenvalue } \lambda \text{ equals } c_1(\lambda, T) = \dim E(\lambda, T) = m_g(\lambda, T). \\[2mm]
& \qquad \text{2. The maximum size of a Jordan block with eigenvalue } \lambda \text{ equals the ascent of } T - \lambda I_V\text{,} \\[2mm]
& \qquad \quad \text{which coincides with the multiplicity of } \lambda \text{ as a zero of the minimal polynomial } p_T. \\[2mm]
& \qquad \text{3. The sum of the sizes of all Jordan blocks with eigenvalue } \lambda \text{ equals } \sum_{k \ge 1} k\, b_k(\lambda, T) = \sum_{k \ge 1} c_k(\lambda, T) \\[2mm]
& \qquad \quad = \dim G(\lambda, T) = m_a(\lambda, T)\text{, which coincides with the multiplicity of } \lambda \text{ as a zero of } \chi_T.
\end{align}
$$
(see [[Proof of Uniqueness of the Jordan Canonical Form up to Block Permutation]])

>[!info]+ Remark: What Minimal and Characteristic Polynomials Do—and Do Not—Determine
>By *Theorem: Uniqueness of the Jordan Canonical Form up to Block Permutation*, $\chi_T$ fixes the total size $m_a(\lambda, T)$ of the Ferrers diagram at each $\lambda \in \sigma(T)$, while $p_T$ fixes its maximum row length $r(\lambda, T)$ (the number of columns). Whenever $m_a(\lambda, T) \le 3$—or whenever $r(\lambda, T) \in \{1,\, m_a(\lambda, T) - 1,\, m_a(\lambda, T)\}$—the partition of $m_a(\lambda, T)$ is uniquely locked by $m_a(\lambda, T)$ and $r(\lambda, T)$ alone, so $p_T$ and $\chi_T$ together determine the Jordan form completely. Starting at $m_a(\lambda, T) = 4$, however, the distinct partitions $(2, 2)$ and $(2, 1, 1)$ share both $m_a = 4$ and $r = 2$, yielding identical minimal polynomials $(z - \lambda)^2$ and identical characteristic polynomials $(z - \lambda)^4$, yet distinct Jordan forms distinguished only by $\dim \operatorname{null}(T - \lambda I_V) = m_g(\lambda, T)$ ($2$ versus $3$). Similarly, partitions $(2, 2)$ and $(3, 1)$ share both $m_a = 4$ and $m_g = 2$, and are separated only by $\dim \operatorname{null}(T - \lambda I_V)^2$ ($4$ versus $3$).

Because two matrices $A, B \in \mathbb{C}^{n, n}$ are similar ($B = P A P^{-1}$ for some invertible $P \in \mathbb{C}^{n, n}$) if and only if they represent the same linear operator relative to two bases of $\mathbb{C}^{n, 1}$ (*Theorem: Change-of-Basis Formula* in [[Chapter 4 - Invertibility and Isomorphisms]]), *Theorem: Existence of a Jordan Basis and Jordan Canonical Form over C* and *Theorem: Uniqueness of the Jordan Canonical Form up to Block Permutation* provide a complete, basis-free invariant classifying complex operators and matrices up to similarity:
$$
\begin{align}
& \textbf{Corollary: Complete Similarity Classification of Complex Operators via Jordan Form} \\[5mm]
& \quad \text{Let } n \ge 0 \text{ be a nonnegative integer.} \\[3.5mm]
& \qquad \text{1. \textit{Operator Similarity Classification:}} \quad \text{Let } V \text{ and } W \text{ be } n\text{-dimensional complex vector spaces,} \\[2mm]
& \qquad \quad \text{and let } S \in \mathcal{L}(V) \text{ and } T \in \mathcal{L}(W). \text{ Then there exists an isomorphism } P \in \mathcal{L}(V, W) \text{ satisfying} \\[2mm]
& \qquad \quad T = P S P^{-1} \text{ if and only if } S \text{ and } T \text{ have the same Jordan canonical form up to permutation of} \\[2mm]
& \qquad \quad \text{Jordan blocks—equivalently, if and only if } \dim \operatorname{null}(S - \lambda I_V)^k = \dim \operatorname{null}(T - \lambda I_W)^k \\[2mm]
& \qquad \quad \text{(equivalently, } \operatorname{rank}(S - \lambda I_V)^k = \operatorname{rank}(T - \lambda I_W)^k\text{) for all } \lambda \in \mathbb{C} \text{ and all integers } k \ge 1. \\[3.5mm]
& \qquad \text{2. \textit{Matrix Similarity Classification:}} \quad \text{Two complex matrices } A, B \in \mathbb{C}^{n, n} \text{ are similar (meaning } B = P A P^{-1} \\[2mm]
& \qquad \quad \text{for some invertible } P \in \mathbb{C}^{n, n}\text{) if and only if } A \text{ and } B \text{ have the same Jordan canonical form up to} \\[2mm]
& \qquad \quad \text{block permutation—equivalently, } \operatorname{rank}(A - \lambda I_n)^k = \operatorname{rank}(B - \lambda I_n)^k \text{ for all } \lambda \in \mathbb{C} \text{ and } k \ge 1. \\[3.5mm]
& \qquad \text{3. \textit{Similarity to the Transpose:}} \quad \text{Every complex square matrix } A \in \mathbb{C}^{n, n} \text{ is similar to its transpose } A^{\mathrm{t}} \\[2mm]
& \qquad \quad \text{over } \mathbb{C}\text{; that is, there exists an invertible matrix } S \in \mathbb{C}^{n, n} \text{ such that } A^{\mathrm{t}} = S A S^{-1}.
\end{align}
$$
(see [[Proof of Complete Similarity Classification of Complex Operators via Jordan Form]])

>[!question]+ Application: Algorithmic Similarity Testing and Powers of Jordan Blocks
>*Corollary: Complete Similarity Classification of Complex Operators via Jordan Form* turns similarity testing between two complex matrices $A, B \in \mathbb{C}^{n, n}$ into a finite, deterministic rank comparison: once the eigenvalues $\sigma(A) = \sigma(B)$ match, comparing $\operatorname{rank}(A - \lambda I_n)^k$ against $\operatorname{rank}(B - \lambda I_n)^k$ for $1 \le k \le n$ resolves similarity without constructing transition matrices $P$. Furthermore, once an operator is conjugated to Jordan form $A = P J P^{-1}$, high powers $A^m = P J^m P^{-1}$ follow in closed form from the binomial expansion on each block $J_k(\lambda) = \lambda I_k + N_k$ ($N_k^k = 0$):
>$$
>\begin{gather}
>J_k(\lambda)^m = \sum_{j=0}^{\min(m, k - 1)} \binom{m}{j} \lambda^{m - j} N_k^j, \tag{2}
>\end{gather}
>$$
>revealing exact polynomial-times-exponential transient growth before asymptotic decay whenever $|\lambda| < 1$.

---
# Worked Examples Across Science and Engineering

>[!example]- Example: Autonomous Mobile-Robot Half-Step State Transition via Binomial Operator Square Root (Robotics / Mechatronics Engineering)
>In a four-state autonomous mobile-robot kinematic estimator tracking heading error, lateral offset, longitudinal offset, and wheel-slip bias on $\mathbb{C}^{4, 1}$, one full-period discrete state transition $\Delta t$ is modeled by the operator $T \in \mathcal{L}(\mathbb{C}^{4, 1})$ with standard-basis matrix:
>$$
>\begin{gather}
>A := \begin{pmatrix} 4 & 1 & -4 & 4 \\ 0 & 4 & -4 & 5 \\ 0 & 0 & 4 & 0 \\ 0 & 0 & -5 & 9 \end{pmatrix}. \tag{3}
>\end{gather}
>$$
>Decompose $\mathbb{C}^{4, 1}$ into generalized eigenspaces of $T$, extract the half-step transition operator $R \in \mathcal{L}(\mathbb{C}^{4, 1})$ ($R^2 = T$) with positive diagonal roots via *Lemma: Existence of Square Roots of Unipotent Operators via Binomial Expansion* and *Theorem: Existence of Square Roots of Invertible Complex Operators*, express $R = p(T)$ explicitly as a polynomial in $T$ (*Proposition: Polynomial Expressibility and Commutativity of Constructed Operator Roots*), and confirm that $R^2 = A$ and that every operator commuting with $T$ commutes with $R$.
>
>**Step 1 (Identify $\sigma(T)$, Nilpotent Index, and Generalized Eigenspace Splitting):**
>Reorder the standard basis $(e_1, e_2, e_3, e_4)$ as $\mathcal{U} := (e_1, e_2, e_4, e_3)$. Because $A e_1 = 4 e_1$, $A e_2 = e_1 + 4 e_2$, $A e_4 = 4 e_1 + 5 e_2 + 9 e_4$, and $A e_3 = -4 e_1 - 4 e_2 + 4 e_3 - 5 e_4$, the matrix $\mathcal{M}(T, \mathcal{U})$ is upper triangular with main diagonal entries $4, 4, 9, 4$. By *Theorem: Determination of Eigenvalues from an Upper-Triangular Matrix* ([[Chapter 3 - Upper-Triangular Matrices]]) and *Theorem: Diagonal Entry Count in Upper-Triangular Matrices Equals Algebraic Multiplicity* ([[Chapter 2 - Generalized Eigenspace Decomposition]]), $\sigma(T) = \{4, 9\}$ with $m_a(4, T) = \dim G(4, T) = 3$ and $m_a(9, T) = \dim G(9, T) = 1$. Since $0_{\mathbb{C}} \notin \sigma(T)$, $T$ is invertible.
>
>Computing powers of $M_4 := A - 4 I_{\mathbb{C}^{4, 1}}$ from step 3 gives:
>$$
>\begin{gather}
>M_4 = \begin{pmatrix} 0 & 1 & -4 & 4 \\ 0 & 0 & -4 & 5 \\ 0 & 0 & 0 & 0 \\ 0 & 0 & -5 & 5 \end{pmatrix}, \qquad M_4^2 = \begin{pmatrix} 0 & 0 & -24 & 25 \\ 0 & 0 & -25 & 25 \\ 0 & 0 & 0 & 0 \\ 0 & 0 & -25 & 25 \end{pmatrix}, \qquad M_4^3 = \begin{pmatrix} 0 & 0 & -125 & 125 \\ 0 & 0 & -125 & 125 \\ 0 & 0 & 0 & 0 \\ 0 & 0 & -125 & 125 \end{pmatrix}. \tag{4}
>\end{gather}
>$$
>From step 4, $M_4^2 \neq 0$ while $M_4^3(A - 9 I_{\mathbb{C}^{4, 1}}) = 0$ (since every column of $M_4^3$ is proportional to $(1, 1, 0, 1)^{\mathrm{t}}$, which satisfies $A(1, 1, 0, 1)^{\mathrm{t}} = 9(1, 1, 0, 1)^{\mathrm{t}}$). Hence $p_T(z) = (z - 4)^3(z - 9)$, $N_1 := (T - 4 I_{\mathbb{C}^{4, 1}})|_{G(4, T)}$ has index of nilpotency $r_1 = 3$, and $G(9, T) = E(9, T) = \operatorname{span}\big((1, 1, 0, 1)^{\mathrm{t}}\big)$ ($r_2 = 1$).
>
>**Step 2 (Construct the Spectral Projections and Polynomial Expression for $R$):**
>By *Theorem: Primary Decomposition via Coprime Polynomial Factorization* ([[Chapter 2 - Generalized Eigenspace Decomposition]]), expanding $(z - 9) = (z - 4) - 5$ yields the Bézout identity:
>$$
>-\frac{1}{5}(z - 9)\left(1 + \frac{z - 4}{5} + \frac{(z - 4)^2}{25}\right) + \frac{1}{125}(z - 4)^3 = \left(1 - \frac{(z - 4)^3}{125}\right) + \frac{(z - 4)^3}{125} = 1_{\mathbb{C}}.
>$$
>Evaluating at $A$ using step 4 produces the exact polynomial spectral projections $P_9$ onto $G(9, T)$ and $P_4 = I_{\mathbb{C}^{4, 1}} - P_9$ onto $G(4, T)$:
>$$
>\begin{gather}
>P_9 = \frac{1}{125}(A - 4 I_{\mathbb{C}^{4, 1}})^3 = \begin{pmatrix} 0 & 0 & -1 & 1 \\ 0 & 0 & -1 & 1 \\ 0 & 0 & 0 & 0 \\ 0 & 0 & -1 & 1 \end{pmatrix}, \qquad P_4 = I_{\mathbb{C}^{4, 1}} - P_9 = \begin{pmatrix} 1 & 0 & 1 & -1 \\ 0 & 1 & 1 & -1 \\ 0 & 0 & 1 & 0 \\ 0 & 0 & 1 & 0 \end{pmatrix}. \tag{5}
>\end{gather}
>$$
>Applying *Lemma: Existence of Square Roots of Unipotent Operators via Binomial Expansion* and *Theorem: Existence of Square Roots of Invertible Complex Operators* with $\omega_1 = 2$ ($\omega_1^2 = 4$, $r_1 = 3$) and $\omega_2 = 3$ ($\omega_2^2 = 9$, $r_2 = 1$), the half-step square root on $G(4, T)$ uses $\lambda_1^{-1} N_1 = \frac{1}{4} M_4|_{G(4, T)}$:
>$$
>\begin{gather}
>R_1 := 2\left(I_{G(4, T)} + \frac{1}{2}\cdot\frac{1}{4} N_1 - \frac{1}{8}\cdot\frac{1}{16} N_1^2\right) = 2 I_{G(4, T)} + \frac{1}{4} N_1 - \frac{1}{64} N_1^2, \qquad R_2 := 3 I_{G(9, T)}. \tag{6}
>\end{gather}
>$$
>Combining steps 5 and 6 yields the global polynomial realization $R = p(T)$ (*Proposition: Polynomial Expressibility and Commutativity of Constructed Operator Roots*):
>$$
>R = P_4\left(2 I_{\mathbb{C}^{4, 1}} + \frac{1}{4} M_4 - \frac{1}{64} M_4^2\right) + 3 P_9.
>$$
>
>**Step 3 (Evaluate $R$ Explicitly and Verify $R^2 = A$):**
>Substituting steps 4 and 5 into the polynomial formula gives:
>$$
>\begin{gather}
>R = \begin{pmatrix} 1 & 0 & 1 & -1 \\ 0 & 1 & 1 & -1 \\ 0 & 0 & 1 & 0 \\ 0 & 0 & 1 & 0 \end{pmatrix} \begin{pmatrix} 2 & \frac{1}{4} & -\frac{5}{8} & \frac{39}{64} \\[1mm] 0 & 2 & -\frac{39}{64} & \frac{55}{64} \\[1mm] 0 & 0 & 2 & 0 \\[1mm] 0 & 0 & -\frac{55}{64} & \frac{183}{64} \end{pmatrix} + \begin{pmatrix} 0 & 0 & -3 & 3 \\ 0 & 0 & -3 & 3 \\ 0 & 0 & 0 & 0 \\ 0 & 0 & -3 & 3 \end{pmatrix} = \begin{pmatrix} 2 & \frac{1}{4} & -\frac{49}{64} & \frac{3}{4} \\[1mm] 0 & 2 & -\frac{3}{4} & 1 \\[1mm] 0 & 0 & 2 & 0 \\[1mm] 0 & 0 & -1 & 3 \end{pmatrix}. \tag{7}
>\end{gather}
>$$
>Direct multiplication of step 7 with itself yields:
>$$
>R^2 = \begin{pmatrix} 2 & \frac{1}{4} & -\frac{49}{64} & \frac{3}{4} \\[1mm] 0 & 2 & -\frac{3}{4} & 1 \\[1mm] 0 & 0 & 2 & 0 \\[1mm] 0 & 0 & -1 & 3 \end{pmatrix}^2 = \begin{pmatrix} 4 & 1 & -\frac{49}{16} - \frac{3}{16} - \frac{3}{4} & \frac{1}{4} + \frac{3}{2} + \frac{9}{4} \\[1mm] 0 & 4 & -3 - 1 & 5 \\[1mm] 0 & 0 & 4 & 0 \\[1mm] 0 & 0 & -5 & 9 \end{pmatrix} = \begin{pmatrix} 4 & 1 & -4 & 4 \\ 0 & 4 & -4 & 5 \\ 0 & 0 & 4 & 0 \\ 0 & 0 & -5 & 9 \end{pmatrix} = A.
>$$
>Because $R = p(T)$ is a polynomial in $T$, any symmetry operator $S \in \mathcal{L}(\mathbb{C}^{4, 1})$ commuting with $T$ automatically satisfies $SR = S p(T) = p(T) S = RS$; moreover, replacing $(\omega_1, \omega_2) = (2, 3)$ by $(\pm 2, \pm 3)$ generates $2^2 = 4$ distinct polynomial square roots of $T$.

>[!example]- Example: Takens–Bogdanov Codimension-Two Bifurcation Normal Form and Constructive Jordan Basis (Nonlinear Dynamical Systems / Physics)
>Near a codimension-two Takens–Bogdanov bifurcation coupled to a neutral center mode and a strongly damped mode in $\mathbb{C}^{4, 1}$, the linearized vector field $\dot{x} = T x$ is governed by $T \in \mathcal{L}(\mathbb{C}^{4, 1})$ with matrix:
>$$
>\begin{gather}
>A := \begin{pmatrix} 0 & 0 & 1 & -1 \\ 3 & -3 & 4 & -4 \\ 3 & -3 & 3 & -3 \\ 3 & -3 & 3 & -3 \end{pmatrix}. \tag{8}
>\end{gather}
>$$
>Compute the generalized eigenspace splitting of $\mathbb{C}^{4, 1}$, construct an explicit nilpotent chain basis on $G(0, T)$ via *Lemma: Nilpotent Chain Basis Decomposition*, assemble a global Jordan basis $\mathcal{B}$ (*Theorem: Existence of a Jordan Basis and Jordan Canonical Form over C*), and verify $P^{-1} A P = J$.
>
>**Step 1 (Compute Powers of $A$ and Generalized Eigenspaces):**
>Squaring and cubing $A$ in step 8 gives:
>$$
>\begin{gather}
>A^2 = \begin{pmatrix} 0 & 0 & 0 & 0 \\ -9 & 9 & -9 & 9 \\ -9 & 9 & -9 & 9 \\ -9 & 9 & -9 & 9 \end{pmatrix}, \qquad A^3 = \begin{pmatrix} 0 & 0 & 0 & 0 \\ 27 & -27 & 27 & -27 \\ 27 & -27 & 27 & -27 \\ 27 & -27 & 27 & -27 \end{pmatrix} = -3 A^2. \tag{9}
>\end{gather}
>$$
>From step 9, $A^3 + 3 A^2 = A^2(A + 3 I_{\mathbb{C}^{4, 1}}) = 0_{\mathcal{L}(\mathbb{C}^{4, 1})}$, while $A(A + 3 I_{\mathbb{C}^{4, 1}}) \neq 0$ (since $A^2 + 3A$ has first row $(0, 0, 3, -3) \neq 0$). Hence $p_T(z) = z^2(z + 3)$ and $\sigma(T) = \{0, -3\}$. By *Theorem: Primary Decomposition via Coprime Polynomial Factorization* ([[Chapter 2 - Generalized Eigenspace Decomposition]]), $G(0, T) = \operatorname{null} T^2$ and $G(-3, T) = \operatorname{null}(T + 3 I_{\mathbb{C}^{4, 1}})$:
>- From step 9, $A^2 x = 0$ imposes the single equation $x_1 - x_2 + x_3 - x_4 = 0$, so $\dim G(0, T) = 3$.
>- Shifting step 8 by $+3 I_{\mathbb{C}^{4, 1}}$ gives:
>$$
>\begin{gather}
>A + 3 I_{\mathbb{C}^{4, 1}} = \begin{pmatrix} 3 & 0 & 1 & -1 \\ 3 & 0 & 4 & -4 \\ 3 & -3 & 6 & -3 \\ 3 & -3 & 3 & 0 \end{pmatrix}. \tag{10}
>\end{gather}
>$$
>Solving $(A + 3I)x = 0$ from step 10 forces $x_3 = x_4$ (from row 1 and row 2: $3x_1 + x_3 - x_4 = 0$ and $3x_1 + 4(x_3 - x_4) = 0$), hence $x_1 = 0$, and row 4 gives $-3x_2 + 3x_3 = 0 \implies x_2 = x_3 = x_4$. Setting $u_4 := (0, 1, 1, 1)^{\mathrm{t}}$ yields $G(-3, T) = \operatorname{span}(u_4)$ of dimension $1$, with $A u_4 = -3 u_4$.
>
>**Step 2 (Construct the Nilpotent Chain Basis on $G(0, T)$):**
>Set $N := T|_{G(0, T)}$. Inside $G(0, T) = \{x \in \mathbb{C}^{4, 1} : x_1 - x_2 + x_3 - x_4 = 0\}$, solving $Ax = 0$ from step 8 imposes $x_3 - x_4 = 0$ and $3(x_1 - x_2) + 4(x_3 - x_4) = 0$, i.e., $x_1 = x_2$ and $x_3 = x_4$. Thus $\operatorname{null} N = E(0, T)$ has dimension $2$ with basis:
>$$
>\begin{gather}
>u_1 := (1, 1, 0, 0)^{\mathrm{t}}, \qquad u_3 := (1, 1, 1, 1)^{\mathrm{t}}. \tag{11}
>\end{gather}
>$$
>Because $N^2 = 0_{\mathcal{L}(G(0, T))}$ while $\operatorname{range} N \subseteq \operatorname{null} N$ has dimension $\dim G(0, T) - \dim \operatorname{null} N = 3 - 2 = 1$, pick any vector $u_2 \in G(0, T) \setminus \operatorname{null} N$ whose image under $N$ spans $\operatorname{range} N$: choosing $u_2 := (0, 1, 1, 0)^{\mathrm{t}}$ satisfies $0 - 1 + 1 - 0 = 0$ ($u_2 \in G(0, T)$) and yields:
>$$
>N u_2 = A\begin{pmatrix} 0 \\ 1 \\ 1 \\ 0 \end{pmatrix} = \begin{pmatrix} 1 \\ 1 \\ 0 \\ 0 \end{pmatrix} = u_1 \neq 0_{\mathbb{C}^{4, 1}}, \qquad N u_1 = 0_{\mathbb{C}^{4, 1}}.
>$$
>Because $(u_1, u_3)$ is a basis of $\operatorname{null} N$ and $u_2 \notin \operatorname{null} N$, the list $\mathcal{B}_0 := (u_1, u_2, u_3)$ consists of two disjoint nilpotent chains $\mathcal{C}_1 = (u_1, u_2)$ (length $k_1 = 2$) and $\mathcal{C}_2 = (u_3)$ (length $k_2 = 1$) whose direct sum spans $G(0, T)$ (*Lemma: Nilpotent Chain Basis Decomposition*), giving $\mathcal{M}(N, \mathcal{B}_0) = \operatorname{diag}\big(J_2(0), J_1(0)\big)$.
>
>**Step 3 (Assemble the Global Jordan Basis $\mathcal{B}$ and Verify $P^{-1} A P = J$):**
>Concatenating $\mathcal{B}_0$ with $\mathcal{B}_{-3} := (u_4)$ produces $\mathcal{B} := (u_1, u_2, u_3, u_4)$ (*Theorem: Existence of a Jordan Basis and Jordan Canonical Form over C*). Forming the transition matrix $P$ with columns $(u_1, u_2, u_3, u_4)$ and its exact inverse $P^{-1}$:
>$$
>\begin{gather}
>P = \begin{pmatrix} 1 & 0 & 1 & 0 \\ 1 & 1 & 1 & 1 \\ 0 & 1 & 1 & 1 \\ 0 & 0 & 1 & 1 \end{pmatrix}, \qquad P^{-1} = \begin{pmatrix} 0 & 1 & -1 & 0 \\ 0 & 0 & 1 & -1 \\ 1 & -1 & 1 & 0 \\ -1 & 1 & -1 & 1 \end{pmatrix}, \tag{12}
>\end{gather}
>$$
>direct multiplication confirms $P^{-1} P = I_4$ and $A P = P J$, where:
>$$
>J = \mathcal{M}(T, \mathcal{B}) = \begin{pmatrix} 0 & 1 & 0 & 0 \\ 0 & 0 & 0 & 0 \\ 0 & 0 & 0 & 0 \\ 0 & 0 & 0 & -3 \end{pmatrix} = \operatorname{diag}\big(J_2(0),\, J_1(0),\, J_1(-3)\big).
>$$
>In the Jordan coordinates $y := P^{-1} x$, the coupled dynamics of step 8 decouple into the Takens–Bogdanov shear pair $\dot{y}_1 = y_2, \dot{y}_2 = 0$, the neutral conserved mode $\dot{y}_3 = 0$, and the exponentially decaying mode $\dot{y}_4 = -3 y_4$.

>[!example]- Example: Coupled Damped Optical Waveguides — Separating Partitions $(2, 2)$ and $(3, 1)$ via Weyr–Ferrers Counting (Photonics)
>Two four-waveguide coupled non-Hermitian photonic arrays operating at common complex propagation constant $\lambda = 5i$ are governed along the propagation axis $z$ by $i \frac{d\psi}{dz} = H_r \psi$ ($r \in \{1, 2\}$), where $H_1, H_2 \in \mathcal{L}(\mathbb{C}^{4, 1})$ take the form $H_r := 5i I_{\mathbb{C}^{4, 1}} + N_r$ with evanescent coupling matrices:
>$$
>\begin{gather}
>N_1 := \begin{pmatrix} 0 & 1 & -1 & 1 \\ 0 & 0 & 0 & 1 \\ 0 & 0 & 0 & 1 \\ 0 & 0 & 0 & 0 \end{pmatrix}, \qquad N_2 := \begin{pmatrix} 0 & 2 & 0 & -1 \\ -1 & 0 & 1 & 0 \\ 0 & 2 & 0 & -1 \\ -1 & 0 & 1 & 0 \end{pmatrix}. \tag{13}
>\end{gather}
>$$
>Show that $H_1$ and $H_2$ share identical eigenvalues, identical algebraic multiplicities ($\chi_{H_1} = \chi_{H_2}$), and identical geometric multiplicities ($m_g(5i, H_1) = m_g(5i, H_2) = 2$), then use *Proposition: Weyr–Ferrers Counting Formula for Jordan Block Sizes* and *Corollary: Complete Similarity Classification of Complex Operators via Jordan Form* to distinguish their Jordan partitions $(2, 2)$ and $(3, 1)$ and prove that $H_1$ and $H_2$ are not similar.
>
>**Step 1 (Verify Nilpotence, Common Characteristic Polynomial, and Equal Geometric Multiplicity):**
>Computing powers of $N_1 = H_1 - 5i I_{\mathbb{C}^{4, 1}}$ and $N_2 = H_2 - 5i I_{\mathbb{C}^{4, 1}}$ from step 13 yields:
>$$
>\begin{gather}
>N_1^2 = \begin{pmatrix} 0 & 0 & 0 & 0 \\ 0 & 0 & 0 & 0 \\ 0 & 0 & 0 & 0 \\ 0 & 0 & 0 & 0 \end{pmatrix}, \qquad N_2^2 = \begin{pmatrix} -1 & 0 & 1 & 0 \\ 0 & 0 & 0 & 0 \\ -1 & 0 & 1 & 0 \\ 0 & 0 & 0 & 0 \end{pmatrix}, \qquad N_2^3 = \begin{pmatrix} 0 & 0 & 0 & 0 \\ 0 & 0 & 0 & 0 \\ 0 & 0 & 0 & 0 \\ 0 & 0 & 0 & 0 \end{pmatrix}. \tag{14}
>\end{gather}
>$$
>Because both $N_1$ and $N_2$ are nilpotent, *Proposition: Minimal Polynomial and Spectral Characterization of Nilpotent Operators* ([[Chapter 1 - Generalized Eigenvectors and Nilpotent Operators]]) and *Theorem: Polynomial Spectral Mapping on Complex Vector Spaces* ([[Chapter 2 - The Minimal Polynomial]]) imply $\sigma(H_1) = \sigma(H_2) = \{5i\}$ and $G(5i, H_1) = G(5i, H_2) = \mathbb{C}^{4, 1}$. Consequently, both operators share the exact same characteristic polynomial $\chi_{H_1}(z) = \chi_{H_2}(z) = (z - 5i)^4$ ($m_a(5i, H_1) = m_a(5i, H_2) = 4$).
>
>Moreover, inspecting the linear dependencies of columns and rows in step 13:
>- In $N_1$, column 1 is zero, columns 2 and 3 satisfy $\operatorname{col}_2(N_1) + \operatorname{col}_3(N_1) = 0$, and $\operatorname{col}_2(N_1) = (1, 0, 0, 0)^{\mathrm{t}}$ and $\operatorname{col}_4(N_1) = (1, 1, 1, 0)^{\mathrm{t}}$ are linearly independent, so $\operatorname{rank} N_1 = 2$ and $\dim \operatorname{null} N_1 = 4 - 2 = 2$.
>- In $N_2$, rows 1 and 3 are identical, rows 2 and 4 are identical, and rows 1 and 2 are linearly independent, so $\operatorname{rank} N_2 = 2$ and $\dim \operatorname{null} N_2 = 4 - 2 = 2$.
>
>Thus both arrays also possess identical geometric multiplicity $m_g(5i, H_1) = m_g(5i, H_2) = 2$ (two surviving supermodes).
>
>**Step 2 (Apply the Weyr–Ferrers Counting Formula to $H_1$ and $H_2$):**
>By *Theorem: The Fundamental Theorem of Linear Maps* ([[Chapter 2 - Null Spaces and Ranges]]), $\dim \operatorname{null} N_r^k = 4 - \operatorname{rank} N_r^k$. From step 14:
>- For $H_1$: $\operatorname{nullity}(N_1^0) = 0$, $\operatorname{nullity}(N_1^1) = 2$, $\operatorname{nullity}(N_1^2) = 4$, and $\operatorname{nullity}(N_1^k) = 4$ for all $k \ge 2$. By *Proposition: Weyr–Ferrers Counting Formula for Jordan Block Sizes*:
>$$
>\begin{align}
>c_1(5i, H_1) &= 2 - 0 = 2, & c_2(5i, H_1) &= 4 - 2 = 2, & c_k(5i, H_1) &= 4 - 4 = 0 \quad (k \ge 3), \\[2mm]
>b_1(5i, H_1) &= 2 - 2 = 0, & b_2(5i, H_1) &= 2 - 0 = 2, & b_k(5i, H_1) &= 0 \quad (k \ge 3). \tag{15}
>\end{align}
>$$
>- For $H_2$: $\operatorname{rank} N_2^2 = 1$ (only one nonzero linearly independent row $(-1, 0, 1, 0)$ in step 14), so $\operatorname{nullity}(N_2^0) = 0$, $\operatorname{nullity}(N_2^1) = 2$, $\operatorname{nullity}(N_2^2) = 4 - 1 = 3$, and $\operatorname{nullity}(N_2^k) = 4$ for all $k \ge 3$. By *Proposition: Weyr–Ferrers Counting Formula for Jordan Block Sizes*:
>$$
>\begin{align}
>c_1(5i, H_2) &= 2 - 0 = 2, & c_2(5i, H_2) &= 3 - 2 = 1, & c_3(5i, H_2) &= 4 - 3 = 1, & c_k(5i, H_2) &= 0 \quad (k \ge 4), \\[2mm]
>b_1(5i, H_2) &= 2 - 1 = 1, & b_2(5i, H_2) &= 1 - 1 = 0, & b_3(5i, H_2) &= 1 - 0 = 1, & b_k(5i, H_2) &= 0 \quad (k \ge 4). \tag{16}
>\end{align}
>$$
>
>**Step 3 (Compare Jordan Canonical Forms and Similarity):**
>Steps 15 and 16 identify the unique Jordan forms (*Theorem: Uniqueness of the Jordan Canonical Form up to Block Permutation*):
>$$
>J^{(1)} = \operatorname{diag}\big(J_2(5i),\, J_2(5i)\big) \quad \text{(partition } (2, 2)\text{)}, \qquad J^{(2)} = \operatorname{diag}\big(J_3(5i),\, J_1(5i)\big) \quad \text{(partition } (3, 1)\text{)}.
>$$
>Because $\operatorname{rank}(H_1 - 5i I)^2 = 0 \neq 1 = \operatorname{rank}(H_2 - 5i I)^2$, *Corollary: Complete Similarity Classification of Complex Operators via Jordan Form* proves that $H_1$ and $H_2$ are not similar—physically corresponding to two distinct exceptional-point degeneracies: $H_1$ exhibits two coupled second-order exceptional points with quadratic secular amplification $z e^{5iz}$, whereas $H_2$ hosts a third-order exceptional point producing cubic sensitivity $z^2 e^{5iz}$ alongside an uncoupled simple mode.

>[!example]- Example: Lindbladian Superoperator Similarity Classification and Matrix-Transpose Conjugation (Quantum Information)
>In the vectorized $4$-dimensional Liouville space $\mathbb{C}^{4, 1}$ of a two-level quantum system undergoing degenerate relaxation at decay rate $\gamma = 2$, two candidate Liouvillian decay superoperators are represented by the matrices $L_1, L_2 \in \mathbb{C}^{4, 4}$:
>$$
>\begin{gather}
>L_1 := \begin{pmatrix} -5 & 3 & -2 & 1 \\ -4 & 2 & -3 & 2 \\ -2 & 2 & -4 & 2 \\ -1 & 1 & -1 & -1 \end{pmatrix}, \qquad L_2 := \begin{pmatrix} 0 & -2 & 2 & -1 \\ 4 & -6 & 4 & -2 \\ 2 & -2 & 0 & -1 \\ 0 & 0 & 0 & -2 \end{pmatrix}. \tag{17}
>\end{gather}
>$$
>Verify that $L_1$ and $L_2$ share the exact same characteristic polynomial $(z + 2)^4$ and minimal polynomial $(z + 2)^2$, use *Corollary: Complete Similarity Classification of Complex Operators via Jordan Form* to prove they are non-similar by separating their Jordan forms $(2, 2)$ and $(2, 1, 1)$, and construct an explicit invertible matrix $T \in \mathbb{C}^{4, 4}$ realizing the transpose similarity $T^{-1} L_1 T = L_1^{\mathrm{t}}$ guaranteed by item 3 of *Corollary: Complete Similarity Classification of Complex Operators via Jordan Form*.
>
>**Step 1 (Verify Identical Minimal and Characteristic Polynomials):**
>Shifting $L_1$ and $L_2$ in step 17 by $+2 I_{\mathbb{C}^{4, 1}}$ yields:
>$$
>\begin{gather}
>M_1 := L_1 + 2 I_4 = \begin{pmatrix} -3 & 3 & -2 & 1 \\ -4 & 4 & -3 & 2 \\ -2 & 2 & -2 & 2 \\ -1 & 1 & -1 & 1 \end{pmatrix}, \qquad M_2 := L_2 + 2 I_4 = \begin{pmatrix} 2 & -2 & 2 & -1 \\ 4 & -4 & 4 & -2 \\ 2 & -2 & 2 & -1 \\ 0 & 0 & 0 & 0 \end{pmatrix}. \tag{18}
>\end{gather}
>$$
>Direct multiplication on step 18 verifies $M_1^2 = 0_{\mathbb{C}^{4, 4}}$ and $M_2^2 = 0_{\mathbb{C}^{4, 4}}$ while $M_1 \neq 0$ and $M_2 \neq 0$. Thus both $L_1$ and $L_2$ have unique eigenvalue $\lambda = -2$ (*Proposition: Minimal Polynomial and Spectral Characterization of Nilpotent Operators* in [[Chapter 1 - Generalized Eigenvectors and Nilpotent Operators]]), identical minimal polynomials $p_{L_1}(z) = p_{L_2}(z) = (z + 2)^2$, and identical characteristic polynomials $\chi_{L_1}(z) = \chi_{L_2}(z) = (z + 2)^4$.
>
>**Step 2 (Classify Non-Similarity via Rank Invariants):**
>Inspecting the column spaces in step 18:
>- In $M_1$, the first and fourth columns $(-3, -4, -2, -1)^{\mathrm{t}}$ and $(1, 2, 2, 1)^{\mathrm{t}}$ are linearly independent, while $\operatorname{col}_2(M_1) = -\operatorname{col}_1(M_1)$ and $\operatorname{col}_3(M_1) = \operatorname{col}_1(M_1) + \operatorname{col}_4(M_1)$. Hence $\operatorname{rank}(L_1 + 2 I_4) = 2$ and $\dim \operatorname{null}(L_1 + 2 I_4) = 2$. By *Proposition: Weyr–Ferrers Counting Formula for Jordan Block Sizes*, $c_1 = 2$, $c_2 = 4 - 2 = 2$, so $b_2(-2, L_1) = 2$ and $L_1$ has Jordan form $\operatorname{diag}\big(J_2(-2), J_2(-2)\big)$ (partition $(2, 2)$).
>- In $M_2$, every row is a scalar multiple of $(2, -2, 2, -1)$ (with rows $1, 2, 3, 4$ equal to $1, 2, 1, 0$ times this vector), so $\operatorname{rank}(L_2 + 2 I_4) = 1$ and $\dim \operatorname{null}(L_2 + 2 I_4) = 3$. By *Proposition: Weyr–Ferrers Counting Formula for Jordan Block Sizes*, $c_1 = 3$, $c_2 = 4 - 3 = 1$, giving $b_1(-2, L_2) = 2$ and $b_2(-2, L_2) = 1$, so $L_2$ has Jordan form $\operatorname{diag}\big(J_2(-2), J_1(-2), J_1(-2)\big)$ (partition $(2, 1, 1)$).
>
>Because $\operatorname{rank}(L_1 + 2 I_4) = 2 \neq 1 = \operatorname{rank}(L_2 + 2 I_4)$, item 2 of *Corollary: Complete Similarity Classification of Complex Operators via Jordan Form* confirms that $L_1$ and $L_2$ are not similar, despite sharing identical spectra, minimal polynomials, and characteristic polynomials.
>
>**Step 3 (Construct Explicit Conjugation $T^{-1} L_1 T = L_1^{\mathrm{t}}$):**
>To construct a Jordan basis for $L_1$, choose vectors $q_2 := (1, 2, 1, 0)^{\mathrm{t}}$ and $q_4 := (0, 0, 1, 2)^{\mathrm{t}}$ outside $\operatorname{null} M_1$ and compute their images $q_1 := M_1 q_2$ and $q_3 := M_1 q_4$ from step 18:
>$$
>q_1 = M_1 \begin{pmatrix} 1 \\ 2 \\ 1 \\ 0 \end{pmatrix} = \begin{pmatrix} 1 \\ 1 \\ 0 \\ 0 \end{pmatrix}, \qquad q_3 = M_1 \begin{pmatrix} 0 \\ 0 \\ 1 \\ 2 \end{pmatrix} = \begin{pmatrix} 0 \\ 1 \\ 2 \\ 1 \end{pmatrix}.
>$$
>Since $M_1^2 = 0$, $M_1 q_1 = 0$ and $M_1 q_3 = 0$, while $q_1$ and $q_3$ are linearly independent. Forming $Q := \begin{pmatrix} q_1 & q_2 & q_3 & q_4 \end{pmatrix} = \begin{pmatrix} 1 & 1 & 0 & 0 \\ 1 & 2 & 1 & 0 \\ 0 & 1 & 2 & 1 \\ 0 & 0 & 1 & 2 \end{pmatrix}$ yields $Q^{-1} L_1 Q = J := \operatorname{diag}\big(J_2(-2), J_2(-2)\big)$ (where $Q$ factors as the product of lower- and upper-unitriangular matrices with $1$s on the main diagonal, guaranteeing invertibility). On each $2 \times 2$ Jordan block, the reversal permutation $R_2 := \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ satisfies $R_2^{-1} J_2(-2) R_2 = J_2(-2)^{\mathrm{t}}$. Setting $R := \operatorname{diag}(R_2, R_2)$ gives $R^{-1} J R = J^{\mathrm{t}}$. Taking transposes of $L_1 = Q J Q^{-1}$ yields $L_1^{\mathrm{t}} = Q^{-\mathrm{t}} J^{\mathrm{t}} Q^{\mathrm{t}} = Q^{-\mathrm{t}} R^{-1} Q^{-1} L_1 Q R Q^{\mathrm{t}}$. Thus the symmetric matrix:
>$$
>\begin{gather}
>T := Q R Q^{\mathrm{t}} = \begin{pmatrix} 1 & 1 & 0 & 0 \\ 1 & 2 & 1 & 0 \\ 0 & 1 & 2 & 1 \\ 0 & 0 & 1 & 2 \end{pmatrix} \begin{pmatrix} 0 & 1 & 0 & 0 \\ 1 & 0 & 0 & 0 \\ 0 & 0 & 0 & 1 \\ 0 & 0 & 1 & 0 \end{pmatrix} \begin{pmatrix} 1 & 1 & 0 & 0 \\ 1 & 2 & 1 & 0 \\ 0 & 1 & 2 & 1 \\ 0 & 0 & 1 & 2 \end{pmatrix} = \begin{pmatrix} 2 & 3 & 1 & 0 \\ 3 & 4 & 2 & 2 \\ 1 & 2 & 4 & 5 \\ 0 & 2 & 5 & 4 \end{pmatrix} \tag{19}
>\end{gather}
>$$
>is invertible (as a product of invertible factors) and satisfies $L_1 T = T L_1^{\mathrm{t}}$, i.e., $T^{-1} L_1 T = L_1^{\mathrm{t}}$:
>$$
>L_1 T = \begin{pmatrix} -3 & -5 & -2 & 0 \\ -5 & -6 & -2 & -3 \\ -2 & -2 & -4 & -8 \\ 0 & -3 & -8 & -7 \end{pmatrix} = T L_1^{\mathrm{t}}.
>$$

>[!example]- Example: Non-Normal Krylov Stationary Iteration — Transient Hump Growth via Jordan Block Powers $J_k(\lambda)^m$ (Numerical Analysis)
>A stationary linear solver $x^{(m+1)} = G x^{(m)} + b$ on $\mathbb{C}^{4, 1}$ is governed by the iteration operator $G \in \mathcal{L}(\mathbb{C}^{4, 1})$ with standard-basis matrix:
>$$
>\begin{gather}
>G := \begin{pmatrix} \frac{1}{2} & 1 & 1 & -1 \\[1mm] 0 & \frac{1}{2} & 1 & 0 \\[1mm] 0 & 0 & \frac{1}{2} & 0 \\[1mm] 0 & 0 & 1 & -\frac{1}{2} \end{pmatrix}. \tag{20}
>\end{gather}
>$$
>Find a Jordan basis $\mathcal{B}$ and the Jordan canonical form $J = P^{-1} G P$ (*Theorem: Existence of a Jordan Basis and Jordan Canonical Form over C*), derive the exact closed-form power $G^m e_3$ via step 2, and demonstrate how a $3 \times 3$ Jordan block at $\lambda = \frac{1}{2}$ produces transient non-normal error growth before asymptotic exponential decay takes over.
>
>**Step 1 (Determine Spectrum, Generalized Eigenspaces, and Jordan Basis):**
>Notice from step 20 that $G e_1 = \frac{1}{2} e_1$, $G e_2 = e_1 + \frac{1}{2} e_2$, $G(e_1 + e_4) = -\frac{1}{2}(e_1 + e_4)$, and $G(e_3 + e_4) = e_2 + \frac{1}{2}(e_3 + e_4)$. Defining the ordered list:
>$$
>\mathcal{B} := \big(u_1, u_2, u_3, u_4\big) := \big(e_1,\; e_2,\; e_3 + e_4,\; e_1 + e_4\big) = \left(\begin{pmatrix} 1 \\ 0 \\ 0 \\ 0 \end{pmatrix},\; \begin{pmatrix} 0 \\ 1 \\ 0 \\ 0 \end{pmatrix},\; \begin{pmatrix} 0 \\ 0 \\ 1 \\ 1 \end{pmatrix},\; \begin{pmatrix} 1 \\ 0 \\ 0 \\ 1 \end{pmatrix}\right),
>$$
>the coordinate transition matrix $P$ and its inverse $P^{-1}$ are:
>$$
>\begin{gather}
>P = \begin{pmatrix} 1 & 0 & 0 & 1 \\ 0 & 1 & 0 & 0 \\ 0 & 0 & 1 & 0 \\ 0 & 0 & 1 & 1 \end{pmatrix}, \qquad P^{-1} = \begin{pmatrix} 1 & 0 & 1 & -1 \\ 0 & 1 & 0 & 0 \\ 0 & 0 & 1 & 0 \\ 0 & 0 & -1 & 1 \end{pmatrix}. \tag{21}
>\end{gather}
>$$
>Direct evaluation gives $(G - \frac{1}{2}I_4) u_3 = u_2$, $(G - \frac{1}{2}I_4) u_2 = u_1$, $(G - \frac{1}{2}I_4) u_1 = 0$, and $G u_4 = -\frac{1}{2} u_4$. Therefore $\mathcal{B}$ is a Jordan basis for $G$ with:
>$$
>\begin{gather}
>J = P^{-1} G P = \begin{pmatrix} \frac{1}{2} & 1 & 0 & 0 \\[1mm] 0 & \frac{1}{2} & 1 & 0 \\[1mm] 0 & 0 & \frac{1}{2} & 0 \\[1mm] 0 & 0 & 0 & -\frac{1}{2} \end{pmatrix} = \operatorname{diag}\!\left(J_3\!\left(\tfrac{1}{2}\right),\; J_1\!\left(-\tfrac{1}{2}\right)\right). \tag{22}
>\end{gather}
>$$
>
>**Step 2 (Closed-Form Jordan Power $J^m$ and Action on $e_3$):**
>By step 2 and step 22, for every integer $m \ge 2$:
>$$
>J_3\!\left(\tfrac{1}{2}\right)^m = \begin{pmatrix} \left(\frac{1}{2}\right)^m & m\left(\frac{1}{2}\right)^{m-1} & \frac{m(m-1)}{2}\left(\frac{1}{2}\right)^{m-2} \\[2mm] 0 & \left(\frac{1}{2}\right)^m & m\left(\frac{1}{2}\right)^{m-1} \\[2mm] 0 & 0 & \left(\frac{1}{2}\right)^m \end{pmatrix} = \left(\frac{1}{2}\right)^m \begin{pmatrix} 1 & 2m & 2m(m-1) \\ 0 & 1 & 2m \\ 0 & 0 & 1 \end{pmatrix},
>$$
>and $J_1\!\left(-\tfrac{1}{2}\right)^m = (-1)^m \left(\frac{1}{2}\right)^m$. From step 21, the Jordan coordinates of the unit initial error $e_3 = (0, 0, 1, 0)^{\mathrm{t}}$ are given by column 3 of $P^{-1}$: $[e_3]_{\mathcal{B}} = (1, 0, 1, -1)^{\mathrm{t}}$, i.e., $e_3 = u_1 + u_3 - u_4$. Applying $J^m$ to $[e_3]_{\mathcal{B}}$ gives:
>$$
>J^m [e_3]_{\mathcal{B}} = \left(\frac{1}{2}\right)^m \begin{pmatrix} 1 + 2m(m-1) \\ 2m \\ 1 \\ (-1)^{m+1} \end{pmatrix}.
>$$
>Multiplying by $P$ from step 21 yields the exact closed-form residual at every iteration $m \ge 1$:
>$$
>\begin{gather}
>G^m e_3 = P J^m [e_3]_{\mathcal{B}} = \left(\frac{1}{2}\right)^m \begin{pmatrix} 1 + 2m(m-1) + (-1)^{m+1} \\[1mm] 2m \\[1mm] 1 \\[1mm] 1 + (-1)^{m+1} \end{pmatrix}. \tag{23}
>\end{gather}
>$$
>
>**Step 3 (Quantify the Transient Amplification Hump Before Decay):**
>Evaluating step 23 at $m = 1, 2, 3, 4, 8$ tracks the exact trajectory of the initial error $e_3$ (whose initial first coordinate is $0$ and Euclidean norm is $1$):
>$$
>\begin{align}
>G^1 e_3 &= \begin{pmatrix} 1 \\ 1 \\ \frac{1}{2} \\ 1 \end{pmatrix}, & G^2 e_3 &= \begin{pmatrix} 1 \\ 1 \\ \frac{1}{4} \\ 0 \end{pmatrix}, & G^3 e_3 &= \begin{pmatrix} \frac{7}{4} \\ \frac{3}{4} \\ \frac{1}{8} \\ \frac{1}{4} \end{pmatrix}, & G^4 e_3 &= \begin{pmatrix} \frac{3}{2} \\ \frac{1}{2} \\ \frac{1}{16} \\ 0 \end{pmatrix}, & G^8 e_3 &= \begin{pmatrix} \frac{7}{16} \\ \frac{1}{16} \\ \frac{1}{256} \\ 0 \end{pmatrix}.
>\end{align}
>$$
>Although every eigenvalue of $G$ has modulus $\frac{1}{2} < 1$, forcing $\lim_{m \to \infty} G^m = 0_{\mathcal{L}(\mathbb{C}^{4, 1})}$, the quadratic binomial factor $2m(m-1)$ generated by the size-$3$ Jordan block $J_3(\frac{1}{2})$ temporarily amplifies the first error component from $0$ to $\frac{7}{4} = 1.75$ at step $m = 3$ before the exponential factor $2^{-m}$ eventually suppresses the polynomial hump for $m \ge 7$.

---
# Chapter Navigation
- **Previous Chapter:** [[Chapter 2 - Generalized Eigenspace Decomposition]]
- **Module Overview:** [[Chapter 1 - Generalized Eigenvectors and Nilpotent Operators]]
