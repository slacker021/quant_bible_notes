---
dg-publish: true
---
# Commuting Operators
Unlike scalar multiplication in $\mathbb{R}$ or $\mathbb{C}$, operator composition in $\mathcal{L}(V)$ fails to commute whenever $\dim V \ge 2$ ([[Proof of Noncommutativity of the Operator Space in Dimension Exceeding One]]); indeed, only scalar multiples $\lambda I_V$ commute with every operator on $V$ ([[Proof of Center of the Operator Algebra]]). When two or more operators *do* happen to commute, however, their spectral geometries lock together: every eigenspace, polynomial null space, and polynomial range of one operator becomes invariant under the other, unlocking simultaneous diagonalization of diagonalizable families, common eigenvectors and simultaneous upper-triangularization over $\mathbb{C}$, and exact spectral additivity and multiplicativity.

Throughout this chapter, $\mathbb{F}$ denotes either $\mathbb{R}$ or $\mathbb{C}$ in the sense of [[Chapter 1 - Scalar Fields and Coordinate Spaces]], $V$ denotes a vector space over $\mathbb{F}$ (assumed finite-dimensional whenever matrix representations or dimensions are invoked), and $\mathcal{L}(V)$, $I_V$, $\sigma(T)$, $p(T)$, $p_T$, $\mathcal{M}\big(T, (v_1, \dots, v_n)\big)$, and $E(\lambda, T)$ retain their meanings from [[Chapter 1 - Vector Space of Linear Maps]], [[Chapter 1 - Invariant Subspaces]], [[Chapter 2 - The Minimal Polynomial]], [[Chapter 3 - Upper-Triangular Matrices]], and [[Chapter 4 - Diagonalizable Operators]]. Building upon [[Chapter 3 - Subspaces, Sums, and Direct Sums]], [[Chapter 1 - Span and Linear Independence]], [[Chapter 2 - Bases]], [[Chapter 3 - Dimension]], [[Chapter 2 - Null Spaces and Ranges]], [[Chapter 3 - Matrices]], [[Chapter 4 - Invertibility and Isomorphisms]], [[Chapter 6 - Duality]], [[Chapter 1 - Polynomials and Factorization]], and Chapters 1–4 of Module 5, this chapter formalizes commutativity and the commutator bracket, establishes matrix and dual equivalences, proves subspace invariance and simultaneous diagonalizability for pairs and arbitrary families, derives common-eigenvector and simultaneous upper-triangular canonical forms over $\mathbb{C}$, and characterizes the spectra and joint range defects of commuting complex operators.

---
# Commutativity, the Commutator Bracket, and Equivalences

### Commuting Operators, Matrices, and the Commutator Bracket
Two operators on the same space (or two square matrices of identical size) *commute* when their composition order is interchangeable, and an entire family of operators commutes when every pair within it does:
$$
\begin{align}
& \textbf{Definition: Commuting Operators and Commuting Matrices} \\[5mm]
& \quad \text{1. \textit{Commuting Operators:}} \quad \text{Let } V \text{ be a vector space over } \mathbb{F}. \text{ Two linear operators } S, T \in \mathcal{L}(V) \\[2mm]
& \qquad \text{are said to \textit{commute} if } ST = TS. \\[3.5mm]
& \quad \text{2. \textit{Commuting Matrices:}} \quad \text{Let } n \ge 0 \text{ be a nonnegative integer. Two square matrices } A, B \in \mathbb{F}^{n, n} \\[2mm]
& \qquad \text{are said to \textit{commute} if } AB = BA \text{ (where the empty } 0\text{-by-}0 \text{ matrix commutes with itself vacuously).} \\[3.5mm]
& \quad \text{3. \textit{Pairwise Commuting Family:}} \quad \text{A subset } \mathcal{E} \subseteq \mathcal{L}(V) \text{ is called \textit{pairwise commuting} if } ST = TS \\[2mm]
& \qquad \text{for every } S, T \in \mathcal{E}.
\end{align}
$$

Two canonical sources of commutativity arise immediately from Module 5 Chapter 1: the identity operator $I_V$ (and more generally every scalar operator $\lambda I_V$, forming the center of $\mathcal{L}(V)$ by [[Proof of Center of the Operator Algebra]]) commutes with every $T \in \mathcal{L}(V)$, and for any fixed $T \in \mathcal{L}(V)$ and polynomials $p, q \in \mathcal{P}(\mathbb{F})$, the polynomial operators $p(T)$ and $q(T)$ commute by *Theorem: Linearity, Multiplicativity, and Similarity Equivariance of Operator Polynomial Evaluation* in [[Chapter 1 - Invariant Subspaces]]. To measure the exact failure of two operators or matrices to commute, introduce their *commutator bracket*:
$$
\begin{align}
& \textbf{Definition: Commutator Bracket of Linear Operators} \\[5mm]
& \quad \text{1. Let } V \text{ be a vector space over } \mathbb{F} \text{ and let } S, T \in \mathcal{L}(V). \text{ The \textit{commutator} (or \textit{commutator bracket})} \\[2mm]
& \qquad \text{of } S \text{ and } T \text{ is the linear operator } [S, T] \in \mathcal{L}(V) \text{ defined by:} \\[3.5mm]
& \qquad \qquad [S, T] := ST - TS. \\[3.5mm]
& \quad \text{2. Analogously, for any integer } n \ge 0 \text{ and } A, B \in \mathbb{F}^{n, n}\text{, the \textit{matrix commutator} is:} \\[3.5mm]
& \qquad \qquad [A, B] := AB - BA \in \mathbb{F}^{n, n}.
\end{align}
$$

In particular, $S$ and $T$ commute if and only if $[S, T] = 0_{\mathcal{L}(V)}$, and $A$ and $B$ commute if and only if $[A, B] = 0_{\mathbb{F}^{n, n}}$. Even though operator multiplication is not commutative, the commutator bracket obeys rigid bilinear, alternating, derivation, and cyclic *Jacobi* laws that match matrix commutators in any basis:
$$
\begin{align}
& \textbf{Proposition: Algebraic Laws of the Commutator Bracket} \\[5mm]
& \quad \text{Let } V \text{ be a vector space over } \mathbb{F}\text{, let } R, S, T, U \in \mathcal{L}(V)\text{, and let } c_1, c_2 \in \mathbb{F}. \text{ Then:} \\[3.5mm]
& \qquad \text{1. \textit{Bilinearity:}} \quad [c_1 R + c_2 S, T] = c_1[R, T] + c_2[S, T] \quad \text{and} \quad [R, c_1 S + c_2 T] = c_1[R, S] + c_2[R, T]. \\[2mm]
& \qquad \text{2. \textit{Alternating and Antisymmetry:}} \quad [S, S] = 0_{\mathcal{L}(V)} \quad \text{and} \quad [S, T] = -[T, S]. \\[2mm]
& \qquad \text{3. \textit{Leibniz Derivation Rules:}} \quad [S, TU] = [S, T]U + T[S, U] \quad \text{and} \quad [ST, U] = S[T, U] + [S, U]T. \\[2mm]
& \qquad \text{4. \textit{Jacobi Identity:}} \quad [R, [S, T]] + [S, [T, R]] + [T, [R, S]] = 0_{\mathcal{L}(V)}. \\[2mm]
& \qquad \text{5. \textit{Matrix Correspondence:}} \quad \text{If } V \text{ is finite-dimensional with basis } v_1, \dots, v_n \text{ (empty if } \dim V = 0\text{), then} \\[3.5mm]
& \qquad \qquad \mathcal{M}\big([S, T], (v_1, \dots, v_n)\big) = \big[\mathcal{M}\big(S, (v_1, \dots, v_n)\big),\; \mathcal{M}\big(T, (v_1, \dots, v_n)\big)\big].
\end{align}
$$
(see [[Proof of Algebraic Laws of the Commutator Bracket]])

### Matrix and Dual Equivalences of Commutativity
Because both matrix representation in a fixed basis and dualization $T \mapsto T'$ are vector-space isomorphisms reversing or preserving composition order in a controlled way, commutativity of operators on a finite-dimensional space is equivalent both to commutativity of their matrices in a single common basis and to commutativity of their dual operators on $V'$:
$$
\begin{align}
& \textbf{Proposition: Matrix and Dual Equivalence of Commutativity} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional vector space over } \mathbb{F} \text{ with } n := \dim V \ge 0\text{, let } S, T \in \mathcal{L}(V)\text{,} \\[2mm]
& \quad \text{and let } v_1, \dots, v_n \text{ be a basis of } V \text{ (empty when } n = 0\text{). Then the following three conditions are equivalent:} \\[3.5mm]
& \qquad \text{(a) } S \text{ and } T \text{ commute (}ST = TS\text{).} \\[2mm]
& \qquad \text{(b) } \mathcal{M}\big(S, (v_1, \dots, v_n)\big) \text{ and } \mathcal{M}\big(T, (v_1, \dots, v_n)\big) \text{ commute.} \\[2mm]
& \qquad \text{(c) The dual operators } S', T' \in \mathcal{L}(V') \text{ commute (}S' T' = T' S'\text{).}
\end{align}
$$
(see [[Proof of Matrix and Dual Equivalence of Commutativity]])

---
# Invariance and Simultaneous Diagonalizability

### Invariance of Eigenspaces, Null Spaces, and Ranges
The single structural mechanism driving almost every theorem about commuting operators is subspace preservation: whenever $S$ and $T$ commute, $T$ commutes with every polynomial $p(S)$ in $S$ and therefore maps every eigenspace, polynomial null space, and polynomial range of $S$ back into itself:
$$
\begin{align}
& \textbf{Proposition: Subspace Invariance under Commuting Operators} \\[5mm]
& \quad \text{Let } V \text{ be a vector space over } \mathbb{F}\text{, let } S, T \in \mathcal{L}(V) \text{ commute (}ST = TS\text{), let } \lambda \in \mathbb{F}\text{,} \\[2mm]
& \quad \text{and let } p \in \mathcal{P}(\mathbb{F}). \text{ Then:} \\[3.5mm]
& \qquad \text{1. The eigenspace } E(\lambda, S) \text{ is invariant under } T. \\[2mm]
& \qquad \text{2. The null space } \operatorname{null} p(S) \text{ is invariant under } T. \\[2mm]
& \qquad \text{3. The range } \operatorname{range} p(S) \text{ is invariant under } T.
\end{align}
$$
(see [[Proof of Subspace Invariance under Commuting Operators]])

Setting $S = T$ in *Proposition: Subspace Invariance under Commuting Operators* recovers *Proposition: Invariance of Null Spaces, Ranges, and Subspaces under Operator Polynomials* in [[Chapter 1 - Invariant Subspaces]] for $\operatorname{null} p(T)$ and $\operatorname{range} p(T)$. Here, however, the invariance crosses between *distinct* operators $S$ and $T$, preventing $T$ from scattering vectors out of the eigenspace slices of $S$.

### Simultaneous Diagonalizability for Pairs and Arbitrary Families
By *Theorem: Equivalent Geometric Characterizations of Diagonalizability* ([[Chapter 4 - Diagonalizable Operators]]), a single diagonalizable operator $S$ splits $V$ as a direct sum $V = E(\lambda_1, S) \oplus \cdots \oplus E(\lambda_m, S)$. If a second diagonalizable operator $T$ commutes with $S$, *Proposition: Subspace Invariance under Commuting Operators* forces each slice $E(\lambda_k, S)$ to be $T$-invariant, and *Theorem: Restriction, Invariant Lattice, Quotient, and Dual Diagonalizability* ([[Chapter 4 - Diagonalizable Operators]]) certifies that $T|_{E(\lambda_k, S)}$ remains diagonalizable, supplying a basis of joint eigenvectors inside each eigenspace slice. By exploiting the finite dimensionality of $\mathcal{L}(V)$ ($\dim \mathcal{L}(V) = (\dim V)^2$), this pairwise argument extends seamlessly to arbitrary—even uncountably infinite—pairwise commuting families of diagonalizable operators:
$$
\begin{align}
& \textbf{Theorem: Simultaneous Diagonalizability of Commuting Families} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional vector space over } \mathbb{F}. \text{ Then:} \\[3.5mm]
& \qquad \text{1. \textit{Pairwise Case:}} \quad \text{Two diagonalizable operators } S, T \in \mathcal{L}(V) \text{ have diagonal matrices with respect to} \\[2mm]
& \qquad \quad \text{a common basis of } V \text{ if and only if } S \text{ and } T \text{ commute (}ST = TS\text{).} \\[3.5mm]
& \qquad \text{2. \textit{Arbitrary Family Case:}} \quad \text{Let } \mathcal{E} \subseteq \mathcal{L}(V) \text{ be an arbitrary (possibly empty or infinite) subset} \\[2mm]
& \qquad \quad \text{consisting of diagonalizable operators. Then there exists a basis of } V \text{ with respect to which every} \\[2mm]
& \qquad \quad \text{operator in } \mathcal{E} \text{ has a diagonal matrix if and only if } \mathcal{E} \text{ is pairwise commuting (}ST = TS \text{ for all } S, T \in \mathcal{E}\text{).}
\end{align}
$$
(see [[Proof of Simultaneous Diagonalizability of Commuting Families]])

```easy-tikz
title $\text{Commuting Operator } T \text{ Preserving Eigenspace Slices } E(\lambda_k, S)$
xlabel $x_1$
ylabel $x_2$
show x from -1.0 to 6.8 and y from -0.8 to 4.8
axes in the middle
equal scale
size 12 x 8
draw a line from (-0.9, -0.3) to (6.3, 2.1) in teal, dashed
draw a line from (-0.35, -0.7) to (2.25, 4.5) in orange, dashed
draw an arrow from (0.0, 0.0) to (2.4, 0.8) in teal, very thick
draw an arrow from (2.4, 0.8) to (5.1, 1.7) in teal, thick
draw an arrow from (0.0, 0.0) to (0.9, 1.8) in orange, very thick
draw an arrow from (0.9, 1.8) to (1.8, 3.6) in orange, thick
mark (2.4, 0.8), in teal, large
mark (5.1, 1.7), in teal, large
mark (0.9, 1.8), in orange, large
mark (1.8, 3.6), in orange, large
write "$E(\\lambda_1, S)$" at (6.0, 2.25) in teal, above
write "$E(\\lambda_2, S)$" at (2.05, 4.25) in orange, right
write "$v_1$" at (2.3, 0.45) in teal, below
write "$Tv_1 = \\mu_1 v_1 \\in E(\\lambda_1, S)$" at (4.85, 1.3) in teal, below
write "$v_2$" at (0.55, 1.8) in orange, left
write "$Tv_2 = \\mu_2 v_2 \\in E(\\lambda_2, S)$" at (1.55, 3.55) in orange, left
```

>[!danger]+ Intuition: Refining Coarse Eigenspaces Without Crossing Slices
>An operator $S$ with a repeated eigenvalue $\lambda_k$ ($\dim E(\lambda_k, S) \ge 2$) leaves a degree of rotational freedom inside $E(\lambda_k, S)$: any basis of $E(\lambda_k, S)$ diagonalizes $S|_{E(\lambda_k, S)}$. When $T$ commutes with $S$, *Proposition: Subspace Invariance under Commuting Operators* prevents $T$ from mapping vectors out of $E(\lambda_k, S)$, so diagonalizing $T|_{E(\lambda_k, S)}$ merely selects a *preferred* basis inside each slice without disturbing the diagonal action of $S$.

>[!warning]+ Warning: What Commutativity Does Not Guarantee
>Even when $S, T \in \mathcal{L}(V)$ commute and are simultaneously diagonalizable, two natural assumptions fail in general:
>1. **Disjoint Spectra:** Commuting operators need not share any *eigenvalues*—only *eigenvectors*. For example, $S := 2I_V$ and $T := 5I_V$ commute on any nonzero space $V$ with $\sigma(S) = \{2\}$ and $\sigma(T) = \{5\}$ completely disjoint, even though every nonzero vector in $V$ is a common eigenvector.
>2. **Distinct Invariant Subspace Lattices:** A subspace invariant under $S$ need not be invariant under $T$, and vice versa. On $\mathbb{F}^4$, define commuting diagonal operators by $S(x_1, x_2, x_3, x_4) := (x_1, x_2, 2x_3, 3x_4)$ and $T(x_1, x_2, x_3, x_4) := (4x_1, 5x_2, 6x_3, 6x_4)$. Because $ST = TS$ in the standard basis, both commute. Yet $U_1 := \operatorname{span}(e_1 + e_2)$ satisfies $S(e_1 + e_2) = e_1 + e_2 \in U_1$ ($S$-invariant) while $T(e_1 + e_2) = 4e_1 + 5e_2 \notin U_1$ (not $T$-invariant); symmetrically, $U_2 := \operatorname{span}(e_3 + e_4)$ satisfies $T(e_3 + e_4) = 6(e_3 + e_4) \in U_2$ ($T$-invariant) while $S(e_3 + e_4) = 2e_3 + 3e_4 \notin U_2$ (not $S$-invariant).

---
# Common Eigenvectors and Simultaneous Triangularization over $\mathbb{C}$

### Common Eigenvectors for Commuting Complex Families
Over $\mathbb{C}$, non-diagonalizable commuting operators need not admit a common eigenbasis, because neither operator need have an eigenbasis at all. Nevertheless, because every operator on a finite-dimensional nonzero complex vector space possesses at least one eigenvalue (*Theorem: Existence of Eigenvalues on Finite-Dimensional Complex Vector Spaces* in [[Chapter 2 - The Minimal Polynomial]]), restricting $T$ to a single nonzero eigenspace $E(\lambda, S)$ immediately yields a *common eigenvector*—a conclusion that extends via finite dimensionality of $\mathcal{L}(V)$ to any pairwise commuting subset of $\mathcal{L}(V)$:
$$
\begin{align}
& \textbf{Theorem: Common Eigenvector for Complex Commuting Families} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional nonzero complex vector space (}\dim V \ge 1\text{). Then:} \\[3.5mm]
& \qquad \text{1. \textit{Pairwise Case:}} \quad \text{Every pair of commuting operators } S, T \in \mathcal{L}(V) \text{ has a common eigenvector;} \\[2mm]
& \qquad \quad \text{that is, there exist } v \in V \setminus \{0_V\} \text{ and } \alpha, \beta \in \mathbb{C} \text{ such that } Sv = \alpha v \text{ and } Tv = \beta v. \\[3.5mm]
& \qquad \text{2. \textit{Arbitrary Family Case:}} \quad \text{For every (possibly infinite) pairwise commuting subset } \mathcal{E} \subseteq \mathcal{L}(V)\text{,} \\[2mm]
& \qquad \quad \text{there exists a vector } v \in V \setminus \{0_V\} \text{ that is an eigenvector of } T \text{ for every } T \in \mathcal{E}.
\end{align}
$$
(see [[Proof of Common Eigenvector for Complex Commuting Families]])

### Simultaneous Upper-Triangularizability and Mixed Canonical Form
Splitting $V = \operatorname{span}(v_1) \oplus W$ along a common eigenvector $v_1$ of a commuting family $\mathcal{E} \subseteq \mathcal{L}(V)$ and projecting onto $W$ preserves pairwise commutativity on the $(n - 1)$-dimensional complement $W$, enabling an inductive proof that every commuting pair—and indeed every arbitrary pairwise commuting family—of complex operators admits a single basis making all matrices simultaneously upper triangular:
$$
\begin{align}
& \textbf{Theorem: Simultaneous Upper-Triangularizability over C} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional complex vector space with } \dim V \ge 0. \text{ Then:} \\[3.5mm]
& \qquad \text{1. \textit{Pairwise Case:}} \quad \text{For every pair of commuting operators } S, T \in \mathcal{L}(V)\text{, there exists a basis of } V \\[2mm]
& \qquad \quad \text{with respect to which both } S \text{ and } T \text{ have upper-triangular matrices.} \\[3.5mm]
& \qquad \text{2. \textit{Arbitrary Family Case:}} \quad \text{For every (possibly empty or infinite) pairwise commuting subset } \mathcal{E} \subseteq \mathcal{L}(V)\text{,} \\[2mm]
& \qquad \quad \text{there exists a basis of } V \text{ with respect to which every operator in } \mathcal{E} \text{ has an upper-triangular matrix.}
\end{align}
$$
(see [[Proof of Simultaneous Upper-Triangularizability over C]])

When one of two commuting complex operators is diagonalizable while the other is arbitrary (possibly defective), combining eigenspace invariance with single-operator complex upper-triangularization (*Theorem: Complex Upper- and Lower-Triangularizability* in [[Chapter 3 - Upper-Triangular Matrices]]) yields a sharper *mixed* canonical form:
$$
\begin{align}
& \textbf{Proposition: Mixed Diagonal and Upper-Triangular Canonical Form} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional complex vector space, let } S, T \in \mathcal{L}(V) \text{ commute (}ST = TS\text{),} \\[2mm]
& \quad \text{and suppose } S \text{ is diagonalizable. Then there exists a basis of } V \text{ with respect to which} \\[2mm]
& \quad \mathcal{M}(S) \text{ is diagonal and } \mathcal{M}(T) \text{ is upper triangular.}
\end{align}
$$
(see [[Proof of Mixed Diagonal and Upper-Triangular Canonical Form]])

---
# Spectra and Joint Range Defects of Commuting Operators

### Eigenvalues of Sums and Products over $\mathbb{C}$
Because *Proposition: Subalgebra and Inverse Closure of Upper-Triangular Matrices* ([[Chapter 3 - Upper-Triangular Matrices]]) guarantees that sums and products of upper-triangular matrices remain upper triangular with entrywise sums and products on the main diagonal, placing commuting complex operators $S$ and $T$ into a single simultaneous upper-triangular basis locks every eigenvalue of $S + T$ and $ST$ to paired diagonal entries:
$$
\begin{align}
& \textbf{Theorem: Eigenvalues of Sums and Products of Commuting Operators} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional complex vector space and let } S, T \in \mathcal{L}(V) \text{ commute (}ST = TS\text{). Then:} \\[3.5mm]
& \qquad \text{1. Every eigenvalue of } S + T \text{ equals } \alpha + \beta \text{ for some } \alpha \in \sigma(S) \text{ and } \beta \in \sigma(T) \text{;} \\[2mm]
& \qquad \quad \text{that is, } \sigma(S + T) \subseteq \{\alpha + \beta : \alpha \in \sigma(S),\; \beta \in \sigma(T)\}. \\[3.5mm]
& \qquad \text{2. Every eigenvalue of } ST \text{ equals } \alpha \beta \text{ for some } \alpha \in \sigma(S) \text{ and } \beta \in \sigma(T) \text{;} \\[2mm]
& \qquad \quad \text{that is, } \sigma(ST) \subseteq \{\alpha \beta : \alpha \in \sigma(S),\; \beta \in \sigma(T)\}.
\end{align}
$$
(see [[Proof of Eigenvalues of Sums and Products of Commuting Operators]])

```easy-tikz
title $\text{Aligned Invariant Flag } V_k \text{ and Diagonal Extraction for } S + T \text{ and } ST$
xlabel $x_1$
ylabel $x_2$
show x from 0.0 to 13.0 and y from 0.0 to 6.8
axes on the edges
equal scale
size 12 x 8
draw a segment from (0.5, 5.3) to (4.5, 5.3) in teal, very thick
draw a segment from (0.5, 3.6) to (4.5, 3.6) in orange, very thick
draw a segment from (0.5, 1.9) to (4.5, 1.9) in purple, very thick
mark (0.5, 5.3), in teal, large
mark (0.5, 3.6), in orange, large
mark (0.5, 1.9), in purple, large
write "$V_1 = \\operatorname{span}(v_1)$" at (2.5, 5.65) in teal, above
write "$V_k = \\operatorname{span}(v_1, \\dots, v_k)$" at (2.5, 3.95) in orange, above
write "$V_n = \\operatorname{span}(v_1, \\dots, v_n)$" at (2.5, 2.25) in purple, above
write "$S(V_k) \\subseteq V_k,\\; T(V_k) \\subseteq V_k$" at (2.5, 0.75) in black, above
draw an arrow from (2.5, 5.2) to (2.5, 4.35) in teal, dashed
draw an arrow from (2.5, 3.5) to (2.5, 2.65) in orange, dashed
draw a segment from (5.6, 3.8) to (5.6, 5.9) in teal, very thick
draw a segment from (7.8, 3.8) to (7.8, 5.9) in teal, very thick
draw a segment from (5.6, 5.9) to (5.85, 5.9) in teal, very thick
draw a segment from (7.55, 5.9) to (7.8, 5.9) in teal, very thick
draw a segment from (5.6, 3.8) to (5.85, 3.8) in teal, very thick
draw a segment from (7.55, 3.8) to (7.8, 3.8) in teal, very thick
draw a segment from (6.0, 5.5) to (7.4, 4.1) in teal, dashed
write "$\\mathcal{M}(S):\\; \\alpha_k$" at (6.7, 6.1) in teal, above
write "$0$" at (6.15, 4.2) in teal, above
write "$*$" at (7.2, 5.2) in teal, above
draw a segment from (8.8, 3.8) to (8.8, 5.9) in orange, very thick
draw a segment from (11.0, 3.8) to (11.0, 5.9) in orange, very thick
draw a segment from (8.8, 5.9) to (9.05, 5.9) in orange, very thick
draw a segment from (10.75, 5.9) to (11.0, 5.9) in orange, very thick
draw a segment from (8.8, 3.8) to (9.05, 3.8) in orange, very thick
draw a segment from (10.75, 3.8) to (11.0, 3.8) in orange, very thick
draw a segment from (9.2, 5.5) to (10.6, 4.1) in orange, dashed
write "$\\mathcal{M}(T):\\; \\beta_k$" at (9.9, 6.1) in orange, above
write "$0$" at (9.35, 4.2) in orange, above
write "$*$" at (10.4, 5.2) in orange, above
draw an arrow from (6.7, 3.6) to (8.0, 2.8) in teal, thick
draw an arrow from (9.9, 3.6) to (8.6, 2.8) in orange, thick
draw a segment from (7.0, 0.6) to (7.0, 2.6) in purple, very thick
draw a segment from (9.6, 0.6) to (9.6, 2.6) in purple, very thick
draw a segment from (7.0, 2.6) to (7.25, 2.6) in purple, very thick
draw a segment from (9.35, 2.6) to (9.6, 2.6) in purple, very thick
draw a segment from (7.0, 0.6) to (7.25, 0.6) in purple, very thick
draw a segment from (9.35, 0.6) to (9.6, 0.6) in purple, very thick
draw a segment from (7.4, 2.2) to (9.2, 0.9) in purple, dashed
write "$\\alpha_k + \\beta_k,\\; \\alpha_k \\beta_k$" at (8.3, 1.45) in purple, above
write "$0$" at (7.55, 0.9) in purple, above
write "$\\mathcal{M}(S+T),\\; \\mathcal{M}(ST)$" at (10.0, 1.35) in purple, right
```

>[!info]+ Remark: Strict Inclusion in Spectral Sum and Product Sets
>The inclusions in *Theorem: Eigenvalues of Sums and Products of Commuting Operators* can be strict, because $\sigma(S + T) = \{\alpha_k + \beta_k : 1 \le k \le n\}$ and $\sigma(ST) = \{\alpha_k \beta_k : 1 \le k \le n\}$ pair diagonal entries at the *same* basis index $k$ rather than across all Cartesian combinations $(\alpha_j, \beta_k)$. On $\mathbb{C}^2$, the commuting operators $S(z_1, z_2) := (z_1, 0)$ and $T(z_1, z_2) := (0, z_2)$ have $\sigma(S) = \sigma(T) = \{0, 1\}$, whereas $S + T = I_{\mathbb{C}^2}$ has $\sigma(S + T) = \{1\} \subsetneq \{0, 1, 2\}$ and $ST = 0_{\mathcal{L}(\mathbb{C}^2)}$ has $\sigma(ST) = \{0\} \subsetneq \{0, 1\}$.

### Joint Range Defect via Duality
Dualizing a commuting complex pair $S, T \in \mathcal{L}(V)$ produces a commuting dual pair $S', T' \in \mathcal{L}(V')$ (*Proposition: Matrix and Dual Equivalence of Commutativity*). Extracting a common eigenvector $\varphi \in V' \setminus \{0_{V'}\}$ of $S'$ and $T'$ via *Theorem: Common Eigenvector for Complex Commuting Families* places $\varphi$ in the joint annihilator of $\operatorname{range}(S - \alpha I_V)$ and $\operatorname{range}(T - \lambda I_V)$, forcing the sum of those two ranges to remain strictly smaller than $V$:
$$
\begin{align}
& \textbf{Corollary: Joint Range Defect of Commuting Complex Operators} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional nonzero complex vector space (}\dim V \ge 1\text{) and let } S, T \in \mathcal{L}(V) \\[2mm]
& \quad \text{commute (}ST = TS\text{). Then there exist scalars } \alpha, \lambda \in \mathbb{C} \text{ such that:} \\[3.5mm]
& \qquad \qquad \operatorname{range}(S - \alpha I_V) + \operatorname{range}(T - \lambda I_V) \neq V.
\end{align}
$$
(see [[Proof of Joint Range Defect of Commuting Complex Operators]])

>[!warning]+ Warning: Failure Over $\mathbb{R}$, Failure Without Commutativity, and Diagonal vs. Upper-Triangular Matrices
>1. **Failure of Spectral Additivity and Multiplicativity Over $\mathbb{R}$:** *Theorem: Eigenvalues of Sums and Products of Commuting Operators* fails on real vector spaces even when $\sigma(S)$ and $\sigma(T)$ are nonempty. On $\mathbb{R}^3$, define $S(x, y, z) := (-y, x, z)$ and $T(x, y, z) := (y, -x, 2z)$. Direct computation gives $(ST)(x, y, z) = (x, y, 2z) = (TS)(x, y, z)$ and $(S + T)(x, y, z) = (0, 0, 3z)$. Because a $90^\circ$ rotation in the $(x, y)$-plane has no real eigenvalues, $\sigma(S) = \{1\}$ and $\sigma(T) = \{2\}$; yet $\sigma(S + T) = \{0, 3\}$ contains $0 \neq 1 + 2$, and $\sigma(ST) = \{1, 2\}$ contains $1 \neq 1 \cdot 2$.
>2. **Failure Without Commutativity Over $\mathbb{C}$:** On $\mathbb{C}^2$, define non-commuting operators $S(z_1, z_2) := (z_1 + z_2, z_2)$ and $T(z_1, z_2) := (z_1, z_1 + z_2)$, whose standard-basis matrices $A = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ and $B = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$ are triangular with $\sigma(S) = \sigma(T) = \{1\}$. Because $A + B = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$ satisfies $(A + B)(1, -1)^{\mathrm{t}} = 1(1, -1)^{\mathrm{t}}$, $1 \in \sigma(S + T)$ even though $1 + 1 = 2$ is the sole sum of eigenvalues; likewise, $AB = \begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix}$ has eigenvalues $\frac{3 \pm \sqrt{5}}{2} \notin \{1 \cdot 1\} = \{1\}$.
>3. **Diagonal Plus Upper-Triangular Matrices Need Not Commute:** In *Proposition: Mixed Diagonal and Upper-Triangular Canonical Form*, the basis making $S$ diagonal and $T$ upper triangular must be chosen specifically from the commutativity hypothesis $ST = TS$. In general, a diagonal matrix $D$ and an upper-triangular matrix $U$ of the same size need not commute: for $D := \begin{pmatrix} 1 & 0 \\ 0 & 2 \end{pmatrix}$ and $U := \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$, $[D, U] = DU - UD = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix} - \begin{pmatrix} 0 & 2 \\ 0 & 0 \end{pmatrix} = \begin{pmatrix} 0 & -1 \\ 0 & 0 \end{pmatrix} \neq 0_{\mathbb{F}^{2, 2}}$.

---
# Worked Examples Across Physics, Engineering, Chemistry, Computing, and Finance

>[!example]- Example: Composite Discrete Quantum Observable Algebra and Non-Commuting Obstruction (Physics)
>Consider a finite-dimensional complex state space $V = \mathbb{C}^4$ representing two coupled two-level discrete sites, equipped with two linear observable operators $S, T \in \mathcal{L}(\mathbb{C}^4)$ and a third shift observable $R \in \mathcal{L}(\mathbb{C}^4)$ defined by:
>$$
>\begin{align}
>S(z_1, z_2, z_3, z_4) &:= (z_1, z_4, z_3, z_2), \tag{1} \\[2mm]
>T(z_1, z_2, z_3, z_4) &:= (2z_1 + z_3,\; 3z_2,\; z_1 + 2z_3,\; 3z_4), \tag{2} \\[2mm]
>R(z_1, z_2, z_3, z_4) &:= (z_2, z_1, z_4, z_3). \tag{3}
>\end{align}
>$$
>Verify that $[S, T] = 0_{\mathcal{L}(\mathbb{C}^4)}$, construct a simultaneous eigenbasis for $S$ and $T$ using *Theorem: Simultaneous Diagonalizability of Commuting Families*, and prove via $[S, R]$ that $S$ and $R$ admit no common eigenbasis.
>
>**Step 1 (Verify Commutativity $[S, T] = 0_{\mathcal{L}(\mathbb{C}^4)}$):**
>Evaluating $ST$ and $TS$ on an arbitrary vector $z = (z_1, z_2, z_3, z_4) \in \mathbb{C}^4$ via step 1 and step 2 yields:
>$$
>\begin{align}
>(ST)(z_1, z_2, z_3, z_4) &= S(2z_1 + z_3, 3z_2, z_1 + 2z_3, 3z_4) = (2z_1 + z_3,\; 3z_4,\; z_1 + 2z_3,\; 3z_2), \tag{4} \\[2mm]
>(TS)(z_1, z_2, z_3, z_4) &= T(z_1, z_4, z_3, z_2) = (2z_1 + z_3,\; 3z_4,\; z_1 + 2z_3,\; 3z_2). \tag{5}
>\end{align}
>$$
>Comparison of step 4 and step 5 establishes $[S, T] = ST - TS = 0_{\mathcal{L}(\mathbb{C}^4)}$.
>
>**Step 2 (Decompose $\mathbb{C}^4$ into $S$-Eigenspaces and Diagonalize $T$ on Each Slice):**
>Because $S^2 = I_{\mathbb{C}^4}$ and $S \neq \pm I_{\mathbb{C}^4}$, *Theorem: Minimal-Polynomial Characterization of Diagonalizability* ([[Chapter 4 - Diagonalizable Operators]]) guarantees that $S$ is diagonalizable with $p_S(z) = (z - 1)(z + 1)$ and $\sigma(S) = \{1, -1\}$. Direct inspection of step 1 gives:
>$$
>\begin{gather}
>E(1, S) = \operatorname{span}\big((1, 0, 0, 0),\; (0, 0, 1, 0),\; (0, 1, 0, 1)\big), \qquad E(-1, S) = \operatorname{span}\big((0, 1, 0, -1)\big). \tag{6}
>\end{gather}
>$$
>By *Proposition: Subspace Invariance under Commuting Operators*, both $E(1, S)$ and $E(-1, S)$ in step 6 are $T$-invariant:
>- On the $1$-dimensional slice $E(-1, S)$, $T(0, 1, 0, -1) = (0, 3, 0, -3) = 3(0, 1, 0, -1)$ immediately provides the joint eigenvector $v_4 := (0, 1, 0, -1)$ with eigenvalues $-1$ (for $S$) and $3$ (for $T$).
>- On the $3$-dimensional slice $E(1, S)$, $T$ maps $(0, 1, 0, 1) \mapsto 3(0, 1, 0, 1)$ and acts on $(1, 0, 0, 0)$ and $(0, 0, 1, 0)$ by $(1, 0, 0, 0) \mapsto (2, 0, 1, 0)$ and $(0, 0, 1, 0) \mapsto (1, 0, 2, 0)$. Forming the sum and difference yields $v_1 := (1, 0, 1, 0)$ ($T v_1 = (3, 0, 3, 0) = 3 v_1$), $v_2 := (1, 0, -1, 0)$ ($T v_2 = (1, 0, -1, 0) = 1 \cdot v_2$), and $v_3 := (0, 1, 0, 1)$ ($T v_3 = 3 v_3$).
>
>Because $\dim E(1, S) + \dim E(-1, S) = 3 + 1 = 4$, $(v_1, v_2, v_3, v_4)$ is a simultaneous eigenbasis of $\mathbb{C}^4$ satisfying:
>$$
>\begin{gather}
>\mathcal{M}\big(S, (v_1, v_2, v_3, v_4)\big) = \begin{pmatrix} 1 & 0 & 0 & 0 \\ 0 & 1 & 0 & 0 \\ 0 & 0 & 1 & 0 \\ 0 & 0 & 0 & -1 \end{pmatrix}, \qquad \mathcal{M}\big(T, (v_1, v_2, v_3, v_4)\big) = \begin{pmatrix} 3 & 0 & 0 & 0 \\ 0 & 1 & 0 & 0 \\ 0 & 0 & 3 & 0 \\ 0 & 0 & 0 & 3 \end{pmatrix}. \tag{7}
>\end{gather}
>$$
>Notice that $T$ itself is diagonalizable because $p_T(z) = (z - 3)(z - 1)$, matching *Theorem: Simultaneous Diagonalizability of Commuting Families* in step 7.
>
>**Step 3 (Diagnose Simultaneous Non-Diagonalizability of $S$ and $R$):**
>For $R$ in step 3, evaluating $[S, R]$ at $e_1 = (1, 0, 0, 0)$ gives:
>$$
>\begin{gather}
>[S, R](e_1) = S(Re_1) - R(Se_1) = S(e_2) - R(e_1) = e_4 - e_2 = (0, -1, 0, 1) \neq 0_{\mathbb{C}^4}. \tag{8}
>\end{gather}
>$$
>Even though $R$ is also diagonalizable ($R^2 = I_{\mathbb{C}^4}$), step 8 gives $SR \neq RS$, so *Theorem: Simultaneous Diagonalizability of Commuting Families* certifies that no basis of $\mathbb{C}^4$ diagonalizes both $S$ and $R$.

>[!example]- Example: Discrete Circulant Convolution Filters via the Algebraic Fourier Basis (Electrical Engineering)
>In $3$-point discrete circular signal processing on $\mathbb{C}^3$, let $W \in \mathcal{L}(\mathbb{C}^3)$ denote the cyclic shift operator $W(z_0, z_1, z_2) := (z_2, z_0, z_1)$, and define two circular finite-impulse-response filter operators $H_1, H_2 \in \mathcal{L}(\mathbb{C}^3)$ as polynomials in $W$:
>$$
>\begin{gather}
>H_1 := 4I_{\mathbb{C}^3} + 2W - W^2, \qquad H_2 := I_{\mathbb{C}^3} - 3W + 2W^2. \tag{9}
>\end{gather}
>$$
>Simultaneously diagonalize the entire family $\{W, H_1, H_2\}$ via *Theorem: Simultaneous Diagonalizability of Commuting Families*, and verify *Theorem: Eigenvalues of Sums and Products of Commuting Operators* for $H_1 + H_2$ and $H_1 H_2$.
>
>**Step 1 (Verify Pairwise Commutativity and Diagonalizability of $W$):**
>Because $H_1 = p_1(W)$ and $H_2 = p_2(W)$ for $p_1(z) := 4 + 2z - z^2$ and $p_2(z) := 1 - 3z + 2z^2$, *Theorem: Linearity, Multiplicativity, and Similarity Equivariance of Operator Polynomial Evaluation* ([[Chapter 1 - Invariant Subspaces]]) guarantees that $W$, $H_1$, and $H_2$ pairwise commute. Direct evaluation shows $W^3 = I_{\mathbb{C}^3}$, while $I_{\mathbb{C}^3}, W, W^2$ send $(1, 0, 0)$ to $(1, 0, 0), (0, 1, 0), (0, 0, 1)$, so $p_W(z) = z^3 - 1$. Setting $\omega := -\frac{1}{2} + i\frac{\sqrt{3}}{2}$ (satisfying $\omega^3 = 1$ and $\omega^2 + \omega + 1 = 0$), $p_W(z) = (z - 1)(z - \omega)(z - \omega^2)$ has three distinct complex zeros. By *Theorem: Minimal-Polynomial Characterization of Diagonalizability* ([[Chapter 4 - Diagonalizable Operators]]), $W$ is diagonalizable with $\sigma(W) = \{1, \omega, \omega^2\}$, and direct checking yields the three eigenvectors:
>$$
>\begin{gather}
>f_0 := (1, 1, 1), \qquad f_1 := (1, \omega^2, \omega), \qquad f_2 := (1, \omega, \omega^2), \tag{10}
>\end{gather}
>$$
>satisfying $W f_0 = f_0$, $W f_1 = (\omega, 1, \omega^2) = \omega f_1$, and $W f_2 = (\omega^2, 1, \omega) = \omega^2 f_2$.
>
>**Step 2 (Simultaneously Diagonalize $H_1$ and $H_2$ in $(f_0, f_1, f_2)$):**
>Because each eigenspace $E(\omega^k, W) = \operatorname{span}(f_k)$ is $1$-dimensional and invariant under both $H_1$ and $H_2$ by *Proposition: Subspace Invariance under Commuting Operators*, every vector $f_k$ in step 10 is automatically a joint eigenvector of $H_1$ and $H_2$. Using step 9 and $\omega^2 = -1 - \omega$ computes the frequency-domain eigenvalues:
>$$
>\begin{align}
>p_1(1) &= 5, & p_1(\omega) &= 4 + 2\omega - (-1 - \omega) = 5 + 3\omega, & p_1(\omega^2) &= 5 + 3\omega^2, \tag{11} \\[2mm]
>p_2(1) &= 0, & p_2(\omega) &= 1 - 3\omega + 2(-1 - \omega) = -1 - 5\omega, & p_2(\omega^2) &= -1 - 5\omega^2. \tag{12}
>\end{align}
>$$
>Hence in the algebraic Fourier basis $B := (f_0, f_1, f_2)$, step 11 and step 12 give:
>$$
>\begin{gather}
>\mathcal{M}(H_1, B) = \operatorname{diag}(5,\; 5 + 3\omega,\; 5 + 3\omega^2), \qquad \mathcal{M}(H_2, B) = \operatorname{diag}(0,\; -1 - 5\omega,\; -1 - 5\omega^2). \tag{13}
>\end{gather}
>$$
>
>**Step 3 (Verify Spectral Additivity and Multiplicativity on $H_1 + H_2$ and $H_1 H_2$):**
>Computing the cascade sum and product directly in $\mathcal{L}(\mathbb{C}^3)$ using $W^3 = I_{\mathbb{C}^3}$ and $W^4 = W$ gives $H_1 + H_2 = 5I_{\mathbb{C}^3} - W + W^2$ and $H_1 H_2 = 11I_{\mathbb{C}^3} - 12W + W^2$. Evaluating at $\omega^k$ via step 13 yields:
>$$
>\begin{align}
>(p_1 + p_2)(1) &= 5 + 0 = 5, & (p_1 + p_2)(\omega) &= 4 - 2\omega = (5 + 3\omega) + (-1 - 5\omega), \tag{14} \\[2mm]
>(p_1 p_2)(1) &= 5 \cdot 0 = 0, & (p_1 p_2)(\omega) &= 11 - 12\omega + \omega^2 = 10 - 13\omega = (5 + 3\omega)(-1 - 5\omega), \tag{15}
>\end{align}
>$$
>with conjugate values $4 - 2\omega^2$ and $10 - 13\omega^2$ at $f_2$. Step 14 and step 15 confirm $\sigma(H_1 + H_2) = \{5, 4 - 2\omega, 4 - 2\omega^2\}$ and $\sigma(H_1 H_2) = \{0, 10 - 13\omega, 10 - 13\omega^2\}$, matching the paired diagonal sums and products predicted by *Theorem: Eigenvalues of Sums and Products of Commuting Operators*.

>[!example]- Example: Molecular Reflection-Symmetry Mode Decoupling (Chemistry)
>For small displacement coordinates $(q_1, q_2, q_3)^{\mathrm{t}} \in \mathbb{R}^{3, 1}$ of a symmetric triatomic $ABA$ molecular fragment, let $S \in \mathcal{L}(\mathbb{R}^{3, 1})$ be the reflection-exchange symmetry swapping the two outer $A$-atoms, and let $T \in \mathcal{L}(\mathbb{R}^{3, 1})$ be a bond-coupling force operator, represented in the standard basis by:
>$$
>\begin{gather}
>A_S := \begin{pmatrix} 0 & 0 & 1 \\ 0 & 1 & 0 \\ 1 & 0 & 0 \end{pmatrix}, \qquad A_T := \begin{pmatrix} 5 & -2 & 1 \\ -1 & 4 & -1 \\ 1 & -2 & 5 \end{pmatrix}. \tag{16}
>\end{gather}
>$$
>Verify that $S$ and $T$ commute via *Proposition: Matrix and Dual Equivalence of Commutativity*, partition $\mathbb{R}^{3, 1}$ into symmetric and antisymmetric $S$-eigenspaces, and use *Proposition: Subspace Invariance under Commuting Operators* to decouple and simultaneously diagonalize $S$ and $T$ over $\mathbb{R}$.
>
>**Step 1 (Verify Matrix Commutativity):**
>Multiplying the standard-basis matrices in step 16 yields:
>$$
>\begin{gather}
>A_S A_T = \begin{pmatrix} 1 & -2 & 5 \\ -1 & 4 & -1 \\ 5 & -2 & 1 \end{pmatrix} = A_T A_S. \tag{17}
>\end{gather}
>$$
>By step 17 and *Proposition: Matrix and Dual Equivalence of Commutativity*, $ST = TS$.
>
>**Step 2 (Decompose $\mathbb{R}^{3, 1}$ by Reflection Parity and Restrict $T$):**
>Because $A_S^2 = I_3$ and $A_S \neq \pm I_3$, $S$ is diagonalizable with minimal polynomial $p_S(z) = (z - 1)(z + 1)$ and eigenspaces:
>$$
>\begin{gather}
>E(1, S) = \operatorname{span}\big((1, 0, 1)^{\mathrm{t}},\; (0, 1, 0)^{\mathrm{t}}\big), \qquad E(-1, S) = \operatorname{span}\big((1, 0, -1)^{\mathrm{t}}\big). \tag{18}
>\end{gather}
>$$
>By *Proposition: Subspace Invariance under Commuting Operators*, $T$ preserves both subspaces in step 18:
>- On the $1$-dimensional antisymmetric subspace $E(-1, S)$:
>$$
>\begin{gather}
>A_T \begin{pmatrix} 1 \\ 0 \\ -1 \end{pmatrix} = \begin{pmatrix} 4 \\ 0 \\ -4 \end{pmatrix} = 4\begin{pmatrix} 1 \\ 0 \\ -1 \end{pmatrix}, \tag{19}
>\end{gather}
>$$
>  isolating the antisymmetric mode $w_3 := (1, 0, -1)^{\mathrm{t}}$ with $\lambda_3 = 4$ without solving a cubic equation.
>- On the $2$-dimensional symmetric subspace $E(1, S)$, applying $A_T$ to the basis $\big(u_1 := (1, 0, 1)^{\mathrm{t}}, u_2 := (0, 1, 0)^{\mathrm{t}}\big)$ gives $A_T u_1 = (6, -2, 6)^{\mathrm{t}} = 6 u_1 - 2 u_2$ and $A_T u_2 = (-2, 4, -2)^{\mathrm{t}} = -2 u_1 + 4 u_2$, reducing $T|_{E(1, S)}$ to the $2$-by-$2$ matrix $\begin{pmatrix} 6 & -2 \\ -2 & 4 \end{pmatrix}$.
>
>**Step 3 (Diagonalize $T|_{E(1, S)}$ to Form a Joint Real Eigenbasis):**
>An eigenvector $a u_1 + b u_2$ of $T|_{E(1, S)}$ with eigenvalue $\lambda \in \mathbb{R}$ satisfies $(6 - \lambda)a - 2b = 0$ and $-2a + (4 - \lambda)b = 0$. Substituting $2b = (6 - \lambda)a$ into $-4a + (4 - \lambda)(2b) = 0$ gives $\big((4 - \lambda)(6 - \lambda) - 4\big)a = (\lambda^2 - 10\lambda + 20)a = 0$. Because $a = 0$ forces $b = 0$, the symmetric-mode eigenvalues are $\lambda_1 := 5 + \sqrt{5}$ and $\lambda_2 := 5 - \sqrt{5}$, with corresponding vectors $w_1 := 2 u_1 + (1 - \sqrt{5})u_2 = (2, 1 - \sqrt{5}, 2)^{\mathrm{t}}$ and $w_2 := 2 u_1 + (1 + \sqrt{5})u_2 = (2, 1 + \sqrt{5}, 2)^{\mathrm{t}}$. Combining $w_1, w_2$ with $w_3$ from step 19 produces a simultaneous real eigenbasis $(w_1, w_2, w_3)$ of $\mathbb{R}^{3, 1}$ satisfying:
>$$
>\begin{gather}
>\mathcal{M}\big(S, (w_1, w_2, w_3)\big) = \operatorname{diag}(1, 1, -1), \qquad \mathcal{M}\big(T, (w_1, w_2, w_3)\big) = \operatorname{diag}(5 + \sqrt{5},\; 5 - \sqrt{5},\; 4). \tag{20}
>\end{gather}
>$$
>Step 20 decouples the $3$-mode coupled vibration algebra completely into one antisymmetric mode and two symmetric modes.

>[!example]- Example: Commuting Differential and Finite-Difference Operators on $\mathcal{P}_2(\mathbb{C})$ (Computer Science / Numerical Algebra)
>Let $V = \mathcal{P}_2(\mathbb{C})$ be the $3$-dimensional complex vector space of univariate polynomials of degree at most $2$. Define the formal derivative $D \in \mathcal{L}(\mathcal{P}_2(\mathbb{C}))$ ([[Chapter 1 - Polynomials and Factorization]]) by $D(a_0 + a_1 x + a_2 x^2) := a_1 + 2a_2 x$ and the forward finite-difference operator $\Delta \in \mathcal{L}(\mathcal{P}_2(\mathbb{C}))$ by $(\Delta p)(x) := p(x + 1) - p(x)$, and consider the shifted operators:
>$$
>\begin{gather}
>S := D + 2I_{\mathcal{P}_2(\mathbb{C})}, \qquad T := \Delta + 3I_{\mathcal{P}_2(\mathbb{C})}. \tag{21}
>\end{gather}
>$$
>Verify that $S$ and $T$ commute despite neither being diagonalizable, construct their simultaneous upper-triangular matrices in the standard monomial basis $(1, x, x^2)$ (*Theorem: Simultaneous Upper-Triangularizability over C*), verify *Theorem: Eigenvalues of Sums and Products of Commuting Operators*, and exhibit an explicit joint range defect realizing *Corollary: Joint Range Defect of Commuting Complex Operators*.
>
>**Step 1 (Verify Commutativity and Non-Diagonalizability):**
>For any $p(x) = a_0 + a_1 x + a_2 x^2 \in \mathcal{P}_2(\mathbb{C})$, direct algebraic expansion gives:
>$$
>\begin{gather}
>(\Delta p)(x) = a_1 + a_2(2x + 1), \qquad D(\Delta p) = 2a_2 = \Delta(a_1 + 2a_2 x) = \Delta(Dp). \tag{22}
>\end{gather}
>$$
>By step 22, $D \Delta = \Delta D$, whence $S$ and $T$ in step 21 commute:
>$$
>\begin{gather}
>ST = (D + 2I_{\mathcal{P}_2(\mathbb{C})})(\Delta + 3I_{\mathcal{P}_2(\mathbb{C})}) = D\Delta + 3D + 2\Delta + 6I_{\mathcal{P}_2(\mathbb{C})} = TS. \tag{23}
>\end{gather}
>$$
>Because $(S - 2I)^3 = D^3 = 0$ with $(S - 2I)^2(x^2) = D^2(x^2) = 2 \neq 0$, the minimal polynomial of $S$ is $p_S(z) = (z - 2)^3$; similarly, $(T - 3I)^3 = \Delta^3 = 0$ with $(T - 3I)^2(x^2) = \Delta^2(x^2) = 2 \neq 0$ gives $p_T(z) = (z - 3)^3$. By *Theorem: Minimal-Polynomial Characterization of Diagonalizability* ([[Chapter 4 - Diagonalizable Operators]]), neither $S$ nor $T$ is diagonalizable.
>
>**Step 2 (Simultaneous Upper-Triangular Representation and Spectral Verification):**
>In the standard monomial basis $B := (1, x, x^2)$, evaluating $S(1) = 2$, $S(x) = 1 + 2x$, $S(x^2) = 2x + 2x^2$ and $T(1) = 3$, $T(x) = 1 + 3x$, $T(x^2) = 1 + 2x + 3x^2$ produces simultaneous upper-triangular matrices:
>$$
>\begin{gather}
>\mathcal{M}(S, B) = \begin{pmatrix} 2 & 1 & 0 \\ 0 & 2 & 2 \\ 0 & 0 & 2 \end{pmatrix}, \qquad \mathcal{M}(T, B) = \begin{pmatrix} 3 & 1 & 1 \\ 0 & 3 & 2 \\ 0 & 0 & 3 \end{pmatrix}. \tag{24}
>\end{gather}
>$$
>Adding and multiplying the upper-triangular matrices in step 24 yields:
>$$
>\begin{gather}
>\mathcal{M}(S + T, B) = \begin{pmatrix} 5 & 2 & 1 \\ 0 & 5 & 4 \\ 0 & 0 & 5 \end{pmatrix}, \qquad \mathcal{M}(ST, B) = \begin{pmatrix} 6 & 5 & 4 \\ 0 & 6 & 10 \\ 0 & 0 & 6 \end{pmatrix}. \tag{25}
>\end{gather}
>$$
>Applying *Theorem: Determination of Eigenvalues from an Upper-Triangular Matrix* ([[Chapter 3 - Upper-Triangular Matrices]]) to step 24 and step 25 yields $\sigma(S) = \{2\}$, $\sigma(T) = \{3\}$, $\sigma(S + T) = \{5\} = \{2 + 3\}$, and $\sigma(ST) = \{6\} = \{2 \cdot 3\}$, confirming *Theorem: Eigenvalues of Sums and Products of Commuting Operators* and illustrating step 23 directly on upper-triangular matrices.
>
>**Step 3 (Verify the Joint Range Defect via the Dual Common Eigenvector):**
>Define $\varphi \in (\mathcal{P}_2(\mathbb{C}))'$ by $\varphi(a_0 + a_1 x + a_2 x^2) := a_2$. Because $\operatorname{range}(S - 2I_{\mathcal{P}_2(\mathbb{C})}) = \operatorname{range} D = \mathcal{P}_1(\mathbb{C})$ and $\operatorname{range}(T - 3I_{\mathcal{P}_2(\mathbb{C})}) = \operatorname{range} \Delta = \mathcal{P}_1(\mathbb{C})$, setting $\alpha := 2$ and $\lambda := 3$ yields:
>$$
>\begin{gather}
>\operatorname{range}(S - 2I_{\mathcal{P}_2(\mathbb{C})}) + \operatorname{range}(T - 3I_{\mathcal{P}_2(\mathbb{C})}) = \mathcal{P}_1(\mathbb{C}) \neq \mathcal{P}_2(\mathbb{C}), \tag{26}
>\end{gather}
>$$
>realizing *Corollary: Joint Range Defect of Commuting Complex Operators* in step 26 with $\varphi$ serving as the common dual eigenvector ($S'\varphi = 2\varphi$, $T'\varphi = 3\varphi$) annihilating $\mathcal{P}_1(\mathbb{C})$.

>[!example]- Example: Deterministic Multi-Factor Risk-Transformation Algebra (Quantitative Finance)
>In deterministic three-factor equity, rates, and credit sensitivity analysis on $\mathbb{R}^{3, 1}$, suppose two linear factor-rebalancing operators $S, T \in \mathcal{L}(\mathbb{R}^{3, 1})$ act on factor exposure vectors $x = (x_1, x_2, x_3)^{\mathrm{t}}$ with standard-basis matrices:
>$$
>\begin{gather}
>A_S := \begin{pmatrix} 3 & 0 & 0 \\ 0 & 3 & -4 \\ 0 & 0 & -1 \end{pmatrix}, \qquad A_T := \begin{pmatrix} -1 & 3 & -3 \\ 3 & -1 & 6 \\ 0 & 0 & 5 \end{pmatrix}. \tag{27}
>\end{gather}
>$$
>Verify that $S$ and $T$ commute, construct a basis of simultaneous eigen-portfolios via *Theorem: Simultaneous Diagonalizability of Commuting Families*, compute $\mathcal{M}(S + T)$ and $\mathcal{M}(ST)$ in that basis, and contrast with a non-commuting factor tilt $R(x_1, x_2, x_3)^{\mathrm{t}} := (x_1 + x_3, x_2, x_3)^{\mathrm{t}}$.
>
>**Step 1 (Verify Commutativity in the Standard Basis):**
>Multiplying the matrices in step 27 gives:
>$$
>\begin{gather}
>A_S A_T = \begin{pmatrix} -3 & 9 & -9 \\ 9 & -3 & -2 \\ 0 & 0 & -5 \end{pmatrix} = A_T A_S. \tag{28}
>\end{gather}
>$$
>By step 28 and *Proposition: Matrix and Dual Equivalence of Commutativity*, $ST = TS$.
>
>**Step 2 (Extract $S$-Eigenspaces and Refine with $T$):**
>Because $A_S$ in step 27 is upper triangular, *Theorem: Determination of Eigenvalues from an Upper-Triangular Matrix* ([[Chapter 3 - Upper-Triangular Matrices]]) yields $\sigma(S) = \{3, -1\}$. Direct computation of $\operatorname{null}(A_S - \lambda I_3)$ gives:
>$$
>\begin{gather}
>E(3, S) = \operatorname{span}\big((1, 0, 0)^{\mathrm{t}},\; (0, 1, 0)^{\mathrm{t}}\big), \qquad E(-1, S) = \operatorname{span}\big((0, 1, 1)^{\mathrm{t}}\big). \tag{29}
>\end{gather}
>$$
>Because $\dim E(3, S) + \dim E(-1, S) = 2 + 1 = 3$, *Theorem: Equivalent Geometric Characterizations of Diagonalizability* ([[Chapter 4 - Diagonalizable Operators]]) certifies that $S$ is diagonalizable. By *Proposition: Subspace Invariance under Commuting Operators*, $T$ leaves both slices in step 29 invariant:
>- On $E(-1, S)$, $A_T (0, 1, 1)^{\mathrm{t}} = (0, 5, 5)^{\mathrm{t}} = 5(0, 1, 1)^{\mathrm{t}}$, giving the joint eigen-portfolio $v_3 := (0, 1, 1)^{\mathrm{t}}$ with $T$-eigenvalue $5$.
>- On $E(3, S)$, $A_T$ acts as the $2$-by-$2$ block $\begin{pmatrix} -1 & 3 \\ 3 & -1 \end{pmatrix}$, which has eigenvalues $2$ and $-4$ with eigenvectors $v_1 := (1, 1, 0)^{\mathrm{t}}$ ($A_T v_1 = (2, 2, 0)^{\mathrm{t}} = 2 v_1$) and $v_2 := (1, -1, 0)^{\mathrm{t}}$ ($A_T v_2 = (-4, 4, 0)^{\mathrm{t}} = -4 v_2$).
>
>**Step 3 (Verify Simultaneous Diagonal Form and Contrast with Non-Commuting $R$):**
>In the joint eigen-portfolio basis $B := (v_1, v_2, v_3)$:
>$$
>\begin{gather}
>\mathcal{M}(S, B) = \operatorname{diag}(3, 3, -1), \qquad \mathcal{M}(T, B) = \operatorname{diag}(2, -4, 5), \tag{30}
>\end{gather}
>$$
>from which $\mathcal{M}(S + T, B) = \operatorname{diag}(5, -1, 4)$ ($\sigma(S + T) = \{5, -1, 4\}$) and $\mathcal{M}(ST, B) = \operatorname{diag}(6, -12, -5)$ ($\sigma(ST) = \{6, -12, -5\}$) follow directly from step 30. In contrast, the non-diagonalizable factor tilt $R(x_1, x_2, x_3)^{\mathrm{t}} := (x_1 + x_3, x_2, x_3)^{\mathrm{t}}$ satisfies:
>$$
>\begin{gather}
>[S, R](0, 0, 1)^{\mathrm{t}} = S(1, 0, 1)^{\mathrm{t}} - R(0, -4, -1)^{\mathrm{t}} = (3, -4, -1)^{\mathrm{t}} - (-1, -4, -1)^{\mathrm{t}} = (4, 0, 0)^{\mathrm{t}} \neq 0_{\mathbb{R}^{3, 1}}, \tag{31}
>\end{gather}
>$$
>so $S$ and $R$ do not commute (step 31). Indeed, $R$ maps $E(-1, S) = \operatorname{span}((0, 1, 1)^{\mathrm{t}})$ to $(1, 1, 1)^{\mathrm{t}} \notin E(-1, S)$, breaking eigenspace invariance and precluding simultaneous decoupling.
