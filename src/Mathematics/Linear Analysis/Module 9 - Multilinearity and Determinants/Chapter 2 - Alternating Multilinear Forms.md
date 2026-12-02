---
dg-publish: true
---
# Alternating Multilinear Forms
In [[Chapter 1 - Bilinear Forms and Quadratic Forms]], bilinear forms on a vector space $V$ were analyzed as two-slot scalar-valued pairings linear in each argument separately, culminating in the decomposition $V^{(2)} = V^{(2)}_{\mathrm{sym}} \oplus V^{(2)}_{\mathrm{alt}}$. Generalizing from two slots to an arbitrary positive integer number of slots $m \ge 1$ yields *multilinear forms* on $V$, while isolating those multilinear forms that vanish whenever two inputs coincide yields *alternating multilinear forms*. Alternating multilinear forms provide the coordinate-free algebraic foundation for oriented volume, exterior algebra, and the determinant of a linear operator.

Throughout this chapter, $\mathbb{F}$ denotes either $\mathbb{R}$ or $\mathbb{C}$ in the sense of [[Chapter 1 - Scalar Fields and Coordinate Spaces]], $V$ and $W$ denote finite-dimensional nonzero vector spaces over $\mathbb{F}$, and $m \ge 1$ is a positive integer. Notation such as $\mathcal{L}(V)$, $I_V$, $V'$, $\dim V$, and linear independence retains its meaning from [[Chapter 3 - Dimension]], [[Chapter 5 - Products and Quotients of Vector Spaces]], [[Chapter 1 - Vector Space of Linear Maps]], [[Chapter 3 - Matrices]], and [[Chapter 6 - Duality]]. Building upon these foundations, this chapter develops the vector space $V^{(m)}$ of $m$-linear forms, characterizes its alternating subspace $V^{(m)}_{\mathrm{alt}}$ via slot transpositions and permutation equivariance, introduces the alternation and symmetrization operators, proves that the top-degree alternating space $V^{(\dim V)}_{\mathrm{alt}}$ is one-dimensional, and establishes the combinatorial dimension formula $\dim V^{(m)}_{\mathrm{alt}} = \binom{\dim V}{m}$.

---
# Multilinear Forms and the Space $V^{(m)}$

### $m$-Fold Cartesian Powers and $m$-Linear Forms
To accept $m$ vector inputs simultaneously, a multilinear form takes its domain as the $m$-fold Cartesian product of $V$ with itself, and requires linearity in each slot when the remaining $m - 1$ slots are held fixed:
$$
\begin{align}
& \textbf{Definition: } m\textbf{-Fold Cartesian Power } V^m\textbf{, } m\textbf{-Linear Form, and the Space } V^{(m)} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional nonzero vector space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\} \text{ and let } m \ge 1 \text{ be a positive integer.} \\[2mm]
& \quad \text{1. \textit{Cartesian Power } } V^m\text{:} \quad \text{The } m\text{-fold Cartesian power } V^m \text{ is defined by} \\[3.5mm]
& \qquad \qquad V^m := \underbrace{V \times \cdots \times V}_{m \text{ times}} = \{(v_1, \dots, v_m) : v_1, \dots, v_m \in V\}. \\[3.5mm]
& \quad \text{2. } m\text{\textit{-Linear Form:}} \quad \text{An } m\text{-linear form on } V \text{ is a function } \beta : V^m \to \mathbb{F} \text{ that is linear in each slot} \\[2mm]
& \qquad \quad \text{when the other } m - 1 \text{ slots are held fixed; that is, for every } k \in \{1, \dots, m\} \text{ and all } u_1, \dots, u_m \in V\text{,} \\[2mm]
& \qquad \quad \text{the single-variable map} \\[3.5mm]
& \qquad \qquad v \longmapsto \beta(u_1, \dots, u_{k-1}, v, u_{k+1}, \dots, u_m) \\[3.5mm]
& \qquad \quad \text{belongs to } V' \text{ (where } u_1, \dots, u_{k-1} \text{ is omitted if } k = 1 \text{ and } u_{k+1}, \dots, u_m \text{ is omitted if } k = m\text{).} \\[2mm]
& \quad \text{3. \textit{Space of } } m\text{\textit{-Linear Forms:}} \quad \text{The set of all } m\text{-linear forms on } V \text{ is denoted by } V^{(m)}. \\[2mm]
& \quad \text{A function } \beta \text{ is called a \textit{multilinear form} on } V \text{ if } \beta \in V^{(m)} \text{ for some positive integer } m \ge 1.
\end{align}
$$

>[!danger]+ Intuition: Multi-Channel Linear Measurement
>A $1$-linear form on $V$ is a linear functional in $V^{(1)} = V'$, and a $2$-linear form is a bilinear form in $V^{(2)}$ as studied in [[Chapter 1 - Bilinear Forms and Quadratic Forms]]. For general $m \ge 1$, an $m$-linear form $\beta \in V^{(m)}$ acts as an $m$-channel measurement device: scaling the $k$-th input vector by $\lambda \in \mathbb{F}$ scales the output by $\lambda$, and replacing the $k$-th input by a sum $v + w$ splits the output into a sum of two evaluations while keeping all other $m - 1$ channels untouched. For instance, if $\varphi_1, \dots, \varphi_m \in V'$, then $(v_1, \dots, v_m) \mapsto \varphi_1(v_1) \cdots \varphi_m(v_m)$ defines an element of $V^{(m)}$, and on $\mathcal{L}(V)$ the trace product $(T_1, \dots, T_m) \mapsto \operatorname{tr}(T_1 \cdots T_m)$ is an $m$-linear form.

>[!warning]+ Warning: Distinguishing the Domain $V^m$ from the Function Space $V^{(m)}$
>Although $V^m$ and $V^{(m)}$ differ visually only by parentheses around the superscript, they represent completely different mathematical objects:
>1. **$V^m$ is a space of $m$-tuples of vectors:** Elements of $V^m$ are ordered lists $(v_1, \dots, v_m)$ with $v_j \in V$. Under componentwise addition and scalar multiplication ([[Chapter 5 - Products and Quotients of Vector Spaces]]), $\dim(V^m) = m \dim V$.
>2. **$V^{(m)}$ is a space of scalar-valued functions on $V^m$:** Elements of $V^{(m)}$ are $m$-linear maps $\beta : V^m \to \mathbb{F}$. As established below, $\dim V^{(m)} = (\dim V)^m$, which grows exponentially in $m$ rather than linearly.
>3. **Multilinearity Versus Linearity on $V^m$:** For $m \ge 2$, an $m$-linear form $\beta \in V^{(m)}$ is *not* a linear functional on the product vector space $V^m$ unless $\beta = 0$. Scaling every coordinate of $(v_1, \dots, v_m) \in V^m$ by $\lambda \in \mathbb{F}$ yields $\beta(\lambda v_1, \dots, \lambda v_m) = \lambda^m \beta(v_1, \dots, v_m)$, whereas a linear functional on $V^m$ scales by $\lambda^1$. Setting $\lambda = 2$ forces $2^m \beta = 2 \beta$, and hence $\beta = 0$ whenever $m \ge 2$.

Under pointwise addition and pointwise scalar multiplication of functions $V^m \to \mathbb{F}$, the set $V^{(m)}$ forms a finite-dimensional vector space whose dimension equals $(\dim V)^m$:
$$
\begin{align}
& \textbf{Proposition: Vector Space Structure and Dimension of } V^{(m)} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional nonzero vector space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\} \text{ with } n := \dim V \ge 1\text{,} \\[2mm]
& \quad \text{and let } m \ge 1 \text{ be a positive integer. Under pointwise addition } (\beta_1 + \beta_2)(v_1, \dots, v_m) := \beta_1(v_1, \dots, v_m) \\[2mm]
& \quad + \beta_2(v_1, \dots, v_m) \text{ and pointwise scalar multiplication } (\lambda \beta)(v_1, \dots, v_m) := \lambda \beta(v_1, \dots, v_m)\text{,} \\[2mm]
& \quad \text{the set } V^{(m)} \text{ is a vector space over } \mathbb{F} \text{ with:} \\[3.5mm]
& \qquad \qquad \dim V^{(m)} = (\dim V)^m = n^m.
\end{align}
$$
(see [[Proof of Vector Space Structure and Dimension of Multilinear Forms]])

---
# Alternating Multilinear Forms and Linear Dependence

### Definition and the Adjacent-Equality Criterion
Among all $m$-linear forms on $V$, the *alternating* forms are those that vanish whenever any two input slots receive the same vector:
$$
\begin{align}
& \textbf{Definition: Alternating Multilinear Form and the Subspace } V^{(m)}_{\mathrm{alt}} \\[5mm]
& \quad \text{Let } m \ge 1 \text{ be a positive integer.} \\[2mm]
& \quad \text{1. \textit{Alternating } } m\text{\textit{-Linear Form:}} \quad \text{An } m\text{-linear form } \alpha \in V^{(m)} \text{ is called \textit{alternating} if} \\[3.5mm]
& \qquad \qquad \alpha(v_1, \dots, v_m) = 0 \\[3.5mm]
& \qquad \quad \text{whenever } v_1, \dots, v_m \in V \text{ is a list with } v_j = v_k \text{ for some two distinct indices } j, k \in \{1, \dots, m\}. \\[2mm]
& \quad \text{2. \textit{Subspace } } V^{(m)}_{\mathrm{alt}}\text{:} \quad \text{The set of all alternating } m\text{-linear forms on } V \text{ is denoted by} \\[3.5mm]
& \qquad \qquad V^{(m)}_{\mathrm{alt}} := \{\alpha \in V^{(m)} : \alpha \text{ is an alternating } m\text{-linear form on } V\}.
\end{align}
$$

>[!danger]+ Intuition: Degenerate Parallelepipeds and Pauli Exclusion
>Geometrically, an alternating $m$-linear form $\alpha \in V^{(m)}_{\mathrm{alt}}$ measures the oriented $m$-dimensional volume of the parallelepiped spanned by $v_1, \dots, v_m$ when projected onto an $m$-dimensional subspace. If two spanning edges coincide ($v_j = v_k$ with $j \neq k$), the parallelepiped collapses into a lower-dimensional figure with zero $m$-dimensional volume, forcing $\alpha(v_1, \dots, v_m) = 0$. When $m = 1$, there are no pairs of distinct indices in $\{1\}$, so every linear functional is vacuously alternating and $V^{(1)}_{\mathrm{alt}} = V^{(1)} = V'$. Under pointwise operations, $V^{(m)}_{\mathrm{alt}}$ is closed under addition and scalar multiplication and is therefore a subspace of $V^{(m)}$.

Checking all $\binom{m}{2}$ pairs $(j, k)$ directly can be cumbersome for large $m$. Remarkably, it suffices to check only the $m - 1$ pairs of *adjacent* slots:
$$
\begin{align}
& \textbf{Proposition: Adjacent-Equality Criterion for Alternating Multilinear Forms} \\[5mm]
& \quad \text{Let } m \ge 2 \text{ be an integer and let } \alpha \in V^{(m)} \text{ be an } m\text{-linear form on } V. \\[2mm]
& \quad \text{Then } \alpha \in V^{(m)}_{\mathrm{alt}} \text{ if and only if } \alpha(v_1, \dots, v_m) = 0 \text{ whenever } v_1, \dots, v_m \in V \\[2mm]
& \quad \text{satisfies } v_j = v_{j+1} \text{ for some } j \in \{1, \dots, m - 1\}.
\end{align}
$$
(see [[Proof of Adjacent-Equality Criterion for Alternating Multilinear Forms]])

### Linear Dependence and Ambient Dimension Bounds
Because each slot of $\alpha \in V^{(m)}_{\mathrm{alt}}$ is linear, the requirement that $\alpha$ vanish on repeated vectors immediately extends to all linearly dependent lists of length $m$:
$$
\begin{align}
& \textbf{Proposition: Vanishing of Alternating Multilinear Forms on Linearly Dependent Lists} \\[5mm]
& \quad \text{Suppose } m \ge 1 \text{ is a positive integer and } \alpha \in V^{(m)}_{\mathrm{alt}}. \\[2mm]
& \quad \text{If } v_1, \dots, v_m \text{ is a linearly dependent list of vectors in } V\text{, then:} \\[3.5mm]
& \qquad \qquad \alpha(v_1, \dots, v_m) = 0.
\end{align}
$$
(see [[Proof of Vanishing of Alternating Multilinear Forms on Linearly Dependent Lists]])

In a finite-dimensional vector space $V$, no linearly independent list can have length strictly exceeding $\dim V$ ([[Chapter 3 - Dimension]]). Combining that bound with *Proposition: Vanishing of Alternating Multilinear Forms on Linearly Dependent Lists* forces every alternating $m$-linear form above the ambient dimension to be identically zero:
$$
\begin{align}
& \textbf{Corollary: Triviality of Alternating } m\textbf{-Linear Forms Above Ambient Dimension} \\[5mm]
& \quad \text{Suppose } m > \dim V. \text{ Then } 0 \text{ is the only alternating } m\text{-linear form on } V\text{; that is,} \\[3.5mm]
& \qquad \qquad V^{(m)}_{\mathrm{alt}} = \{0\} \qquad \text{and} \qquad \dim V^{(m)}_{\mathrm{alt}} = 0.
\end{align}
$$
(see [[Proof of Triviality of Alternating Multilinear Forms Above Ambient Dimension]])

---
# Permutations and Equivariance of Alternating Forms

### Slot Transpositions and Permutations
Just as an alternating bilinear form satisfies $\alpha(u, w) = -\alpha(w, u)$ ([[Chapter 1 - Bilinear Forms and Quadratic Forms]]), exchanging the vectors in any two slots of an alternating $m$-linear form reverses its sign:
$$
\begin{align}
& \textbf{Proposition: Sign Reversal Under Pairwise Slot Transposition} \\[5mm]
& \quad \text{Suppose } m \ge 2 \text{ is an integer, } \alpha \in V^{(m)}_{\mathrm{alt}}\text{, and } v_1, \dots, v_m \in V. \\[2mm]
& \quad \text{Then swapping the vectors in any two distinct slots } j \text{ and } k \text{ of } \alpha(v_1, \dots, v_m) \text{ multiplies} \\[2mm]
& \quad \text{the value of } \alpha \text{ by } -1\text{:} \\[3.5mm]
& \qquad \qquad \alpha(v_1, \dots, v_k, \dots, v_j, \dots, v_m) = -\alpha(v_1, \dots, v_j, \dots, v_k, \dots, v_m).
\end{align}
$$
(see [[Proof of Sign Reversal Under Pairwise Slot Transposition]])

To track the net sign change produced by an arbitrary rearrangement of the $m$ input slots, one formalizes rearrangements of $(1, \dots, m)$ as *permutations* and assigns to each permutation a well-defined *sign* via its inversion count:
$$
\begin{align}
& \textbf{Definition: Permutation, } \operatorname{perm}_m\textbf{, and Sign of a Permutation} \\[5mm]
& \quad \text{Let } m \ge 1 \text{ be a positive integer.} \\[2mm]
& \quad \text{1. \textit{Permutation and } } \operatorname{perm}_m\text{:} \quad \text{A \textit{permutation} of } (1, \dots, m) \text{ is an ordered } m\text{-tuple } (j_1, \dots, j_m) \\[2mm]
& \qquad \quad \text{that contains each of the integers } 1, \dots, m \text{ exactly once. The set of all permutations of } (1, \dots, m) \\[2mm]
& \qquad \quad \text{is denoted by } \operatorname{perm}_m\text{.} \\[2mm]
& \quad \text{2. \textit{Sign of a Permutation:}} \quad \text{The \textit{sign} of a permutation } (j_1, \dots, j_m) \in \operatorname{perm}_m \text{ is defined by} \\[3.5mm]
& \qquad \qquad \operatorname{sign}(j_1, \dots, j_m) := (-1)^N, \\[3.5mm]
& \qquad \quad \text{where } N \text{ is the number of \textit{inversions}—that is, pairs of integers } (k, \ell) \text{ with } 1 \le k < \ell \le m \\[2mm]
& \qquad \quad \text{such that } k \text{ appears after } \ell \text{ in the list } (j_1, \dots, j_m).
\end{align}
$$

>[!danger]+ Intuition: Counting Out-of-Order Pairs
>There are $m!$ elements in $\operatorname{perm}_m$, corresponding to all ways of reordering $m$ distinct indices. The identity permutation $(1, \dots, m)$ has $N = 0$ inversions and therefore $\operatorname{sign}(1, \dots, m) = (-1)^0 = 1$. In $(2, 1, 3, 4) \in \operatorname{perm}_4$, the sole out-of-order pair with $k < \ell$ is $(1, 2)$, giving $N = 1$ and $\operatorname{sign}(2, 1, 3, 4) = -1$. Defining $\operatorname{sign}$ through the inversion count $N$ avoids any ambiguity about how many swaps are used to sort $(j_1, \dots, j_m)$ back to $(1, \dots, m)$: a permutation has sign $+1$ if the natural order is inverted an even number of times, and sign $-1$ if it is inverted an odd number of times.

The inversion-count definition behaves consistently under transpositions: exchanging any two entries of a permutation flips the parity of $N$ and thus multiplies $\operatorname{sign}$ by $-1$:
$$
\begin{align}
& \textbf{Lemma: Parity Reversal Under Transposition of Two Permutation Entries} \\[5mm]
& \quad \text{Suppose } m \ge 2 \text{ is an integer and } (j_1, \dots, j_m) \in \operatorname{perm}_m. \\[2mm]
& \quad \text{Swapping any two distinct entries in the list } (j_1, \dots, j_m) \text{ multiplies its sign by } -1.
\end{align}
$$
(see [[Proof of Parity Reversal Under Transposition of Two Permutation Entries]])

```easy-tikz
title $\text{Permutation Inversion Graph and Transposition Parity Flip: } (3, 1, 4, 2) \in \operatorname{perm}_4$
xlabel $\text{Slot Position}$
ylabel $\text{Permutation State}$
show x from 0.5 to 11.5 and y from -0.5 to 6.5
axes on the edges
equal scale
size 12 x 7
mark (1.5, 5.0), in teal, large
mark (2.5, 5.0), in teal, large
mark (3.5, 5.0), in teal, large
mark (4.5, 5.0), in teal, large
write "$1$" at (1.5, 5.3) in teal, above
write "$2$" at (2.5, 5.3) in teal, above
write "$3$" at (3.5, 5.3) in teal, above
write "$4$" at (4.5, 5.3) in teal, above
write "$\\text{Natural Order } (1, 2, 3, 4)$" at (3.0, 5.95) in teal, above
mark (1.5, 2.5), in orange, large
mark (2.5, 2.5), in orange, large
mark (3.5, 2.5), in orange, large
mark (4.5, 2.5), in orange, large
write "$3$" at (1.5, 2.15) in orange, below
write "$1$" at (2.5, 2.15) in orange, below
write "$4$" at (3.5, 2.15) in orange, below
write "$2$" at (4.5, 2.15) in orange, below
draw a segment from (1.5, 5.0) to (2.5, 2.5) in red, very thick
draw a segment from (2.5, 5.0) to (4.5, 2.5) in red, very thick
draw a segment from (3.5, 5.0) to (1.5, 2.5) in teal, thick
draw a segment from (4.5, 5.0) to (3.5, 2.5) in teal, thick
write "$3 \\text{ crossings: } (1,3), (2,3), (2,4)$" at (3.0, 1.35) in red, below
write "$\\operatorname{sign}(3,1,4,2) = (-1)^3 = -1$" at (3.0, 0.7) in red, below
draw an arrow from (5.3, 2.5) to (6.7, 2.5) in purple, very thick
write "$\\text{Swap } 1 \\leftrightarrow 4$" at (6.0, 2.8) in purple, above
mark (7.5, 5.0), in teal, large
mark (8.5, 5.0), in teal, large
mark (9.5, 5.0), in teal, large
mark (10.5, 5.0), in teal, large
write "$1$" at (7.5, 5.3) in teal, above
write "$2$" at (8.5, 5.3) in teal, above
write "$3$" at (9.5, 5.3) in teal, above
write "$4$" at (10.5, 5.3) in teal, above
write "$\\text{Natural Order } (1, 2, 3, 4)$" at (9.0, 5.95) in teal, above
mark (7.5, 2.5), in green, large
mark (8.5, 2.5), in green, large
mark (9.5, 2.5), in green, large
mark (10.5, 2.5), in green, large
write "$3$" at (7.5, 2.15) in green, below
write "$4$" at (8.5, 2.15) in green, below
write "$1$" at (9.5, 2.15) in green, below
write "$2$" at (10.5, 2.15) in green, below
draw a segment from (7.5, 5.0) to (9.5, 2.5) in green, thick
draw a segment from (8.5, 5.0) to (10.5, 2.5) in green, thick
draw a segment from (9.5, 5.0) to (7.5, 2.5) in orange, thick
draw a segment from (10.5, 5.0) to (8.5, 2.5) in orange, thick
write "$4 \\text{ crossings: } (1,3), (1,4), (2,3), (2,4)$" at (9.0, 1.35) in green, below
write "$\\operatorname{sign}(3,4,1,2) = (-1)^4 = +1$" at (9.0, 0.7) in green, below
```

Because every swap of two slots multiplies both $\alpha$ and $\operatorname{sign}$ by $-1$, any sequence of swaps reducing $(j_1, \dots, j_m)$ to $(1, \dots, m)$ leaves their product invariant, yielding full permutation equivariance:
$$
\begin{align}
& \textbf{Theorem: Permutation Equivariance of Alternating Multilinear Forms} \\[5mm]
& \quad \text{Suppose } m \ge 1 \text{ is a positive integer and } \alpha \in V^{(m)}_{\mathrm{alt}}. \text{ Then} \\[3.5mm]
& \qquad \qquad \alpha(v_{j_1}, \dots, v_{j_m}) = \big(\operatorname{sign}(j_1, \dots, j_m)\big) \alpha(v_1, \dots, v_m) \\[3.5mm]
& \quad \text{for every list } v_1, \dots, v_m \in V \text{ and every permutation } (j_1, \dots, j_m) \in \operatorname{perm}_m.
\end{align}
$$
(see [[Proof of Permutation Equivariance of Alternating Multilinear Forms]])

### Alternation and Symmetrization Operators
Given an arbitrary $m$-linear form $\beta \in V^{(m)}$, averaging over $\operatorname{perm}_m$ with or without $\operatorname{sign}$ produces alternating and completely symmetric $m$-linear forms, respectively:
$$
\begin{align}
& \textbf{Proposition: Alternation and Symmetrization Operators on } V^{(m)} \\[5mm]
& \quad \text{Let } m \ge 1 \text{ be a positive integer, and for any } \beta \in V^{(m)} \text{ define } \operatorname{Alt}(\beta), \operatorname{Sym}(\beta) : V^m \to \mathbb{F} \text{ by} \\[3.5mm]
& \qquad \qquad \operatorname{Alt}(\beta)(v_1, \dots, v_m) := \sum_{(j_1, \dots, j_m) \in \operatorname{perm}_m} \big(\operatorname{sign}(j_1, \dots, j_m)\big) \beta(v_{j_1}, \dots, v_{j_m}), \\[2mm]
& \qquad \qquad \operatorname{Sym}(\beta)(v_1, \dots, v_m) := \sum_{(j_1, \dots, j_m) \in \operatorname{perm}_m} \beta(v_{j_1}, \dots, v_{j_m}) \qquad \text{for all } v_1, \dots, v_m \in V. \\[3.5mm]
& \quad \text{Then:} \\[2mm]
& \quad \text{1. \textit{Alternating Output:}} \quad \operatorname{Alt}(\beta) \in V^{(m)}_{\mathrm{alt}}\text{, and if } \alpha \in V^{(m)}_{\mathrm{alt}}\text{, then } \operatorname{Alt}(\alpha) = m! \, \alpha. \\[2mm]
& \quad \text{2. \textit{Symmetric Output:}} \quad \operatorname{Sym}(\beta) \in V^{(m)} \text{ satisfies } \operatorname{Sym}(\beta)(v_{k_1}, \dots, v_{k_m}) = \operatorname{Sym}(\beta)(v_1, \dots, v_m) \\[2mm]
& \qquad \quad \text{for all } v_1, \dots, v_m \in V \text{ and every } (k_1, \dots, k_m) \in \operatorname{perm}_m.
\end{align}
$$
(see [[Proof of Alternation and Symmetrization Operators on Multilinear Forms]])

>[!info]+ Remark: Normalized Projection onto $V^{(m)}_{\mathrm{alt}}$
>Because $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ has characteristic $0$, the integer $m!$ is always invertible in $\mathbb{F}$. Rescaling by $\frac{1}{m!}$ defines the normalized alternation operator $\widetilde{\operatorname{Alt}} := \frac{1}{m!}\operatorname{Alt} \in \mathcal{L}(V^{(m)})$, which acts as the identity on $V^{(m)}_{\mathrm{alt}}$ and therefore satisfies $\widetilde{\operatorname{Alt}}^2 = \widetilde{\operatorname{Alt}}$ with $\operatorname{range} \widetilde{\operatorname{Alt}} = V^{(m)}_{\mathrm{alt}}$. When $m = 2$, $\frac{1}{2}\operatorname{Alt}(\beta)$ and $\frac{1}{2}\operatorname{Sym}(\beta)$ recover the alternating and symmetric parts of a bilinear form in the direct-sum decomposition $V^{(2)} = V^{(2)}_{\mathrm{sym}} \oplus V^{(2)}_{\mathrm{alt}}$ ([[Chapter 1 - Bilinear Forms and Quadratic Forms]]).

---
# Top-Degree Alternating Forms and Dimension of $V^{(m)}_{\mathrm{alt}}$

### Coordinate Expansion and One-Dimensionality in Top Degree
When $m = n := \dim V$, expanding every input vector $v_1, \dots, v_n \in V$ in a fixed basis $(e_1, \dots, e_n)$ and discarding all terms with repeated basis vectors collapses the $n^n$ multilinear terms into a sum over the $n!$ permutations in $\operatorname{perm}_n$:
$$
\begin{align}
& \textbf{Theorem: Coordinate Expansion Formula for Top-Degree Alternating Forms} \\[5mm]
& \quad \text{Let } n := \dim V \ge 1\text{, let } (e_1, \dots, e_n) \text{ be a basis of } V\text{, and let } v_1, \dots, v_n \in V. \\[2mm]
& \quad \text{For each } k \in \{1, \dots, n\}\text{, let } b_{1, k}, \dots, b_{n, k} \in \mathbb{F} \text{ be the unique scalars such that} \\[3.5mm]
& \qquad \qquad v_k = \sum_{j=1}^n b_{j, k} e_j. \\[3.5mm]
& \quad \text{Then for every alternating } n\text{-linear form } \alpha \in V^{(n)}_{\mathrm{alt}}\text{:} \\[3.5mm]
& \qquad \qquad \alpha(v_1, \dots, v_n) = \alpha(e_1, \dots, e_n) \sum_{(j_1, \dots, j_n) \in \operatorname{perm}_n} \big(\operatorname{sign}(j_1, \dots, j_n)\big) b_{j_1, 1} \cdots b_{j_n, n}.
\end{align}
$$
(see [[Proof of Coordinate Expansion Formula for Top-Degree Alternating Forms]])

Because the permutation sum in *Theorem: Coordinate Expansion Formula for Top-Degree Alternating Forms* depends only on the basis coordinates $b_{j, k}$ and not on $\alpha$, every $\alpha \in V^{(n)}_{\mathrm{alt}}$ is uniquely determined by the single scalar $\alpha(e_1, \dots, e_n)$. Constructing one explicit nonzero element via the dual basis $\varphi_1, \dots, \varphi_n \in V'$ ([[Chapter 6 - Duality]]) proves that the top-degree alternating space has dimension $1$:
$$
\begin{align}
& \textbf{Theorem: One-Dimensionality of the Space of Top-Degree Alternating Forms} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional nonzero vector space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}. \text{ Then:} \\[3.5mm]
& \qquad \qquad \dim V^{(\dim V)}_{\mathrm{alt}} = 1.
\end{align}
$$
(see [[Proof of One-Dimensionality of Top-Degree Alternating Forms]])

This one-dimensionality upgrades *Proposition: Vanishing of Alternating Multilinear Forms on Linearly Dependent Lists* to a full equivalence when the number of vectors equals $\dim V$:
$$
\begin{align}
& \textbf{Corollary: Top-Degree Alternating Form Criterion for Linear Independence} \\[5mm]
& \quad \text{Let } n := \dim V \ge 1\text{, suppose } \alpha \in V^{(n)}_{\mathrm{alt}} \text{ is nonzero (not identically } 0 \text{ on } V^n\text{),} \\[2mm]
& \quad \text{and let } e_1, \dots, e_n \in V. \text{ Then:} \\[3.5mm]
& \qquad \qquad \alpha(e_1, \dots, e_n) \neq 0 \quad \text{if and only if} \quad e_1, \dots, e_n \text{ is linearly independent.}
\end{align}
$$
(see [[Proof of Top-Degree Alternating Form Criterion for Linear Independence]])

>[!warning]+ Warning: Failure Below Top Degree and Non-Subspace Zero Loci
>Two natural conjectures regarding alternating forms fail in general:
>1. **Converse of Linear Independence Fails for $m < \dim V$:** If $m < \dim V$, a nonzero alternating $m$-linear form $\alpha \in V^{(m)}_{\mathrm{alt}}$ can vanish on a linearly independent list $v_1, \dots, v_m \in V$. For example, on $V = \mathbb{R}^3$ ($\dim V = 3 > 2 = m$), define $\alpha \in (\mathbb{R}^3)^{(2)}_{\mathrm{alt}}$ by
>$$
>\begin{gather}
>\alpha\big((x_1, x_2, x_3), (y_1, y_2, y_3)\big) := x_1 y_2 - x_2 y_1. \tag{1}
>\end{gather}
>$$
>This form is nonzero because $\alpha\big((1, 0, 0), (0, 1, 0)\big) = 1 \neq 0$, yet the linearly independent vectors $v_1 := (1, 0, 0)$ and $v_2 := (0, 0, 1)$ satisfy $\alpha(v_1, v_2) = 1 \cdot 0 - 0 \cdot 0 = 0$.
>2. **The Zero Locus Is Not a Subspace of $V^m$:** For a nonzero $\alpha \in V^{(m)}_{\mathrm{alt}}$ with $m \ge 2$, the zero locus $Z(\alpha) := \{(v_1, \dots, v_m) \in V^m : \alpha(v_1, \dots, v_m) = 0\}$ is generally *not* a subspace of $V^m$. For instance, with $V = \mathbb{R}^4$, $m = 4$, and $\alpha \in (\mathbb{R}^4)^{(4)}_{\mathrm{alt}}$ nonzero, let $(e_1, e_2, e_3, e_4)$ be the standard basis of $\mathbb{R}^4$, and consider the two tuples $u := (e_1, e_2, e_3, e_1)$ and $w := (0, 0, 0, e_4)$ in $V^4$. Both $u$ and $w$ lie in $Z(\alpha)$ because $e_1$ repeats in $u$ and $w$ is linearly dependent. However, their sum in $V^4$ is $u + w = (e_1, e_2, e_3, e_1 + e_4)$, which is linearly independent and therefore satisfies $\alpha(u + w) = \alpha(e_1, e_2, e_3, e_4) \neq 0$, so $u + w \notin Z(\alpha)$.

### Combinatorial Dimension of $V^{(m)}_{\mathrm{alt}}$ Across All Degrees
While $V^{(m)}$ has dimension $(\dim V)^m$ for every $m \ge 1$, the alternating subspace $V^{(m)}_{\mathrm{alt}}$ has dimension governed by the binomial coefficients of $n = \dim V$, peaking at middle degree and vanishing for $m > n$:
$$
\begin{align}
& \textbf{Theorem: Combinatorial Dimension Formula for Alternating } m\textbf{-Linear Forms} \\[5mm]
& \quad \text{Let } V \text{ be a finite-dimensional nonzero vector space over } \mathbb{F} \in \{\mathbb{R}, \mathbb{C}\} \text{ with } n := \dim V \ge 1\text{,} \\[2mm]
& \quad \text{and let } m \ge 1 \text{ be a positive integer. Then:} \\[3.5mm]
& \qquad \qquad \dim V^{(m)}_{\mathrm{alt}} = \begin{cases} \dbinom{n}{m} = \dfrac{n!}{m!(n - m)!} & \text{if } 1 \le m \le n, \\[4mm] 0 & \text{if } m > n. \end{cases}
\end{align}
$$
(see [[Proof of Combinatorial Dimension Formula for Alternating Multilinear Forms]])

```easy-tikz
title $\text{Dimension Profile of } V^{(m)}_{\mathrm{alt}} \text{ Across Degree } m \text{ for } n = \dim V = 4$
xlabel $\text{Degree } m$
ylabel $\dim V^{(m)}_{\mathrm{alt}}$
show x from 0.0 to 6.5 and y from -0.6 to 7.2
axes on the edges
equal scale
size 12 x 7
draw a segment from (0.8, 0.0) to (0.8, 4.0) in teal, very thick
draw a segment from (1.2, 0.0) to (1.2, 4.0) in teal, very thick
draw a segment from (0.8, 4.0) to (1.2, 4.0) in teal, very thick
mark (1.0, 4.0), in teal
write "$\\binom{4}{1} = 4$" at (1.0, 4.35) in teal, above
write "$m = 1$" at (1.0, -0.3) in teal, below
draw a segment from (1.8, 0.0) to (1.8, 6.0) in orange, very thick
draw a segment from (2.2, 0.0) to (2.2, 6.0) in orange, very thick
draw a segment from (1.8, 6.0) to (2.2, 6.0) in orange, very thick
mark (2.0, 6.0), in orange
write "$\\binom{4}{2} = 6$" at (2.0, 6.35) in orange, above
write "$m = 2$" at (2.0, -0.3) in orange, below
draw a segment from (2.8, 0.0) to (2.8, 4.0) in green, very thick
draw a segment from (3.2, 0.0) to (3.2, 4.0) in green, very thick
draw a segment from (2.8, 4.0) to (3.2, 4.0) in green, very thick
mark (3.0, 4.0), in green
write "$\\binom{4}{3} = 4$" at (3.0, 4.35) in green, above
write "$m = 3$" at (3.0, -0.3) in green, below
draw a segment from (3.8, 0.0) to (3.8, 1.0) in purple, very thick
draw a segment from (4.2, 0.0) to (4.2, 1.0) in purple, very thick
draw a segment from (3.8, 1.0) to (4.2, 1.0) in purple, very thick
mark (4.0, 1.0), in purple
write "$\\binom{4}{4} = 1$" at (4.0, 1.35) in purple, above
write "$m = 4$" at (4.0, -0.3) in purple, below
mark (5.0, 0.0), in red, large
write "$0$" at (5.0, 0.35) in red, above
write "$m = 5$" at (5.0, -0.3) in red, below
draw a segment from (4.5, 0.0) to (4.5, 6.5) in red, dashed
write "$m > \\dim V = 4 \\implies V^{(m)}_{\\mathrm{alt}} = \\{0\\}$" at (5.5, 3.5) in red, above
```

---
# Applied Worked Examples

>[!example]- Example: Faraday's Electromagnetic Field 2-Form (Electromagnetism)
>In relativistic electrodynamics on four-dimensional spacetime $V = \mathbb{R}^4$ with coordinates $(x^0, x^1, x^2, x^3) = (ct, x, y, z)$, an electromagnetic field with electric field $\mathbf{E} = (E_x, E_y, E_z)$ and magnetic field $\mathbf{B} = (B_x, B_y, B_z)$ is represented by the Faraday $2$-form $F : \mathbb{R}^4 \times \mathbb{R}^4 \to \mathbb{R}$ defined in the standard basis $(e_0, e_1, e_2, e_3)$ by $F(u, v) := u^{\mathrm{t}} \mathbf{F} v$, where:
>$$
>\begin{gather}
>\mathbf{F} := \begin{pmatrix} 0 & -E_x & -E_y & -E_z \\ E_x & 0 & -B_z & B_y \\ E_y & B_z & 0 & -B_x \\ E_z & -B_y & B_x & 0 \end{pmatrix}. \tag{2}
>\end{gather}
>$$
>Consider the specific configuration $\mathbf{E} = (2, 0, -1)$ and $\mathbf{B} = (0, 3, 4)$. Verify that $F \in (\mathbb{R}^4)^{(2)}_{\mathrm{alt}}$, compute $F(u, v)$ and $F(v, u)$ for $u = (1, 2, 0, -1)^{\mathrm{t}}$ and $v = (0, 1, -2, 3)^{\mathrm{t}}$, and evaluate $F(u, 3u)$ via *Proposition: Vanishing of Alternating Multilinear Forms on Linearly Dependent Lists*.
>
>**Step 1 (Verify $F \in (\mathbb{R}^4)^{(2)}_{\mathrm{alt}}$):**
>Because $F(u, v) = u^{\mathrm{t}} \mathbf{F} v$ is linear in $u$ and linear in $v$, $F \in (\mathbb{R}^4)^{(2)}$. From step 2, $\mathbf{F}^{\mathrm{t}} = -\mathbf{F}$, so for every $w \in \mathbb{R}^4$:
>$$
>F(w, w) = w^{\mathrm{t}} \mathbf{F} w = (w^{\mathrm{t}} \mathbf{F} w)^{\mathrm{t}} = w^{\mathrm{t}} \mathbf{F}^{\mathrm{t}} w = -w^{\mathrm{t}} \mathbf{F} w = -F(w, w),
>$$
>which forces $2F(w, w) = 0$ and hence $F(w, w) = 0$. Therefore $F \in (\mathbb{R}^4)^{(2)}_{\mathrm{alt}}$.
>
>**Step 2 (Evaluate $F(u, v)$ and Verify Sign Reversal):**
>Substituting $\mathbf{E} = (2, 0, -1)$ and $\mathbf{B} = (0, 3, 4)$ into step 2 gives:
>$$
>\mathbf{F} = \begin{pmatrix} 0 & -2 & 0 & 1 \\ 2 & 0 & -4 & 3 \\ 0 & 4 & 0 & 0 \\ -1 & -3 & 0 & 0 \end{pmatrix}.
>$$
>Computing $\mathbf{F} v$ for $v = (0, 1, -2, 3)^{\mathrm{t}}$ yields:
>$$
>\mathbf{F} v = \begin{pmatrix} -2(1) + 1(3) \\ 2(0) - 4(-2) + 3(3) \\ 4(1) \\ -1(0) - 3(1) \end{pmatrix} = \begin{pmatrix} 1 \\ 17 \\ 4 \\ -3 \end{pmatrix}.
>$$
>Taking the dot product with $u = (1, 2, 0, -1)^{\mathrm{t}}$ gives:
>$$
>F(u, v) = u^{\mathrm{t}} (\mathbf{F} v) = 1(1) + 2(17) + 0(4) + (-1)(-3) = 1 + 34 + 3 = 38.
>$$
>By *Proposition: Sign Reversal Under Pairwise Slot Transposition*, $F(v, u) = -F(u, v) = -38$.
>
>**Step 3 (Verify Vanishing on a Linearly Dependent Pair):**
>The list $(u, 3u)$ is linearly dependent in $\mathbb{R}^4$, so *Proposition: Vanishing of Alternating Multilinear Forms on Linearly Dependent Lists* guarantees $F(u, 3u) = 0$ (which also follows directly by multilinearity: $F(u, 3u) = 3F(u, u) = 0$).

>[!example]- Example: Oriented Simplex Signed Volume and Linear Independence (Computational Geometry)
>In three-dimensional computational geometry on $V = \mathbb{R}^3$, the signed volume of the tetrahedron with vertices $0, v_1, v_2, v_3 \in \mathbb{R}^3$ is $\frac{1}{6}\alpha(v_1, v_2, v_3)$, where $\alpha \in (\mathbb{R}^3)^{(3)}_{\mathrm{alt}}$ is the standard top-degree alternating $3$-linear form:
>$$
>\begin{gather}
>\alpha\big((x_1, x_2, x_3), (y_1, y_2, y_3), (z_1, z_2, z_3)\big) := x_1 y_2 z_3 - x_2 y_1 z_3 - x_3 y_2 z_1 - x_1 y_3 z_2 + x_3 y_1 z_2 + x_2 y_3 z_1. \tag{3}
>\end{gather}
>$$
>Consider the edge vectors $v_1 = (2, 1, 0)$, $v_2 = (-1, 3, 2)$, and $v_3 = (1, 0, 4)$. Compute $\alpha(v_1, v_2, v_3)$ using *Theorem: Coordinate Expansion Formula for Top-Degree Alternating Forms*, determine the signed volume of the tetrahedron, certify linear independence of $(v_1, v_2, v_3)$ via *Corollary: Top-Degree Alternating Form Criterion for Linear Independence*, and find the new evaluation after permuting the edges to $(v_3, v_1, v_2)$.
>
>**Step 1 (Evaluate $\alpha$ on the Standard Basis and Expand):**
>On the standard basis $(e_1, e_2, e_3)$ of $\mathbb{R}^3$, substituting into step 3 yields $\alpha(e_1, e_2, e_3) = 1 \cdot 1 \cdot 1 = 1$, so $\alpha$ is nonzero. Writing $v_k = \sum_{j=1}^3 b_{j,k} e_j$, *Theorem: Coordinate Expansion Formula for Top-Degree Alternating Forms* reproduces step 3 directly:
>$$
>\begin{aligned}
>\alpha(v_1, v_2, v_3) &= (2)(3)(4) - (1)(-1)(4) - (0)(3)(1) - (2)(2)(0) + (0)(-1)(0) + (1)(2)(1) \\
>&= 24 + 4 - 0 - 0 + 0 + 2 = 30.
>\end{aligned}
>$$
>
>**Step 2 (Signed Volume and Linear Independence Certification):**
>The signed volume of the tetrahedron is $\frac{1}{6}\alpha(v_1, v_2, v_3) = \frac{30}{6} = 5$. Because $\alpha(v_1, v_2, v_3) = 30 \neq 0$ and $\dim \mathbb{R}^3 = 3$, *Corollary: Top-Degree Alternating Form Criterion for Linear Independence* certifies that $(v_1, v_2, v_3)$ is linearly independent and hence forms a basis of $\mathbb{R}^3$.
>
>**Step 3 (Permutation Equivariance Under Cyclic Reordering):**
>The reordered list $(v_3, v_1, v_2)$ corresponds to the permutation $(3, 1, 2) \in \operatorname{perm}_3$. The inversions $(k, \ell)$ with $k < \ell$ where $k$ appears after $\ell$ are $(1, 3)$ and $(2, 3)$, giving $N = 2$ and $\operatorname{sign}(3, 1, 2) = (-1)^2 = +1$. By *Theorem: Permutation Equivariance of Alternating Multilinear Forms*:
>$$
>\alpha(v_3, v_1, v_2) = (+1)\alpha(v_1, v_2, v_3) = 30,
>$$
>whereas swapping only $v_1$ and $v_2$ yields $\alpha(v_2, v_1, v_3) = -30$ by *Proposition: Sign Reversal Under Pairwise Slot Transposition*.

>[!example]- Example: Slater Determinant Antisymmetrization of Three-Electron Spin-Orbitals (Quantum Chemistry)
>In molecular orbital theory, three electrons occupy a single-particle state space $V$ with three orthonormal spin-orbital functionals $\chi_1, \chi_2, \chi_3 \in V'$. Define the product $3$-linear form $\beta \in V^{(3)}$ by:
>$$
>\begin{gather}
>\beta(v_1, v_2, v_3) := \chi_1(v_1)\chi_2(v_2)\chi_3(v_3) \qquad \text{for all } v_1, v_2, v_3 \in V. \tag{4}
>\end{gather}
>$$
>Construct the antisymmetrized wavefunctional $\Psi := \operatorname{Alt}(\beta)$ via *Proposition: Alternation and Symmetrization Operators on $V^{(m)}$*, verify that $\Psi$ obeys the Pauli exclusion principle when two electrons are placed in the same state, and evaluate $\Psi$ on a concrete three-electron configuration in $V = \mathbb{R}^3$ where $\chi_k(v) := v_k$ (the $k$-th coordinate functional) for $v^{(1)} = (1, 2, 0)$, $v^{(2)} = (0, 1, 3)$, and $v^{(3)} = (2, 0, 1)$.
>
>**Step 1 (Apply $\operatorname{Alt}$ to $\beta$):**
>By *Proposition: Alternation and Symmetrization Operators on $V^{(m)}$* applied to step 4 over the $3! = 6$ permutations in $\operatorname{perm}_3$:
>- Even permutations ($\operatorname{sign} = +1$): $(1, 2, 3)$, $(2, 3, 1)$, $(3, 1, 2)$.
>- Odd permutations ($\operatorname{sign} = -1$): $(2, 1, 3)$, $(1, 3, 2)$, $(3, 2, 1)$.
>
>Summing $\big(\operatorname{sign}(j_1, j_2, j_3)\big)\beta(v_{j_1}, v_{j_2}, v_{j_3})$ yields the unnormalized Slater determinant form:
>$$
>\begin{aligned}
>\Psi(v_1, v_2, v_3) ={}& \chi_1(v_1)\chi_2(v_2)\chi_3(v_3) + \chi_1(v_2)\chi_2(v_3)\chi_3(v_1) + \chi_1(v_3)\chi_2(v_1)\chi_3(v_2) \\
>& - \chi_1(v_2)\chi_2(v_1)\chi_3(v_3) - \chi_1(v_1)\chi_2(v_3)\chi_3(v_2) - \chi_1(v_3)\chi_2(v_2)\chi_3(v_1).
>\end{aligned}
>$$
>
>**Step 2 (Verify the Pauli Exclusion Principle):**
>By *Proposition: Alternation and Symmetrization Operators on $V^{(m)}$*, $\Psi = \operatorname{Alt}(\beta) \in V^{(3)}_{\mathrm{alt}}$. Consequently, if any two electrons occupy identical states ($v_j = v_k$ for $j \neq k$), then $\Psi(v_1, v_2, v_3) = 0$ by *Definition: Alternating Multilinear Form and the Subspace $V^{(m)}_{\mathrm{alt}}$*.
>
>**Step 3 (Evaluate on the Concrete Configuration):**
>With $\chi_k(v) = v_k$ on $V = \mathbb{R}^3$ and $v^{(1)} = (1, 2, 0)$, $v^{(2)} = (0, 1, 3)$, $v^{(3)} = (2, 0, 1)$:
>$$
>\begin{aligned}
>\Psi\big(v^{(1)}, v^{(2)}, v^{(3)}\big) &= (1)(1)(1) + (0)(0)(0) + (2)(2)(3) - (0)(2)(1) - (1)(0)(3) - (2)(1)(0) \\
>&= 1 + 0 + 12 - 0 - 0 - 0 = 13.
>\end{aligned}
>$$

>[!example]- Example: Canonical Symplectic 2-Form and Isotropic Lagrangian Pairs (Classical Mechanics)
>In Hamiltonian mechanics, the phase space of a two-degree-of-freedom system is $V = \mathbb{R}^4$ with canonical coordinates $z = (q_1, q_2, p_1, p_2)^{\mathrm{t}}$. The canonical symplectic $2$-form $\omega \in (\mathbb{R}^4)^{(2)}$ is defined by:
>$$
>\begin{gather}
>\omega(u, v) := (u_1 v_3 - u_3 v_1) + (u_2 v_4 - u_4 v_2) \qquad \text{for } u, v \in \mathbb{R}^4. \tag{5}
>\end{gather}
>$$
>Verify that $\omega \in (\mathbb{R}^4)^{(2)}_{\mathrm{alt}}$ is nonzero, compute $\dim (\mathbb{R}^4)^{(2)}_{\mathrm{alt}}$ via *Theorem: Combinatorial Dimension Formula for Alternating $m$-Linear Forms*, and exhibit a linearly independent pair $(u, v)$ in $\mathbb{R}^4$ satisfying $\omega(u, v) = 0$ to illustrate why *Corollary: Top-Degree Alternating Form Criterion for Linear Independence* does not hold below top degree.
>
>**Step 1 (Verify $\omega \in (\mathbb{R}^4)^{(2)}_{\mathrm{alt}}$ and Nonzero Property):**
>Each term in step 5 is linear in $u$ and linear in $v$, so $\omega \in (\mathbb{R}^4)^{(2)}$. Setting $u = v$ gives:
>$$
>\omega(u, u) = (u_1 u_3 - u_3 u_1) + (u_2 u_4 - u_4 u_2) = 0,
>$$
>so $\omega \in (\mathbb{R}^4)^{(2)}_{\mathrm{alt}}$. Evaluating on $e_1 = (1, 0, 0, 0)^{\mathrm{t}}$ and $e_3 = (0, 0, 1, 0)^{\mathrm{t}}$ yields $\omega(e_1, e_3) = 1 \cdot 1 - 0 \cdot 0 = 1 \neq 0$, confirming that $\omega$ is nonzero.
>
>**Step 2 (Dimension of $(\mathbb{R}^4)^{(2)}_{\mathrm{alt}}$):**
>Here $n = \dim \mathbb{R}^4 = 4$ and $m = 2 \le 4$. By *Theorem: Combinatorial Dimension Formula for Alternating $m$-Linear Forms*:
>$$
>\dim (\mathbb{R}^4)^{(2)}_{\mathrm{alt}} = \binom{4}{2} = \frac{4!}{2! \, 2!} = 6,
>$$
>which agrees with $\frac{n(n-1)}{2} = \frac{4 \cdot 3}{2} = 6$ from [[Chapter 1 - Bilinear Forms and Quadratic Forms]].
>
>**Step 3 (Isotropic Lagrangian Pair):**
>Consider the two configuration-space vectors $u := (1, 0, 0, 0)^{\mathrm{t}}$ and $v := (0, 1, 0, 0)^{\mathrm{t}}$. The list $(u, v)$ is linearly independent in $\mathbb{R}^4$, yet evaluating step 5 yields:
>$$
>\omega(u, v) = (1 \cdot 0 - 0 \cdot 0) + (0 \cdot 0 - 0 \cdot 1) = 0.
>$$
>Thus $\operatorname{span}(u, v)$ is a two-dimensional *Lagrangian* (isotropic) subspace on which $\omega$ vanishes identically, demonstrating that linear independence does not imply non-vanishing when $m = 2 < 4 = \dim V$.

>[!example]- Example: Permutation Inversion Parity in 4-DOF Gimbal Reindexing (Combinatorics & Robotics)
>A four-axis robotic gimbal controller receives four sensor-channel vectors $v_1, v_2, v_3, v_4 \in \mathbb{R}^4$ through an alternating calibration form $\alpha \in (\mathbb{R}^4)^{(4)}_{\mathrm{alt}}$ satisfying $\alpha(v_1, v_2, v_3, v_4) = 12$. A firmware update reindexes the four channels according to the permutation $\sigma := (3, 1, 4, 2) \in \operatorname{perm}_4$, followed by swapping the second and third channels to produce $\tau := (3, 4, 1, 2) \in \operatorname{perm}_4$. Compute $\operatorname{sign}(\sigma)$ directly from the inversion count, verify $\operatorname{sign}(\tau) = -\operatorname{sign}(\sigma)$ via *Lemma: Parity Reversal Under Transposition of Two Permutation Entries*, and determine $\alpha(v_3, v_1, v_4, v_2)$ and $\alpha(v_3, v_4, v_1, v_2)$ using *Theorem: Permutation Equivariance of Alternating Multilinear Forms*.
>
>**Step 1 (Count Inversions of $\sigma = (3, 1, 4, 2)$):**
>Inspecting all $\binom{4}{2} = 6$ pairs $(k, \ell)$ with $1 \le k < \ell \le 4$:
>- $(1, 2)$: $1$ precedes $2$ (natural order).
>- $(1, 3)$: $1$ appears after $3$ (inversion).
>- $(1, 4)$: $1$ precedes $4$ (natural order).
>- $(2, 3)$: $2$ appears after $3$ (inversion).
>- $(2, 4)$: $2$ appears after $4$ (inversion).
>- $(3, 4)$: $3$ precedes $4$ (natural order).
>
>There are $N = 3$ inversions, so *Definition: Permutation, $\operatorname{perm}_m$, and Sign of a Permutation* gives:
>$$
>\operatorname{sign}(3, 1, 4, 2) = (-1)^3 = -1.
>$$
>
>**Step 2 (Verify Transposition Parity Flip to $\tau = (3, 4, 1, 2)$):**
>Swapping the entries $1$ and $4$ in $\sigma = (3, 1, 4, 2)$ produces $\tau = (3, 4, 1, 2)$. By *Lemma: Parity Reversal Under Transposition of Two Permutation Entries*, $\operatorname{sign}(\tau) = -\operatorname{sign}(\sigma) = -(-1) = +1$. Counting inversions of $(3, 4, 1, 2)$ directly confirms this: the pairs $(1, 3)$, $(1, 4)$, $(2, 3)$, and $(2, 4)$ are inverted, giving $N = 4$ and $(-1)^4 = +1$.
>
>**Step 3 (Evaluate the Reindexed Calibration Form):**
>Applying *Theorem: Permutation Equivariance of Alternating Multilinear Forms* yields:
>$$
>\alpha(v_3, v_1, v_4, v_2) = \operatorname{sign}(3, 1, 4, 2)\alpha(v_1, v_2, v_3, v_4) = (-1)(12) = -12,
>$$
>$$
>\alpha(v_3, v_4, v_1, v_2) = \operatorname{sign}(3, 4, 1, 2)\alpha(v_1, v_2, v_3, v_4) = (+1)(12) = 12.
>$$
