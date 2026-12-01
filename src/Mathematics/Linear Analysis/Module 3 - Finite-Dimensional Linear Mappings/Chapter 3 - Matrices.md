---
dg-publish: true
---
# Matrices
In [[Chapter 1 - Vector Space of Linear Maps]] and [[Chapter 2 - Null Spaces and Ranges]], linear maps $T \in \mathcal{L}(V, W)$ were studied coordinate-free through additivity, homogeneity, *Lemma: The Linear Map Lemma*, and the conservation law $\dim V = \dim \operatorname{null} T + \dim \operatorname{range} T$. Whenever $V$ and $W$ are finite-dimensional, *Lemma: The Linear Map Lemma* shows that specifying a basis $v_1, \dots, v_n$ of $V$ reduces the entire map $T$ to the finite list of image vectors $Tv_1, \dots, Tv_n \in W$. Choosing a basis $w_1, \dots, w_m$ of $W$ in turn encodes each vector $Tv_k$ as a unique $m$-tuple of scalar coordinates by *Theorem: Unique Representation Criterion for a Basis* in [[Chapter 2 - Bases]].

Throughout this chapter, $\mathbb{F}$ denotes either $\mathbb{R}$ or $\mathbb{C}$ in the sense of [[Chapter 1 - Scalar Fields and Coordinate Spaces]], and $U$, $V$, and $W$ denote finite-dimensional vector spaces over $\mathbb{F}$. Organizing those coordinate expansions into rectangular arrays—matrices—transfers linear combinations, compositions, and subspace dimensions from abstract mapping spaces into explicit algebraic operations on $\mathbb{F}^{m,n}$, culminating in the column–row factorization, the equality of column rank and row rank, canonical rank-normal forms, and square-matrix injectivity criteria.

---
# Matrix Representation of Linear Maps

### Matrices, Entry Indexing, and the Matrix of a Linear Map
Before encoding linear maps as arrays, one specifies the indexing convention for rectangular arrays of scalars and the boundary convention when either dimension vanishes:
$$
\begin{align}
& \textbf{Definition: Matrix and Entry Notation} \\[5mm]
& \quad \text{Suppose } m \text{ and } n \text{ are nonnegative integers. An } m\text{-by-}n \text{ \textit{matrix} } A \text{ over } \mathbb{F} \text{ is a rectangular array} \\[2mm]
& \quad \text{of elements of } \mathbb{F} \text{ arranged in } m \text{ rows and } n \text{ columns:} \\[3.5mm]
& \qquad \qquad A := \begin{pmatrix} A_{1, 1} & \cdots & A_{1, n} \\ \vdots & & \vdots \\ A_{m, 1} & \cdots & A_{m, n} \end{pmatrix}. \\[3.5mm]
& \quad \text{1. For } 1 \le j \le m \text{ and } 1 \le k \le n\text{, the notation } A_{j, k} \in \mathbb{F} \text{ denotes the entry in row } j\text{, column } k \text{ of } A. \\[2mm]
& \quad \text{2. In the boundary case where } m = 0 \text{ or } n = 0\text{, } A \text{ is the unique } m\text{-by-}n \text{ empty array with no entries.}
\end{align}
$$
In matrix entry notation $A_{j, k}$, the first index $j$ always designates the row and the second index $k$ always designates the column.

>[!example]- Example: Reading Matrix Entries by Row and Column Index
>Consider the $2$-by-$3$ complex matrix $A$ over $\mathbb{C}$ given by:
>$$
>\begin{gather}
>A = \begin{pmatrix} 8 & 4 & 5 - 3i \\ 1 & 9 & 7 \end{pmatrix}. \tag{1}
>\end{gather}
>$$
>In step 1, the symbol $A_{2, 3}$ designates the entry in the second row and third column of $A$, yielding $A_{2, 3} = 7$. Likewise, $A_{1, 3} = 5 - 3i$ and $A_{2, 1} = 1$.

With fixed bases of a finite-dimensional domain $V$ and codomain $W$, every linear map $T \in \mathcal{L}(V, W)$ admits a unique coordinate array whose $k$-th column records the expansion of $Tv_k$ along the codomain basis:
$$
\begin{align}
& \textbf{Definition: Matrix of a Linear Map} \\[5mm]
& \quad \text{Suppose } T \in \mathcal{L}(V, W)\text{, let } v_1, \dots, v_n \text{ be a basis of } V\text{, and let } w_1, \dots, w_m \text{ be a basis of } W. \\[2mm]
& \quad \text{The \textit{matrix of } } T \text{ \textit{with respect to these bases}}, \text{ denoted } \mathcal{M}(T) \text{ or more explicitly} \\[2mm]
& \quad \mathcal{M}\big(T, (v_1, \dots, v_n), (w_1, \dots, w_m)\big)\text{, is the } m\text{-by-}n \text{ matrix whose entries } A_{j, k} \in \mathbb{F} \text{ are defined by:} \\[3.5mm]
& \qquad \qquad T v_k = A_{1, k} w_1 + \cdots + A_{m, k} w_m = \sum_{j=1}^m A_{j, k} w_j \qquad \text{for each } k \in \{1, \dots, n\}. \\[3.5mm]
& \quad \text{Standard Conventions:} \\[2mm]
& \qquad \text{1. If } T \in \mathcal{L}(\mathbb{F}^n, \mathbb{F}^m)\text{, the bases are assumed to be the standard bases unless stated otherwise.} \\[2mm]
& \qquad \text{2. On the polynomial space } \mathcal{P}_m(\mathbb{F})\text{, the basis is assumed to be the standard monomial basis} \\[2mm]
& \qquad \quad 1, x, x^2, \dots, x^m \text{ unless context indicates otherwise.} \\[2mm]
& \qquad \text{3. If } \dim V = 0 \text{ (empty domain basis, } n = 0\text{) or } \dim W = 0 \text{ (empty codomain basis, } m = 0\text{),} \\[2mm]
& \qquad \quad \mathcal{M}(T) \text{ is the unique } m\text{-by-}0 \text{ or } 0\text{-by-}n \text{ empty matrix representing the zero map.}
\end{align}
$$

>[!danger]+ Intuition: Column-by-Column Encoding Across Domain and Codomain Bases
>Notice the dimension reversal between mapping arrow and matrix dimensions: a linear map $T : V \to W$ from an $n$-dimensional space to an $m$-dimensional space is represented by an $m$-by-$n$ matrix $\mathcal{M}(T)$, because each of the $n$ domain basis vectors $v_k$ produces one column of length $m$ containing its $w_1, \dots, w_m$ coordinates. Writing the domain basis $v_1, \dots, v_n$ across the top of the array and the codomain basis $w_1, \dots, w_m$ down the left edge keeps the indexing effortless: multiplying each entry $A_{j, k}$ in column $k$ by the corresponding row label $w_j$ and summing over $j = 1, \dots, m$ recovers $Tv_k$ directly.

```easy-tikz
title $\text{Basis-Annotated Matrix Schematic for } \mathcal{M}(T, (v_1, \dots, v_n), (w_1, \dots, w_m))$
xlabel $x_1$
ylabel $x_2$
show x from 0.0 to 11.5 and y from 0.0 to 6.5
axes on the edges
equal scale
size 12 x 8
draw a segment from (3.4, 0.8) to (3.4, 4.8) in black, very thick
draw a segment from (3.4, 4.8) to (3.75, 4.8) in black, very thick
draw a segment from (3.4, 0.8) to (3.75, 0.8) in black, very thick
draw a segment from (10.4, 0.8) to (10.4, 4.8) in black, very thick
draw a segment from (10.05, 4.8) to (10.4, 4.8) in black, very thick
draw a segment from (10.05, 0.8) to (10.4, 0.8) in black, very thick
draw a segment from (6.2, 0.95) to (7.6, 0.95) in orange, dashed
draw a segment from (7.6, 0.95) to (7.6, 4.65) in orange, dashed
draw a segment from (7.6, 4.65) to (6.2, 4.65) in orange, dashed
draw a segment from (6.2, 4.65) to (6.2, 0.95) in orange, dashed
draw a segment from (3.85, 2.05) to (10.0, 2.05) in red, dashed
draw a segment from (3.85, 2.75) to (10.0, 2.75) in red, dashed
write "$\\mathcal{M}(T) =$" at (1.55, 2.8) in black, left
write "$\\text{Domain Basis of } V$" at (6.9, 5.9) in teal, above
write "$v_1$" at (4.4, 5.25) in teal, above
write "$\\cdots$" at (5.5, 5.25) in black, above
write "$v_k$" at (6.9, 5.25) in orange, above
write "$\\cdots$" at (8.3, 5.25) in black, above
write "$v_n$" at (9.4, 5.25) in teal, above
write "$w_1$" at (2.7, 4.15) in green, left
write "$\\vdots$" at (2.7, 3.25) in black, left
write "$w_j$" at (2.7, 2.35) in red, left
write "$\\vdots$" at (2.7, 1.55) in black, left
write "$w_m$" at (2.7, 1.1) in green, left
write "$A_{1,1}$" at (4.4, 4.15) in teal, above
write "$A_{m,1}$" at (4.4, 1.1) in teal, above
write "$A_{1,k}$" at (6.9, 4.15) in orange, above
write "$\\vdots$" at (6.9, 3.25) in orange, above
write "$A_{j,k}$" at (6.9, 2.25) in red, above
write "$\\vdots$" at (6.9, 1.55) in orange, above
write "$A_{m,k}$" at (6.9, 1.1) in orange, above
write "$A_{1,n}$" at (9.4, 4.15) in teal, above
write "$A_{m,n}$" at (9.4, 1.1) in teal, above
write "$Tv_k = A_{1,k} w_1 + \\cdots + A_{m,k} w_m$" at (6.9, 0.25) in orange, above
```

>[!example]- Example: Standard-Basis Matrices of Coordinate and Differentiation Maps
>1. **Coordinate Linear Map from $\mathbb{F}^2$ to $\mathbb{F}^3$:** Define $T \in \mathcal{L}(\mathbb{F}^2, \mathbb{F}^3)$ by $T(x, y) := (x + 3y,\, 2x + 5y,\, 7x + 9y)$. Evaluating $T$ on the standard basis of $\mathbb{F}^2$ gives $T(1, 0) = (1, 2, 7)$ and $T(0, 1) = (3, 5, 9)$. Expressing these outputs in the standard basis of $\mathbb{F}^3$ places them directly into the columns of $\mathcal{M}(T)$:
>$$
>\begin{gather}
>\mathcal{M}(T) = \begin{pmatrix} 1 & 3 \\ 2 & 5 \\ 7 & 9 \end{pmatrix}. \tag{2}
>\end{gather}
>$$
>2. **Polynomial Differentiation Map from $\mathcal{P}_3(\mathbb{R})$ to $\mathcal{P}_2(\mathbb{R})$:** Define $D \in \mathcal{L}(\mathcal{P}_3(\mathbb{R}), \mathcal{P}_2(\mathbb{R}))$ by $Dp := p'$. Applying $D$ to the standard basis $1, x, x^2, x^3$ of $\mathcal{P}_3(\mathbb{R})$ produces $D(1) = 0$, $D(x) = 1$, $D(x^2) = 2x$, and $D(x^3) = 3x^2$. Recording each derivative in the standard basis $1, x, x^2$ of $\mathcal{P}_2(\mathbb{R})$ gives the $3$-by-$4$ matrix:
>$$
>\begin{gather}
>\mathcal{M}(D) = \begin{pmatrix} 0 & 1 & 0 & 0 \\ 0 & 0 & 2 & 0 \\ 0 & 0 & 0 & 3 \end{pmatrix}. \tag{3}
>\end{gather}
>$$

### Vector Space Structure of Matrix Spaces
To mirror the vector space structure of $\mathcal{L}(V, W)$ established in [[Chapter 1 - Vector Space of Linear Maps]], matrices of identical dimensions are added and scaled entrywise:
$$
\begin{align}
& \textbf{Definition: Matrix Addition, Scalar Multiplication, and the Space } \mathbb{F}^{m,n} \\[5mm]
& \quad \text{Let } m \text{ and } n \text{ be positive integers.} \\[3.5mm]
& \qquad \text{1. The set of all } m\text{-by-}n \text{ matrices with entries in } \mathbb{F} \text{ is denoted by } \mathbb{F}^{m,n}. \\[2mm]
& \qquad \text{2. For } A, C \in \mathbb{F}^{m,n}\text{, the \textit{matrix sum} } A + C \in \mathbb{F}^{m,n} \text{ is defined entrywise by} \\[2mm]
& \qquad \quad (A + C)_{j, k} := A_{j, k} + C_{j, k} \quad \text{for all } 1 \le j \le m \text{ and } 1 \le k \le n. \\[2mm]
& \qquad \text{3. For } \lambda \in \mathbb{F} \text{ and } A \in \mathbb{F}^{m,n}\text{, the \textit{scalar multiple} } \lambda A \in \mathbb{F}^{m,n} \text{ is defined entrywise by} \\[2mm]
& \qquad \quad (\lambda A)_{j, k} := \lambda A_{j, k} \quad \text{for all } 1 \le j \le m \text{ and } 1 \le k \le n. \\[2mm]
& \qquad \text{4. The } m\text{-by-}n \text{ \textit{zero matrix}}, \text{ denoted } 0_{m,n} \text{ (or } 0 \text{ when unambiguous), is the matrix in } \mathbb{F}^{m,n} \\[2mm]
& \qquad \quad \text{all of whose entries equal } 0 \in \mathbb{F}.
\end{align}
$$

>[!example]- Example: Entrywise Addition and Scalar Multiplication in $\mathbb{R}^{2,2}$
>Computing a linear combination of two $2$-by-$2$ matrices proceeds entry by entry:
>$$
>\begin{gather}
>2\begin{pmatrix} 3 & 1 \\ -1 & 5 \end{pmatrix} + \begin{pmatrix} 4 & 2 \\ 1 & 6 \end{pmatrix} = \begin{pmatrix} 6 & 2 \\ -2 & 10 \end{pmatrix} + \begin{pmatrix} 4 & 2 \\ 1 & 6 \end{pmatrix} = \begin{pmatrix} 10 & 4 \\ -1 & 16 \end{pmatrix}. \tag{4}
>\end{gather}
>$$

Fixing a basis of $V$ and a basis of $W$, the matrix assignment $T \mapsto \mathcal{M}(T)$ respects both addition and scalar multiplication in $\mathcal{L}(V, W)$:
$$
\begin{align}
& \textbf{Proposition: Linearity of Matrix Representation} \\[5mm]
& \quad \text{Suppose } V \text{ and } W \text{ are finite-dimensional vector spaces over } \mathbb{F} \text{ with } \dim V = n \ge 1 \text{ and } \dim W = m \ge 1\text{,} \\[2mm]
& \quad \text{and fix bases } v_1, \dots, v_n \text{ of } V \text{ and } w_1, \dots, w_m \text{ of } W. \text{ Then with respect to these fixed bases,} \\[2mm]
& \quad \text{for all } S, T \in \mathcal{L}(V, W) \text{ and all } \lambda \in \mathbb{F}\text{:} \\[3.5mm]
& \qquad \text{1. } \mathcal{M}(S + T) = \mathcal{M}(S) + \mathcal{M}(T). \\[2mm]
& \qquad \text{2. } \mathcal{M}(\lambda T) = \lambda \mathcal{M}(T).
\end{align}
$$
(see [[Proof of Linearity of Matrix Representation]])

Equipped with entrywise addition and scalar multiplication, $\mathbb{F}^{m,n}$ satisfies all vector space axioms of [[Chapter 2 - Axiomatic Vector Spaces and Elementary Properties]] and admits a canonical basis of $mn$ single-entry indicator matrices:
$$
\begin{align}
& \textbf{Proposition: Vector Space Structure and Dimension of } \mathbb{F}^{m,n} \\[5mm]
& \quad \text{Suppose } m \text{ and } n \text{ are positive integers. Equipped with matrix addition and scalar multiplication,} \\[2mm]
& \quad \mathbb{F}^{m,n} \text{ is a vector space over } \mathbb{F} \text{ with additive identity } 0_{m,n} \text{ and dimension} \\[3.5mm]
& \qquad \qquad \dim \mathbb{F}^{m,n} = mn. \\[3.5mm]
& \quad \text{Specifically, the list of } mn \text{ distinct \textit{standard matrix units} } E_{j, k} \in \mathbb{F}^{m,n} \text{ (} 1 \le j \le m,\, 1 \le k \le n \text{),} \\[2mm]
& \quad \text{defined by } (E_{j, k})_{r, s} := 1 \text{ when } (r, s) = (j, k) \text{ and } 0 \text{ otherwise, forms a basis of } \mathbb{F}^{m,n}.
\end{align}
$$
(see [[Proof of Vector Space Structure and Dimension of Matrix Spaces]])

>[!info]+ Remark: Linear Representation Into $\mathbb{F}^{m,n}$
>*Proposition: Linearity of Matrix Representation* asserts precisely that the assignment $T \mapsto \mathcal{M}(T)$ is a linear map from $\mathcal{L}(V, W)$ into $\mathbb{F}^{m,n}$. Because every $A \in \mathbb{F}^{m,n}$ expands uniquely as $\sum_{j=1}^m \sum_{k=1}^n A_{j,k} E_{j,k}$ while *Lemma: The Linear Map Lemma* prescribes a unique $T \in \mathcal{L}(V, W)$ for every choice of columns in $W$, this representation establishes an exact correspondence between linear maps and $m$-by-$n$ matrices.

---
# Matrix Multiplication and Slice Representations

### Matrix Multiplication and Composition of Linear Maps
In [[Chapter 1 - Vector Space of Linear Maps]], two linear maps $T \in \mathcal{L}(U, V)$ and $S \in \mathcal{L}(V, W)$ compose to form $ST \in \mathcal{L}(U, W)$. Expressing $(ST)u_k$ in terms of the chosen bases $u_1, \dots, u_p$ of $U$, $v_1, \dots, v_n$ of $V$, and $w_1, \dots, w_m$ of $W$ dictates the exact algebraic formula for multiplying two matrices:
$$
\begin{align}
& \textbf{Definition: Matrix Multiplication} \\[5mm]
& \quad \text{Suppose } A \text{ is an } m\text{-by-}n \text{ matrix and } B \text{ is an } n\text{-by-}p \text{ matrix over } \mathbb{F}. \text{ The \textit{product} } AB \text{ is defined} \\[2mm]
& \quad \text{to be the } m\text{-by-}p \text{ matrix whose entry in row } j\text{, column } k \text{ (} 1 \le j \le m,\, 1 \le k \le p \text{) is:} \\[3.5mm]
& \qquad \qquad (AB)_{j, k} := \sum_{r=1}^n A_{j, r} B_{r, k} = A_{j, 1} B_{1, k} + \cdots + A_{j, n} B_{n, k}.
\end{align}
$$

>[!example]- Example: Multiplying a $3$-by-$2$ Matrix and a $2$-by-$4$ Matrix
>Multiplying a $3$-by-$2$ matrix on the left by a $2$-by-$4$ matrix on the right produces a $3$-by-$4$ matrix because the inner dimensions both equal $2$:
>$$
>\begin{gather}
>\begin{pmatrix} 1 & 2 \\ 3 & 4 \\ 5 & 6 \end{pmatrix} \begin{pmatrix} 6 & 5 & 4 & 3 \\ 2 & 1 & 0 & -1 \end{pmatrix} = \begin{pmatrix} 10 & 7 & 4 & 1 \\ 26 & 19 & 12 & 5 \\ 42 & 31 & 20 & 9 \end{pmatrix}. \tag{5}
>\end{gather}
>$$
>For example, the entry in row $2$, column $1$ of the product in step 5 is $3 \cdot 6 + 4 \cdot 2 = 26$.

>[!warning]+ Warning: Dimension-Matching Requirements and Noncommutativity
>Two structural constraints distinguish matrix multiplication from scalar multiplication in $\mathbb{F}$:
>1. **Dimension Matching:** The product $AB$ is defined *only* when the number of columns of the left factor $A$ equals the number of rows of the right factor $B$. Consequently, in step 5 above, the $3$-by-$2$ times $2$-by-$4$ product is well-defined, whereas the reversed product is completely undefined because $4 \neq 3$.
>2. **Noncommutativity ($AB \neq BA$):** Even when both $A$ and $B$ are square $n$-by-$n$ matrices with $n \ge 2$ so that both $AB$ and $BA$ are defined, $AB$ need not equal $BA$. For instance, taking
>$$
>\begin{gather}
>A := \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}, \qquad B := \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix} \tag{6}
>\end{gather}
>$$
>in $\mathbb{F}^{2,2}$ yields $AB = 0_{2,2}$, whereas $BA = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix} \neq 0_{2,2}$. Thus $AB \neq BA$ in step 6, mirroring *Proposition: Noncommutativity of $\mathcal{L}(V)$ for $\dim V > 1$* in [[Chapter 1 - Vector Space of Linear Maps]].

With *Definition: Matrix Multiplication* in place, matrix multiplication corresponds identically to composition of linear maps whenever shared intermediate bases agree:
$$
\begin{align}
& \textbf{Theorem: Matrix of a Product of Linear Maps} \\[5mm]
& \quad \text{Suppose } U, V, \text{ and } W \text{ are finite-dimensional vector spaces over } \mathbb{F} \text{ with bases } u_1, \dots, u_p \text{ of } U\text{,} \\[2mm]
& \quad v_1, \dots, v_n \text{ of } V\text{, and } w_1, \dots, w_m \text{ of } W \text{ (} m, n, p \ge 1 \text{). If } T \in \mathcal{L}(U, V) \text{ and } S \in \mathcal{L}(V, W)\text{, then:} \\[3.5mm]
& \qquad \qquad \mathcal{M}\big(ST, (u_1, \dots, u_p), (w_1, \dots, w_m)\big) = \mathcal{M}\big(S, (v_1, \dots, v_n), (w_1, \dots, w_m)\big)\, \mathcal{M}\big(T, (u_1, \dots, u_p), (v_1, \dots, v_n)\big), \\[3.5mm]
& \quad \text{abbreviated } \mathcal{M}(ST) = \mathcal{M}(S)\mathcal{M}(T) \text{ when the bases are clear from context.}
\end{align}
$$
(see [[Proof of Matrix of a Product of Linear Maps]])

>[!danger]+ Intuition: Why Matrix Multiplication Is Defined That Way
>The row-by-column summation formula $(AB)_{j, k} = \sum_{r=1}^n A_{j, r} B_{r, k}$ is not an arbitrary computational rule; it is uniquely forced by linearity of composition. Expanding $T u_k = \sum_{r=1}^n B_{r, k} v_r$ and then applying $S$ expands $S v_r = \sum_{j=1}^m A_{j, r} w_j$. Reversing the order of the two finite sums gathers the total coefficient of $w_j$ in $(ST)u_k$ as $\sum_{r=1}^n A_{j, r} B_{r, k}$. *Theorem: Matrix of a Product of Linear Maps* is the exact reason matrix multiplication is neither entrywise nor commutative.

Although matrix multiplication fails commutativity, it inherits associativity, left and right distributivity over matrix addition, and scalar bilinearity directly from *Proposition: Linearity and Algebraic Properties of Products of Linear Maps* in [[Chapter 1 - Vector Space of Linear Maps]]:
$$
\begin{align}
& \textbf{Proposition: Algebraic Properties of Matrix Multiplication} \\[5mm]
& \quad \text{Whenever matrix dimensions match so that the indicated products and sums are defined:} \\[3.5mm]
& \qquad \text{1. \textit{Associativity:}} \quad (AB)C = A(BC) \quad \text{for all } A \in \mathbb{F}^{m, n},\; B \in \mathbb{F}^{n, p},\; C \in \mathbb{F}^{p, q}. \\[2mm]
& \qquad \text{2. \textit{Left Distributivity:}} \quad A(B + C) = AB + AC \quad \text{for all } A \in \mathbb{F}^{m, n} \text{ and } B, C \in \mathbb{F}^{n, p}. \\[2mm]
& \qquad \text{3. \textit{Right Distributivity:}} \quad (D + E)F = DF + EF \quad \text{for all } D, E \in \mathbb{F}^{m, n} \text{ and } F \in \mathbb{F}^{n, p}. \\[2mm]
& \qquad \text{4. \textit{Scalar Bilinearity:}} \quad (\lambda A)B = A(\lambda B) = \lambda(AB) \quad \text{for all } \lambda \in \mathbb{F},\; A \in \mathbb{F}^{m, n},\; B \in \mathbb{F}^{n, p}.
\end{align}
$$
(see [[Proof of Algebraic Properties of Matrix Multiplication]])

### Row and Column Views of Matrix Multiplication
Treating individual rows and columns of a matrix as matrices in $\mathbb{F}^{1, n}$ and $\mathbb{F}^{m, 1}$ reframes matrix multiplication at three progressively higher structural levels: entrywise, slicewise, and as linear combinations.
$$
\begin{align}
& \textbf{Definition: Row and Column Slices of a Matrix} \\[5mm]
& \quad \text{Suppose } A \in \mathbb{F}^{m, n}. \\[3.5mm]
& \qquad \text{1. For each } j \in \{1, \dots, m\}\text{, } A_{j, \cdot} \in \mathbb{F}^{1, n} \text{ denotes the } 1\text{-by-}n \text{ matrix consisting of row } j \text{ of } A. \\[2mm]
& \qquad \text{2. For each } k \in \{1, \dots, n\}\text{, } A_{\cdot, k} \in \mathbb{F}^{m, 1} \text{ denotes the } m\text{-by-}1 \text{ matrix consisting of column } k \text{ of } A. \\[3.5mm]
& \quad \text{\textit{Scalar Identification Convention:}} \text{ A } 1\text{-by-}1 \text{ matrix } (c) \in \mathbb{F}^{1, 1} \text{ is identified with its scalar entry } c \in \mathbb{F}.
\end{align}
$$

>[!example]- Example: Extracting Row and Column Slices and $1$-by-$1$ Scalar Products
>If $A = \begin{pmatrix} 8 & 4 & 5 \\ 1 & 9 & 7 \end{pmatrix} \in \mathbb{R}^{2, 3}$, then its second row and second column are:
>$$
>\begin{gather}
>A_{2, \cdot} = \begin{pmatrix} 1 & 9 & 7 \end{pmatrix} \in \mathbb{R}^{1, 3}, \qquad A_{\cdot, 2} = \begin{pmatrix} 4 \\ 9 \end{pmatrix} \in \mathbb{R}^{2, 1}. \tag{7}
>\end{gather}
>$$
>Multiplying a $1$-by-$2$ row by a $2$-by-$1$ column produces a $1$-by-$1$ matrix identified with a scalar:
>$$
>\begin{gather}
>\begin{pmatrix} 3 & 4 \end{pmatrix} \begin{pmatrix} 6 \\ 2 \end{pmatrix} = \begin{pmatrix} 26 \end{pmatrix} = 26. \tag{8}
>\end{gather}
>$$

Using the slice notation of *Definition: Row and Column Slices of a Matrix* and the $1$-by-$1$ scalar identification illustrated in step 8, every entry of $AB$ equals the product of the corresponding row of $A$ and column of $B$:
$$
\begin{align}
& \textbf{Proposition: Entry of a Matrix Product as Row-Times-Column} \\[5mm]
& \quad \text{Suppose } A \in \mathbb{F}^{m, n} \text{ and } B \in \mathbb{F}^{n, p}. \text{ Then under the } 1\text{-by-}1 \text{ scalar identification convention,} \\[3.5mm]
& \qquad \qquad (AB)_{j, k} = A_{j, \cdot} B_{\cdot, k} \qquad \text{for all } 1 \le j \le m \text{ and } 1 \le k \le p.
\end{align}
$$
(see [[Proof of Entry of a Matrix Product as Row-Times-Column]])

More broadly, forming an entire column or row of $AB$ requires only the corresponding column of $B$ or row of $A$:
$$
\begin{align}
& \textbf{Proposition: Columns and Rows of a Matrix Product} \\[5mm]
& \quad \text{Suppose } A \in \mathbb{F}^{m, n} \text{ and } B \in \mathbb{F}^{n, p}. \text{ Then:} \\[3.5mm]
& \qquad \text{1. For each } k \in \{1, \dots, p\}\text{, } (AB)_{\cdot, k} = A B_{\cdot, k} \text{ (column } k \text{ of } AB \text{ equals } A \text{ times column } k \text{ of } B\text{).} \\[2mm]
& \qquad \text{2. For each } j \in \{1, \dots, m\}\text{, } (AB)_{j, \cdot} = A_{j, \cdot} B \text{ (row } j \text{ of } AB \text{ equals row } j \text{ of } A \text{ times } B\text{).}
\end{align}
$$
(see [[Proof of Columns and Rows of a Matrix Product]])

When a matrix multiplies a single column vector on the right or a single row vector on the left, the product expands explicitly as a linear combination of the columns or rows of the matrix:
$$
\begin{align}
& \textbf{Proposition: Matrix-Vector Products as Linear Combinations of Columns and Rows} \\[5mm]
& \quad \text{1. Suppose } A \in \mathbb{F}^{m, n} \text{ and } b = \begin{pmatrix} b_1 \\ \vdots \\ b_n \end{pmatrix} \in \mathbb{F}^{n, 1}. \text{ Then:} \\[3.5mm]
& \qquad \qquad A b = \sum_{k=1}^n b_k A_{\cdot, k} = b_1 A_{\cdot, 1} + \cdots + b_n A_{\cdot, n} \in \mathbb{F}^{m, 1}. \\[3.5mm]
& \quad \text{2. Suppose } a = \begin{pmatrix} a_1 & \cdots & a_n \end{pmatrix} \in \mathbb{F}^{1, n} \text{ and } B \in \mathbb{F}^{n, p}. \text{ Then:} \\[3.5mm]
& \qquad \qquad a B = \sum_{j=1}^n a_j B_{j, \cdot} = a_1 B_{1, \cdot} + \cdots + a_n B_{n, \cdot} \in \mathbb{F}^{1, p}.
\end{align}
$$
(see [[Proof of Matrix-Vector Products as Linear Combinations of Columns and Rows]])

>[!example]- Example: Matrix-Column Product as a Linear Combination of Columns
>Multiplying a $3$-by-$2$ matrix by a $2$-by-$1$ column vector produces a linear combination of the columns weighted by the entries of the column vector:
>$$
>\begin{gather}
>\begin{pmatrix} 1 & 2 \\ 3 & 4 \\ 5 & 6 \end{pmatrix} \begin{pmatrix} 5 \\ 1 \end{pmatrix} = \begin{pmatrix} 7 \\ 19 \\ 31 \end{pmatrix} = 5\begin{pmatrix} 1 \\ 3 \\ 5 \end{pmatrix} + 1\begin{pmatrix} 2 \\ 4 \\ 6 \end{pmatrix}. \tag{9}
>\end{gather}
>$$

Combining *Proposition: Columns and Rows of a Matrix Product* with *Proposition: Matrix-Vector Products as Linear Combinations of Columns and Rows* yields the dual column-combination and row-combination interpretations of any matrix product $CR$, which serve as the structural engine of the column–row factorization:
$$
\begin{align}
& \textbf{Corollary: Matrix Multiplication as Linear Combinations of Columns and Rows} \\[5mm]
& \quad \text{Suppose } C \in \mathbb{F}^{m, c} \text{ and } R \in \mathbb{F}^{c, n}. \text{ Then:} \\[3.5mm]
& \qquad \text{1. For each } k \in \{1, \dots, n\}\text{, column } k \text{ of } CR \text{ is a linear combination of the columns of } C \text{ with} \\[2mm]
& \qquad \quad \text{coefficients from column } k \text{ of } R\text{:} \quad (CR)_{\cdot, k} = \sum_{r=1}^c R_{r, k} C_{\cdot, r}. \\[3.5mm]
& \qquad \text{2. For each } j \in \{1, \dots, m\}\text{, row } j \text{ of } CR \text{ is a linear combination of the rows of } R \text{ with} \\[2mm]
& \qquad \quad \text{coefficients from row } j \text{ of } C\text{:} \quad (CR)_{j, \cdot} = \sum_{r=1}^c C_{j, r} R_{r, \cdot}.
\end{align}
$$
(see [[Proof of Matrix Multiplication as Linear Combinations of Columns and Rows]])

>[!danger]+ Intuition: Four Complementary Viewpoints of a Matrix Product $CR$
>*Corollary: Matrix Multiplication as Linear Combinations of Columns and Rows* reveals why matrix factorization controls subspace dimension. From the column perspective, every column of $CR$ lies inside $\operatorname{span}(C_{\cdot, 1}, \dots, C_{\cdot, c}) \subseteq \mathbb{F}^{m, 1}$, so the columns of $C$ generate all columns of $CR$ using the columns of $R$ as coefficient recipes. Simultaneously, from the row perspective, every row of $CR$ lies inside $\operatorname{span}(R_{1, \cdot}, \dots, R_{c, \cdot}) \subseteq \mathbb{F}^{1, n}$, so the rows of $R$ generate all rows of $CR$ using the rows of $C$ as coefficient recipes.

---
# Rank, Transposition, and Factorizations

### Column Rank, Row Rank, and the Matrix Transpose
Every matrix $A \in \mathbb{F}^{m, n}$ determines two intrinsic subspaces: the span of its $n$ columns inside $\mathbb{F}^{m, 1}$ and the span of its $m$ rows inside $\mathbb{F}^{1, n}$. Their dimensions define the column rank and row rank of $A$:
$$
\begin{align}
& \textbf{Definition: Column Rank and Row Rank of a Matrix} \\[5mm]
& \quad \text{Suppose } A \in \mathbb{F}^{m, n}. \\[3.5mm]
& \qquad \text{1. The \textit{column rank} of } A \text{ is } \dim \operatorname{span}(A_{\cdot, 1}, \dots, A_{\cdot, n}) \subseteq \mathbb{F}^{m, 1}. \\[2mm]
& \qquad \text{2. The \textit{row rank} of } A \text{ is } \dim \operatorname{span}(A_{1, \cdot}, \dots, A_{m, \cdot}) \subseteq \mathbb{F}^{1, n}.
\end{align}
$$
Because $A$ has $n$ columns inside the $m$-dimensional space $\mathbb{F}^{m, 1}$ and $m$ rows inside the $n$-dimensional space $\mathbb{F}^{1, n}$, *Proposition: Monotonicity of Subspace Dimension* and *Theorem: Length of a Linearly Independent List Bounds the Length of a Spanning List* (from [[Chapter 3 - Dimension]] and [[Chapter 1 - Span and Linear Independence]]) force both the column rank and the row rank of $A$ to be at most $\min\{m, n\}$.

>[!example]- Example: Computing Column Rank and Row Rank of a $2$-by-$4$ Matrix
>Consider the $2$-by-$4$ matrix:
>$$
>\begin{gather}
>A = \begin{pmatrix} 4 & 7 & 1 & 8 \\ 3 & 5 & 2 & 9 \end{pmatrix} \in \mathbb{R}^{2, 4}. \tag{10}
>\end{gather}
>$$
>The column rank of $A$ in step 10 is the dimension of $\operatorname{span}\!\left(\begin{pmatrix} 4 \\ 3 \end{pmatrix}, \begin{pmatrix} 7 \\ 5 \end{pmatrix}, \begin{pmatrix} 1 \\ 2 \end{pmatrix}, \begin{pmatrix} 8 \\ 9 \end{pmatrix}\right)$ in $\mathbb{R}^{2, 1}$. Neither of the first two columns is a scalar multiple of the other, so this span has dimension at least $2$; since $\dim \mathbb{R}^{2, 1} = 2$, the column rank of $A$ equals $2$.
>
>Similarly, the row rank of $A$ is the dimension of $\operatorname{span}\!\big((4, 7, 1, 8),\, (3, 5, 2, 9)\big)$ in $\mathbb{R}^{1, 4}$. Because neither row is a scalar multiple of the other, the two rows are linearly independent, so the row rank of $A$ also equals $2$.

Exchanging rows and columns converts column operations into row operations and vice versa through the matrix transpose:
$$
\begin{align}
& \textbf{Definition: Transpose of a Matrix} \\[5mm]
& \quad \text{Suppose } A \in \mathbb{F}^{m, n}. \text{ The \textit{transpose} of } A\text{, denoted } A^{\mathrm{t}} \in \mathbb{F}^{n, m}\text{, is the } n\text{-by-}m \text{ matrix} \\[2mm]
& \quad \text{obtained by interchanging rows and columns of } A\text{, defined entrywise by:} \\[3.5mm]
& \qquad \qquad (A^{\mathrm{t}})_{k, j} := A_{j, k} \qquad \text{for all } 1 \le k \le n \text{ and } 1 \le j \le m.
\end{align}
$$

>[!info]+ Remark: Alternative Transpose Notations
>Alongside the upright-superscript notation $A^{\mathrm{t}}$ used throughout this volume, scientific and engineering literature routinely denotes the matrix transpose by $A^{\mathsf{T}}$ or $A^\top$.

>[!example]- Example: Transposing a $3$-by-$2$ Matrix
>Interchanging rows and columns of a $3$-by-$2$ matrix produces a $2$-by-$3$ matrix:
>$$
>\begin{gather}
>A = \begin{pmatrix} 5 & -7 \\ 3 & 8 \\ -4 & 2 \end{pmatrix} \in \mathbb{R}^{3, 2} \qquad \implies \qquad A^{\mathrm{t}} = \begin{pmatrix} 5 & 3 & -4 \\ -7 & 8 & 2 \end{pmatrix} \in \mathbb{R}^{2, 3}. \tag{11}
>\end{gather}
>$$

Matrix transposition is linear, involutive, and reverses the order of matrix products:
$$
\begin{align}
& \textbf{Proposition: Algebraic Properties of Matrix Transposition} \\[5mm]
& \quad \text{Suppose } m, n, \text{ and } p \text{ are positive integers, } A, B \in \mathbb{F}^{m, n}\text{, } C \in \mathbb{F}^{n, p}\text{, and } \lambda \in \mathbb{F}. \text{ Then:} \\[3.5mm]
& \qquad \text{1. \textit{Linearity:}} \quad (A + B)^{\mathrm{t}} = A^{\mathrm{t}} + B^{\mathrm{t}} \quad \text{and} \quad (\lambda A)^{\mathrm{t}} = \lambda A^{\mathrm{t}} \quad \text{(so } A \mapsto A^{\mathrm{t}} \text{ belongs to } \mathcal{L}(\mathbb{F}^{m, n}, \mathbb{F}^{n, m})\text{).} \\[2mm]
& \qquad \text{2. \textit{Involution:}} \quad (A^{\mathrm{t}})^{\mathrm{t}} = A. \\[2mm]
& \qquad \text{3. \textit{Order Reversal on Products:}} \quad (AC)^{\mathrm{t}} = C^{\mathrm{t}} A^{\mathrm{t}}.
\end{align}
$$
(see [[Proof of Algebraic Properties of Matrix Transposition]])

### Column–Row Factorization and Matrix Rank
Whenever $A \in \mathbb{F}^{m, n}$ has nonzero column rank $c \ge 1$, *Theorem: Spanning-List Reduction to a Basis* in [[Chapter 2 - Bases]] extracts a basis of $c$ columns of $A$ to form an $m$-by-$c$ matrix $C$, while the unique basis expansion of each column of $A$ fills a $c$-by-$n$ coefficient matrix $R$ such that $A = CR$:
$$
\begin{align}
& \textbf{Theorem: Column–Row Factorization} \\[5mm]
& \quad \text{Suppose } A \in \mathbb{F}^{m, n} \text{ has entries in } \mathbb{F} \text{ and column rank } c \ge 1. \text{ Then there exist} \\[2mm]
& \quad \text{an } m\text{-by-}c \text{ matrix } C \in \mathbb{F}^{m, c} \text{ and a } c\text{-by-}n \text{ matrix } R \in \mathbb{F}^{c, n} \text{ such that} \\[3.5mm]
& \qquad \qquad A = C R.
\end{align}
$$
(see [[Proof of Column-Row Factorization]])

>[!danger]+ Intuition: Compressing an $m$-by-$n$ Array Through a Rank-$c$ Bottleneck
>In a large rectangular array $A \in \mathbb{F}^{m, n}$ whose column rank $c$ is much smaller than both $m$ and $n$, the columns of $A$ carry massive redundancy: only $c$ linearly independent dictionary columns (assembled into $C \in \mathbb{F}^{m, c}$) are needed to reconstruct every single column of $A$ via $c$-entry weight recipes (assembled into $R \in \mathbb{F}^{c, n}$). Storing $C$ and $R$ replaces $mn$ entries with $c(m + n)$ entries and routes every matrix-vector multiplication $Ax = C(Rx)$ through an intermediate space of dimension $c$.

```easy-tikz
title $\text{Column–Row Factorization Block Schematic: } A_{m \times n} = C_{m \times c} R_{c \times n}$
xlabel $x_1$
ylabel $x_2$
show x from 0.0 to 12.2 and y from 0.0 to 5.8
axes on the edges
equal scale
size 12 x 8
draw a segment from (0.8, 1.2) to (4.6, 1.2) in teal, very thick
draw a segment from (4.6, 1.2) to (4.6, 4.4) in teal, very thick
draw a segment from (4.6, 4.4) to (0.8, 4.4) in teal, very thick
draw a segment from (0.8, 4.4) to (0.8, 1.2) in teal, very thick
draw a segment from (5.9, 1.2) to (7.0, 1.2) in orange, very thick
draw a segment from (7.0, 1.2) to (7.0, 4.4) in orange, very thick
draw a segment from (7.0, 4.4) to (5.9, 4.4) in orange, very thick
draw a segment from (5.9, 4.4) to (5.9, 1.2) in orange, very thick
draw a segment from (7.6, 2.25) to (11.4, 2.25) in green, very thick
draw a segment from (11.4, 2.25) to (11.4, 3.35) in green, very thick
draw a segment from (11.4, 3.35) to (7.6, 3.35) in green, very thick
draw a segment from (7.6, 3.35) to (7.6, 2.25) in green, very thick
draw an arrow from (7.5, 5.1) to (6.65, 4.85) in red, dashed
draw an arrow from (7.9, 4.95) to (7.35, 3.45) in red, dashed
write "$A$" at (2.7, 2.7) in teal, above
write "$m$" at (0.55, 2.7) in teal, left
write "$n$" at (2.7, 4.55) in teal, above
write "$m \\times n$" at (2.7, 0.5) in teal, above
write "$=$" at (5.25, 2.7) in black, above
write "$C$" at (6.45, 2.7) in orange, above
write "$m$" at (5.7, 2.7) in orange, left
write "$c$" at (6.45, 4.55) in orange, above
write "$m \\times c$" at (6.45, 0.5) in orange, above
write "$R$" at (9.5, 2.7) in green, above
write "$c$" at (7.38, 2.7) in green, left
write "$n$" at (9.5, 3.5) in green, above
write "$c \\times n$" at (9.5, 0.5) in green, above
write "$\\text{rank bottleneck } c \\le \\min\\{m, n\\}$" at (9.2, 5.1) in red, above
```

Applying *Corollary: Matrix Multiplication as Linear Combinations of Columns and Rows* to $A = CR$ shows immediately that every row of $A$ lies in the span of the $c$ rows of $R$, forcing $\text{row rank}(A) \le \text{column rank}(A)$. Repeating the exact same inequality on $A^{\mathrm{t}}$ yields the reverse inequality and proves one of the central structural symmetries of linear algebra:
$$
\begin{gather}
\textbf{Theorem: Equality of Column Rank and Row Rank} \\[5mm]
\text{Suppose } A \in \mathbb{F}^{m, n}. \text{ Then the column rank of } A \text{ equals the row rank of } A.
\end{gather}
$$
(see [[Proof of Equality of Column Rank and Row Rank]])

Because the column rank and row rank coincide for every matrix in $\mathbb{F}^{m, n}$, a single integer captures both invariants:
$$
\begin{align}
& \textbf{Definition: Rank of a Matrix} \\[5mm]
& \quad \text{For } A \in \mathbb{F}^{m, n}\text{, the \textit{rank} of } A\text{, denoted } \operatorname{rank} A\text{, is the common value of the column rank} \\[2mm]
& \quad \text{and row rank of } A\text{:} \\[3.5mm]
& \qquad \qquad \operatorname{rank} A := \dim \operatorname{span}(A_{\cdot, 1}, \dots, A_{\cdot, n}) = \dim \operatorname{span}(A_{1, \cdot}, \dots, A_{m, \cdot}).
\end{align}
$$

Specializing *Theorem: Column–Row Factorization* to the smallest nonzero rank $c = 1$ shows that nonzero rank-$1$ matrices are precisely outer products of a column vector and a row vector:
$$
\begin{align}
& \textbf{Proposition: Outer-Product Characterization of Rank-One Matrices} \\[5mm]
& \quad \text{Suppose } A \in \mathbb{F}^{m, n} \text{ with } A \neq 0_{m, n}. \text{ Then } \operatorname{rank} A = 1 \text{ if and only if there exist} \\[2mm]
& \quad (c_1, \dots, c_m) \in \mathbb{F}^m \text{ and } (d_1, \dots, d_n) \in \mathbb{F}^n \text{ such that} \\[3.5mm]
& \qquad \qquad A_{j, k} = c_j d_k \qquad \text{for every } j \in \{1, \dots, m\} \text{ and every } k \in \{1, \dots, n\} \\[3.5mm]
& \quad \text{(equivalently, } A = c d \text{ for the column vector } c \in \mathbb{F}^{m, 1} \text{ and row vector } d \in \mathbb{F}^{1, n}\text{).}
\end{align}
$$
(see [[Proof of Outer-Product Characterization of Rank-One Matrices]])

### Canonical Rank-Normal Form and Square-Matrix Injectivity
For a linear map $T \in \mathcal{L}(V, W)$ between finite-dimensional spaces, choosing arbitrary bases can produce dense matrices $\mathcal{M}(T)$, yet $\mathcal{M}(T)$ can never be made sparser than $\dim \operatorname{range} T$ nonzero entries. Conversely, adapting a basis of $V$ to $\operatorname{null} T$ and extending the resulting range basis in $W$ puts $\mathcal{M}(T)$ into canonical diagonal-$1$ block form:
$$
\begin{align}
& \textbf{Proposition: Canonical Rank-Normal Form and Nonzero-Entry Lower Bound} \\[5mm]
& \quad \text{Suppose } V \text{ and } W \text{ are finite-dimensional vector spaces over } \mathbb{F} \text{ with } \dim V = n \ge 1 \text{ and } \dim W = m \ge 1\text{,} \\[2mm]
& \quad \text{and let } T \in \mathcal{L}(V, W) \text{ with } r := \dim \operatorname{range} T. \text{ Then:} \\[3.5mm]
& \qquad \text{1. With respect to every choice of basis of } V \text{ and basis of } W\text{, the matrix } \mathcal{M}(T) \text{ has at least } r \text{ nonzero entries.} \\[2mm]
& \qquad \text{2. There exist a basis } v_1, \dots, v_n \text{ of } V \text{ and a basis } w_1, \dots, w_m \text{ of } W \text{ such that} \\[3.5mm]
& \qquad \qquad \mathcal{M}\big(T, (v_1, \dots, v_n), (w_1, \dots, w_m)\big)_{j, k} = \begin{cases} 1 & \text{if } 1 \le j = k \le r, \\ 0 & \text{otherwise.} \end{cases}
\end{align}
$$
(see [[Proof of Canonical Rank-Normal Form and Nonzero-Entry Lower Bound]])

>[!example]- Example: Canonical Rank-Normal Form of Differentiation on $\mathcal{P}_3(\mathbb{R})$
>Recall the differentiation map $D \in \mathcal{L}(\mathcal{P}_3(\mathbb{R}), \mathcal{P}_2(\mathbb{R}))$ from step 3, which satisfies $\operatorname{range} D = \mathcal{P}_2(\mathbb{R})$ and $\dim \operatorname{range} D = 3$. Replacing the standard bases by $v_1 := x$, $v_2 := \frac{1}{2}x^2$, $v_3 := \frac{1}{3}x^3$, $v_4 := 1$ of $\mathcal{P}_3(\mathbb{R})$ and $w_1 := 1$, $w_2 := x$, $w_3 := x^2$ of $\mathcal{P}_2(\mathbb{R})$ yields $Dv_1 = w_1$, $Dv_2 = w_2$, $Dv_3 = w_3$, and $Dv_4 = 0$, transforming step 3 into the canonical rank-normal form:
>$$
>\begin{gather}
>\mathcal{M}\big(D, (v_1, v_2, v_3, v_4), (w_1, w_2, w_3)\big) = \begin{pmatrix} 1 & 0 & 0 & 0 \\ 0 & 1 & 0 & 0 \\ 0 & 0 & 1 & 0 \end{pmatrix}. \tag{12}
>\end{gather}
>$$

Finally, when $T \in \mathcal{L}(V)$ is a linear operator on an $n$-dimensional space $V$, its matrix $M$ with respect to any pair of bases of $V$ is a square $n$-by-$n$ matrix, and injectivity of $T$ is equivalent to full rank $n$ from either the column or row viewpoint:
$$
\begin{align}
& \textbf{Proposition: Square-Matrix Rank and Injectivity Equivalences} \\[5mm]
& \quad \text{Suppose } V \text{ is finite-dimensional with } \dim V = n \ge 1\text{, } T \in \mathcal{L}(V)\text{, and } u_1, \dots, u_n \text{ and } v_1, \dots, v_n \\[2mm]
& \quad \text{are bases of } V. \text{ Let } M := \mathcal{M}\big(T, (u_1, \dots, u_n), (v_1, \dots, v_n)\big) \in \mathbb{F}^{n, n}. \text{ Then the following five} \\[2mm]
& \quad \text{conditions are equivalent:} \\[3.5mm]
& \qquad \text{(a) } T \text{ is injective.} \\[2mm]
& \qquad \text{(b) The columns } M_{\cdot, 1}, \dots, M_{\cdot, n} \text{ are linearly independent in } \mathbb{F}^{n, 1}. \\[2mm]
& \qquad \text{(c) The columns } M_{\cdot, 1}, \dots, M_{\cdot, n} \text{ span } \mathbb{F}^{n, 1}. \\[2mm]
& \qquad \text{(d) The rows } M_{1, \cdot}, \dots, M_{n, \cdot} \text{ span } \mathbb{F}^{1, n}. \\[2mm]
& \qquad \text{(e) The rows } M_{1, \cdot}, \dots, M_{n, \cdot} \text{ are linearly independent in } \mathbb{F}^{1, n}.
\end{align}
$$
(see [[Proof of Square-Matrix Rank and Injectivity Equivalences]])

>[!question]+ Application: Column-Space and Row-Space Diagnostics for Square Systems
>*Proposition: Square-Matrix Rank and Injectivity Equivalences* connects operator injectivity directly to matrix rank: an operator $T \in \mathcal{L}(V)$ on an $n$-dimensional space is injective if and only if its square matrix representation $M \in \mathbb{F}^{n, n}$ has $\operatorname{rank} M = n$. Whenever $\operatorname{rank} M < n$, both the columns fail to span $\mathbb{F}^{n, 1}$ and the rows fail to span $\mathbb{F}^{1, n}$, signaling a nonzero null space $\operatorname{null} T \neq \{0_V\}$ by *Theorem: Null-Space Criterion for Injectivity* in [[Chapter 2 - Null Spaces and Ranges]].

---
# Applied Examples

>[!example]- Example: Differential Velocity Matrix Across Non-Standard Joint and Twist Bases (Robotics and Kinematics)
>
>**Premise:**
>Consider a planar three-degree-of-freedom serial robotic manipulator whose instantaneous joint angular velocities are $\dot{q} = (\dot{q}_1, \dot{q}_2, \dot{q}_3) \in \mathbb{R}^3$ and whose instantaneous end-effector spatial twist is $\xi = (v_x, v_y, \omega_z) \in \mathbb{R}^3$, where $(v_x, v_y)$ denotes planar linear velocity and $\omega_z$ denotes planar angular velocity. At a nominal arm configuration, the differential kinematics operator $T \in \mathcal{L}(\mathbb{R}^3)$ is defined in standard coordinates by:
>$$
>\begin{gather}
>T(\dot{q}_1, \dot{q}_2, \dot{q}_3) := \big(-2\dot{q}_1 - \dot{q}_2,\;\; 3\dot{q}_1 + 2\dot{q}_2 + \dot{q}_3,\;\; \dot{q}_1 + \dot{q}_2 + 2\dot{q}_3\big). \tag{13}
>\end{gather}
>$$
>To decouple shoulder–elbow synergies from wrist actuation, kinematics engineers specify a synergistic joint-velocity basis $(u_1, u_2, u_3)$ and a task-space twist basis $(w_1, w_2, w_3)$ of $\mathbb{R}^3$:
>$$
>\begin{align}
>u_1 &:= (1, -1, 0), \qquad & u_2 &:= (0, 1, -1), \qquad & u_3 &:= (0, 0, 1), \\[2mm]
>w_1 &:= (1, 0, 0), \qquad & w_2 &:= (0, 1, 1), \qquad & w_3 &:= (0, 0, 1). \tag{14}
>\end{align}
>$$
>
>**Problem Statement:**
>1. Verify that $(u_1, u_2, u_3)$ and $(w_1, w_2, w_3)$ in step 14 are bases of $\mathbb{R}^3$, and compute both the standard-basis matrix $\mathcal{M}(T)$ and the synergistic-to-task matrix $M := \mathcal{M}(T, (u_1, u_2, u_3), (w_1, w_2, w_3))$.
>2. Express the joint velocity $\dot{q} = (2, -1, 3)$ in the basis $(u_1, u_2, u_3)$ as a coordinate column $b \in \mathbb{R}^{3, 1}$, compute $Mb$ via *Proposition: Matrix-Vector Products as Linear Combinations of Columns and Rows*, and reconstruct the resulting end-effector twist $T\dot{q}$ in standard coordinates.
>3. Apply *Proposition: Square-Matrix Rank and Injectivity Equivalences* to determine whether $T$ is injective (kinematically non-singular) directly from the columns of $M$.
>
>**Solution:**
>
>**Step 1: Basis Verification and Computation of $\mathcal{M}(T)$ and $M$:**
>Suppose $c_1 u_1 + c_2 u_2 + c_3 u_3 = (0, 0, 0)$. Step 14 gives $(c_1,\, -c_1 + c_2,\, -c_2 + c_3) = (0, 0, 0)$, forcing $c_1 = 0$, hence $c_2 = 0$, hence $c_3 = 0$. Similarly, $d_1 w_1 + d_2 w_2 + d_3 w_3 = (d_1,\, d_2,\, d_2 + d_3) = (0, 0, 0)$ forces $d_1 = d_2 = d_3 = 0$. Because $\dim \mathbb{R}^3 = 3$, *Theorem: Linearly Independent List of Full Dimension Is a Basis* in [[Chapter 3 - Dimension]] certifies that $(u_1, u_2, u_3)$ and $(w_1, w_2, w_3)$ are both bases of $\mathbb{R}^3$.
>
>Evaluating step 13 on the standard basis $e_1, e_2, e_3$ yields $Te_1 = (-2, 3, 1)$, $Te_2 = (-1, 2, 1)$, and $Te_3 = (0, 1, 2)$, so the standard-basis matrix is:
>$$
>\begin{gather}
>\mathcal{M}(T) = \begin{pmatrix} -2 & -1 & 0 \\ 3 & 2 & 1 \\ 1 & 1 & 2 \end{pmatrix}. \tag{15}
>\end{gather}
>$$
>To construct $M = \mathcal{M}(T, (u_1, u_2, u_3), (w_1, w_2, w_3))$, evaluate step 13 on each $u_k$ and expand the result in $(w_1, w_2, w_3)$:
>$$
>\begin{align}
>Tu_1 &= T(1, -1, 0) = (-1, 1, 0) = -1 w_1 + 1 w_2 - 1 w_3, \\[2mm]
>Tu_2 &= T(0, 1, -1) = (-1, 1, -1) = -1 w_1 + 1 w_2 - 2 w_3, \\[2mm]
>Tu_3 &= T(0, 0, 1) = (0, 1, 2) = 0 w_1 + 1 w_2 + 1 w_3. \tag{16}
>\end{align}
>$$
>Collecting the coordinate scalars from step 16 into columns produces:
>$$
>\begin{gather}
>M = \mathcal{M}\big(T, (u_1, u_2, u_3), (w_1, w_2, w_3)\big) = \begin{pmatrix} -1 & -1 & 0 \\ 1 & 1 & 1 \\ -1 & -2 & 1 \end{pmatrix}. \tag{17}
>\end{gather}
>$$
>
>**Step 2: Coordinate Transformation and Linear Combination of Columns:**
>Writing $\dot{q} = (2, -1, 3) = b_1 u_1 + b_2 u_2 + b_3 u_3 = (b_1,\, -b_1 + b_2,\, -b_2 + b_3)$ gives $b_1 = 2$, $b_2 = 1$, and $b_3 = 4$, so $b = \begin{pmatrix} 2 \\ 1 \\ 4 \end{pmatrix} \in \mathbb{R}^{3, 1}$. Applying *Proposition: Matrix-Vector Products as Linear Combinations of Columns and Rows* to $M$ from step 17 yields:
>$$
>\begin{gather}
>Mb = 2\begin{pmatrix} -1 \\ 1 \\ -1 \end{pmatrix} + 1\begin{pmatrix} -1 \\ 1 \\ -2 \end{pmatrix} + 4\begin{pmatrix} 0 \\ 1 \\ 1 \end{pmatrix} = \begin{pmatrix} -3 \\ 7 \\ 0 \end{pmatrix}. \tag{18}
>\end{gather}
>$$
>Reconstructing the end-effector twist from the $(w_1, w_2, w_3)$-coordinates in step 18 gives $T\dot{q} = -3 w_1 + 7 w_2 + 0 w_3 = (-3, 7, 7)$, which matches direct evaluation of step 13: $T(2, -1, 3) = (-4 + 1,\, 6 - 2 + 3,\, 2 - 1 + 6) = (-3, 7, 7)$.
>
>**Step 3: Injectivity Verification via Columns of $M$:**
>Suppose $\alpha_1 M_{\cdot, 1} + \alpha_2 M_{\cdot, 2} + \alpha_3 M_{\cdot, 3} = 0_{3, 1}$. From step 17:
>$$
>\begin{gather}
>\big(-\alpha_1 - \alpha_2,\;\; \alpha_1 + \alpha_2 + \alpha_3,\;\; -\alpha_1 - 2\alpha_2 + \alpha_3\big) = (0, 0, 0). \tag{19}
>\end{gather}
>$$
>Adding the first two components of step 19 forces $\alpha_3 = 0$; substituting $\alpha_2 = -\alpha_1$ and $\alpha_3 = 0$ into the third component yields $-\alpha_1 + 2\alpha_1 = \alpha_1 = 0$, whence $\alpha_2 = 0$. Hence the columns of $M$ are linearly independent in $\mathbb{R}^{3, 1}$. By *Proposition: Square-Matrix Rank and Injectivity Equivalences*, $T$ is injective, confirming that no nonzero joint-velocity combination produces zero end-effector twist.
>
>---

>[!example]- Example: Constitutive Compliance Representation and Superposition Under Composite Loading (Materials Science)
>
>**Premise:**
>In linearized planar elasticity for an orthotropic composite lamina, in-plane engineering stress is parameterized by $\sigma = (\sigma_{11}, \sigma_{22}, \tau_{12}) \in \mathbb{R}^3$ and in-plane engineering strain by $\varepsilon = (\varepsilon_{11}, \varepsilon_{22}, \gamma_{12}) \in \mathbb{R}^3$ (measured in dimensionless units scaled by $10^{-3}\,\text{GPa}^{-1}$ per unit stress). Engineers measure material compliance relative to the hydrostatic–deviatoric–shear basis $u_1 := (1, 1, 0)$, $u_2 := (1, -1, 0)$, $u_3 := (0, 0, 1)$ of $\mathbb{R}^3$ for both domain stress and codomain strain. Relative to $(u_1, u_2, u_3)$, the baseline compliance operator $S_1 \in \mathcal{L}(\mathbb{R}^3)$ and the microcrack-damage compliance increment $S_2 \in \mathcal{L}(\mathbb{R}^3)$ satisfy:
>$$
>\begin{align}
>S_1 u_1 &= 2 u_1 - u_2, \qquad & S_1 u_2 &= -u_1 + 3 u_2, \qquad & S_1 u_3 &= 4 u_3, \\[2mm]
>S_2 u_1 &= u_1 + u_2, \qquad & S_2 u_2 &= u_2 + u_3, \qquad & S_2 u_3 &= 2 u_3. \tag{20}
>\end{align}
>$$
>Under coupled thermal-mechanical degradation, the effective constitutive compliance map is $S_{\text{eff}} := 3 S_1 + 2 S_2 \in \mathcal{L}(\mathbb{R}^3)$.
>
>**Problem Statement:**
>1. Write $A := \mathcal{M}(S_1, (u_1, u_2, u_3), (u_1, u_2, u_3))$ and $B := \mathcal{M}(S_2, (u_1, u_2, u_3), (u_1, u_2, u_3))$ in $\mathbb{R}^{3, 3}$, and use *Proposition: Linearity of Matrix Representation* to compute $\mathcal{M}(S_{\text{eff}}, (u_1, u_2, u_3), (u_1, u_2, u_3))$.
>2. Expand $\mathcal{M}(S_{\text{eff}})$ in the standard matrix-unit basis $\{E_{j, k}\}$ of *Proposition: Vector Space Structure and Dimension of $\mathbb{F}^{m, n}$*, and state $\dim \mathbb{R}^{3, 3}$.
>3. Compute the strain response $S_{\text{eff}}(\sigma)$ to the stress state $\sigma = (3, 1, 2)$ in standard coordinates.
>
>**Solution:**
>
>**Step 1: Matrices of $S_1$, $S_2$, and $S_{\text{eff}}$:**
>By *Definition: Matrix of a Linear Map* applied to step 20 with identical domain and codomain basis $(u_1, u_2, u_3)$:
>$$
>\begin{gather}
>A = \begin{pmatrix} 2 & -1 & 0 \\ -1 & 3 & 0 \\ 0 & 0 & 4 \end{pmatrix}, \qquad B = \begin{pmatrix} 1 & 0 & 0 \\ 1 & 1 & 0 \\ 0 & 1 & 2 \end{pmatrix}. \tag{21}
>\end{gather}
>$$
>Applying *Proposition: Linearity of Matrix Representation* twice—first for sums and then for scalar multiples—together with *Definition: Matrix Addition, Scalar Multiplication, and the Space $\mathbb{F}^{m, n}$* to step 21 gives:
>$$
>\begin{gather}
>\mathcal{M}(S_{\text{eff}}) = \mathcal{M}(3S_1 + 2S_2) = 3\mathcal{M}(S_1) + 2\mathcal{M}(S_2) = 3\begin{pmatrix} 2 & -1 & 0 \\ -1 & 3 & 0 \\ 0 & 0 & 4 \end{pmatrix} + 2\begin{pmatrix} 1 & 0 & 0 \\ 1 & 1 & 0 \\ 0 & 1 & 2 \end{pmatrix} = \begin{pmatrix} 8 & -3 & 0 \\ -1 & 11 & 0 \\ 0 & 2 & 16 \end{pmatrix}. \tag{22}
>\end{gather}
>$$
>
>**Step 2: Expansion in the Standard Matrix-Unit Basis:**
>By *Proposition: Vector Space Structure and Dimension of $\mathbb{F}^{m, n}$*, $\mathbb{R}^{3, 3}$ has dimension $3 \cdot 3 = 9$, and the nonzero entries in step 22 yield the unique basis expansion:
>$$
>\begin{gather}
>\mathcal{M}(S_{\text{eff}}) = 8 E_{1, 1} - 3 E_{1, 2} - E_{2, 1} + 11 E_{2, 2} + 2 E_{3, 2} + 16 E_{3, 3}. \tag{23}
>\end{gather}
>$$
>Step 23 shows explicitly that a general planar compliance operator on $\mathbb{R}^3$ requires at most $9$ independent scalar parameters, of which $6$ are active in $S_{\text{eff}}$.
>
>**Step 3: Strain Response Under Composite Stress:**
>Notice that $\sigma = (3, 1, 2) = 2 u_1 + 1 u_2 + 2 u_3$, corresponding to coordinate column $b = \begin{pmatrix} 2 \\ 1 \\ 2 \end{pmatrix} \in \mathbb{R}^{3, 1}$. Multiplying $\mathcal{M}(S_{\text{eff}})$ from step 22 by $b$ via *Proposition: Matrix-Vector Products as Linear Combinations of Columns and Rows* gives:
>$$
>\begin{gather}
>\mathcal{M}(S_{\text{eff}}) b = 2\begin{pmatrix} 8 \\ -1 \\ 0 \end{pmatrix} + 1\begin{pmatrix} -3 \\ 11 \\ 2 \end{pmatrix} + 2\begin{pmatrix} 0 \\ 0 \\ 16 \end{pmatrix} = \begin{pmatrix} 13 \\ 9 \\ 34 \end{pmatrix}. \tag{24}
>\end{gather}
>$$
>Converting the $(u_1, u_2, u_3)$-coordinates in step 24 back into standard coordinates yields:
>$$
>\begin{gather}
>S_{\text{eff}}(\sigma) = 13 u_1 + 9 u_2 + 34 u_3 = 13(1, 1, 0) + 9(1, -1, 0) + 34(0, 0, 1) = (22, 4, 34). \tag{25}
>\end{gather}
>$$
>Cross-checking directly from step 20 confirms $3(2(2u_1 - u_2) + (-u_1 + 3u_2) + 8u_3) + 2(2(u_1 + u_2) + (u_2 + u_3) + 4u_3) = 13u_1 + 9u_2 + 34u_3 = (22, 4, 34)$, matching step 25.
>
>---

>[!example]- Example: Column–Row Factorization of a Planar Projection Matrix (Computer Graphics)
>
>**Premise:**
>In a $3\text{D}$ graphics rendering pipeline acting on homogeneous coordinate tuples $(x, y, z, w) \in \mathbb{R}^4$, an oblique planar projection operator is represented in the standard basis by the $4$-by-$4$ matrix:
>$$
>\begin{gather}
>A = \begin{pmatrix} 1 & 0 & 2 & -1 \\ 0 & 1 & -1 & 3 \\ 2 & 1 & 3 & 1 \\ -1 & 2 & -4 & 7 \end{pmatrix} \in \mathbb{R}^{4, 4}. \tag{26}
>\end{gather}
>$$
>
>**Problem Statement:**
>1. Determine the column rank of $A$ in step 26 by reducing its column list to a basis of $\operatorname{span}(A_{\cdot, 1}, A_{\cdot, 2}, A_{\cdot, 3}, A_{\cdot, 4})$ in $\mathbb{R}^{4, 1}$, and construct an explicit column–row factorization $A = CR$ with $C \in \mathbb{R}^{4, 2}$ and $R \in \mathbb{R}^{2, 4}$ as guaranteed by *Theorem: Column–Row Factorization*.
>2. Verify via *Corollary: Matrix Multiplication as Linear Combinations of Columns and Rows* that every row of $A$ is a linear combination of the rows of $R$, and verify explicitly that the row rank of $A$ equals its column rank in accordance with *Theorem: Equality of Column Rank and Row Rank*.
>3. Compute the projected vector $Ab$ for a vertex $b = (1, -2, 3, 1)^{\mathrm{t}} \in \mathbb{R}^{4, 1}$ both directly from $A$ and via the associative factorization $C(Rb)$ justified by *Proposition: Algebraic Properties of Matrix Multiplication*.
>
>**Solution:**
>
>**Step 1: Column Rank and Column–Row Factorization $A = CR$:**
>Inspecting the first two columns of $A$ in step 26 shows that $A_{\cdot, 1} = (1, 0, 2, -1)^{\mathrm{t}}$ and $A_{\cdot, 2} = (0, 1, 1, 2)^{\mathrm{t}}$ are linearly independent in $\mathbb{R}^{4, 1}$ because neither is a scalar multiple of the other (their top $2$-by-$2$ entries form standard unit vectors). Expressing the remaining two columns in terms of $A_{\cdot, 1}$ and $A_{\cdot, 2}$ yields:
>$$
>\begin{gather}
>A_{\cdot, 3} = 2 A_{\cdot, 1} - 1 A_{\cdot, 2}, \qquad A_{\cdot, 4} = -1 A_{\cdot, 1} + 3 A_{\cdot, 2}. \tag{27}
>\end{gather}
>$$
>By step 27, $A_{\cdot, 1}, A_{\cdot, 2}$ spans $\operatorname{span}(A_{\cdot, 1}, A_{\cdot, 2}, A_{\cdot, 3}, A_{\cdot, 4})$ and is linearly independent; hence $A_{\cdot, 1}, A_{\cdot, 2}$ is a basis of the column span and the column rank of $A$ equals $c = 2$. Following the construction in *Theorem: Column–Row Factorization* places $A_{\cdot, 1}, A_{\cdot, 2}$ into $C \in \mathbb{R}^{4, 2}$ and places the four coefficient columns from step 27 into $R \in \mathbb{R}^{2, 4}$:
>$$
>\begin{gather}
>C := \begin{pmatrix} 1 & 0 \\ 0 & 1 \\ 2 & 1 \\ -1 & 2 \end{pmatrix}, \qquad R := \begin{pmatrix} 1 & 0 & 2 & -1 \\ 0 & 1 & -1 & 3 \end{pmatrix}. \tag{28}
>\end{gather}
>$$
>By item 1 of *Corollary: Matrix Multiplication as Linear Combinations of Columns and Rows*, the columns of $CR$ match $A_{\cdot, 1}, A_{\cdot, 2}, A_{\cdot, 3}, A_{\cdot, 4}$, so $A = CR$.
>
>**Step 2: Verification of Row Span and Row Rank Equality:**
>Applying item 2 of *Corollary: Matrix Multiplication as Linear Combinations of Columns and Rows* to $A = CR$ in step 28 expresses all four rows of $A$ directly as linear combinations of $R_{1, \cdot} = (1, 0, 2, -1)$ and $R_{2, \cdot} = (0, 1, -1, 3)$:
>$$
>\begin{align}
>A_{1, \cdot} &= 1 R_{1, \cdot} + 0 R_{2, \cdot}, \qquad & A_{2, \cdot} &= 0 R_{1, \cdot} + 1 R_{2, \cdot}, \\[2mm]
>A_{3, \cdot} &= 2 R_{1, \cdot} + 1 R_{2, \cdot}, \qquad & A_{4, \cdot} &= -1 R_{1, \cdot} + 2 R_{2, \cdot}. \tag{29}
>\end{align}
>$$
>Step 29 shows that $A_{1, \cdot} = R_{1, \cdot}$ and $A_{2, \cdot} = R_{2, \cdot}$ span the row space of $A$ in $\mathbb{R}^{1, 4}$. Because their first two entries are $(1, 0)$ and $(0, 1)$, $A_{1, \cdot}, A_{2, \cdot}$ is linearly independent and forms a basis of $\operatorname{span}(A_{1, \cdot}, \dots, A_{4, \cdot})$. Thus the row rank of $A$ is $2$, matching the column rank $2$ in accordance with *Theorem: Equality of Column Rank and Row Rank*.
>
>**Step 3: Vertex Projection via Direct Multiplication and Factored Pipeline $C(Rb)$:**
>Using *Proposition: Matrix-Vector Products as Linear Combinations of Columns and Rows* directly on step 26 for $b = (1, -2, 3, 1)^{\mathrm{t}}$ yields:
>$$
>\begin{gather}
>Ab = 1\begin{pmatrix} 1 \\ 0 \\ 2 \\ -1 \end{pmatrix} - 2\begin{pmatrix} 0 \\ 1 \\ 1 \\ 2 \end{pmatrix} + 3\begin{pmatrix} 2 \\ -1 \\ 3 \\ -4 \end{pmatrix} + 1\begin{pmatrix} -1 \\ 3 \\ 1 \\ 7 \end{pmatrix} = \begin{pmatrix} 6 \\ -2 \\ 10 \\ -10 \end{pmatrix}. \tag{30}
>\end{gather}
>$$
>Alternatively, by *Proposition: Algebraic Properties of Matrix Multiplication* (associativity), $Ab = (CR)b = C(Rb)$. Computing first in the $2$-dimensional bottleneck gives:
>$$
>\begin{gather}
>Rb = \begin{pmatrix} 1(1) + 0(-2) + 2(3) - 1(1) \\ 0(1) + 1(-2) - 1(3) + 3(1) \end{pmatrix} = \begin{pmatrix} 6 \\ -2 \end{pmatrix}, \qquad C(Rb) = 6\begin{pmatrix} 1 \\ 0 \\ 2 \\ -1 \end{pmatrix} - 2\begin{pmatrix} 0 \\ 1 \\ 1 \\ 2 \end{pmatrix} = \begin{pmatrix} 6 \\ -2 \\ 10 \\ -10 \end{pmatrix}, \tag{31}
>\end{gather}
>$$
>reproducing step 30 with two $2$-dimensional intermediates instead of the full $4$-by-$4$ array.
>
>---

>[!example]- Example: Outer-Product Decomposition of an Interaction Enthalpy Array (Chemical Thermodynamics)
>
>**Premise:**
>In a regular-solution thermodynamic model mixing $4$ donor solvents ($j \in \{1, 2, 3, 4\}$) with $3$ acceptor solutes ($k \in \{1, 2, 3\}$), the molar excess-enthalpy interaction matrix $A \in \mathbb{R}^{4, 3}$ (in $\text{kJ}\cdot\text{mol}^{-1}$) measured at fixed temperature is:
>$$
>\begin{gather}
>A = \begin{pmatrix} 6 & -9 & 15 \\ -2 & 3 & -5 \\ 4 & -6 & 10 \\ 10 & -15 & 25 \end{pmatrix}. \tag{32}
>\end{gather}
>$$
>
>**Problem Statement:**
>1. Apply *Proposition: Outer-Product Characterization of Rank-One Matrices* to prove that $\operatorname{rank} A = 1$ by exhibiting vectors $c = (c_1, c_2, c_3, c_4) \in \mathbb{R}^4$ and $d = (d_1, d_2, d_3) \in \mathbb{R}^3$ such that $A_{j, k} = c_j d_k$ (equivalently $A = \tilde{c}\tilde{d}$ with $\tilde{c} \in \mathbb{R}^{4, 1}$ and $\tilde{d} \in \mathbb{R}^{1, 3}$), and explain why any nonzero scalar $\alpha \in \mathbb{R} \setminus \{0\}$ generates an equally valid pair $(\alpha \tilde{c}, \alpha^{-1}\tilde{d})$.
>2. Compute $A^{\mathrm{t}} \in \mathbb{R}^{3, 4}$ and verify directly the transpose-product reversal identity $A^{\mathrm{t}} = (\tilde{c}\tilde{d})^{\mathrm{t}} = \tilde{d}^{\mathrm{t}}\tilde{c}^{\mathrm{t}}$ from *Proposition: Algebraic Properties of Matrix Transposition*.
>3. For a solute mole-fraction vector $x = (0.2, 0.5, 0.3)^{\mathrm{t}} \in \mathbb{R}^{3, 1}$, compute the solvent chemical-potential response $Ax$ both via *Proposition: Matrix-Vector Products as Linear Combinations of Columns and Rows* and via $\tilde{c}(\tilde{d}x)$.
>
>**Solution:**
>
>**Step 1: Rank-One Outer-Product Decomposition:**
>Factoring common integer divisors out of the rows and columns of step 32 shows that every entry satisfies $A_{j, k} = c_j d_k$ with:
>$$
>\begin{gather}
>c = (3, -1, 2, 5) \in \mathbb{R}^4, \qquad d = (2, -3, 5) \in \mathbb{R}^3. \tag{33}
>\end{gather}
>$$
>Writing $\tilde{c} := \begin{pmatrix} 3 \\ -1 \\ 2 \\ 5 \end{pmatrix} \in \mathbb{R}^{4, 1}$ and $\tilde{d} := \begin{pmatrix} 2 & -3 & 5 \end{pmatrix} \in \mathbb{R}^{1, 3}$ gives:
>$$
>\begin{gather}
>\tilde{c}\tilde{d} = \begin{pmatrix} 3 \\ -1 \\ 2 \\ 5 \end{pmatrix} \begin{pmatrix} 2 & -3 & 5 \end{pmatrix} = \begin{pmatrix} 6 & -9 & 15 \\ -2 & 3 & -5 \\ 4 & -6 & 10 \\ 10 & -15 & 25 \end{pmatrix} = A. \tag{34}
>\end{gather}
>$$
>Because $A \neq 0_{4, 3}$, *Proposition: Outer-Product Characterization of Rank-One Matrices* certifies immediately from step 33 and step 34 that $\operatorname{rank} A = 1$. Moreover, by scalar bilinearity (*Proposition: Algebraic Properties of Matrix Multiplication*), for any $\alpha \in \mathbb{R} \setminus \{0\}$, $(\alpha \tilde{c})(\alpha^{-1}\tilde{d}) = (\alpha \alpha^{-1})(\tilde{c}\tilde{d}) = \tilde{c}\tilde{d} = A$, reflecting the physical freedom to rescale donor strengths if acceptor strengths are reciprocally rescaled.
>
>**Step 2: Transpose and Order-Reversal Verification:**
>Applying *Definition: Transpose of a Matrix* to step 32 and to $\tilde{c}, \tilde{d}$ produces:
>$$
>\begin{gather}
>A^{\mathrm{t}} = \begin{pmatrix} 6 & -2 & 4 & 10 \\ -9 & 3 & -6 & -15 \\ 15 & -5 & 10 & 25 \end{pmatrix} \in \mathbb{R}^{3, 4}, \qquad \tilde{d}^{\mathrm{t}} = \begin{pmatrix} 2 \\ -3 \\ 5 \end{pmatrix} \in \mathbb{R}^{3, 1}, \qquad \tilde{c}^{\mathrm{t}} = \begin{pmatrix} 3 & -1 & 2 & 5 \end{pmatrix} \in \mathbb{R}^{1, 4}. \tag{35}
>\end{gather}
>$$
>Multiplying $\tilde{d}^{\mathrm{t}}$ and $\tilde{c}^{\mathrm{t}}$ from step 35 gives:
>$$
>\begin{gather}
>\tilde{d}^{\mathrm{t}} \tilde{c}^{\mathrm{t}} = \begin{pmatrix} 2 \\ -3 \\ 5 \end{pmatrix} \begin{pmatrix} 3 & -1 & 2 & 5 \end{pmatrix} = \begin{pmatrix} 6 & -2 & 4 & 10 \\ -9 & 3 & -6 & -15 \\ 15 & -5 & 10 & 25 \end{pmatrix} = A^{\mathrm{t}}, \tag{36}
>\end{gather}
>$$
>verifying $(\tilde{c}\tilde{d})^{\mathrm{t}} = \tilde{d}^{\mathrm{t}}\tilde{c}^{\mathrm{t}}$ from *Proposition: Algebraic Properties of Matrix Transposition*.
>
>**Step 3: Solvent Response via Column Combination and Scalar Factorization:**
>Using *Proposition: Matrix-Vector Products as Linear Combinations of Columns and Rows* on step 32 with $x = (0.2, 0.5, 0.3)^{\mathrm{t}}$ gives:
>$$
>\begin{gather}
>Ax = 0.2\begin{pmatrix} 6 \\ -2 \\ 4 \\ 10 \end{pmatrix} + 0.5\begin{pmatrix} -9 \\ 3 \\ -6 \\ -15 \end{pmatrix} + 0.3\begin{pmatrix} 15 \\ -5 \\ 10 \\ 25 \end{pmatrix} = \begin{pmatrix} 1.2 - 4.5 + 4.5 \\ -0.4 + 1.5 - 1.5 \\ 0.8 - 3.0 + 3.0 \\ 2.0 - 7.5 + 7.5 \end{pmatrix} = \begin{pmatrix} 1.2 \\ -0.4 \\ 0.8 \\ 2.0 \end{pmatrix}. \tag{37}
>\end{gather}
>$$
>Using associativity on $A = \tilde{c}\tilde{d}$ from step 34 yields $\tilde{d}x = 2(0.2) - 3(0.5) + 5(0.3) = 0.4 \in \mathbb{R}^{1, 1}$, whence:
>$$
>\begin{gather}
>\tilde{c}(\tilde{d}x) = 0.4 \begin{pmatrix} 3 \\ -1 \\ 2 \\ 5 \end{pmatrix} = \begin{pmatrix} 1.2 \\ -0.4 \\ 0.8 \\ 2.0 \end{pmatrix}, \tag{38}
>\end{gather}
>$$
>confirming step 37 and illustrating that every solute mixture induces a scalar multiple of the single donor signature vector $\tilde{c}$.
>
>---

>[!example]- Example: Sequential Stage Transition Matrices (Nuclear Decay and Compartmental Modeling)
>
>**Premise:**
>Consider a two-stage compartmental isotope-processing cascade transferring radionuclide mass across storage stages. Stage $1$ maps an initial inventory vector $x \in \mathbb{R}^3$ across three reactor fuel zones into four intermediate cooling pools $y \in \mathbb{R}^4$ via a linear transfer map $T_1 \in \mathcal{L}(\mathbb{R}^3, \mathbb{R}^4)$ whose standard-basis matrix is $M_1 := \mathcal{M}(T_1) \in \mathbb{R}^{4, 3}$, and Stage $2$ routes the four intermediate pools into two final waste-repository streams $z \in \mathbb{R}^2$ via a linear extraction map $T_2 \in \mathcal{L}(\mathbb{R}^4, \mathbb{R}^2)$ whose standard-basis matrix is $M_2 := \mathcal{M}(T_2) \in \mathbb{R}^{2, 4}$:
>$$
>\begin{gather}
>M_1 = \begin{pmatrix} 1 & 0 & 2 \\ 2 & 1 & 0 \\ 0 & 3 & 1 \\ 1 & 1 & 1 \end{pmatrix}, \qquad M_2 = \begin{pmatrix} 2 & 1 & 0 & 3 \\ 0 & 2 & 1 & 1 \end{pmatrix}. \tag{39}
>\end{gather}
>$$
>
>**Problem Statement:**
>1. Invoke *Theorem: Matrix of a Product of Linear Maps* to express $\mathcal{M}(T_2 T_1)$ for the composite map $T_2 T_1 \in \mathcal{L}(\mathbb{R}^3, \mathbb{R}^2)$ in terms of $M_1$ and $M_2$ from step 39, and explain why $M_1 M_2$ is undefined.
>2. Compute $M := M_2 M_1 \in \mathbb{R}^{2, 3}$ in two independent ways: (a) via *Proposition: Entry of a Matrix Product as Row-Times-Column*, and (b) via *Corollary: Matrix Multiplication as Linear Combinations of Columns and Rows* (computing columns of $M_2 M_1$ as linear combinations of columns of $M_2$, and rows of $M_2 M_1$ as linear combinations of rows of $M_1$).
>3. Compute the final repository output $Mb$ for an input batch $b = (4, 1, 3)^{\mathrm{t}} \in \mathbb{R}^{3, 1}$ via *Proposition: Matrix-Vector Products as Linear Combinations of Columns and Rows*, and determine $\operatorname{rank} M$ using *Definition: Rank of a Matrix*.
>
>**Solution:**
>
>**Step 1: Composite Transfer Matrix and Dimension Compatibility:**
>Because $T_1 \in \mathcal{L}(\mathbb{R}^3, \mathbb{R}^4)$ and $T_2 \in \mathcal{L}(\mathbb{R}^4, \mathbb{R}^2)$ share the standard basis of $\mathbb{R}^4$ as intermediate basis, *Theorem: Matrix of a Product of Linear Maps* yields:
>$$
>\begin{gather}
>\mathcal{M}(T_2 T_1) = \mathcal{M}(T_2)\mathcal{M}(T_1) = M_2 M_1. \tag{40}
>\end{gather}
>$$
>Here $M_2$ has size $2$-by-$4$ and $M_1$ has size $4$-by-$3$, so the column count of $M_2$ matches the row count of $M_1$ (both equal $4$), making $M_2 M_1 \in \mathbb{R}^{2, 3}$ well-defined. Conversely, $M_1 M_2$ is undefined because $M_1$ has $3$ columns whereas $M_2$ has $2$ rows ($3 \neq 2$).
>
>**Step 2: Computation of $M_2 M_1$ via Row-Times-Column and Slice Combinations:**
>First, applying *Proposition: Entry of a Matrix Product as Row-Times-Column* to step 39 computes each $(M_2 M_1)_{j, k} = (M_2)_{j, \cdot} (M_1)_{\cdot, k}$:
>$$
>\begin{align}
>(M_2 M_1)_{1, 1} &= 2(1) + 1(2) + 0(0) + 3(1) = 7, \qquad & (M_2 M_1)_{1, 2} &= 2(0) + 1(1) + 0(3) + 3(1) = 4, \\[2mm]
>(M_2 M_1)_{1, 3} &= 2(2) + 1(0) + 0(1) + 3(1) = 7, \qquad & (M_2 M_1)_{2, 1} &= 0(1) + 2(2) + 1(0) + 1(1) = 5, \\[2mm]
>(M_2 M_1)_{2, 2} &= 0(0) + 2(1) + 1(3) + 1(1) = 6, \qquad & (M_2 M_1)_{2, 3} &= 0(2) + 2(0) + 1(1) + 1(1) = 2, \tag{41}
>\end{align}
>$$
>yielding $M = \begin{pmatrix} 7 & 4 & 7 \\ 5 & 6 & 2 \end{pmatrix}$.
>
>Second, applying item 1 of *Corollary: Matrix Multiplication as Linear Combinations of Columns and Rows* expresses the three columns of $M_2 M_1$ as linear combinations of the columns of $M_2$:
>$$
>\begin{align}
>(M_2 M_1)_{\cdot, 1} &= 1\begin{pmatrix} 2 \\ 0 \end{pmatrix} + 2\begin{pmatrix} 1 \\ 2 \end{pmatrix} + 0\begin{pmatrix} 0 \\ 1 \end{pmatrix} + 1\begin{pmatrix} 3 \\ 1 \end{pmatrix} = \begin{pmatrix} 7 \\ 5 \end{pmatrix}, \\[2mm]
>(M_2 M_1)_{\cdot, 2} &= 0\begin{pmatrix} 2 \\ 0 \end{pmatrix} + 1\begin{pmatrix} 1 \\ 2 \end{pmatrix} + 3\begin{pmatrix} 0 \\ 1 \end{pmatrix} + 1\begin{pmatrix} 3 \\ 1 \end{pmatrix} = \begin{pmatrix} 4 \\ 6 \end{pmatrix}, \\[2mm]
>(M_2 M_1)_{\cdot, 3} &= 2\begin{pmatrix} 2 \\ 0 \end{pmatrix} + 0\begin{pmatrix} 1 \\ 2 \end{pmatrix} + 1\begin{pmatrix} 0 \\ 1 \end{pmatrix} + 1\begin{pmatrix} 3 \\ 1 \end{pmatrix} = \begin{pmatrix} 7 \\ 2 \end{pmatrix}. \tag{42}
>\end{align}
>$$
>Equivalently, item 2 of *Corollary: Matrix Multiplication as Linear Combinations of Columns and Rows* expresses the two rows of $M_2 M_1$ as linear combinations of the rows of $M_1$:
>$$
>\begin{align}
>(M_2 M_1)_{1, \cdot} &= 2(1, 0, 2) + 1(2, 1, 0) + 0(0, 3, 1) + 3(1, 1, 1) = (7, 4, 7), \\[2mm]
>(M_2 M_1)_{2, \cdot} &= 0(1, 0, 2) + 2(2, 1, 0) + 1(0, 3, 1) + 1(1, 1, 1) = (5, 6, 2). \tag{43}
>\end{align}
>$$
>All three methods in step 41, step 42, and step 43 agree identically on $M = \begin{pmatrix} 7 & 4 & 7 \\ 5 & 6 & 2 \end{pmatrix}$.
>
>**Step 3: Repository Output and Matrix Rank:**
>Applying *Proposition: Matrix-Vector Products as Linear Combinations of Columns and Rows* to $b = (4, 1, 3)^{\mathrm{t}}$ with $M$ gives:
>$$
>\begin{gather}
>Mb = 4\begin{pmatrix} 7 \\ 5 \end{pmatrix} + 1\begin{pmatrix} 4 \\ 6 \end{pmatrix} + 3\begin{pmatrix} 7 \\ 2 \end{pmatrix} = \begin{pmatrix} 28 + 4 + 21 \\ 20 + 6 + 6 \end{pmatrix} = \begin{pmatrix} 53 \\ 32 \end{pmatrix}. \tag{44}
>\end{gather}
>$$
>Finally, neither row $(7, 4, 7)$ nor $(5, 6, 2)$ of $M$ is a scalar multiple of the other (since $\frac{7}{5} \neq \frac{4}{6}$), so the row rank of $M$ is $2$. By *Theorem: Equality of Column Rank and Row Rank* and *Definition: Rank of a Matrix*, $\operatorname{rank} M = 2$, confirming that the two-stage cascade reaches every state in $\mathbb{R}^2$.
