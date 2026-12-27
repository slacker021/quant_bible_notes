---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $n$ be a positive integer ($n \ge 1$) so that the [[Chapter 3 - Matrices|matrix space]] $\mathbb{F}^{n, n}$ is defined, let $I_n \in \mathbb{F}^{n, n}$ denote the $n$-by-$n$ [[Chapter 4 - Invertibility and Isomorphisms|identity matrix]], and let $V$ be a finite-dimensional vector space over $\mathbb{F}$ of dimension $\dim V = n$ with fixed basis $v_1, \dots, v_n$. Taking $n = 2$ and $V = \mathbb{F}^2$ with the [[Chapter 2 - Bases|standard basis]], $A = \begin{pmatrix} 1_{\mathbb{F}} & 1_{\mathbb{F}} \\ 0_{\mathbb{F}} & 1_{\mathbb{F}} \end{pmatrix}$, $B = \begin{pmatrix} 1_{\mathbb{F}} & -1_{\mathbb{F}} \\ 0_{\mathbb{F}} & 1_{\mathbb{F}} \end{pmatrix}$, $C = \begin{pmatrix} 1_{\mathbb{F}} + 1_{\mathbb{F}} & 0_{\mathbb{F}} \\ 0_{\mathbb{F}} & 1_{\mathbb{F}} \end{pmatrix}$, and $T(x_1, x_2) := (x_1 + x_2, x_2)$—where $AB = I_2 = BA$, $(AC)^{-1} = C^{-1} A^{-1}$, and $\mathcal{M}(T) = A$ is invertible—supplies an explicit non-degenerate witness satisfying the hypotheses of all three propositions simultaneously.

---
### Identity-Matrix Multiplication Property
For any matrix $M \in \mathbb{F}^{n, n}$ and any $j, k \in \{1, \dots, n\}$, definition of $I_n$ ($(I_n)_{r, s} = 1_{\mathbb{F}}$ if $r = s$ and $0_{\mathbb{F}}$ if $r \neq s$) and the [[Chapter 3 - Matrices|definition of matrix multiplication]] give:
$$
\begin{gather}
(M I_n)_{j, k} = \sum_{r=1}^n M_{j, r} (I_n)_{r, k} = M_{j, k} \cdot 1_{\mathbb{F}} = M_{j, k}, \qquad (I_n M)_{j, k} = \sum_{r=1}^n (I_n)_{j, r} M_{r, k} = 1_{\mathbb{F}} \cdot M_{j, k} = M_{j, k} \tag{1}
\end{gather}
$$
Step 1 establishes $M I_n = M = I_n M$ for every $M \in \mathbb{F}^{n, n}$.

---
# Proposition 1
1. **Uniqueness of Matrix Inverse:** Suppose $A \in \mathbb{F}^{n, n}$ is [[Chapter 4 - Invertibility and Isomorphisms|invertible]], and let $B_1, B_2 \in \mathbb{F}^{n, n}$ both satisfy $A B_1 = B_1 A = I_n$ and $A B_2 = B_2 A = I_n$. Applying step 1 and [[Proof of Algebraic Properties of Matrix Multiplication|associativity of matrix multiplication]] yields:
$$
\begin{gather}
B_1 = B_1 I_n = B_1 (A B_2) = (B_1 A) B_2 = I_n B_2 = B_2 \tag{2}
\end{gather}
$$
   Step 2 proves that an invertible matrix $A \in \mathbb{F}^{n, n}$ has a unique inverse, justifying the notation $A^{-1}$.
2. **Involution ($(A^{-1})^{-1} = A$):** Because $A^{-1} A = I_n$ and $A A^{-1} = I_n$, $A$ satisfies the [[Chapter 4 - Invertibility and Isomorphisms|defining equations for an inverse]] of $A^{-1}$. Thus $A^{-1}$ is invertible, and uniqueness (step 2) forces $(A^{-1})^{-1} = A$.
3. **Inverse of a Product ($(AC)^{-1} = C^{-1} A^{-1}$):** Suppose $A, C \in \mathbb{F}^{n, n}$ are invertible, with inverses $A^{-1}, C^{-1} \in \mathbb{F}^{n, n}$. Applying [[Proof of Algebraic Properties of Matrix Multiplication|associativity of matrix multiplication]] and step 1 yields:
$$
\begin{align}
(AC)(C^{-1} A^{-1}) &= A(C C^{-1})A^{-1} = A I_n A^{-1} = A A^{-1} = I_n \tag{3} \\[2mm]
(C^{-1} A^{-1})(AC) &= C^{-1}(A^{-1} A)C = C^{-1} I_n C = C^{-1} C = I_n \tag{4}
\end{align}
$$
   Step 3 and step 4 show that $C^{-1} A^{-1}$ is an inverse of $AC$, so $AC$ is invertible and step 2 forces $(AC)^{-1} = C^{-1} A^{-1}$.

---
# Proposition 2
Let $T \in \mathcal{L}(V)$ and write the [[Chapter 4 - Invertibility and Isomorphisms|single-basis shorthand]] $\mathcal{M}(M)$ for $\mathcal{M}(M, (v_1, \dots, v_n), (v_1, \dots, v_n))$ for any $M \in \mathcal{L}(V)$. Because $I_V v_k = v_k = \sum_{j=1}^n (I_n)_{j, k} v_j$ for each $k \in \{1, \dots, n\}$, the [[Proof of the Unique Representation Criterion for a Basis|unique representation criterion for a basis]] yields $\mathcal{M}(I_V) = I_n$. (At the degenerate boundary $n = 0$, $T = I_{\{0_V\}}$ is invertible and its empty $0$-by-$0$ matrix is vacuously invertible.)

1. **Converse Direction ($T$ Invertible $\implies \mathcal{M}(T)$ Invertible):** Assume that $T \in \mathcal{L}(V)$ is invertible, with [[Proof of Uniqueness and Algebraic Laws of Operator Inverses|unique inverse]] $T^{-1} \in \mathcal{L}(V)$. Applying the [[Proof of Matrix of a Product of Linear Maps|matrix-of-a-product property]] to $T T^{-1} = I_V$ and $T^{-1} T = I_V$ gives:
$$
\begin{gather}
\mathcal{M}(T)\mathcal{M}(T^{-1}) = \mathcal{M}(T T^{-1}) = \mathcal{M}(I_V) = I_n, \qquad \mathcal{M}(T^{-1})\mathcal{M}(T) = \mathcal{M}(T^{-1} T) = \mathcal{M}(I_V) = I_n \tag{5}
\end{gather}
$$
   Step 5 shows that $\mathcal{M}(T)$ is invertible (with inverse $\mathcal{M}(T^{-1})$).
2. **Forward Direction ($\mathcal{M}(T)$ Invertible $\implies T$ Invertible):** Assume that $\mathcal{M}(T) \in \mathbb{F}^{n, n}$ is invertible, and let $B := (\mathcal{M}(T))^{-1} \in \mathbb{F}^{n, n}$. By the [[Proof of Matrix-Representation Isomorphism|matrix-representation isomorphism]], $\mathcal{M} : \mathcal{L}(V) \to \mathbb{F}^{n, n}$ is an isomorphism (hence both injective and surjective by the [[Proof of Equivalence of Invertibility and Bijectivity for Linear Maps|equivalence of invertibility and bijectivity]]). By surjectivity of $\mathcal{M}$, there exists $S \in \mathcal{L}(V)$ such that $\mathcal{M}(S) = B$. Applying the [[Proof of Matrix of a Product of Linear Maps|matrix-of-a-product property]] gives:
$$
\begin{gather}
\mathcal{M}(TS) = \mathcal{M}(T)\mathcal{M}(S) = \mathcal{M}(T) B = I_n = \mathcal{M}(I_V), \qquad \mathcal{M}(ST) = \mathcal{M}(S)\mathcal{M}(T) = B \mathcal{M}(T) = I_n = \mathcal{M}(I_V) \tag{6}
\end{gather}
$$
   Because $\mathcal{M}$ is injective, step 6 forces $TS = I_V$ and $ST = I_V$. Thus $T$ is [[Chapter 4 - Invertibility and Isomorphisms|invertible]].

---
# Proposition 3
Suppose $A, B \in \mathbb{F}^{n, n}$ satisfy $AB = I_n$. Equip $\mathbb{F}^n$ with its [[Chapter 2 - Bases|standard basis]] $e_1, \dots, e_n$. By the [[Proof of Matrix-Representation Isomorphism|matrix-representation isomorphism]], the matrix map $\mathcal{M} : \mathcal{L}(\mathbb{F}^n) \to \mathbb{F}^{n, n}$ with respect to $e_1, \dots, e_n$ is an isomorphism (hence both injective and surjective by the [[Proof of Equivalence of Invertibility and Bijectivity for Linear Maps|equivalence of invertibility and bijectivity]]). Choose $S, T \in \mathcal{L}(\mathbb{F}^n)$ such that $\mathcal{M}(S) = A$ and $\mathcal{M}(T) = B$. Applying the [[Proof of Matrix of a Product of Linear Maps|matrix-of-a-product property]] together with $\mathcal{M}(I_{\mathbb{F}^n}) = I_n$ yields:
$$
\begin{gather}
\mathcal{M}(ST) = \mathcal{M}(S)\mathcal{M}(T) = AB = I_n = \mathcal{M}(I_{\mathbb{F}^n}) \tag{7}
\end{gather}
$$
Because $\mathcal{M}$ is injective, step 7 forces $ST = I_{\mathbb{F}^n}$. Since $\mathbb{F}^n$ is finite-dimensional of dimension $n$, the [[Proof of Equivalence of Left and Right Inverses on Equidimensional Spaces|equivalence of left and right inverses on equidimensional spaces]] (with $V = W = \mathbb{F}^n$) gives $TS = I_{\mathbb{F}^n}$. Applying the [[Proof of Matrix of a Product of Linear Maps|matrix-of-a-product property]] once more produces:
$$
\begin{gather}
BA = \mathcal{M}(T)\mathcal{M}(S) = \mathcal{M}(TS) = \mathcal{M}(I_{\mathbb{F}^n}) = I_n \tag{8}
\end{gather}
$$
Step 8 establishes $BA = I_n$; combined with $AB = I_n$ and uniqueness (item 1 of Proposition 1), both $A$ and $B$ are invertible with $B = A^{-1}$.
$$\textbf{Q.E.D.}$$