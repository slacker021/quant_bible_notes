---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), and let $S, T \in \mathcal{L}(V)$ be linear operators on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]). By [[Proof of Algebraic Properties of Products of Linear Maps]], $ST, TS \in \mathcal{L}(V)$, and by [[Chapter 6 - Duality]] and Proposition 1 of [[Proof of Algebraic Properties of Dual Maps]], $T' \in \mathcal{L}(V')$. Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $S(x_1, x_2) := (x_1 + x_2, x_2)$ and $T(x_1, x_2) := (x_1, 0_{\mathbb{F}})$—where $(ST)(x_1, x_2) = (x_1, 0_{\mathbb{F}})$, $(TS)(x_1, x_2) = (x_1 + x_2, 0_{\mathbb{F}})$, and $\sigma(ST) = \sigma(TS) = \{0_{\mathbb{F}}, 1_{\mathbb{F}}\}$ while $\sigma(T') = \{0_{\mathbb{F}}, 1_{\mathbb{F}}\} = \sigma(T)$—supplies an explicit non-degenerate witness satisfying the hypotheses of both parts simultaneously.

---
### Boundary Case ($\dim V = 0$)
If $\dim V = 0$, then $V = \{0_V\}$ ([[Proof of Uniqueness of Basis Classification]]) and $\dim V' = \dim V = 0$ by Proposition 2 of [[Proof of Dichotomy of Linear Functionals and Dimension of the Dual Space]], so $V' = \{0_{V'}\}$. Because neither $V$ nor $V'$ contains a nonzero vector, $\sigma(ST) = \emptyset = \sigma(TS)$ and $\sigma(T') = \emptyset = \sigma(T)$.

---
### Part 1 ($\sigma(ST) = \sigma(TS)$)
Assume $\dim V \ge 1$. It suffices by symmetry of $S$ and $T$ to prove $\sigma(ST) \subseteq \sigma(TS)$; swapping the roles of $S$ and $T$ then yields $\sigma(TS) \subseteq \sigma(ST)$. Let $\lambda \in \sigma(ST)$ be arbitrary.

1. **Case $\lambda = 0_{\mathbb{F}}$:** Because $0_{\mathbb{F}} \in \sigma(ST)$ and $V$ is finite-dimensional, [[Proof of Equivalent Conditions for Eigenvalues on Finite-Dimensional Spaces]] implies that $ST = ST - 0_{\mathbb{F}} I_V$ is not invertible. Suppose for the sake of contradiction that $0_{\mathbb{F}} \notin \sigma(TS)$, so by [[Proof of Equivalent Conditions for Eigenvalues on Finite-Dimensional Spaces]], $TS$ is invertible. By [[Proof of Equivalence of Invertibility and Bijectivity for Linear Maps]], $TS$ is both injective and surjective.
   - If $Su = 0_V$ for some $u \in V$, then $(TS)u = T(Su) = T(0_V) = 0_V$ (Proposition 1 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]]), forcing $u = 0_V$ by injectivity of $TS$; hence $\operatorname{null} S = \{0_V\}$, so $S$ is injective ([[Proof of Null-Space Criterion for Injectivity]]).
   - For any $w \in V$, surjectivity of $TS$ yields $u \in V$ with $T(Su) = (TS)u = w$, placing $w \in \operatorname{range} T$; hence $T$ is surjective.
   Because $S, T \in \mathcal{L}(V)$ act on the finite-dimensional space $V$ of equal domain and codomain dimension, [[Proof of Equivalence of Invertibility Injectivity and Surjectivity on Equidimensional Spaces]] certifies that both $S$ and $T$ are invertible. By [[Proof of Invertibility of Products of Operators]], the product $ST$ is invertible, contradicting the non-invertibility of $ST$. Therefore $0_{\mathbb{F}} \in \sigma(TS)$.
2. **Case $\lambda \neq 0_{\mathbb{F}}$:** Because $\lambda \in \sigma(ST)$, there exists $v \in V \setminus \{0_V\}$ such that $(ST)v = \lambda v$. Set $w := Tv \in V$. Because $\lambda \neq 0_{\mathbb{F}}$ and $v \neq 0_V$, [[Proof of Elementary Arithmetic Properties of Vector Spaces]] gives $\lambda v \neq 0_V$, whence:
$$
\begin{gather}
Sw = S(Tv) = (ST)v = \lambda v \neq 0_V. \tag{1}
\end{gather}
   Because $S(0_V) = 0_V$ (Proposition 1 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]]), step 1 forces $w \neq 0_V$. Applying $T$ to step 1 and invoking homogeneity of $T$ ([[Chapter 1 - Vector Space of Linear Maps]]) yields:
$$
\begin{gather}
(TS)w = T(Sw) = T(\lambda v) = \lambda (Tv) = \lambda w. \tag{2}
\end{gather}
   Because $w \neq 0_V$, step 2 proves $\lambda \in \sigma(TS)$.

Combining both cases establishes $\sigma(ST) \subseteq \sigma(TS)$; by symmetry, $\sigma(ST) = \sigma(TS)$.

---
### Part 2 ($\sigma(T') = \sigma(T)$)
Assume $\dim V \ge 1$. Because $V$ is finite-dimensional, Proposition 2 of [[Proof of Dichotomy of Linear Functionals and Dimension of the Dual Space]] ensures that $V'$ is also finite-dimensional (with $\dim V' = \dim V$). Let $\lambda \in \mathbb{F}$ be arbitrary. By parts 1, 2, and 3 of Proposition 2 of [[Proof of Algebraic Properties of Dual Maps]]:
$$
\begin{gather}
(T - \lambda I_V)' = T' + (-\lambda I_V)' = T' - \lambda I_V' = T' - \lambda I_{V'}. \tag{3}
\end{gather}
Applying [[Proof of Equivalent Conditions for Eigenvalues on Finite-Dimensional Spaces]] to $T \in \mathcal{L}(V)$ on the finite-dimensional space $V$, Proposition 2 of [[Proof of Dual-Map Isomorphism and Invertibility Correspondence]] to the operator $T - \lambda I_V \in \mathcal{L}(V)$, step 3, and [[Proof of Equivalent Conditions for Eigenvalues on Finite-Dimensional Spaces]] to $T' \in \mathcal{L}(V')$ on the finite-dimensional space $V'$ yields the chain of equivalences:
$$
\begin{align}
\lambda \in \sigma(T) &\iff T - \lambda I_V \text{ is not invertible} \nonumber \\[2mm]
&\iff (T - \lambda I_V)' \text{ is not invertible} \nonumber \\[2mm]
&\iff T' - \lambda I_{V'} \text{ is not invertible} \nonumber \\[2mm]
&\iff \lambda \in \sigma(T'). \tag{4}
\end{align}
$$
Step 4 establishes $\sigma(T') = \sigma(T)$.
$$\textbf{Q.E.D.}$$