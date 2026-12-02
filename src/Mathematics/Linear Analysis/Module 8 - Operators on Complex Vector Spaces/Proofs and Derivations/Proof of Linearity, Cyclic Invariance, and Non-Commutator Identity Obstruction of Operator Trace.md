---
dg-publish: true
---
Let $\mathbb{F}$ denote either the real field $\mathbb{R}$ or the complex field $\mathbb{C}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]) with additive identity $0_{\mathbb{F}} \in \mathbb{F}$ and multiplicative identity $1_{\mathbb{F}} \in \mathbb{F}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and dimension $n := \dim V \ge 0$ ([[Chapter 3 - Dimension]]), and let $S, T \in \mathcal{L}(V)$ be linear operators on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]). Denote the commutator bracket by $[S, T] := ST - TS \in \mathcal{L}(V)$ ([[Chapter 5 - Commuting Operators]]). Taking $\mathbb{F} = \mathbb{C}$, $V = \mathbb{C}^2$ ($n = 2$), $\alpha = 3$, $S(z_1, z_2) := (z_2, 0_{\mathbb{C}})$, and $T(z_1, z_2) := (0_{\mathbb{C}}, z_1)$—for which $\operatorname{tr}(S + T) = 0_{\mathbb{C}} = \operatorname{tr}(S) + \operatorname{tr}(T)$, $\operatorname{tr}(\alpha S) = 0_{\mathbb{C}} = \alpha \operatorname{tr}(S)$, $\operatorname{tr}(ST) = \operatorname{tr}\!\begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix} = 1 = \operatorname{tr}\!\begin{pmatrix} 0 & 0 \\ 0 & 1 \end{pmatrix} = \operatorname{tr}(TS)$, and $[S, T] = \operatorname{diag}(1, -1) \neq I_{\mathbb{C}^2}$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

Fix a basis $\mathcal{B}$ of $V$ ([[Chapter 2 - Bases]]; when $n = 0$, $\mathcal{B} = ()$ is the empty basis).

---
### Part 1 (Linearity of the Operator Trace)
Let $\alpha \in \mathbb{F}$ be arbitrary. By [[Proof of Equality of Operator Trace and Matrix Trace]], [[Proof of Linearity of Matrix Representation]], and Part 1 of [[Proof of Linearity and Cyclic Commutativity of the Matrix Trace]],
$$
\begin{gather}
\operatorname{tr}(S + T) = \operatorname{tr}\!\big(\mathcal{M}(S + T, \mathcal{B})\big) = \operatorname{tr}\!\big(\mathcal{M}(S, \mathcal{B}) + \mathcal{M}(T, \mathcal{B})\big) = \operatorname{tr}\!\big(\mathcal{M}(S, \mathcal{B})\big) + \operatorname{tr}\!\big(\mathcal{M}(T, \mathcal{B})\big) = \operatorname{tr}(S) + \operatorname{tr}(T), \tag{1} \\[3mm]
\operatorname{tr}(\alpha T) = \operatorname{tr}\!\big(\mathcal{M}(\alpha T, \mathcal{B})\big) = \operatorname{tr}\!\big(\alpha \mathcal{M}(T, \mathcal{B})\big) = \alpha \operatorname{tr}\!\big(\mathcal{M}(T, \mathcal{B})\big) = \alpha \operatorname{tr}(T). \tag{2}
\end{gather}
$$
Thus $\operatorname{tr} \in \mathcal{L}(\mathcal{L}(V), \mathbb{F})$ is a linear functional on $\mathcal{L}(V)$ ([[Chapter 1 - Vector Space of Linear Maps]]).

---
### Part 2 (Cyclic Invariance and Vanishing on Commutators)
By [[Proof of Equality of Operator Trace and Matrix Trace]], [[Proof of Matrix of a Product of Linear Maps]], and Part 2 of [[Proof of Linearity and Cyclic Commutativity of the Matrix Trace]],
$$
\begin{gather}
\operatorname{tr}(ST) = \operatorname{tr}\!\big(\mathcal{M}(ST, \mathcal{B})\big) = \operatorname{tr}\!\big(\mathcal{M}(S, \mathcal{B})\mathcal{M}(T, \mathcal{B})\big) = \operatorname{tr}\!\big(\mathcal{M}(T, \mathcal{B})\mathcal{M}(S, \mathcal{B})\big) = \operatorname{tr}\!\big(\mathcal{M}(TS, \mathcal{B})\big) = \operatorname{tr}(TS). \tag{3}
\end{gather}
$$
Applying Part 1 (steps 1 and 2) together with step 3 to the commutator $[S, T] = ST - TS$ yields
$$
\begin{gather}
\operatorname{tr}([S, T]) = \operatorname{tr}(ST - TS) = \operatorname{tr}(ST) - \operatorname{tr}(TS) = 0_{\mathbb{F}}. \tag{4}
\end{gather}
$$
More generally, for any finite-dimensional vector spaces $U, V$ over $\mathbb{F}$ with bases $\mathcal{B}_U, \mathcal{B}_V$ and any maps $A \in \mathcal{L}(U, V)$, $B \in \mathcal{L}(V, U)$, the same factorization $\mathcal{M}(AB, \mathcal{B}_V) = \mathcal{M}(A, \mathcal{B}_U, \mathcal{B}_V)\mathcal{M}(B, \mathcal{B}_V, \mathcal{B}_U)$ ([[Proof of Matrix of a Product of Linear Maps]]) and rectangular cyclic commutativity ([[Proof of Linearity and Cyclic Commutativity of the Matrix Trace]]) yield $\operatorname{tr}(AB) = \operatorname{tr}(BA)$.

---
### Part 3 (Non-Commutator Identity Obstruction)
Assume now that $n := \dim V \ge 1$, and suppose for the sake of contradiction that there exist $S, T \in \mathcal{L}(V)$ such that $[S, T] = ST - TS = I_V$. Taking the operator trace of both sides and invoking step 4 gives
$$
\begin{gather}
\operatorname{tr}(I_V) = \operatorname{tr}([S, T]) = 0_{\mathbb{F}}. \tag{5}
\end{gather}
$$
On the other hand, because $\mathcal{M}(I_V, \mathcal{B}) = I_n \in \mathbb{F}^{n, n}$ has diagonal entries equal to $1_{\mathbb{F}}$ ([[Chapter 3 - Matrices]]), [[Proof of Equality of Operator Trace and Matrix Trace]] and the definition of the matrix trace give
$$
\begin{gather}
\operatorname{tr}(I_V) = \operatorname{tr}(I_n) = \sum_{j=1}^n 1_{\mathbb{F}} = n \cdot 1_{\mathbb{F}}. \tag{6}
\end{gather}
$$
Because $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ has characteristic zero ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]) and $n \ge 1$, $n \cdot 1_{\mathbb{F}} \neq 0_{\mathbb{F}}$, contradicting steps 5 and 6. Consequently, $[S, T] \neq I_V$ for all $S, T \in \mathcal{L}(V)$ whenever $\dim V \ge 1$. (In the degenerate boundary case $n = 0$, $V = \{0_V\}$ forces $\mathcal{L}(V) = \{0_{\mathcal{L}(V)}\}$ and $I_V = 0_{\mathcal{L}(V)} = [0_{\mathcal{L}(V)}, 0_{\mathcal{L}(V)}]$, demonstrating that the condition $\dim V \ge 1$ is sharp.)
$$\textbf{Q.E.D.}$$