---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be a finite-dimensional vector space over $\mathbb{F}$ of dimension $n := \dim V \ge 0$ ([[Chapter 3 - Dimension]]) with unique additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), let $T \in \mathcal{L}(V)$ be a linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]), and let $m \in \{0, 1, \dots, n\}$ be an integer satisfying $\operatorname{null} T^m = \operatorname{null} T^{m+1}$ (where [[Proof of Stabilization of Null Spaces at Ambient Dimension]] guarantees that $m = n$ always suffices). Taking $V = \mathbb{F}^3$ ($n = 3$) over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $T(x_1, x_2, x_3) := (x_2, 0_{\mathbb{F}}, x_3)$ and $m = 2$—where $\operatorname{null} T^2 = \operatorname{null} T^3 = \operatorname{span}((1_{\mathbb{F}}, 0_{\mathbb{F}}, 0_{\mathbb{F}}), (0_{\mathbb{F}}, 1_{\mathbb{F}}, 0_{\mathbb{F}}))$ carries a nontrivial nilpotent restriction with $T(0_{\mathbb{F}}, 1_{\mathbb{F}}, 0_{\mathbb{F}}) = (1_{\mathbb{F}}, 0_{\mathbb{F}}, 0_{\mathbb{F}}) \neq 0_V$ and $T^2 = 0$, $\operatorname{range} T^2 = \operatorname{range} T^3 = \operatorname{span}((0_{\mathbb{F}}, 0_{\mathbb{F}}, 1_{\mathbb{F}}))$ carries the invertible restriction $I_{\operatorname{range} T^3}$, and $\mathbb{F}^3 = \operatorname{null} T^3 \oplus \operatorname{range} T^3 = \operatorname{null} T^2 \oplus \operatorname{range} T^2$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

By [[Proof of Exponent Laws for Linear Operators]], $T^k \in \mathcal{L}(V)$ for every integer $k \ge 0$. Consequently, by [[Proof that the Null Space Is a Subspace]] and [[Proof that the Range Is a Subspace]], $\operatorname{null} T^k$ and $\operatorname{range} T^k$ are subspaces of $V$ for every $k \ge 0$ (in particular, for $k = m$ and $k = n$), and by [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional]], each is finite-dimensional.

---
### Part 1 (Direct-Sum Splitting)
First prove that $\operatorname{null} T^n \cap \operatorname{range} T^n = \{0_V\}$. Because $\operatorname{null} T^n \cap \operatorname{range} T^n$ is a subspace of $V$ ([[Proof of Arbitrary Intersections of Subspaces]]), $0_V \in \operatorname{null} T^n \cap \operatorname{range} T^n$, so $\{0_V\} \subseteq \operatorname{null} T^n \cap \operatorname{range} T^n$. Conversely, let $v \in \operatorname{null} T^n \cap \operatorname{range} T^n$ be arbitrary. Because $v \in \operatorname{range} T^n$, there exists $u \in V$ such that $v = T^n u$ ([[Chapter 2 - Null Spaces and Ranges]]). Because $v \in \operatorname{null} T^n$, $T^n v = 0_V$. Combining these two relations with the exponent law $T^{2n} = T^n \circ T^n$ ([[Proof of Exponent Laws for Linear Operators]]) yields
$$
\begin{gather}
T^{2n} u = (T^n \circ T^n)(u) = T^n(T^n u) = T^n v = 0_V. \tag{1}
\end{gather}
$$
Step 1 places $u \in \operatorname{null} T^{2n}$. Because $2n \ge n$, [[Proof of Stabilization of Null Spaces at Ambient Dimension]] implies $\operatorname{null} T^{2n} = \operatorname{null} T^n$. Hence $u \in \operatorname{null} T^n$, which means $v = T^n u = 0_V$. Because $v \in \operatorname{null} T^n \cap \operatorname{range} T^n$ was arbitrary, $\operatorname{null} T^n \cap \operatorname{range} T^n \subseteq \{0_V\}$, establishing
$$
\begin{gather}
\operatorname{null} T^n \cap \operatorname{range} T^n = \{0_V\}. \tag{2}
\end{gather}
$$

Next prove that $\operatorname{null} T^n + \operatorname{range} T^n = V$. Because $\operatorname{null} T^n$ and $\operatorname{range} T^n$ are subspaces of $V$, their sum $\operatorname{null} T^n + \operatorname{range} T^n$ is a subspace of $V$ ([[Proof that Sum of Subspaces is the Smallest Containing Subspace]]). Applying [[Proof of the Dimension Formula for the Sum of Two Subspaces]], [[Proof of the Fundamental Theorem of Linear Maps]] to $T^n \in \mathcal{L}(V)$, and step 2 (noting that $\dim \{0_V\} = 0$; [[Chapter 3 - Dimension]]) gives
$$
\begin{align}
\dim(\operatorname{null} T^n + \operatorname{range} T^n) &= \dim \operatorname{null} T^n + \dim \operatorname{range} T^n - \dim(\operatorname{null} T^n \cap \operatorname{range} T^n) \\[2mm]
&= \dim V - 0 = \dim V. \tag{3}
\end{align}
$$
Because $\operatorname{null} T^n + \operatorname{range} T^n$ is a subspace of the finite-dimensional space $V$ satisfying step 3, [[Proof that a Subspace of Full Dimension Equals the Ambient Space]] yields
$$
\begin{gather}
\operatorname{null} T^n + \operatorname{range} T^n = V. \tag{4}
\end{gather}
$$
Combining step 2 and step 4 via the [[Proof of Intersection Criterion for Direct Sums of Two Subspaces|two-subspace intersection criterion for direct sums]] establishes
$$
\begin{gather}
V = \operatorname{null} T^n \oplus \operatorname{range} T^n. \tag{5}
\end{gather}
$$
Notice that steps 1 through 5 hold uniformly for $n = 0$ as well, since $2n = 0 \ge 0$, $T^0 = I_V$, and $\operatorname{null} T^0 = \operatorname{range} T^0 = \{0_V\} = V$.

Now relate the $n$-th powers to the $m$-th powers. Because $\operatorname{null} T^m = \operatorname{null} T^{m+1}$ and $n \ge m$, [[Proof of Strict Inclusion Until Stabilization of Null Spaces]] implies
$$
\begin{gather}
\operatorname{null} T^m = \operatorname{null} T^n. \tag{6}
\end{gather}
$$
Applying [[Proof of the Fundamental Theorem of Linear Maps]] to both $T^m \in \mathcal{L}(V)$ and $T^n \in \mathcal{L}(V)$ and using step 6 yields
$$
\begin{gather}
\dim \operatorname{range} T^n = \dim V - \dim \operatorname{null} T^n = \dim V - \dim \operatorname{null} T^m = \dim \operatorname{range} T^m. \tag{7}
\end{gather}
$$
Because $n \ge m$, Part 1 of [[Proof of Decreasing Chain and Stabilization of Ranges of Operator Powers]] gives the subspace inclusion $\operatorname{range} T^n \subseteq \operatorname{range} T^m$. As $\operatorname{range} T^m$ is finite-dimensional, step 7 and [[Proof that a Subspace of Full Dimension Equals the Ambient Space]] force $\operatorname{range} T^n = \operatorname{range} T^m$. Substituting this equality together with step 6 into step 5 yields
$$
\begin{gather}
V = \operatorname{null} T^n \oplus \operatorname{range} T^n = \operatorname{null} T^m \oplus \operatorname{range} T^m. \tag{8}
\end{gather}
$$

---
### Part 2 (Invariant Block Reduction)
Set $U := \operatorname{null} T^n$ and $W := \operatorname{range} T^n$. Taking $p(z) := z^n$ (with $p(z) := 1_{\mathbb{F}}$ when $n = 0$, so $p(T) = T^n$ in all cases) and $q(z) := z$ in Part 1 of [[Proof of Invariance of Null Spaces, Ranges, and Subspaces under Operator Polynomials]] shows that both $U$ and $W$ are $T$-invariant subspaces of $V$. Consequently, the restrictions $T|_U \in \mathcal{L}(U)$ and $T|_W \in \mathcal{L}(W)$ are well-defined linear operators.

1. **Nilpotency of $T|_{\operatorname{null} T^n}$:** First verify by induction on $k \ge 0$ that $(T|_U)^k v = T^k v$ for every $v \in U$.
   - *Base Case ($k = 0$):* For every $v \in U$, $(T|_U)^0 v = I_U v = v = I_V v = T^0 v$.
   - *Inductive Step:* Assume $(T|_U)^k v = T^k v$ for every $v \in U$ at a fixed integer $k \ge 0$. Because $U$ is $T$-invariant, $T^k v \in U$, so $(T|_U)^{k+1} v = T|_U\big((T|_U)^k v\big) = T|_U(T^k v) = T(T^k v) = T^{k+1} v$ (by [[Proof of Exponent Laws for Linear Operators]]).

   By step 6, $U = \operatorname{null} T^n = \operatorname{null} T^m$. Hence, for every $v \in U$, $(T|_U)^m v = T^m v = 0_V$ and $(T|_U)^n v = T^n v = 0_V$, establishing
$$
\begin{gather}
(T|_{\operatorname{null} T^n})^m = 0_{\mathcal{L}(\operatorname{null} T^n)} \qquad \text{and} \qquad (T|_{\operatorname{null} T^n})^n = 0_{\mathcal{L}(\operatorname{null} T^n)}. \tag{9}
\end{gather}
$$
   If $m \ge 1$, the first identity in step 9 provides a positive annihilating exponent $k = m$. If $m = 0$, then $U = \operatorname{null} T^0 = \{0_V\}$, so $(T|_U)^1(0_V) = T(0_V) = 0_V$ gives $(T|_U)^1 = 0_{\mathcal{L}(U)}$ with positive exponent $k = 1$. In either case, $T|_{\operatorname{null} T^n}$ is nilpotent.

2. **Invertibility of $T|_{\operatorname{range} T^n}$:** If $n = 0$, then $W = \operatorname{range} T^0 = \{0_V\}$, and $T|_W = I_{\{0_V\}}$ is invertible with inverse $I_{\{0_V\}}$. Assume now that $n \ge 1$, and let $w \in W = \operatorname{range} T^n$ be arbitrary. Because $n + 1 \ge n$, Part 3 of [[Proof of Decreasing Chain and Stabilization of Ranges of Operator Powers]] gives $\operatorname{range} T^n = \operatorname{range} T^{n+1}$, so there exists $x \in V$ such that $w = T^{n+1} x$. Applying the exponent law $T^{n+1} = T \circ T^n$ ([[Proof of Exponent Laws for Linear Operators]]) yields
$$
\begin{gather}
w = T^{n+1} x = (T \circ T^n)(x) = T(T^n x) = T|_W(T^n x), \tag{10}
\end{gather}
$$
   where $T^n x \in \operatorname{range} T^n = W$. Step 10 shows that $T|_W \in \mathcal{L}(W)$ is surjective. Because $W$ is finite-dimensional, [[Proof of Equivalence of Invertibility Injectivity and Surjectivity on Equidimensional Spaces]] implies that $T|_{\operatorname{range} T^n}$ is invertible.
$$\textbf{Q.E.D.}$$