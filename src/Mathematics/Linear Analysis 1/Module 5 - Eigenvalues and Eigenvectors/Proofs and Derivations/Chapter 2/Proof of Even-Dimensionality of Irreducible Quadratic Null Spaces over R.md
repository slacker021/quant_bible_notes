---
dg-publish: true
---
Let $V$ be a finite-dimensional real vector space over $\mathbb{R}$ with [[Proof of Uniqueness of Additive Identity and Inverses|additive identity]] $0_V \in V$, let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|real-linear operator]] on $V$, and let $b, c \in \mathbb{R}$ satisfy $b^2 < 4c$. Set $N := \operatorname{null}(T^2 + bT + cI_V)$. Taking the [[Proof of Algebraic Properties of Fn|standard real vector space]] $V = \mathbb{R}^2$ with $T(x_1, x_2) := (-x_2, x_1)$, $b = 0$, and $c = 1$—where $0^2 < 4(1)$ and $\dim \operatorname{null}(T^2 + I_{\mathbb{R}^2}) = \dim \mathbb{R}^2 = 2$ is even—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Step 1 (Restrict $T$ to the Invariant Subspace $N$)
Because the [[Proof that the Null Space Is a Subspace|null space is a subspace]], $N = \operatorname{null}(T^2 + bT + cI_V)$ is a subspace of $V$, and by [[Proof of Monotonicity of Subspace Dimension|monotonicity of subspace dimension]], $N$ is finite-dimensional. By [[Proof of Invariance of Null Spaces, Ranges, and Subspaces under Operator Polynomials|invariance of null spaces under operator polynomials]] (item 1, applied to $p(z) := z^2 + bz + c \in \mathcal{P}(\mathbb{R})$), $N$ is invariant under $T$. Hence [[Proof of Canonical Invariant Subspaces of a Linear Operator|canonical invariant subspace restriction]] (item 1) yields the restriction operator $S := T|_N \in \mathcal{L}(N)$. Because $S^2 v = T(Tv) = T^2 v$ for every $v \in N$:
$$
\begin{gather}
(S^2 + bS + cI_N)v = (T^2 + bT + cI_V)v = 0_V \qquad \text{for all } v \in N, \tag{1}
\end{gather}
so $S^2 + bS + cI_N = 0_{\mathcal{L}(N)}$.

If $\dim N = 0$, then $\dim N$ is already an even integer and the proof is complete. Assume henceforth that $\dim N \ge 1$.

---
### Step 2 (Prove $\sigma(S) = \emptyset$)
Suppose for the sake of contradiction that $S$ has an eigenvalue $\lambda \in \mathbb{R}$, so there exists $v \in N \setminus \{0_V\}$ with $Sv = \lambda v$. By [[Proof of Invariance of Null Spaces, Ranges, and Subspaces under Operator Polynomials|operator polynomial action on eigenvectors]] (item 3) and step 1, completing the square gives:
$$
\begin{gather}
0_V = (S^2 + bS + cI_N)v = (\lambda^2 + b\lambda + c)v = \left(\left(\lambda + \frac{b}{2}\right)^2 + \left(c - \frac{b^2}{4}\right)\right)v. \tag{2}
\end{gather}
Because $(\lambda + \frac{b}{2})^2 \ge 0$ and $b^2 < 4c$ implies $c - \frac{b^2}{4} > 0$, the real scalar $(\lambda + \frac{b}{2})^2 + (c - \frac{b^2}{4})$ is strictly positive and therefore nonzero. By [[Proof of Elementary Arithmetic Properties of Vector Spaces|elementary arithmetic properties of vector spaces]], step 2 forces $v = 0_V$, contradicting $v \neq 0_V$. Hence $S$ has no real eigenvalues: $\sigma(S) = \emptyset$.

---
### Step 3 (Maximality Argument for Even-Dimensional $S$-Invariant Subspaces of $N$)
Let $\mathcal{F}$ denote the collection of all $S$-invariant subspaces $E$ of $N$ such that $\dim E$ is an even integer. The zero subspace $\{0_V\}$ is [[Proof of Canonical Invariant Subspaces of a Linear Operator|canonically $S$-invariant]] (item 2) and has even dimension $0$, so $\{0_V\} \in \mathcal{F}$ and $\mathcal{F}$ is nonempty. Because every $E \in \mathcal{F}$ satisfies $0 \le \dim E \le \dim N$ by [[Proof of Monotonicity of Subspace Dimension|monotonicity of subspace dimension]], the set $\{\dim E : E \in \mathcal{F}\}$ is a nonempty finite subset of nonnegative even integers and therefore attains a maximum. Choose $U \in \mathcal{F}$ such that $\dim U \ge \dim E$ for every $E \in \mathcal{F}$.

Suppose for the sake of contradiction that $U \neq N$. Because $U \subseteq N$ and $U \neq N$, there exists a vector $w \in N \setminus U$ (in particular, $w \neq 0_V$ because $0_V \in U$). Define the subspace:
$$
\begin{gather}
W := \operatorname{span}(w, Sw) \subseteq N. \tag{3}
\end{gather}
Verify three structural properties of $W$:

1. **$S$-Invariance of $W$:** By step 1, $S(Sw) = S^2 w = -b Sw - cw \in \operatorname{span}(w, Sw) = W$. For an arbitrary vector $\alpha w + \beta Sw \in W$ ($\alpha, \beta \in \mathbb{R}$), linearity of $S$ gives:
$$
\begin{gather}
S(\alpha w + \beta Sw) = \alpha Sw + \beta S^2 w = (-c\beta)w + (\alpha - b\beta)Sw \in W, \tag{4}
\end{gather}
   so $W$ is invariant under $S$.
2. **Dimension $\dim W = 2$:** Because $w \neq 0_V$ lies in $W$, $W \neq \{0_V\}$, so $\dim W \in \{1, 2\}$. If $\dim W = 1$, then $W$ would be a one-dimensional $S$-invariant subspace of $N$, which by the [[Proof of One-Dimensional Invariant Subspace Correspondence|one-dimensional invariant subspace correspondence]] would yield an eigenvalue of $S$, contradicting $\sigma(S) = \emptyset$ from Step 2. Thus $\dim W = 2$.
3. **Zero Intersection $U \cap W = \{0_V\}$:** By [[Proof of Lattice Closure of Invariant Subspaces under Sums and Arbitrary Intersections|lattice closure of invariant subspaces]] (item 2), $U \cap W$ is an $S$-invariant subspace of $N$. Because $U \cap W \subseteq W$, [[Proof of Monotonicity of Subspace Dimension|monotonicity of subspace dimension]] gives $\dim(U \cap W) \in \{0, 1, 2\}$.
   - If $\dim(U \cap W) = 2 = \dim W$, then [[Proof of Monotonicity of Subspace Dimension|Subspace of Full Dimension Equals the Ambient Space]] in [[Chapter 3 - Dimension|Chapter 3]] forces $U \cap W = W$, placing $w \in W \subseteq U$ and contradicting $w \notin U$.
   - If $\dim(U \cap W) = 1$, then $U \cap W$ would be a one-dimensional $S$-invariant subspace of $N$, contradicting $\sigma(S) = \emptyset$ via the [[Proof of One-Dimensional Invariant Subspace Correspondence|one-dimensional invariant subspace correspondence]].
   Hence $\dim(U \cap W) = 0$, so $U \cap W = \{0_V\}$.

Finally, consider the sum $U + W \subseteq N$. By [[Proof of Lattice Closure of Invariant Subspaces under Sums and Arbitrary Intersections|lattice closure of invariant subspaces]] (item 1), $U + W$ is invariant under $S$. Applying the [[Proof of the Dimension Formula for the Sum of Two Subspaces|dimension formula for the sum of two subspaces]] yields:
$$
\begin{gather}
\dim(U + W) = \dim U + \dim W - \dim(U \cap W) = \dim U + 2 - 0 = \dim U + 2. \tag{5}
\end{gather}
Because $\dim U$ is even, step 5 shows that $U + W \in \mathcal{F}$ is an $S$-invariant subspace of $N$ of even dimension strictly greater than $\dim U$, contradicting the maximality of $\dim U$.

Therefore $U = N$, so $\dim N = \dim U$ is an even integer.
$$\textbf{Q.E.D.}$$
