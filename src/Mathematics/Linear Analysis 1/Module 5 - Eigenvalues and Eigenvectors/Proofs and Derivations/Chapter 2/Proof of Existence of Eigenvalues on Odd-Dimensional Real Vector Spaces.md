---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]], let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|additive identity]] $0_V \in V$ whose [[Chapter 3 - Dimension|dimension]] $n := \dim V \ge 1$ is an odd integer, and let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]] on $V$. Taking [[Proof of Algebraic Properties of Fn|$V = \mathbb{R}^3$]] over $\mathbb{R}$ with $T(x_1, x_2, x_3) := (x_1, -x_3, x_2)$—where $\dim \mathbb{R}^3 = 3$ is odd and $1 \in \sigma(T)$ with eigenvector $(1, 0, 0)$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Case $\mathbb{F} = \mathbb{C}$
If $\mathbb{F} = \mathbb{C}$, then because $n = \dim V \ge 1$ is odd (hence nonzero), [[Proof of Existence of Eigenvalues on Finite-Dimensional Complex Vector Spaces|existence of eigenvalues on finite-dimensional complex vector spaces]] directly guarantees that $T$ has at least one eigenvalue in $\mathbb{C}$.

---
### Case $\mathbb{F} = \mathbb{R}$
Assume $\mathbb{F} = \mathbb{R}$. Prove by strong induction on odd positive integers $n := \dim V \ge 1$ (advancing in steps of size two) that every operator on an $n$-dimensional real vector space has at least one eigenvalue in $\mathbb{R}$.

**Base Case ($n = 1$):**
Suppose $\dim V = 1$. Choose a nonzero vector $v \in V \setminus \{0_V\}$ (which exists since $\dim V = 1$). Because the singleton list $v$ is [[Proof of Elementary Characterizations of Linear Independence|linearly independent]] and has length $1 = \dim V$, [[Chapter 3 - Dimension|Linearly Independent Lists of Full Length Are Bases]] ensures that $v$ is a basis of $V$, so $V = \operatorname{span}(v)$. Because $Tv \in V$, there exists $\lambda \in \mathbb{R}$ such that $Tv = \lambda v$. Since $v \neq 0_V$, $\lambda \in \sigma(T)$.

**Inductive Step ($n \ge 3$ Odd):**
Assume $n \ge 3$ is odd and that every operator on any real vector space of odd dimension strictly less than $n$ possesses an eigenvalue in $\mathbb{R}$. Let $p_T \in \mathcal{P}(\mathbb{R})$ be the [[Proof of Existence, Uniqueness, and Degree Bound of the Minimal Polynomial|minimal polynomial]] of $T$. Because $\dim V = n \ge 3$, $I_V \neq 0_{\mathcal{L}(V)}$, so $\deg p_T \ge 1$. By [[Proof of Unique Irreducible Factorization of Polynomials over R|unique irreducible factorization over $\mathbb{R}$]], the monic nonconstant polynomial $p_T$ factors in $\mathcal{P}(\mathbb{R})$ into a product of monic linear polynomials $z - \lambda$ ($\lambda \in \mathbb{R}$) and monic irreducible quadratic polynomials $z^2 + bz + c$ ($b, c \in \mathbb{R}$ with $b^2 < 4c$). Consider two exhaustive subcases:

1. **Subcase 1 ($p_T$ has a real linear factor $z - \lambda$):**
   Then $p_T(\lambda) = 0$ for some $\lambda \in \mathbb{R}$. By part (a) of [[Proof of Identification of Eigenvalues with Zeros of the Minimal Polynomial|the identification of eigenvalues with zeros of the minimal polynomial]], $\lambda \in \sigma(T)$, completing the inductive step.

2. **Subcase 2 ($p_T$ has an irreducible quadratic factor $z^2 + bz + c$ with $b^2 < 4c$):**
   There exists a monic polynomial $q \in \mathcal{P}(\mathbb{R})$ such that:
$$
\begin{gather}
p_T(z) = q(z)(z^2 + bz + c) \qquad \text{for all } z \in \mathbb{R}. \tag{1}
\end{gather}
   By [[Proof of Degree Arithmetic and Integral-Domain Property of Polynomials|degree arithmetic for polynomials]], $\deg q = \deg p_T - 2 < \deg p_T$. Evaluating step 1 at $T$ via part 2 of [[Proof of Algebraic Properties of Operator Polynomial Evaluation|the algebraic properties of operator polynomial evaluation]] gives:
$$
\begin{gather}
0_{\mathcal{L}(V)} = p_T(T) = q(T)(T^2 + bT + cI_V). \tag{2}
\end{gather}
   Set $W := \operatorname{range}(T^2 + bT + cI_V)$. By [[Proof that the Range Is a Subspace|the subspace property of the range]], $W$ is a subspace of $V$, and by item 1 of [[Proof of Invariance of Null Spaces, Ranges, and Subspaces under Operator Polynomials|invariance under operator polynomials]], $W$ is invariant under $T$. For every $w \in W$, there exists $v \in V$ with $w = (T^2 + bT + cI_V)v$, so step 2 yields:
$$
\begin{gather}
q(T)w = q(T)(T^2 + bT + cI_V)v = p_T(T)v = 0_V. \tag{3}
\end{gather}
   If $W = V$, then step 3 would force $q(T) = 0_{\mathcal{L}(V)}$, contradicting the minimal degree of $p_T$ because $q$ is monic with $\deg q < \deg p_T$. Therefore $W \neq V$ is a proper subspace of $V$, so [[Proof of Monotonicity of Subspace Dimension|$\dim W < \dim V = n$]].

   Applying the [[Proof of the Fundamental Theorem of Linear Maps|Fundamental Theorem of Linear Maps]] to $T^2 + bT + cI_V \in \mathcal{L}(V)$ yields:
$$
\begin{gather}
\dim W = \dim \operatorname{range}(T^2 + bT + cI_V) = \dim V - \dim \operatorname{null}(T^2 + bT + cI_V). \tag{4}
\end{gather}
   By hypothesis $\dim V = n$ is odd, and because $b^2 < 4c$, [[Proof of Even-Dimensionality of Irreducible Quadratic Null Spaces over R|the even-dimensionality of irreducible quadratic null spaces over $\mathbb{R}$]] guarantees that $\dim \operatorname{null}(T^2 + bT + cI_V)$ is an even integer. Consequently, step 4 implies that $\dim W$ is an odd positive integer satisfying $1 \le \dim W < n$.

   Because $W$ is invariant under $T$, item 1 of [[Proof of Canonical Invariant Subspaces of a Linear Operator|the canonical invariant subspace properties]] gives $T|_W \in \mathcal{L}(W)$. By the inductive hypothesis applied to $T|_W$ on the odd-dimensional real space $W$ with $\dim W < n$, $T|_W$ has an eigenvalue $\lambda \in \mathbb{R}$, so there exists $u \in W \setminus \{0_V\}$ such that $Tu = (T|_W)u = \lambda u$. Thus $\lambda \in \sigma(T)$, closing the induction.
$$\textbf{Q.E.D.}$$
