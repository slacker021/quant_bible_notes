---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|additive identity]] $0_V \in V$ and [[Chapter 3 - Dimension|dimension]] $n := \dim V \ge 0$, and let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]] on $V$. Taking [[Proof of Algebraic Properties of Fn|the coordinate space]] $V = \mathbb{F}^2$ over $\mathbb{F}$ with $T(x_1, x_2) := (x_1, 2x_2)$—for which $(z - 1_{\mathbb{F}})(z - 2) = z^2 - 3z + 2$ is the unique monic polynomial of smallest degree annihilating $T$, with degree $2 \le \dim \mathbb{F}^2$—supplies an explicit non-degenerate witness satisfying all conclusions simultaneously over either field $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$.

---
### Step 1 (Existence and Degree Bound by Induction on $\dim V$)
Prove by strong induction on $n := \dim V \ge 0$ (over either field $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$) that there exists a monic polynomial $q \in \mathcal{P}(\mathbb{F})$ with $\deg q \le n$ and $q(T) = 0_{\mathcal{L}(V)}$.

**Base Case ($n = 0$):**
If $\dim V = 0$, then $V = \{0_V\}$ by [[Proof of Uniqueness of Basis Classification|basis classification]], so $I_V = 0_{\mathcal{L}(V)}$. Taking the constant polynomial $q(z) := 1_{\mathbb{F}} \in \mathcal{P}(\mathbb{F})$ yields a monic polynomial of degree $0 = \dim V$ satisfying $q(T) = 1_{\mathbb{F}} I_V = 0_{\mathcal{L}(V)}$.

**Inductive Step ($n \ge 1$):**
Assume $n \ge 1$ and that the existence-and-degree-bound claim holds for every operator on every vector space over $\mathbb{F}$ of dimension strictly less than $n$. Because $\dim V = n \ge 1$, $V \neq \{0_V\}$ by [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|the existence of a basis in finite-dimensional vector spaces]], so there exists a nonzero vector $v \in V \setminus \{0_V\}$. Consider the list of $n + 1$ vectors:
$$
\begin{gather}
v,\; Tv,\; T^2 v,\; \dots,\; T^n v. \tag{1}
\end{gather}
Because the list in step 1 has length $n + 1 > \dim V$, it is [[Chapter 1 - Span and Linear Independence|linearly dependent]] by [[Proof of Invariance of Basis Length|invariance of basis length]]. Because $v \neq 0_V$, the singleton list $v$ is [[Proof of Elementary Characterizations of Linear Independence|linearly independent]]. Hence by the [[Proof of the Linear Dependence Lemma|Linear Dependence Lemma]], there exists a smallest positive integer $m \in \{1, 2, \dots, n\}$ such that $T^m v \in \operatorname{span}(v, Tv, \dots, T^{m-1}v)$ and such that the sublist $v, Tv, \dots, T^{m-1}v$ is linearly independent. Thus there exist scalars $c_0, c_1, \dots, c_{m-1} \in \mathbb{F}$ satisfying:
$$
\begin{gather}
c_0 v + c_1 Tv + \cdots + c_{m-1} T^{m-1} v + T^m v = 0_V. \tag{2}
\end{gather}
Define the monic polynomial $q \in \mathcal{P}(\mathbb{F})$ of degree $m$ by $q(z) := c_0 + c_1 z + \cdots + c_{m-1} z^{m-1} + z^m$, so step 2 reads $q(T)v = 0_V$.

For each integer $k \in \{0, 1, \dots, m - 1\}$, applying [[Proof of Algebraic Properties of Operator Polynomial Evaluation|commutativity of $q(T)$ and $T^k$]] together with [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]] gives:
$$
\begin{gather}
q(T)(T^k v) = T^k\big(q(T)v\big) = T^k(0_V) = 0_V. \tag{3}
\end{gather}
Step 3 places each vector $T^k v$ ($0 \le k \le m - 1$) inside the [[Proof that the Null Space Is a Subspace|subspace]] $\operatorname{null} q(T)$. Because $v, Tv, \dots, T^{m-1}v$ is a linearly independent list of length $m$ contained in $\operatorname{null} q(T)$, the [[Chapter 1 - Span and Linear Independence|Length of a Linearly Independent List Bounds the Length of a Spanning List]] theorem (applied to a basis of $\operatorname{null} q(T)$) forces $\dim \operatorname{null} q(T) \ge m$. Applying the [[Proof of the Fundamental Theorem of Linear Maps|Fundamental Theorem of Linear Maps]] to $q(T) \in \mathcal{L}(V)$ gives:
$$
\begin{gather}
\dim \operatorname{range} q(T) = \dim V - \dim \operatorname{null} q(T) \le n - m < n, \tag{4}
\end{gather}
since $m \ge 1$. Set $W := \operatorname{range} q(T)$. By [[Proof of Invariance of Null Spaces, Ranges, and Subspaces under Operator Polynomials|invariance of ranges under operator polynomials]] (with $p = q$), $W$ is a $T$-invariant subspace of $V$, so [[Proof of Canonical Invariant Subspaces of a Linear Operator|$T|_W \in \mathcal{L}(W)$]]. Because $\dim W \le n - m < n$ by step 4, the inductive hypothesis applied to $T|_W \in \mathcal{L}(W)$ yields a monic polynomial $s \in \mathcal{P}(\mathbb{F})$ such that:
$$
\begin{gather}
\deg s \le \dim W \le n - m \qquad \text{and} \qquad s(T|_W) = 0_{\mathcal{L}(W)}. \tag{5}
\end{gather}
By induction on $k \ge 0$, $(T|_W)^k w = T^k w$ for every $w \in W$ (the base case $k = 0$ holds because $I_W w = w = I_V w$, and the inductive step $(T|_W)^{k+1} w = (T|_W)(T^k w) = T(T^k w) = T^{k+1}w$ uses $T^k w \in W$). Taking linear combinations shows $s(T)w = s(T|_W)w$ for all $w \in W$. For every $u \in V$, $q(T)u \in W = \operatorname{range} q(T)$, so [[Proof of Algebraic Properties of Operator Polynomial Evaluation|multiplicativity of operator polynomial evaluation]] and step 5 yield:
$$
\begin{gather}
(sq)(T)u = s(T)\big(q(T)u\big) = s(T|_W)\big(q(T)u\big) = 0_V. \tag{6}
\end{gather}
By step 6, $(sq)(T) = 0_{\mathcal{L}(V)}$. Moreover, because both $s$ and $q$ are monic, [[Proof of Degree Arithmetic and Integral-Domain Property of Polynomials|degree arithmetic for polynomials]] ensures that $sq \in \mathcal{P}(\mathbb{F})$ is monic (its leading coefficient is $1_{\mathbb{F}} \cdot 1_{\mathbb{F}} = 1_{\mathbb{F}}$) with degree:
$$
\begin{gather}
\deg(sq) = \deg s + \deg q \le (n - m) + m = n. \tag{7}
\end{gather}
Step 6 and step 7 close the induction.

---
### Step 2 (Minimal-Degree Choice and Uniqueness)
By Step 1, the set $\mathcal{M} := \{\deg q : q \in \mathcal{P}(\mathbb{F}) \text{ is monic and } q(T) = 0_{\mathcal{L}(V)}\}$ is a nonempty subset of $\{0, 1, \dots, n\}$. By the well-ordering property of the nonnegative integers, $\mathcal{M}$ has a least element $d \le n$, so there exists at least one monic polynomial $p \in \mathcal{P}(\mathbb{F})$ of degree $d \le \dim V$ satisfying $p(T) = 0_{\mathcal{L}(V)}$.

To prove uniqueness, suppose $p, r \in \mathcal{P}(\mathbb{F})$ are both monic polynomials of minimal degree $d$ satisfying $p(T) = r(T) = 0_{\mathcal{L}(V)}$.
- If $d = 0$, the only monic polynomial of degree $0$ in $\mathcal{P}(\mathbb{F})$ is the constant polynomial $1_{\mathbb{F}}$, forcing $p = 1_{\mathbb{F}} = r$.
- If $d \ge 1$, write $p(z) = \sum_{k=0}^{d-1} a_k z^k + z^d$ and $r(z) = \sum_{k=0}^{d-1} b_k z^k + z^d$. Then $(p - r)(z) = \sum_{k=0}^{d-1} (a_k - b_k) z^k$, and by [[Proof of Algebraic Properties of Operator Polynomial Evaluation|linearity of operator polynomial evaluation]], $(p - r)(T) = p(T) - r(T) = 0_{\mathcal{L}(V)}$. If $p - r \neq 0_{\mathcal{P}(\mathbb{F})}$, let $k_0 := \deg(p - r) \in \{0, 1, \dots, d - 1\}$ and let $c := a_{k_0} - b_{k_0} \neq 0_{\mathbb{F}}$ be its leading coefficient. Then $c^{-1}(p - r) \in \mathcal{P}(\mathbb{F})$ is a monic polynomial of degree $k_0 < d$ satisfying $\big(c^{-1}(p - r)\big)(T) = c^{-1}(p - r)(T) = 0_{\mathcal{L}(V)}$, contradicting the minimality of $d$ in $\mathcal{M}$. Hence $p - r = 0_{\mathcal{P}(\mathbb{F})}$, so $p = r$.
$$\textbf{Q.E.D.}$$
