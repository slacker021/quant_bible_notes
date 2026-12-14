---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]], let $V$ be an arbitrary (not necessarily finite-dimensional) vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|additive identity]] $0_V \in V$, let $S, T \in \mathcal{L}(V)$ be commuting [[Chapter 1 - Vector Space of Linear Maps|linear operators]] ($ST = TS$), let $\lambda \in \mathbb{F}$, and let $p \in \mathcal{P}(\mathbb{F})$ be a [[Chapter 1 - Polynomials and Factorization|polynomial]]. Taking $V = \mathbb{F}^2$ [[Proof of Algebraic Properties of Fn|over $\mathbb{F}$]] with $S(x_1, x_2) := (2x_1, 3x_2)$, $T(x_1, x_2) := (5x_1, 7x_2)$, $\lambda := 2$, and $p(z) := z - 2$—where $ST = TS$, $E(2, S) = \operatorname{null} p(S) = \operatorname{span}(e_1)$ and $\operatorname{range} p(S) = \operatorname{span}(e_2)$ are both nontrivial proper subspaces invariant under $T$—supplies an explicit non-degenerate witness satisfying all three parts simultaneously.

---
### Part 1 (Invariance of $E(\lambda, S)$ under $T$)
Recall from the [[Chapter 4 - Diagonalizable Operators|Eigenspace of a Linear Operator]] definition that $E(\lambda, S) = \operatorname{null}(S - \lambda I_V) = \{v \in V : Sv = \lambda v\}$, which is a [[Proof that the Null Space Is a Subspace|subspace]] of $V$ since $S - \lambda I_V \in \mathcal{L}(V)$. Let $v \in E(\lambda, S)$ be arbitrary, so $Sv = \lambda v$. Using $ST = TS$, [[Proof of Algebraic Properties of Products of Linear Maps|associativity of operator composition]], and [[Chapter 1 - Vector Space of Linear Maps|homogeneity of $T$]] yields:
$$
\begin{gather}
S(Tv) = (ST)v = (TS)v = T(Sv) = T(\lambda v) = \lambda (Tv). \tag{1}
\end{gather}
$$
Step 1 places $Tv \in E(\lambda, S)$ for every $v \in E(\lambda, S)$. Hence $E(\lambda, S)$ is [[Chapter 1 - Invariant Subspaces|invariant under $T$]].

---
### Commutativity of $T$ with $p(S)$
Prove first by induction on $k \ge 0$ that $S^k T = T S^k$ in $\mathcal{L}(V)$:
- *Base Case ($k = 0$):* By the [[Chapter 1 - Invariant Subspaces|Integer Powers of a Linear Operator]] definition and [[Proof of Algebraic Properties of Products of Linear Maps|Proposition 5 of the algebraic properties of products of linear maps]], $S^0 T = I_V T = T = T I_V = T S^0$.
- *Inductive Step:* Fix an integer $k \ge 0$ and assume $S^k T = T S^k$. Applying the [[Proof of Exponent Laws for Linear Operators|exponent laws for linear operators]], [[Proof of Algebraic Properties of Products of Linear Maps|associativity of composition]], and $ST = TS$ gives:
$$
\begin{gather}
S^{k+1} T = (S S^k) T = S(S^k T) = S(T S^k) = (ST) S^k = (TS) S^k = T(S S^k) = T S^{k+1}, \tag{2}
\end{gather}
$$
completing the induction.

Now write $p(z) = \sum_{k=0}^m a_k z^k$ for some integer $m \ge 0$ and scalars $a_0, \dots, a_m \in \mathbb{F}$ (with $p = 0_{\mathcal{P}(\mathbb{F})}$ represented by $m = 0, a_0 = 0_{\mathbb{F}}$). By the [[Chapter 1 - Invariant Subspaces|Polynomial Evaluation at a Linear Operator]] definition, $p(S) = \sum_{k=0}^m a_k S^k \in \mathcal{L}(V)$. Applying [[Proof of Algebraic Properties of Products of Linear Maps|distributivity and scalar compatibility of operator composition]] together with step 2 yields:
$$
\begin{gather}
p(S) T = \left(\sum_{k=0}^m a_k S^k\right) T = \sum_{k=0}^m a_k (S^k T) = \sum_{k=0}^m a_k (T S^k) = T \left(\sum_{k=0}^m a_k S^k\right) = T p(S). \tag{3}
\end{gather}
$$

---
### Part 2 (Invariance of $\operatorname{null} p(S)$ under $T$)
Because $p(S) \in \mathcal{L}(V)$, $\operatorname{null} p(S)$ is a [[Proof that the Null Space Is a Subspace|subspace]] of $V$. Let $v \in \operatorname{null} p(S)$ be arbitrary, so $p(S)v = 0_V$. Applying step 3 and [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]] to $T$ gives:
$$
\begin{gather}
p(S)(Tv) = \big(p(S)T\big)v = \big(T p(S)\big)v = T\big(p(S)v\big) = T(0_V) = 0_V. \tag{4}
\end{gather}
$$
Step 4 places $Tv \in \operatorname{null} p(S)$ for every $v \in \operatorname{null} p(S)$. Therefore $\operatorname{null} p(S)$ is invariant under $T$.

---
### Part 3 (Invariance of $\operatorname{range} p(S)$ under $T$)
Because $p(S) \in \mathcal{L}(V)$, $\operatorname{range} p(S)$ is a [[Proof that the Range Is a Subspace|subspace]] of $V$. Let $w \in \operatorname{range} p(S)$ be arbitrary, so there exists $v \in V$ with $w = p(S)v$. Applying step 3 yields:
$$
\begin{gather}
Tw = T\big(p(S)v\big) = \big(T p(S)\big)v = \big(p(S)T\big)v = p(S)(Tv) \in \operatorname{range} p(S). \tag{5}
\end{gather}
$$
Step 5 places $Tw \in \operatorname{range} p(S)$ for every $w \in \operatorname{range} p(S)$. Therefore $\operatorname{range} p(S)$ is invariant under $T$.
$$\textbf{Q.E.D.}$$
