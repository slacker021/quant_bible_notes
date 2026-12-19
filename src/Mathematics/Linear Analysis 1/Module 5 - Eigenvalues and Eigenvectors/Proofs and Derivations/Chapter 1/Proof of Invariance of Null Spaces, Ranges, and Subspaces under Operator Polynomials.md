---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$, let $V$ be an arbitrary vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]] on $V$, and let $p \in \mathcal{P}(\mathbb{F})$ be a [[Chapter 1 - Polynomials and Factorization|polynomial]]. Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ (by the [[Proof of Algebraic Properties of Fn|algebraic properties of $\mathbb{F}^n$]]) with $T(x_1, x_2) := (x_1, 2x_2)$, $p(z) := z - 1_{\mathbb{F}}$, $U := \operatorname{span}((1_{\mathbb{F}}, 0_{\mathbb{F}}))$, and $v := (0_{\mathbb{F}}, 1_{\mathbb{F}})$—where $\operatorname{null} p(T) = U$ and $\operatorname{range} p(T) = \operatorname{span}(v)$ are $T$-invariant, $U$ is $p(T)$-invariant, and $p(T)v = p(2)v = v$—supplies an explicit non-degenerate witness satisfying the hypotheses of all three parts simultaneously.

---
### Part 1 (Invariance of $\operatorname{null} p(T)$ and $\operatorname{range} p(T)$ under $T$ and $q(T)$)
By the [[Proof that the Null Space Is a Subspace|subspace property of the null space]] and the [[Proof that the Range Is a Subspace|subspace property of the range]], both $\operatorname{null} p(T)$ and $\operatorname{range} p(T)$ are subspaces of $V$. Let $q \in \mathcal{P}(\mathbb{F})$ be an arbitrary polynomial (note that taking $q(z) := z$ yields $q(T) = T$). By [[Proof of Algebraic Properties of Operator Polynomial Evaluation|commutativity of operator polynomial evaluation]]:
$$
\begin{gather}
p(T) q(T) = q(T) p(T). \tag{1}
\end{gather}
$$
1. **Invariance of $\operatorname{null} p(T)$:** Let $u \in \operatorname{null} p(T)$ be arbitrary, so $p(T)u = 0_V$. Using step 1 and [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]] applied to $q(T) \in \mathcal{L}(V)$:
$$
\begin{gather}
p(T)\big(q(T)u\big) = q(T)\big(p(T)u\big) = q(T)(0_V) = 0_V. \tag{2}
\end{gather}
$$
   Step 2 places $q(T)u \in \operatorname{null} p(T)$. In particular, taking $q(z) = z$ gives $Tu \in \operatorname{null} p(T)$. Thus $\operatorname{null} p(T)$ is invariant under $q(T)$ for every $q \in \mathcal{P}(\mathbb{F})$ (and specifically under $T$).
2. **Invariance of $\operatorname{range} p(T)$:** Let $u \in \operatorname{range} p(T)$ be arbitrary, so there exists $v \in V$ such that $u = p(T)v$. Using step 1:
$$
\begin{gather}
q(T)u = q(T)\big(p(T)v\big) = p(T)\big(q(T)v\big) \in \operatorname{range} p(T), \tag{3}
\end{gather}
$$
   since $q(T)v \in V$. Taking $q(z) = z$ gives $Tu \in \operatorname{range} p(T)$. Thus $\operatorname{range} p(T)$ is invariant under $q(T)$ for every $q \in \mathcal{P}(\mathbb{F})$ (and specifically under $T$).

---
### Part 2 (Invariance of $T$-Invariant Subspaces under $p(T)$)
Let $U$ be a subspace of $V$ invariant under $T$. First prove by induction on $k \ge 0$ that $U$ is invariant under $T^k$:
- *Base Case ($k = 0$):* For every $u \in U$, $T^0 u = I_V u = u \in U$.
- *Inductive Step:* Assume $T^k u \in U$ for every $u \in U$ for a fixed $k \ge 0$. Because $U$ is invariant under $T$, $T(T^k u) \in U$; hence $T^{k+1} u = (T T^k)u = T(T^k u) \in U$ for every $u \in U$.

Now write $p(z) = \sum_{k=0}^m a_k z^k$ ($m \ge 0$, $a_0, \dots, a_m \in \mathbb{F}$). For an arbitrary $u \in U$:
$$
\begin{gather}
p(T)u = \left(\sum_{k=0}^m a_k T^k\right)u = \sum_{k=0}^m a_k (T^k u). \tag{4}
\end{gather}
$$
Because $T^k u \in U$ for each $k \in \{0, \dots, m\}$ and $U$ is a subspace of $V$ (closed under scalar multiplication and finite addition by the [[Proof of the Subspace Criterion|subspace criterion]]), step 4 places $p(T)u \in U$. Thus $U$ is invariant under $p(T)$.

---
### Part 3 (Eigenvalue Transformation $p(T)v = p(\lambda)v$)
Let $v \in V \setminus \{0_V\}$ be an eigenvector of $T$ corresponding to $\lambda \in \mathbb{F}$, so $Tv = \lambda v$. First prove by induction on $k \ge 0$ that $T^k v = \lambda^k v$:
- *Base Case ($k = 0$):* $T^0 v = I_V v = v = 1_{\mathbb{F}} v = \lambda^0 v$.
- *Inductive Step:* Assume $T^k v = \lambda^k v$ for a fixed $k \ge 0$. Using [[Chapter 1 - Vector Space of Linear Maps|homogeneity of $T$]]:
$$
\begin{gather}
T^{k+1} v = T(T^k v) = T(\lambda^k v) = \lambda^k (Tv) = \lambda^k (\lambda v) = \lambda^{k+1} v. \tag{5}
\end{gather}
$$
Writing $p(z) = \sum_{k=0}^m a_k z^k$ and applying step 5 together with the [[Chapter 2 - Axiomatic Vector Spaces and Elementary Properties|vector space distributivity axioms]] in $V$ yields:
$$
\begin{gather}
p(T)v = \sum_{k=0}^m a_k (T^k v) = \sum_{k=0}^m a_k (\lambda^k v) = \left(\sum_{k=0}^m a_k \lambda^k\right) v = p(\lambda) v. \tag{6}
\end{gather}
$$
Because $v \neq 0_V$, step 6 directly certifies that $p(\lambda)$ is an eigenvalue of $p(T)$ with eigenvector $v$, so $p(\lambda) \in \sigma\big(p(T)\big)$. Finally, if $p(T) = 0_{\mathcal{L}(V)}$, then step 6 gives $p(\lambda) v = 0_{\mathcal{L}(V)} v = 0_V$. Because $v \neq 0_V$, [[Proof of Elementary Arithmetic Properties of Vector Spaces|cancellation of nonzero vectors]] forces $p(\lambda) = 0_{\mathbb{F}}$.
$$\textbf{Q.E.D.}$$