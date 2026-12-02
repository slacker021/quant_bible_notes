---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be a finite-dimensional vector space over $\mathbb{F}$ of dimension $n := \dim V \ge 0$ ([[Chapter 3 - Dimension]]) with unique additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), let $T \in \mathcal{L}(V)$ be a linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]), and let $\lambda \in \mathbb{F}$ be a scalar. Recall that the generalized eigenspace of $T$ corresponding to $\lambda$ is defined by
$$
\begin{gather}
G(\lambda, T) := \{v \in V : \exists k \in \mathbb{Z}_{\ge 1} \text{ such that } (T - \lambda I_V)^k v = 0_V\} = \bigcup_{k=1}^{\infty} \operatorname{null}(T - \lambda I_V)^k. \tag{1}
\end{gather}
$$
Taking $V = \mathbb{F}^2$ ($n = 2$) over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $T(x_1, x_2) := (\lambda x_1 + x_2, \lambda x_2)$—where $E(\lambda, T) = \operatorname{span}((1_{\mathbb{F}}, 0_{\mathbb{F}})) \subsetneq G(\lambda, T) = \operatorname{null}(T - \lambda I_V)^2 = \mathbb{F}^2$—supplies an explicit non-degenerate witness satisfying the hypotheses of all three parts simultaneously.

---
### Part 1 (Stabilization and Subspace Structure)
First consider the boundary case $n = 0$, so $V = \{0_V\}$ ([[Chapter 3 - Dimension]]). Because $(T - \lambda I_V)^k 0_V = 0_V$ for every $k \ge 1$ (Proposition 1 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]]) and $(T - \lambda I_V)^0 = I_V$ ([[Proof of Exponent Laws for Linear Operators]]), every term in step 1 equals $\{0_V\}$, whence $G(\lambda, T) = \{0_V\} = \operatorname{null}(T - \lambda I_V)^0$, which is a subspace of $V$.

Assume henceforth that $n \ge 1$. Because $S := T - \lambda I_V \in \mathcal{L}(V)$ ([[Chapter 1 - Vector Space of Linear Maps]]), [[Proof of Increasing Chain of Null Spaces of Operator Powers]] applied to $S$ yields
$$
\begin{gather}
\operatorname{null}(T - \lambda I_V)^1 \subseteq \operatorname{null}(T - \lambda I_V)^2 \subseteq \dots \subseteq \operatorname{null}(T - \lambda I_V)^n \subseteq \operatorname{null}(T - \lambda I_V)^{n+1} \subseteq \dots \tag{2}
\end{gather}
$$
Moreover, [[Proof of Stabilization of Null Spaces at Ambient Dimension]] applied to $S \in \mathcal{L}(V)$ gives $\operatorname{null}(T - \lambda I_V)^k = \operatorname{null}(T - \lambda I_V)^n$ for every integer $k \ge n$. Combining this stabilization with the nested inclusions of step 2 shows that $\operatorname{null}(T - \lambda I_V)^k \subseteq \operatorname{null}(T - \lambda I_V)^n$ for every integer $k \ge 1$, while $n \ge 1$ ensures that $\operatorname{null}(T - \lambda I_V)^n$ is itself one of the sets in the union of step 1. Therefore,
$$
\begin{gather}
G(\lambda, T) = \bigcup_{k=1}^{\infty} \operatorname{null}(T - \lambda I_V)^k = \operatorname{null}(T - \lambda I_V)^n. \tag{3}
\end{gather}
$$
By [[Proof that the Null Space Is a Subspace]] applied to $(T - \lambda I_V)^n \in \mathcal{L}(V)$, step 3 establishes that $G(\lambda, T)$ is a subspace of $V$.

---
### Part 2 (Invariance under $T$ and Operator Polynomials)
Define the polynomial $p \in \mathcal{P}(\mathbb{F})$ ([[Chapter 1 - Polynomials and Factorization]]) by $p(z) := (z - \lambda)^n$. By definition of operator polynomial evaluation ([[Proof of Algebraic Properties of Operator Polynomial Evaluation]]), $p(T) = (T - \lambda I_V)^n$. By step 3 of Part 1 (and the $n = 0$ case, where $p(T) = I_V$ and $\operatorname{null} I_V = \{0_V\} = G(\lambda, T)$),
$$
\begin{gather}
G(\lambda, T) = \operatorname{null} p(T). \tag{4}
\end{gather}
$$
Applying Part 1 of [[Proof of Invariance of Null Spaces, Ranges, and Subspaces under Operator Polynomials]] to $p \in \mathcal{P}(\mathbb{F})$ shows that $\operatorname{null} p(T)$ is invariant under $q(T)$ for every $q \in \mathcal{P}(\mathbb{F})$, and in particular under $T$ (taking $q(z) := z$). By step 4, $G(\lambda, T)$ is invariant under $T$ and under $q(T)$ for every $q \in \mathcal{P}(\mathbb{F})$.

---
### Part 3 (Maximal-Exponent Characterization and Eigenvalue Equivalence)
By step 3 of Part 1 (together with the $n = 0$ case), $v \in G(\lambda, T)$ if and only if $(T - \lambda I_V)^n v = 0_V$. Because $G(\lambda, T)$ is $T$-invariant (Part 2) and $I_V$-invariant, it is $(T - \lambda I_V)$-invariant, so $(T - \lambda I_V)|_{G(\lambda, T)} \in \mathcal{L}(G(\lambda, T))$ (Part 1 of [[Proof of Canonical Invariant Subspaces of a Linear Operator]]). For every $v \in G(\lambda, T)$,
$$
\begin{gather}
\big((T - \lambda I_V)|_{G(\lambda, T)}\big)^n v = (T - \lambda I_V)^n v = 0_V, \tag{5}
\end{gather}
$$
so $\big((T - \lambda I_V)|_{G(\lambda, T)}\big)^n = 0_{\mathcal{L}(G(\lambda, T))}$; that is, $n = \dim V$ is a uniform maximal annihilating exponent for $(T - \lambda I_V)$ on $G(\lambda, T)$ (and $(T - \lambda I_V)|_{G(\lambda, T)}$ is nilpotent).

Furthermore, taking $k = 1$ in step 1 yields $E(\lambda, T) = \operatorname{null}(T - \lambda I_V) \subseteq G(\lambda, T)$. Consequently, if $\lambda$ is an eigenvalue of $T$, then $E(\lambda, T) \neq \{0_V\}$ ([[Proof of Equivalent Conditions for Eigenvalues on Finite-Dimensional Spaces]]), whence $G(\lambda, T) \neq \{0_V\}$. Conversely, suppose $G(\lambda, T) \neq \{0_V\}$ (which forces $n \ge 1$), and choose $v \in G(\lambda, T) \setminus \{0_V\}$. By step 1, the set $\{k \in \mathbb{Z}_{\ge 1} : (T - \lambda I_V)^k v = 0_V\}$ is nonempty, so by the Well-Ordering Principle it possesses a least element $m \ge 1$. Define $u := (T - \lambda I_V)^{m-1} v$ (where $(T - \lambda I_V)^0 = I_V$). By minimality of $m$, $u \neq 0_V$ (if $m = 1$, $u = I_V v = v \neq 0_V$; if $m > 1$, $m - 1 \ge 1$ is strictly smaller than $m$, so $(T - \lambda I_V)^{m-1} v \neq 0_V$). Yet
$$
\begin{gather}
(T - \lambda I_V)u = (T - \lambda I_V)\big((T - \lambda I_V)^{m-1} v\big) = (T - \lambda I_V)^m v = 0_V, \tag{6}
\end{gather}
$$
so $u \in E(\lambda, T) \setminus \{0_V\}$, proving that $\lambda$ is an eigenvalue of $T$.
$$\textbf{Q.E.D.}$$