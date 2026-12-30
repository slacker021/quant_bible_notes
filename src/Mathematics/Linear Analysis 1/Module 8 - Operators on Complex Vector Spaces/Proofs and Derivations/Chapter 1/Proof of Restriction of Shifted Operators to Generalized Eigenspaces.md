---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and dimension $n := \dim V \ge 0$ ([[Chapter 3 - Dimension]]), let $T \in \mathcal{L}(V)$ be a linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]), and let $\lambda \in \mathbb{F}$. Setting $2_{\mathbb{F}} := 1_{\mathbb{F}} + 1_{\mathbb{F}} \in \mathbb{F}$ (so $2_{\mathbb{F}} \neq 1_{\mathbb{F}}$), taking $V = \mathbb{F}^2$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $T(x_1, x_2) := (x_1 + x_2, x_2)$ and $\lambda := 1_{\mathbb{F}}$—where $(T - 1_{\mathbb{F}} I_V)^2 = 0_{\mathcal{L}(V)}$, $G(1_{\mathbb{F}}, T) = \mathbb{F}^2$ has dimension $2$, and $(T - 2_{\mathbb{F}} I_V)|_{G(1_{\mathbb{F}}, T)}$ sends $(x_1, x_2) \mapsto (-x_1 + x_2, -x_2)$ and is invertible—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

By Parts 1 and 2 of [[Proof of Invariance, Stabilization, and Maximal-Exponent Characterization of Generalized Eigenspaces]], $G(\lambda, T)$ is a $T$-invariant subspace of $V$. For every scalar $\mu \in \mathbb{F}$, defining $p_\mu(z) := z - \mu \in \mathcal{P}(\mathbb{F})$ yields $p_\mu(T) = T - \mu I_V$, so Part 2 of [[Proof of Invariance of Null Spaces, Ranges, and Subspaces under Operator Polynomials]] implies that $G(\lambda, T)$ is invariant under $T - \mu I_V$. By Part 1 of [[Proof of Canonical Invariant Subspaces of a Linear Operator]], the restriction $(T - \mu I_V)|_{G(\lambda, T)}$ is a well-defined linear operator in $\mathcal{L}\big(G(\lambda, T)\big)$ for every $\mu \in \mathbb{F}$. Moreover, because $G(\lambda, T)$ is a subspace of the finite-dimensional space $V$, it is finite-dimensional ([[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional]]); set $r := \dim G(\lambda, T) \ge 0$.

---
# Part 1
Set $N := (T - \lambda I_V)|_{G(\lambda, T)} \in \mathcal{L}\big(G(\lambda, T)\big)$. Using the zeroth-power convention $S^0 := I$ from [[Proof of Exponent Laws for Linear Operators]], induction on $k \ge 0$ verifies that for every $v \in G(\lambda, T)$:
$$
\begin{gather}
N^k v = (T - \lambda I_V)^k v. \tag{1}
\end{gather}
$$
- *Base Case ($k = 0$):* $N^0 v = I_{G(\lambda, T)} v = v = I_V v = (T - \lambda I_V)^0 v$.
- *Inductive Step:* Assume step 1 holds for a fixed $k \ge 0$ and all $v \in G(\lambda, T)$. Because $N^k \in \mathcal{L}\big(G(\lambda, T)\big)$ maps $G(\lambda, T)$ into $G(\lambda, T)$, the definition of restriction and the inductive hypothesis yield
$$
\begin{gather}
N^{k+1} v = N(N^k v) = (T - \lambda I_V)(N^k v) = (T - \lambda I_V)\big((T - \lambda I_V)^k v\big) = (T - \lambda I_V)^{k+1} v. \tag{2}
\end{gather}
$$
Step 1 and step 2 establish that $(T - \lambda I_V)^k|_{G(\lambda, T)} = N^k \in \mathcal{L}\big(G(\lambda, T)\big)$ for every integer $k \ge 0$.

If $r = 0$, then $G(\lambda, T) = \{0_V\}$ ([[Chapter 3 - Dimension]]). By [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]], $N^1(0_V) = 0_V$, so $N^1 = 0_{\mathcal{L}(G(\lambda, T))}$, and therefore $N$ is nilpotent (with exponent $1$).

Assume now that $r \ge 1$. Applying [[Proof of Stabilization of Null Spaces at Ambient Dimension]] to the operator $N \in \mathcal{L}\big(G(\lambda, T)\big)$ on the $r$-dimensional vector space $G(\lambda, T)$ yields:
$$
\begin{gather}
\operatorname{null} N^m = \operatorname{null} N^r \qquad \text{for every integer } m \ge r. \tag{3}
\end{gather}
$$
Let $v \in G(\lambda, T)$ be arbitrary. By definition of $G(\lambda, T)$, there exists an integer $k \ge 1$ such that $(T - \lambda I_V)^k v = 0_V$, whence step 1 gives $N^k v = 0_V$. Define $m := \max\{k, r\} \ge r$, so $m - k \ge 0$. By Part 1 of [[Proof of Exponent Laws for Linear Operators]] and [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]]:
$$
\begin{gather}
N^m v = N^{m - k}(N^k v) = N^{m - k}(0_V) = 0_V. \tag{4}
\end{gather}
$$
Step 4 places $v \in \operatorname{null} N^m$, and step 3 then forces $v \in \operatorname{null} N^r$, so step 1 yields $(T - \lambda I_V)^r v = N^r v = 0_V$. Because $v \in G(\lambda, T)$ was arbitrary, $(T - \lambda I_V)^r|_{G(\lambda, T)} = N^r = 0_{\mathcal{L}(G(\lambda, T))}$. Since $r = \dim G(\lambda, T) \ge 1$, this simultaneously establishes that $(T - \lambda I_V)|_{G(\lambda, T)}$ is nilpotent and satisfies the exact bound $(T - \lambda I_V)^{\dim G(\lambda, T)}|_{G(\lambda, T)} = 0_{\mathcal{L}(G(\lambda, T))}$.

---
# Part 2
Let $\mu \in \mathbb{F}$ satisfy $\mu \neq \lambda$, and set $S := (T - \mu I_V)|_{G(\lambda, T)} \in \mathcal{L}\big(G(\lambda, T)\big)$. Let $v \in \operatorname{null} S$, so $v \in G(\lambda, T)$ and $(T - \mu I_V)v = 0_V$. Suppose for the sake of contradiction that $v \neq 0_V$.
1. Because $v \in G(\lambda, T) \setminus \{0_V\}$, it follows that $G(\lambda, T) \neq \{0_V\}$, and therefore $\lambda \in \sigma(T)$ by Part 3 of [[Proof of Invariance, Stabilization, and Maximal-Exponent Characterization of Generalized Eigenspaces]].
2. Because $(T - \mu I_V)v = 0_V$ with $v \neq 0_V$, it follows that $Tv = \mu v$, so $\mu \in \sigma(T)$. Moreover, $-v \neq 0_V$ and $(T - \mu I_V)(-v) = -(T - \mu I_V)v = -0_V = 0_V$ (by [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]] and [[Proof of Elementary Arithmetic Properties of Vector Spaces]]), placing $-v \in G(\mu, T) \setminus \{0_V\}$.

Since $\lambda$ and $\mu$ are distinct eigenvalues of $T$ ($\lambda \neq \mu$), Part 1 of [[Proof of Linear Independence of Generalized Eigenvectors for Distinct Eigenvalues]] implies that the list $(v, -v)$ is linearly independent in $V$. However, $1_{\mathbb{F}} v + 1_{\mathbb{F}} (-v) = v + (-v) = 0_V$ with $1_{\mathbb{F}} \neq 0_{\mathbb{F}}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), contradicting the linear independence of $(v, -v)$ ([[Chapter 1 - Span and Linear Independence]]).

Hence $\operatorname{null} S = \{0_V\}$, so $S$ is injective by [[Proof of Null-Space Criterion for Injectivity]]. Because $G(\lambda, T)$ is finite-dimensional, [[Proof of Equivalence of Invertibility Injectivity and Surjectivity on Equidimensional Spaces]] implies that $S = (T - \mu I_V)|_{G(\lambda, T)}$ is invertible in $\mathcal{L}\big(G(\lambda, T)\big)$.
$$\textbf{Q.E.D.}$$
