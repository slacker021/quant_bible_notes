---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and dimension $n := \dim V$ ([[Chapter 3 - Dimension]]), let $T \in \mathcal{L}(V)$ be a linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]), and let $\lambda \in \mathbb{F}$. Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $T(x_1, x_2) := (x_1 + x_2, x_2)$ and $\lambda := 1_{\mathbb{F}}$—where $G(1_{\mathbb{F}}, T) = \mathbb{F}^2$, $(T - 1_{\mathbb{F}} I_V)^2 = 0_{\mathcal{L}(V)}$, and $(T - 2 I_V)|_{G(1_{\mathbb{F}}, T)}$ is invertible—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Part 1: Subspace Structure and $T$-Invariance of $G(\lambda, T)$
By definition, $G(\lambda, T) = \{v \in V : \exists k \in \mathbb{Z}_{\ge 1},\; (T - \lambda I_V)^k v = 0_V\}$. To verify that $G(\lambda, T)$ is a subspace of $V$:
1. Because $(T - \lambda I_V)^1 (0_V) = 0_V$ ([[Proof of Preservation of Zero and Linear Combinations by Linear Maps]]), $0_V \in G(\lambda, T)$.
2. If $u, v \in G(\lambda, T)$, then there exist integers $j, k \ge 1$ such that $(T - \lambda I_V)^j u = 0_V$ and $(T - \lambda I_V)^k v = 0_V$. Setting $m := \max\{j, k\} \ge 1$, linearity of $(T - \lambda I_V)^m$ gives:
   $$
   \begin{gather}
   (T - \lambda I_V)^m (u + v) = (T - \lambda I_V)^{m-j}\big((T - \lambda I_V)^j u\big) + (T - \lambda I_V)^{m-k}\big((T - \lambda I_V)^k v\big) = 0_V + 0_V = 0_V, \tag{1}
   \end{gather}
   $$
   so $u + v \in G(\lambda, T)$.
3. If $c \in \mathbb{F}$ and $v \in G(\lambda, T)$ with $(T - \lambda I_V)^k v = 0_V$ for some $k \ge 1$, then $(T - \lambda I_V)^k (cv) = c(T - \lambda I_V)^k v = c \cdot 0_V = 0_V$ ([[Proof of Elementary Arithmetic Properties of Vector Spaces]]), so $cv \in G(\lambda, T)$.

To verify $T$-invariance, let $v \in G(\lambda, T)$ with $(T - \lambda I_V)^k v = 0_V$ for some $k \ge 1$. Because $T$ commutes with $(T - \lambda I_V)^k$ by [[Proof of Algebraic Properties of Operator Polynomial Evaluation]], [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]] yields:
$$
\begin{gather}
(T - \lambda I_V)^k (Tv) = T\big((T - \lambda I_V)^k v\big) = T(0_V) = 0_V, \tag{2}
\end{gather}
$$
whence $Tv \in G(\lambda, T)$. Because $G(\lambda, T)$ is a subspace invariant under $T$ and $I_V$, [[Chapter 1 - Invariant Subspaces]] ensures that $G(\lambda, T)$ is invariant under $T - \mu I_V$ for every $\mu \in \mathbb{F}$, so the restriction $(T - \mu I_V)|_{G(\lambda, T)}$ is a well-defined operator in $\mathcal{L}(G(\lambda, T))$.

---
### Part 2: Nilpotency of $(T - \lambda I_V)|_{G(\lambda, T)}$
Because $G(\lambda, T)$ is a subspace of the finite-dimensional space $V$, $G(\lambda, T)$ is finite-dimensional ([[Chapter 3 - Dimension]]). If $G(\lambda, T) = \{0_V\}$, then $(T - \lambda I_V)|_{G(\lambda, T)} = 0_{\mathcal{L}(G(\lambda, T))}$, which is nilpotent with exponent $1$.

Assume now that $G(\lambda, T) \neq \{0_V\}$, and let $(v_1, \dots, v_r)$ be a basis of $G(\lambda, T)$ ([[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces]]), where $r := \dim G(\lambda, T) \ge 1$. For each $i \in \{1, \dots, r\}$, since $v_i \in G(\lambda, T)$, there exists an integer $k_i \ge 1$ such that $(T - \lambda I_V)^{k_i} v_i = 0_V$. Define $M := \max\{k_1, \dots, k_r\} \ge 1$. Then for every $i \in \{1, \dots, r\}$:
$$
\begin{gather}
(T - \lambda I_V)^M v_i = (T - \lambda I_V)^{M - k_i}\big((T - \lambda I_V)^{k_i} v_i\big) = (T - \lambda I_V)^{M - k_i}(0_V) = 0_V. \tag{3}
\end{gather}
$$
For an arbitrary $v \in G(\lambda, T)$, write $v = \sum_{i=1}^r c_i v_i$ for scalars $c_1, \dots, c_r \in \mathbb{F}$. By linearity of $(T - \lambda I_V)^M$ and step 3:
$$
\begin{gather}
\big((T - \lambda I_V)|_{G(\lambda, T)}\big)^M v = (T - \lambda I_V)^M \!\left(\sum_{i=1}^r c_i v_i\right) = \sum_{i=1}^r c_i (T - \lambda I_V)^M v_i = 0_V. \tag{4}
\end{gather}
$$
Thus $\big((T - \lambda I_V)|_{G(\lambda, T)}\big)^M = 0_{\mathcal{L}(G(\lambda, T))}$, establishing that $(T - \lambda I_V)|_{G(\lambda, T)}$ is nilpotent.

---
### Part 3: Invertibility of $(T - \mu I_V)|_{G(\lambda, T)}$ for $\mu \neq \lambda$
Let $\mu \in \mathbb{F}$ satisfy $\mu \neq \lambda$, and let $v \in \ker\big((T - \mu I_V)|_{G(\lambda, T)}\big)$, so $v \in G(\lambda, T)$ and $(T - \mu I_V)v = 0_V$. Suppose for the sake of contradiction that $v \neq 0_V$. Then $v \in G(\lambda, T) \setminus \{0_V\}$ and $-v \in G(\mu, T) \setminus \{0_V\}$ (since $(T - \mu I_V)(-v) = -(T - \mu I_V)v = 0_V$). Because $\lambda \neq \mu$, [[Proof of Linear Independence of Generalized Eigenvectors for Distinct Eigenvalues]] implies that the list $(v, -v)$ is linearly independent, contradicting $v + (-v) = 0_V$.

Hence $\ker\big((T - \mu I_V)|_{G(\lambda, T)}\big) = \{0_V\}$, so $(T - \mu I_V)|_{G(\lambda, T)}$ is injective. Because $G(\lambda, T)$ is finite-dimensional, [[Proof of Equivalence of Invertibility Injectivity and Surjectivity on Equidimensional Spaces]] implies that $(T - \mu I_V)|_{G(\lambda, T)}$ is invertible in $\mathcal{L}(G(\lambda, T))$.
$$\textbf{Q.E.D.}$$