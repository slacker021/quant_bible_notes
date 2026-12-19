---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, and let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]] on $V$. Since $\operatorname{range} T$ is a [[Proof that the Range Is a Subspace|subspace]] of $V$, it is [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional|finite-dimensional]], and it is [[Proof of Canonical Invariant Subspaces of a Linear Operator|invariant under]] $T$. Taking $V = \mathbb{F}^3$ over $\mathbb{F}$ with its [[Proof of Algebraic Properties of Fn|standard coordinate structure]] and $T(x_1, x_2, x_3) := (x_1, 2x_2, 0_{\mathbb{F}})$—where $\dim\operatorname{range} T = 2$ and $T$ has $3 = 1 + \dim\operatorname{range} T$ distinct eigenvalues $0_{\mathbb{F}}, 1_{\mathbb{F}}, 2$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Case ($\operatorname{range} T = \{0_V\}$)
If $\operatorname{range} T = \{0_V\}$, then $\dim\operatorname{range} T = 0$ by [[Proof of Uniqueness of Basis Classification|uniqueness of basis classification]] and $T = 0_{\mathcal{L}(V)}$. For any $v \in V \setminus \{0_V\}$, $Tv = 0_V = 0_{\mathbb{F}} v$; hence any eigenvalue $\lambda$ of $T$ satisfies $\lambda v = 0_V$, forcing $\lambda = 0_{\mathbb{F}}$ by the [[Proof of Elementary Arithmetic Properties of Vector Spaces|elementary arithmetic properties of vector spaces]]. Thus $T$ has at most $1 = 1 + 0 = 1 + \dim\operatorname{range} T$ distinct eigenvalue (specifically $1$ eigenvalue if $\dim V \ge 1$, and $0$ eigenvalues if $\dim V = 0$).

---
### General Case ($\dim\operatorname{range} T = r \ge 1$)
Assume $r := \dim\operatorname{range} T \ge 1$. Suppose that $\lambda_1, \dots, \lambda_m \in \mathbb{F} \setminus \{0_{\mathbb{F}}\}$ is any finite list of pairwise distinct *nonzero* eigenvalues of $T$, with corresponding eigenvectors $v_1, \dots, v_m \in V \setminus \{0_V\}$ satisfying $Tv_k = \lambda_k v_k$ for each $k \in \{1, \dots, m\}$. Because $\lambda_k \neq 0_{\mathbb{F}}$, multiplying by $\lambda_k^{-1} \in \mathbb{F}$ yields:
$$
\begin{gather}
v_k = \lambda_k^{-1}(\lambda_k v_k) = \lambda_k^{-1}(T v_k) = T(\lambda_k^{-1} v_k) \in \operatorname{range} T \qquad \text{for every } k \in \{1, \dots, m\}. \tag{1}
\end{gather}
Because [[Proof of Linear Independence of Eigenvectors for Distinct Eigenvalues|eigenvectors for distinct eigenvalues are linearly independent]], the list $v_1, \dots, v_m$ is linearly independent in $V$. Because step 1 places every $v_k$ inside the [[Chapter 3 - Subspaces, Sums, and Direct Sums|subspace]] $\operatorname{range} T$, the list $v_1, \dots, v_m$ is also [[Chapter 1 - Span and Linear Independence|linearly independent]] in the vector space $\operatorname{range} T$. Since $\operatorname{range} T$ is finite-dimensional of dimension $r$, it admits a [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|basis]] of [[Proof of Invariance of Basis Length|length]] $r$, and because [[Proof that Length of Linearly Independent List is at Most Length of Spanning List|every linearly independent list is at most as long as any spanning list]], we obtain:
$$
\begin{gather}
m \le r = \dim\operatorname{range} T. \tag{2}
\end{gather}
Because step 2 holds for every finite list of distinct nonzero eigenvalues, $T$ has at most $\dim\operatorname{range} T$ distinct nonzero eigenvalues in $\mathbb{F}$. Including the scalar $0_{\mathbb{F}}$ (which contributes at most $1$ additional distinct eigenvalue), the total number of distinct eigenvalues of $T$ is at most $1 + \dim\operatorname{range} T$.
$$\textbf{Q.E.D.}$$