---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]], let $V$ be an arbitrary vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|additive identity]] $0_V \in V$, let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]] on $V$, and let $v \in V \setminus \{0_V\}$ be a nonzero vector. Taking [[Proof of Algebraic Properties of Fn|$V = \mathbb{F}^2$]] over $\mathbb{F}$ with $T(x_1, x_2) := (3x_1, x_2)$ and $v := (1_{\mathbb{F}}, 0_{\mathbb{F}}) \neq 0_{\mathbb{F}^2}$—where $Tv = 3v$ and $\operatorname{span}(v) = \{(c, 0_{\mathbb{F}}) : c \in \mathbb{F}\}$ is a one-dimensional $T$-invariant subspace—supplies an explicit non-degenerate witness satisfying the hypotheses of both parts simultaneously.

---
### Part 1 (Invariance of $\operatorname{span}(v)$ Versus Eigenvector Condition)
Because [[Proof that Span is the Smallest Containing Subspace|span is the smallest containing subspace]], $U := \operatorname{span}(v) = \{cv : c \in \mathbb{F}\}$ is a subspace of $V$. Because $v \neq 0_V$, the singleton list $(v)$ is [[Proof of Elementary Characterizations of Linear Independence|linearly independent]] and spans $U$, so $(v)$ is a [[Chapter 2 - Bases|basis]] of $U$ and [[Chapter 3 - Dimension|$\dim U = 1$]].

1. **Forward Direction ($\operatorname{span}(v)$ is $T$-invariant $\implies v$ is an eigenvector of $T$):** Assume that $U = \operatorname{span}(v)$ is invariant under $T$. Because $v = 1_{\mathbb{F}}v \in U$, $T$-invariance of $U$ implies $Tv \in U = \operatorname{span}(v)$. Hence there exists a scalar $\lambda \in \mathbb{F}$ such that:
$$
\begin{gather}
Tv = \lambda v. \tag{1}
\end{gather}
$$
   Because $v \neq 0_V$ by hypothesis, step 1 shows that $\lambda$ is an eigenvalue of $T$ and $v$ is an eigenvector of $T$ corresponding to $\lambda$.
2. **Converse Direction ($v$ is an eigenvector of $T \implies \operatorname{span}(v)$ is $T$-invariant):** Assume that $v$ is an eigenvector of $T$, so there exists $\lambda \in \mathbb{F}$ such that $Tv = \lambda v$. Let $u \in \operatorname{span}(v)$ be arbitrary; then $u = cv$ for some $c \in \mathbb{F}$. By [[Chapter 1 - Vector Space of Linear Maps|homogeneity of $T$]] and [[Chapter 2 - Axiomatic Vector Spaces and Elementary Properties|vector space associativity]]:
$$
\begin{gather}
Tu = T(cv) = c(Tv) = c(\lambda v) = (c\lambda)v \in \operatorname{span}(v). \tag{2}
\end{gather}
$$
   Because $u \in \operatorname{span}(v)$ was arbitrary, step 2 establishes that $\operatorname{span}(v)$ is invariant under $T$.

---
### Part 2 (Existence of an Eigenvalue Versus Existence of a $1$-Dimensional Invariant Subspace)
1. **Forward Direction ($T$ has an eigenvalue $\implies V$ has a $1$-dimensional $T$-invariant subspace):** Assume that $T$ has an eigenvalue $\lambda \in \mathbb{F}$. By definition, there exists $v \in V \setminus \{0_V\}$ such that $Tv = \lambda v$, meaning $v$ is an eigenvector of $T$. By part 1, $\operatorname{span}(v)$ is invariant under $T$; as noted above, because $v \neq 0_V$, $\dim \operatorname{span}(v) = 1$. Thus $V$ contains a one-dimensional $T$-invariant subspace.
2. **Converse Direction ($V$ has a $1$-dimensional $T$-invariant subspace $\implies T$ has an eigenvalue):** Assume that $U$ is a one-dimensional subspace of $V$ invariant under $T$. Because $\dim U = 1$, the [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|existence of a basis in finite-dimensional vector spaces]] and [[Proof of Invariance of Basis Length|invariance of basis length]] guarantee that $U$ possesses a basis $(v)$ of length $1$. In particular, $v \in U$ satisfies $v \neq 0_V$ (since $(v)$ is [[Proof of Elementary Characterizations of Linear Independence|linearly independent]]) and $U = \operatorname{span}(v)$. Because $\operatorname{span}(v) = U$ is invariant under $T$, part 1 ensures that $v$ is an eigenvector of $T$, so there exists $\lambda \in \mathbb{F}$ with $Tv = \lambda v$ and hence $T$ has an eigenvalue in $\mathbb{F}$.
$$\textbf{Q.E.D.}$$