---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $m \in \mathbb{N}$ be a positive integer, and let $V_1, \dots, V_m$ be vector spaces over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identities]] $0_{V_1} \in V_1, \dots, 0_{V_m} \in V_m$. Let $V_1 \times \cdots \times V_m$ be the [[Chapter 5 - Products and Quotients of Vector Spaces|product]] [[Proof of Vector Space Structure of the Product of Vector Spaces|vector space]] over $\mathbb{F}$, whose additive identity is $0_{V_1 \times \cdots \times V_m} = (0_{V_1}, \dots, 0_{V_m})$. Taking $m = 2$, $V_1 = \mathbb{F}^2$, and $V_2 = \mathbb{F}$ as [[Proof of Algebraic Properties of Fn|vector spaces]] over $\mathbb{F}$—where $\dim V_1 = 2$, $\dim V_2 = 1$, and $V_1 \times V_2$ has basis $((1_{\mathbb{F}}, 0_{\mathbb{F}}), 0_{\mathbb{F}}), ((0_{\mathbb{F}}, 1_{\mathbb{F}}), 0_{\mathbb{F}}), ((0_{\mathbb{F}}, 0_{\mathbb{F}}), 1_{\mathbb{F}})$ of length $3 = 2 + 1$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
# Proposition 1

### Canonical Projections and Embeddings
For each index $k \in \{1, \dots, m\}$, define the $k$-th coordinate projection $\pi_k : V_1 \times \cdots \times V_m \to V_k$ and the $k$-th canonical embedding $\iota_k : V_k \to V_1 \times \cdots \times V_m$ by:
$$
\begin{gather}
\pi_k(v_1, \dots, v_m) := v_k, \qquad \iota_k(w) := (0_{V_1}, \dots, 0_{V_{k-1}}, w, 0_{V_{k+1}}, \dots, 0_{V_m}) \tag{1}
\end{gather}
$$
where $\iota_k(w)$ has $w$ in slot $k$ and $0_{V_r}$ in every slot $r \in \{1, \dots, m\} \setminus \{k\}$ (when $m = 1$, $\pi_1(v_1) := v_1$ and $\iota_1(w) := (w)$). For all $u = (u_1, \dots, u_m), v = (v_1, \dots, v_m) \in V_1 \times \cdots \times V_m$, $w, w' \in V_k$, and $\lambda \in \mathbb{F}$:
$$
\begin{gather}
\pi_k(u + v) = u_k + v_k = \pi_k(u) + \pi_k(v), \qquad \pi_k(\lambda v) = \lambda v_k = \lambda \pi_k(v) \tag{2}
\end{gather}
$$
and, using the additive identity axiom $0_{V_r} + 0_{V_r} = 0_{V_r}$ and the [[Proof of Elementary Arithmetic Properties of Vector Spaces|elementary arithmetic property]] $\lambda 0_{V_r} = 0_{V_r}$ for every $r \neq k$:
$$
\begin{gather}
\iota_k(w + w') = \iota_k(w) + \iota_k(w'), \qquad \iota_k(\lambda w) = \lambda \iota_k(w) \tag{3}
\end{gather}
$$
Step 2 and step 3 confirm that $\pi_k \in \mathcal{L}(V_1 \times \cdots \times V_m, V_k)$ and $\iota_k \in \mathcal{L}(V_k, V_1 \times \cdots \times V_m)$ are [[Chapter 1 - Vector Space of Linear Maps|linear maps]]. Moreover, for every $w \in V_k$, $\pi_k(\iota_k(w)) = w$, so the [[Chapter 2 - Null Spaces and Ranges|range]] satisfies $\operatorname{range} \pi_k = V_k$ and $\pi_k$ is surjective. Also, every $v = (v_1, \dots, v_m) \in V_1 \times \cdots \times V_m$ decomposes via componentwise addition and the additive identity axiom in each $V_k$ as:
$$
\begin{gather}
(v_1, \dots, v_m) = \sum_{k=1}^m \iota_k(v_k) \tag{4}
\end{gather}
$$

### Forward Direction ($V_1 \times \cdots \times V_m$ Finite-Dimensional $\implies$ Each $V_k$ Finite-Dimensional)
Assume that $V_1 \times \cdots \times V_m$ is finite-dimensional, and fix an arbitrary index $k \in \{1, \dots, m\}$. Because the domain $V_1 \times \cdots \times V_m$ of $\pi_k \in \mathcal{L}(V_1 \times \cdots \times V_m, V_k)$ is finite-dimensional, the [[Proof of the Fundamental Theorem of Linear Maps|Fundamental Theorem of Linear Maps]] guarantees that $\operatorname{range} \pi_k$ is finite-dimensional. Because $\pi_k$ is surjective, $V_k = \operatorname{range} \pi_k$ is finite-dimensional. Because $k \in \{1, \dots, m\}$ was arbitrary, $V_k$ is finite-dimensional for every $k \in \{1, \dots, m\}$.

### Converse Direction (Each $V_k$ Finite-Dimensional $\implies V_1 \times \cdots \times V_m$ Finite-Dimensional)
Assume conversely that $V_k$ is finite-dimensional for every $k \in \{1, \dots, m\}$. For each $k$, there exists a finite list $S_k$ (possibly the empty list $()$ if $V_k = \{0_{V_k}\}$) that spans $V_k$. If $V_k = \{0_{V_k}\}$ for every $k \in \{1, \dots, m\}$, then $V_1 \times \cdots \times V_m = \{0_{V_1 \times \cdots \times V_m}\}$, which is spanned by the empty list $()$ and is therefore finite-dimensional. Otherwise, form the finite concatenated list $S$ in $V_1 \times \cdots \times V_m$ consisting of $\iota_k(s)$ as $k$ runs from $1$ to $m$ and $s$ runs through $S_k$. For any $v = (v_1, \dots, v_m) \in V_1 \times \cdots \times V_m$, each $v_k$ is a linear combination of elements of $S_k$ (with $0_{V_k}$ as the empty linear combination when $S_k = ()$). By step 4 and [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of linear combinations]] applied to each $\iota_k$, $v = \sum_{k=1}^m \iota_k(v_k)$ is a linear combination of the finite list $S$. Because $S$ spans $V_1 \times \cdots \times V_m$, the product space $V_1 \times \cdots \times V_m$ is finite-dimensional.

---
# Proposition 2

Assume that $V_1, \dots, V_m$ are finite-dimensional vector spaces over $\mathbb{F}$. By Proposition 1, $V_1 \times \cdots \times V_m$ is finite-dimensional. By the [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|existence of a basis]] and [[Proof of Invariance of Basis Length|invariance of basis length]], every $V_k$ ($1 \le k \le m$) has a well-defined nonnegative integer dimension $d_k := \dim V_k \ge 0$, and $V_1 \times \cdots \times V_m$ has a well-defined nonnegative integer dimension $\dim(V_1 \times \cdots \times V_m) \ge 0$.

### Boundary Case ($\dim V_k = 0$ for All $k \in \{1, \dots, m\}$)
Suppose first that $d_k = 0$ for every $k \in \{1, \dots, m\}$. Then for each $k$, a basis of $V_k$ has length $0$ and is therefore the empty list $()$, whose span is $\{0_{V_k}\}$ by the empty-sum convention; hence $V_k = \{0_{V_k}\}$. Consequently, $V_1 \times \cdots \times V_m = \{(0_{V_1}, \dots, 0_{V_m})\} = \{0_{V_1 \times \cdots \times V_m}\}$, which has basis $()$ of length $0$. By [[Proof of Invariance of Basis Length|invariance of basis length]]:
$$
\begin{gather}
\dim(V_1 \times \cdots \times V_m) = 0 = \sum_{k=1}^m 0 = \sum_{k=1}^m \dim V_k \tag{5}
\end{gather}
$$
Step 5 establishes the dimension formula in the all-zero boundary case.

### General Case ($d_k \ge 1$ for at Least One $k \in \{1, \dots, m\}$)
Assume henceforth that at least one factor satisfies $d_k \ge 1$, and set $K := \{k \in \{1, \dots, m\} : d_k \ge 1\} \neq \emptyset$. For each $k \in \{1, \dots, m\} \setminus K$, one has $d_k = 0$ and hence $V_k = \{0_{V_k}\}$ as above. For each $k \in K$, the [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|existence of a basis]] and [[Proof of Invariance of Basis Length|invariance of basis length]] provide a basis $e_{k, 1}, \dots, e_{k, d_k}$ of $V_k$. Using the canonical embeddings $\iota_k$ from step 1, define for each $k \in K$ and each $j \in \{1, \dots, d_k\}$ the vector:
$$
\begin{gather}
\tilde{e}_{k, j} := \iota_k(e_{k, j}) \in V_1 \times \cdots \times V_m \tag{6}
\end{gather}
$$
Let $B$ denote the finite list of all vectors $\tilde{e}_{k, j}$ of step 6 as $k$ ranges over $K$ in increasing order and $j$ ranges from $1$ to $d_k$. Because each $k \notin K$ has $d_k = 0$, the length of $B$ equals $\sum_{k \in K} d_k = \sum_{k=1}^m d_k = \sum_{k=1}^m \dim V_k$.

1. **Spanning Property of $B$:** Let $v = (v_1, \dots, v_m) \in V_1 \times \cdots \times V_m$ be arbitrary. For every $k \notin K$, $V_k = \{0_{V_k}\}$ forces $v_k = 0_{V_k}$, so [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]] gives $\iota_k(v_k) = \iota_k(0_{V_k}) = 0_{V_1 \times \cdots \times V_m}$. For every $k \in K$, because $e_{k, 1}, \dots, e_{k, d_k}$ spans $V_k$, there exist scalars $c_{k, 1}, \dots, c_{k, d_k} \in \mathbb{F}$ such that $v_k = \sum_{j=1}^{d_k} c_{k, j} e_{k, j}$. Substituting into step 4 and applying [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of linear combinations]] to each $\iota_k$ yields:
$$
\begin{gather}
v = \sum_{k=1}^m \iota_k(v_k) = \sum_{k \in K} \iota_k\!\left(\sum_{j=1}^{d_k} c_{k, j} e_{k, j}\right) = \sum_{k \in K} \sum_{j=1}^{d_k} c_{k, j} \tilde{e}_{k, j} \tag{7}
\end{gather}
$$
   Step 7 shows that $B$ spans $V_1 \times \cdots \times V_m$.
2. **Linear Independence of $B$:** Suppose scalars $c_{k, j} \in \mathbb{F}$ ($k \in K$, $1 \le j \le d_k$) satisfy:
$$
\begin{gather}
\sum_{k \in K} \sum_{j=1}^{d_k} c_{k, j} \tilde{e}_{k, j} = 0_{V_1 \times \cdots \times V_m} = (0_{V_1}, \dots, 0_{V_m}) \tag{8}
\end{gather}
$$
   Fix an arbitrary $r \in K$, and apply the linear projection $\pi_r$ from step 1 to step 8. By [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero and linear combinations]], $\pi_r(\tilde{e}_{r, j}) = \pi_r(\iota_r(e_{r, j})) = e_{r, j}$ for $1 \le j \le d_r$, whereas $\pi_r(\tilde{e}_{k, j}) = 0_{V_r}$ for $k \in K \setminus \{r\}$ (as the $r$-th slot of $\iota_k(e_{k, j})$ is $0_{V_r}$). Applying [[Proof of Elementary Arithmetic Properties of Vector Spaces|elementary arithmetic properties]] ($c_{k, j} 0_{V_r} = 0_{V_r}$) to those terms gives:
$$
\begin{gather}
\sum_{j=1}^{d_r} c_{r, j} e_{r, j} = \pi_r\!\left(\sum_{k \in K} \sum_{j=1}^{d_k} c_{k, j} \tilde{e}_{k, j}\right) = \pi_r(0_{V_1 \times \cdots \times V_m}) = 0_{V_r} \tag{9}
\end{gather}
$$
   Because $e_{r, 1}, \dots, e_{r, d_r}$ is a basis of $V_r$ and is therefore linearly independent in $V_r$, step 9 forces $c_{r, j} = 0_{\mathbb{F}}$ for all $j \in \{1, \dots, d_r\}$. Because $r \in K$ was arbitrary, $c_{k, j} = 0_{\mathbb{F}}$ for all $k \in K$ and $1 \le j \le d_k$. Thus $B$ is linearly independent.

Hence $B$ is a basis of $V_1 \times \cdots \times V_m$ of length $\sum_{k=1}^m \dim V_k$. By [[Proof of Invariance of Basis Length|invariance of basis length]]:
$$
\begin{gather}
\dim(V_1 \times \cdots \times V_m) = \sum_{k=1}^m \dim V_k \tag{10}
\end{gather}
$$
Step 10 completes the proof.
$$\textbf{Q.E.D.}$$
