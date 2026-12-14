---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ and $W$ be finite-dimensional vector spaces over $\mathbb{F}$ with $n := \dim V \ge 0$ and $m := \dim W \ge 0$, and let $T \in \mathcal{L}(V, W)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear map]]. By the [[Proof of the Fundamental Theorem of Linear Maps|Fundamental Theorem of Linear Maps]], $\operatorname{range} T$ is finite-dimensional and $\dim V = \dim \operatorname{null} T + \dim \operatorname{range} T$. Taking $V = \mathbb{F}^3$ and $W = \mathbb{F}^2$ as [[Proof of Algebraic Properties of Fn|vector spaces over $\mathbb{F}$]] with $T(x_1, x_2, x_3) := (x_1, x_2)$—for which $\dim \operatorname{range} T = 2$, $\dim \operatorname{null} T = 1$, every matrix of $T$ has at least $2$ nonzero entries, and with respect to the standard bases $\mathcal{M}(T) = \begin{pmatrix} 1_{\mathbb{F}} & 0_{\mathbb{F}} & 0_{\mathbb{F}} \\ 0_{\mathbb{F}} & 1_{\mathbb{F}} & 0_{\mathbb{F}} \end{pmatrix}$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
# Proposition 1
Let $v_1, \dots, v_n$ be an arbitrary basis of $V$ and $w_1, \dots, w_m$ be an arbitrary basis of $W$, and let $A := \mathcal{M}(T, (v_1, \dots, v_n), (w_1, \dots, w_m))$ be the [[Chapter 3 - Matrices|matrix of $T$]] with respect to these bases.

- **Boundary Case ($\operatorname{range} T = \{0_W\}$):** When $\operatorname{range} T = \{0_W\}$, $\dim \operatorname{range} T = 0$. Because the count of nonzero entries of $A$ is a nonnegative integer (equal to $0$ when $n = 0$ or $m = 0$, and at least $0$ when $n, m \ge 1$), $A$ has at least $0 = \dim \operatorname{range} T$ nonzero entries.
- **General Case ($\dim \operatorname{range} T \ge 1$):** Because $\operatorname{range} T \neq \{0_W\}$, $V \neq \{0_V\}$ and $W \neq \{0_W\}$, so $n \ge 1$ and $m \ge 1$, and $A \in \mathbb{F}^{m, n}$. Let
$$
\begin{gather}
K := \{k \in \{1, \dots, n\} : A_{\cdot, k} \neq 0_{m, 1}\} \tag{1}
\end{gather}
$$
be the set of indices of nonzero columns of $A$. For every $k \in \{1, \dots, n\} \setminus K$, every entry $A_{j, k}$ ($1 \le j \le m$) equals $0_{\mathbb{F}}$, so the [[Chapter 3 - Matrices|definition of $\mathcal{M}(T)$]] yields $Tv_k = \sum_{j=1}^m 0_{\mathbb{F}} w_j = 0_W$.

Because $v_1, \dots, v_n$ spans $V$, [[Proof of Image Preservation of Linear Independence and Spanning Lists|image preservation of spanning lists]] guarantees that $Tv_1, \dots, Tv_n$ spans $\operatorname{range} T$. Any linear combination $\sum_{k=1}^n c_k (Tv_k)$ reduces to $\sum_{k \in K} c_k (Tv_k)$ because $c_k (Tv_k) = c_k 0_W = 0_W$ for every $k \notin K$. Because $\operatorname{range} T \neq \{0_W\}$, $K$ cannot be empty; listing its elements as $1 \le k_1 < \dots < k_s \le n$ (where $s := |K| \ge 1$) therefore yields:
$$
\begin{gather}
\operatorname{range} T = \operatorname{span}(Tv_1, \dots, Tv_n) = \operatorname{span}(Tv_{k_1}, \dots, Tv_{k_s}) \tag{2}
\end{gather}
$$
Because $\operatorname{range} T$ is spanned by a list of length $s$ in step 2, the facts that [[Proof that Every Spanning List Contains a Basis|every spanning list contains a basis]] and that [[Proof of Invariance of Basis Length|basis length is invariant]] imply:
$$
\begin{gather}
\dim \operatorname{range} T \le s \tag{3}
\end{gather}
$$
By step 1, each column $A_{\cdot, k_i}$ ($1 \le i \le s$) is nonzero in $\mathbb{F}^{m, 1}$ and therefore contains at least one nonzero entry in row $j_i$ for some $j_i \in \{1, \dots, m\}$. Because distinct column indices $k_1, \dots, k_s$ locate pairwise distinct matrix positions $(j_1, k_1), \dots, (j_s, k_s)$, the matrix $A$ contains at least $s$ nonzero entries. Combining this count with step 3 proves that $A$ has at least $\dim \operatorname{range} T$ nonzero entries.

---
# Proposition 2
Set $r := \dim \operatorname{range} T \ge 0$ and $d := \dim \operatorname{null} T \ge 0$. By the [[Proof of the Fundamental Theorem of Linear Maps|Fundamental Theorem of Linear Maps]], $n = d + r$.

- **Boundary Case 1 ($\operatorname{range} T = \{0_W\}$, so $r = 0$):** Choose any basis $v_1, \dots, v_n$ of $V$ and any basis $w_1, \dots, w_m$ of $W$, which exist by [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|existence of bases in finite-dimensional vector spaces]] (taking the empty list $()$ if $n = 0$ or $m = 0$). Then $Tv_k = 0_W$ for every $k \in \{1, \dots, n\}$. When $n, m \ge 1$, $Tv_k = \sum_{j=1}^m 0_{\mathbb{F}} w_j$ and the [[Proof of the Unique Representation Criterion for a Basis|unique representation criterion for a basis]] forces $(\mathcal{M}(T))_{j, k} = 0_{\mathbb{F}}$ for all $j, k$; when $n = 0$ or $m = 0$, $\mathcal{M}(T)$ has no entries. Because $\{k \in \mathbb{Z} : 1 \le k \le r = 0\}$ is empty, all entries of $\mathcal{M}(T)$ equal $0_{\mathbb{F}}$, satisfying the condition.
- **Boundary Case 2 ($\operatorname{null} T = \{0_V\}$ and $r \ge 1$, so $d = 0$ and $n = r \ge 1$):** Let $v_1, \dots, v_r$ be any basis of $V$, which exists with length $r$ by [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|existence of bases]] and [[Proof of Invariance of Basis Length|invariance of basis length]]. By the [[Proof of Null-Space Criterion for Injectivity|null-space criterion for injectivity]], $T$ is injective. By [[Proof of Image Preservation of Linear Independence and Spanning Lists|image preservation of linear independence and spanning lists]], $Tv_1, \dots, Tv_r$ is linearly independent in $W$ and spans $\operatorname{range} T$. [[Proof that Every Linearly Independent List Extends to a Basis|Extending the linearly independent list]] $Tv_1, \dots, Tv_r$ produces a basis $w_1, \dots, w_m$ of $W$ ($m \ge r$) with $w_k := Tv_k$ for $1 \le k \le r$. Then for each $k \in \{1, \dots, r\}$:
$$
\begin{gather}
Tv_k = w_k = 1_{\mathbb{F}} w_k + \sum_{\substack{1 \le j \le m \\ j \neq k}} 0_{\mathbb{F}} w_j \tag{4}
\end{gather}
$$
By the [[Proof of the Unique Representation Criterion for a Basis|unique representation criterion for a basis]] applied to step 4, $(\mathcal{M}(T))_{k, k} = 1_{\mathbb{F}}$ for $1 \le k \le r$ and $(\mathcal{M}(T))_{j, k} = 0_{\mathbb{F}}$ whenever $j \neq k$.
- **General Case ($\operatorname{null} T \neq \{0_V\}$ and $\operatorname{range} T \neq \{0_W\}$, so $d \ge 1$ and $r \ge 1$):** Let $u_1, \dots, u_d$ be a basis of $\operatorname{null} T$, which exists by [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|existence of bases in finite-dimensional vector spaces]]. Because $\operatorname{null} T$ is a subspace of $V$, $u_1, \dots, u_d$ is linearly independent in $V$. [[Proof that Every Linearly Independent List Extends to a Basis|Extending $u_1, \dots, u_d$ to a basis]] of $V$ adjoins vectors $v_1, \dots, v_r$, whose count equals $n - d = r$ by [[Proof of Invariance of Basis Length|invariance of basis length]] and the [[Proof of the Fundamental Theorem of Linear Maps|Fundamental Theorem of Linear Maps]]. Reordering this basis places $v_1, \dots, v_r$ first:
$$
\begin{gather}
v_1, \dots, v_r, u_1, \dots, u_d \tag{5}
\end{gather}
$$
Because linear independence and spanning are invariant under reordering a finite list, step 5 is a basis of $V$.

Next, verify that $Tv_1, \dots, Tv_r$ is linearly independent in $W$. Suppose scalars $c_1, \dots, c_r \in \mathbb{F}$ satisfy $\sum_{k=1}^r c_k (Tv_k) = 0_W$. By additivity and homogeneity of $T$, $T\!\left(\sum_{k=1}^r c_k v_k\right) = 0_W$, so $\sum_{k=1}^r c_k v_k \in \operatorname{null} T = \operatorname{span}(u_1, \dots, u_d)$. Writing $\sum_{k=1}^r c_k v_k = \sum_{i=1}^d a_i u_i$ for scalars $a_1, \dots, a_d \in \mathbb{F}$ gives:
$$
\begin{gather}
\sum_{k=1}^r c_k v_k + \sum_{i=1}^d (-a_i) u_i = 0_V \tag{6}
\end{gather}
$$
Linear independence of the basis in step 5 applied to step 6 forces $c_1 = \cdots = c_r = 0_{\mathbb{F}}$, proving that $Tv_1, \dots, Tv_r$ is linearly independent in $W$. [[Proof that Every Linearly Independent List Extends to a Basis|Extending $Tv_1, \dots, Tv_r$]] to a basis of $W$ produces $w_1, \dots, w_m$ ($m \ge r$) with $w_k := Tv_k$ for $1 \le k \le r$.

With respect to the basis $v_1, \dots, v_r, u_1, \dots, u_d$ of $V$ and $w_1, \dots, w_m$ of $W$:
1. For each $k \in \{1, \dots, r\}$, $Tv_k = w_k = 1_{\mathbb{F}} w_k + \sum_{j \neq k} 0_{\mathbb{F}} w_j$.
2. For each $k \in \{r + 1, \dots, r + d\}$, the $k$-th basis vector of $V$ is $u_{k - r} \in \operatorname{null} T$, so $T(u_{k - r}) = 0_W = \sum_{j=1}^m 0_{\mathbb{F}} w_j$.

By the [[Proof of the Unique Representation Criterion for a Basis|unique representation criterion for a basis]], $(\mathcal{M}(T))_{k, k} = 1_{\mathbb{F}}$ for $1 \le k \le r$ and every other entry of $\mathcal{M}(T)$ equals $0_{\mathbb{F}}$.
$$\textbf{Q.E.D.}$$