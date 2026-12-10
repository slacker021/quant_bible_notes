---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$ and dimension $n := \dim V \ge 1$, and let $U$ be a proper subspace of $V$ ($U \subsetneq V$, so $U$ is [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional|finite-dimensional]]). Set $m := \dim U$ (well-defined by [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|basis existence]] and [[Proof of Invariance of Basis Length|basis length invariance]]). By [[Proof of Monotonicity of Subspace Dimension|monotonicity of subspace dimension]], $0 \le m \le n$; moreover, because $U \neq V$, [[Proof that a Subspace of Full Dimension Equals the Ambient Space|a subspace of full dimension equals the ambient space]], which rules out $m = n$ and forces $0 \le m \le n - 1$ and $r := n - m \ge 1$. Taking $V = \mathbb{F}^3$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn|with $n = 3$]]) and $U = \{(x, 0_{\mathbb{F}}, 0_{\mathbb{F}}) : x \in \mathbb{F}\}$ ($m = 1$) gives $U = H_1 \cap H_2$ for the two $(3 - 1)$-dimensional subspaces $H_1 = \{(x, 0_{\mathbb{F}}, z) : x, z \in \mathbb{F}\}$ and $H_2 = \{(x, y, 0_{\mathbb{F}}) : x, y \in \mathbb{F}\}$, supplying an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Cases ($n - m = 1$ and $m = 0$ with $n \ge 2$)
1. **Boundary Case $n - m = 1$ (with $m = 0, n = 1$ or $m \ge 1, n = m + 1$):**
   - If $m = 0$ and $n = 1$, then $\dim U = 0$ forces $U = \operatorname{span}(()) = \{0_V\}$ (by [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|basis existence]], [[Proof of Invariance of Basis Length|basis length invariance]], and [[Proof that Span is the Smallest Containing Subspace|span minimality]]). Setting $H_1 := U = \{0_V\}$ yields a single subspace of $V$ of dimension $0 = n - 1$ satisfying $U = \bigcap_{k=1}^1 H_k$.
   - If $m \ge 1$ and $n = m + 1$, then $\dim U = m = n - 1$ directly. Setting $H_1 := U$ yields a single $(n - 1)$-dimensional subspace of $V$ satisfying $U = \bigcap_{k=1}^1 H_k$.
2. **Boundary Case $m = 0$ with $n \ge 2$:** Here $\dim U = 0$, so $U = \operatorname{span}(()) = \{0_V\}$ (since [[Proof that Span is the Smallest Containing Subspace|the span is the smallest containing subspace]]), and $r = n - 0 = n \ge 2$. By [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|basis existence]] and [[Proof of Invariance of Basis Length|basis length invariance]], choose a basis $B$ of $V$ of length $n$, written $w_1, \dots, w_n$. For each $k \in \{1, \dots, n\}$, let $B^{(k)}$ denote the list of length $n - 1 \ge 1$ obtained by deleting $w_k$ from $w_1, \dots, w_n$ (namely $w_2, \dots, w_n$ when $k = 1$; $w_1, \dots, w_{k-1}, w_{k+1}, \dots, w_n$ when $1 < k < n$; and $w_1, \dots, w_{n-1}$ when $k = n$), and define $H_k := \operatorname{span}(B^{(k)})$.
   - By [[Proof that Span is the Smallest Containing Subspace|the subspace property of span]], each $H_k$ is a subspace of $V$. Because [[Proof of Elementary Characterizations of Linear Independence|every sublist of a linearly independent list is linearly independent]], the sublist $B^{(k)}$ of $w_1, \dots, w_n$ is linearly independent; since $B^{(k)}$ spans $H_k$, $B^{(k)}$ is a basis of $H_k$ of length $n - 1$, giving $\dim H_k = n - 1$ by [[Proof of Invariance of Basis Length|basis length invariance]].
   - By [[Proof of the Subspace Criterion|the subspace criterion]], $0_V \in H_k$ for all $k \in \{1, \dots, n\}$, so $\{0_V\} \subseteq \bigcap_{k=1}^n H_k$. Conversely, let $v \in \bigcap_{k=1}^n H_k$ be arbitrary. By [[Proof of the Unique Representation Criterion for a Basis|unique representation in a basis]], $v$ admits a unique representation $v = \sum_{j=1}^n b_j w_j$ ($b_j \in \mathbb{F}$). Fix any $k \in \{1, \dots, n\}$. Because $v \in H_k = \operatorname{span}(B^{(k)})$, there exist scalars $c_j \in \mathbb{F}$ ($j \in \{1, \dots, n\} \setminus \{k\}$) such that $v = \sum_{j \neq k} c_j w_j + 0_{\mathbb{F}} w_k$ (using $0_{\mathbb{F}} w_k = 0_V$ from [[Proof of Elementary Arithmetic Properties of Vector Spaces|elementary vector space arithmetic]]). [[Proof of the Unique Representation Criterion for a Basis|Uniqueness of representation]] forces $b_k = 0_{\mathbb{F}}$. Because $k \in \{1, \dots, n\}$ was arbitrary, $b_1 = \cdots = b_n = 0_{\mathbb{F}}$, yielding $v = 0_V$ by [[Proof of Elementary Arithmetic Properties of Vector Spaces|elementary vector space arithmetic]]. Hence $U = \{0_V\} = \bigcap_{k=1}^{n-m} H_k$.

---
### General Case ($m \ge 1$ and $r := n - m \ge 2$)
Assume henceforth that $m \ge 1$ and $r = n - m \ge 2$. By [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|basis existence]] and [[Proof of Invariance of Basis Length|basis length invariance]], $U$ possesses a basis $u_1, \dots, u_m$ of length $m \ge 1$. Because $U$ is a subspace of $V$, its operations and additive identity $0_V$ coincide with those restricted from $V$, so $u_1, \dots, u_m$ is linearly independent in $V$. Extending this list via [[Proof that Every Linearly Independent List Extends to a Basis|basis extension]] yields a basis $B$ of $V$, which by [[Proof of Invariance of Basis Length|basis length invariance]] has length $n = m + r$ and therefore takes the form:
$$
\begin{gather}
u_1, \dots, u_m, w_1, \dots, w_r \tag{1}
\end{gather}
$$
For each $k \in \{1, \dots, r\}$, let $B^{(k)}$ denote the list of length $n - 1$ obtained by deleting $w_k$ from the list in step 1 (retaining $u_1, \dots, u_m$ followed by $w_j$ for $j \in \{1, \dots, r\} \setminus \{k\}$), and define:
$$
\begin{gather}
H_k := \operatorname{span}(B^{(k)}) \tag{2}
\end{gather}
$$

1. **Dimension of Each $H_k$:** By [[Proof that Span is the Smallest Containing Subspace|the subspace property of span]], step 2 defines a subspace $H_k$ of $V$. Because [[Proof of Elementary Characterizations of Linear Independence|every sublist of a linearly independent list is linearly independent]], the sublist $B^{(k)}$ of the basis $B$ in step 1 is linearly independent in $V$ (and hence in $H_k$). Because $B^{(k)}$ spans $H_k$ by step 2, $B^{(k)}$ is a basis of $H_k$ of length $n - 1$, whence [[Proof of Invariance of Basis Length|basis length invariance]] establishes $\dim H_k = n - 1$ for every $k \in \{1, \dots, r\}$.
2. **Forward Inclusion ($U \subseteq \bigcap_{k=1}^r H_k$):** Fix any $k \in \{1, \dots, r\}$. Every basis vector $u_1, \dots, u_m$ of $U$ appears in $B^{(k)}$, and therefore belongs to $H_k = \operatorname{span}(B^{(k)})$ by [[Proof that Span is the Smallest Containing Subspace|the containing property of span]]. Because $H_k$ is a subspace of $V$ containing $u_1, \dots, u_m$, [[Proof that Span is the Smallest Containing Subspace|span minimality]] yields $U = \operatorname{span}(u_1, \dots, u_m) \subseteq H_k$. Because $k \in \{1, \dots, r\}$ was arbitrary, $U \subseteq \bigcap_{k=1}^r H_k$.
3. **Reverse Inclusion ($\bigcap_{k=1}^r H_k \subseteq U$):** Let $v \in \bigcap_{k=1}^r H_k$ be arbitrary. Because the list $B$ in step 1 is a basis of $V$, [[Proof of the Unique Representation Criterion for a Basis|unique representation in a basis]] provides unique scalars $a_1, \dots, a_m, b_1, \dots, b_r \in \mathbb{F}$ such that:
$$
\begin{gather}
v = \sum_{i=1}^m a_i u_i + \sum_{j=1}^r b_j w_j \tag{3}
\end{gather}
$$
Fix an arbitrary index $k \in \{1, \dots, r\}$. Because $v \in H_k = \operatorname{span}(B^{(k)})$, there exist scalars $c_1, \dots, c_m \in \mathbb{F}$ and $d_j \in \mathbb{F}$ ($j \in \{1, \dots, r\} \setminus \{k\}$) such that:
$$
\begin{gather}
v = \sum_{i=1}^m c_i u_i + \sum_{\substack{1 \le j \le r \\ j \neq k}} d_j w_j + 0_{\mathbb{F}} w_k \tag{4}
\end{gather}
$$
(where [[Proof of Elementary Arithmetic Properties of Vector Spaces|elementary vector space arithmetic]] ensures $0_{\mathbb{F}} w_k = 0_V$). Comparing step 3 and step 4 via [[Proof of the Unique Representation Criterion for a Basis|uniqueness of basis representation]] forces $b_k = 0_{\mathbb{F}}$. Because $k \in \{1, \dots, r\}$ was arbitrary, $b_1 = \cdots = b_r = 0_{\mathbb{F}}$. Applying [[Proof of Elementary Arithmetic Properties of Vector Spaces|elementary vector space arithmetic]] reduces step 3 to:
$$
\begin{gather}
v = a_1 u_1 + \cdots + a_m u_m \in \operatorname{span}(u_1, \dots, u_m) = U \tag{5}
\end{gather}
$$
Because $v \in \bigcap_{k=1}^r H_k$ was arbitrary, step 5 gives $\bigcap_{k=1}^r H_k \subseteq U$.

Combining items 2 and 3 establishes $U = \bigcap_{k=1}^{n-m} H_k$, representing $U$ as the intersection of $n - m$ subspaces of $V$ each of dimension $n - 1$.
$$\textbf{Q.E.D.}$$