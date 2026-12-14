---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, and let $V$ be a vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$. Taking the [[Proof of Algebraic Properties of Fn|vector space]] $V = \mathbb{F}^3$ over $\mathbb{F}$ with $U = \{(x, y, 0_{\mathbb{F}}) : x, y \in \mathbb{F}\}$ and $W = \{(0_{\mathbb{F}}, 0_{\mathbb{F}}, z) : z \in \mathbb{F}\}$ for Proposition 1, and $m = 3$ with $V_1 = \{(x, 0_{\mathbb{F}}, 0_{\mathbb{F}}) : x \in \mathbb{F}\}$, $V_2 = \{(0_{\mathbb{F}}, y, 0_{\mathbb{F}}) : y \in \mathbb{F}\}$, and $V_3 = \{(0_{\mathbb{F}}, 0_{\mathbb{F}}, z) : z \in \mathbb{F}\}$ for Proposition 2 (having bases $(1_{\mathbb{F}}, 0_{\mathbb{F}}, 0_{\mathbb{F}})$, $(0_{\mathbb{F}}, 1_{\mathbb{F}}, 0_{\mathbb{F}})$, and $(0_{\mathbb{F}}, 0_{\mathbb{F}}, 1_{\mathbb{F}})$), supplies an explicit non-degenerate witness satisfying the hypotheses of both propositions simultaneously.

---
# Proposition 1
Let $U$ and $W$ be subspaces of $V$ satisfying $V = U \oplus W$, let $u_1, \dots, u_m$ ($m \ge 0$) be a basis of $U$, and let $w_1, \dots, w_n$ ($n \ge 0$) be a basis of $W$. Let $B$ denote the concatenated list $u_1, \dots, u_m, w_1, \dots, w_n$ of length $m + n$.

First handle the boundary cases where $U = \{0_V\}$ or $W = \{0_V\}$:
- If $U = \{0_V\}$, then $m = 0$ (any basis of $\{0_V\}$ must be the empty list $()$, because if $m \ge 1$, then $u_1 = 0_V$ would contradict [[Proof of Elementary Characterizations of Linear Independence|elementary characterizations of linear independence]]). Hence $B$ reduces to $w_1, \dots, w_n$. Meanwhile, [[Proof of Algebraic Properties of Subspace Addition|algebraic properties of subspace addition]] yield $V = U + W = \{0_V\} + W = W$, so $B = w_1, \dots, w_n$ is already a basis of $V$.
- Symmetrically, if $W = \{0_V\}$, then $n = 0$, $B$ reduces to $u_1, \dots, u_m$, and [[Proof of Algebraic Properties of Subspace Addition|algebraic properties of subspace addition]] give $V = U + \{0_V\} = U$, so $B = u_1, \dots, u_m$ is already a basis of $V$.

Assume henceforth that $U \neq \{0_V\}$ and $W \neq \{0_V\}$, which forces $m \ge 1$ and $n \ge 1$ (because $\operatorname{span}(()) = \{0_V\}$, as [[Proof that Span is the Smallest Containing Subspace|span is the smallest containing subspace]]).

1. **Spanning Property:** Because $u_1, \dots, u_m \in U \subseteq V$ and $w_1, \dots, w_n \in W \subseteq V$, since [[Proof that Span is the Smallest Containing Subspace|span is the smallest containing subspace]], $\operatorname{span}(B) \subseteq V$. Conversely, let $v \in V = U \oplus W$ be arbitrary, and write $v = u + w$ with $u \in U = \operatorname{span}(u_1, \dots, u_m)$ and $w \in W = \operatorname{span}(w_1, \dots, w_n)$. Expanding $u = a_1 u_1 + \cdots + a_m u_m$ and $w = b_1 w_1 + \cdots + b_n w_n$ for scalars $a_1, \dots, a_m, b_1, \dots, b_n \in \mathbb{F}$ and applying associativity of addition in $V$ yields:
$$
\begin{gather}
v = a_1 u_1 + \cdots + a_m u_m + b_1 w_1 + \cdots + b_n w_n \in \operatorname{span}(B) \tag{1}
\end{gather}
$$
Step 1 proves $V \subseteq \operatorname{span}(B)$, whence $\operatorname{span}(B) = V$.
2. **Linear Independence:** Suppose scalars $a_1, \dots, a_m, b_1, \dots, b_n \in \mathbb{F}$ satisfy:
$$
\begin{gather}
a_1 u_1 + \cdots + a_m u_m + b_1 w_1 + \cdots + b_n w_n = 0_V \tag{2}
\end{gather}
$$
Define $u := a_1 u_1 + \cdots + a_m u_m \in \operatorname{span}(u_1, \dots, u_m) = U$ and $w := b_1 w_1 + \cdots + b_n w_n \in \operatorname{span}(w_1, \dots, w_n) = W$. By associativity of addition in $V$, step 2 reads $u + w = 0_V$. Adding the additive inverse $-w = (-1_{\mathbb{F}})w$ by [[Proof of Elementary Arithmetic Properties of Vector Spaces|elementary arithmetic properties of vector spaces]] gives $u = -w$. Because $W$ is a subspace of $V$ containing $w$, the [[Proof of the Subspace Criterion|subspace criterion]] gives $-w \in W$, placing $u \in U \cap W$. Since $U + W$ is a direct sum, the [[Proof of Intersection Criterion for Direct Sums of Two Subspaces|intersection criterion for direct sums of two subspaces]] yields $U \cap W = \{0_V\}$, forcing $u = 0_V$ and consequently $w = 0_V + w = u + w = 0_V$. Thus:
$$
\begin{gather}
a_1 u_1 + \cdots + a_m u_m = 0_V \quad \text{and} \quad b_1 w_1 + \cdots + b_n w_n = 0_V \tag{3}
\end{gather}
$$
Because $u_1, \dots, u_m$ is linearly independent in $U$ (and hence in $V$) and $w_1, \dots, w_n$ is linearly independent in $W$ (and hence in $V$), step 3 forces $a_1 = \cdots = a_m = 0_{\mathbb{F}}$ and $b_1 = \cdots = b_n = 0_{\mathbb{F}}$. Therefore $B$ is linearly independent.

Combining spanning and linear independence proves that $u_1, \dots, u_m, w_1, \dots, w_n$ is a basis of $V$.

---
# Proposition 2
Let $m \in \mathbb{N}$ be a positive integer ($m \ge 1$), let $V_1, \dots, V_m$ be subspaces of $V$ satisfying $V = V_1 \oplus \cdots \oplus V_m$, and for each $j \in \{1, \dots, m\}$, let $B_j$ be a basis of $V_j$ of length $n_j \ge 0$ (where $B_j = v_{j,1}, \dots, v_{j,n_j}$ if $n_j \ge 1$, and $B_j = ()$ if $n_j = 0$). Let $B$ denote the concatenated list formed by placing $B_1, \dots, B_m$ consecutively in order, of total length $N := n_1 + \cdots + n_m \ge 0$.

First consider the boundary case $N = 0$, so that $n_1 = \cdots = n_m = 0$ and $B_j = ()$ for every $j \in \{1, \dots, m\}$. Since [[Proof that Span is the Smallest Containing Subspace|span is the smallest containing subspace]], $V_j = \operatorname{span}(()) = \{0_V\}$ for each $j \in \{1, \dots, m\}$. Defining $E_0 \subseteq \mathbb{N}$ by $r \in E_0$ if and only if either $r > m$, or $r \le m$ and $V_1 + \cdots + V_r = \{0_V\}$ gives $1 \in E_0$ directly and $r \in E_0 \implies r + 1 \in E_0$ via [[Proof of Algebraic Properties of Subspace Addition|algebraic properties of subspace addition]] ($\{0_V\} + \{0_V\} = \{0_V\}$); by [[Proof that Induction Works|mathematical induction]], $V = V_1 + \cdots + V_m = \{0_V\}$. Meanwhile $B = ()$ is linearly independent by definition and satisfies $\operatorname{span}(()) = \{0_V\} = V$ since [[Proof that Span is the Smallest Containing Subspace|span is the smallest containing subspace]], so $B$ is a basis of $V$.

Assume henceforth that $N \ge 1$, and define the non-empty index set $J := \{j \in \{1, \dots, m\} : n_j \ge 1\}$. For every $j \in \{1, \dots, m\} \setminus J$, $n_j = 0$ forces $B_j = ()$ and hence $V_j = \operatorname{span}(()) = \{0_V\}$ since [[Proof that Span is the Smallest Containing Subspace|span is the smallest containing subspace]].

1. **Spanning Property:** Every entry of $B$ belongs to $\bigcup_{j \in J} V_j \subseteq V$, so [[Proof that Span is the Smallest Containing Subspace|span being the smallest containing subspace]] guarantees that $\operatorname{span}(B)$ is a subspace of $V$ satisfying $\operatorname{span}(B) \subseteq V$. Moreover, for each $j \in \{1, \dots, m\}$:
   - If $j \notin J$, then $V_j = \{0_V\} \subseteq \operatorname{span}(B)$ by the [[Proof of the Subspace Criterion|subspace criterion]].
   - If $j \in J$, every entry $v_{j,1}, \dots, v_{j,n_j}$ of $B_j$ appears in $B$ and hence lies in $\operatorname{span}(B)$; because $\operatorname{span}(B)$ is a subspace of $V$, minimality of [[Proof that Span is the Smallest Containing Subspace|span as the smallest containing subspace]] gives $V_j = \operatorname{span}(B_j) \subseteq \operatorname{span}(B)$.

   Next, define $E_1 \subseteq \mathbb{N}$ to be the set of positive integers $r \in \mathbb{N}$ such that every sum $x_1 + \cdots + x_r$ of $r$ vectors in $\operatorname{span}(B)$ belongs to $\operatorname{span}(B)$. At $r = 1$, $x_1 \in \operatorname{span}(B)$ directly gives $1 \in E_1$. Fixing $r \in E_1$ and vectors $x_1, \dots, x_{r+1} \in \operatorname{span}(B)$, associativity of addition gives $x_1 + \cdots + x_{r+1} = (x_1 + \cdots + x_r) + x_{r+1}$, where $x_1 + \cdots + x_r \in \operatorname{span}(B)$ by $r \in E_1$ and $x_{r+1} \in \operatorname{span}(B)$ by hypothesis; the [[Proof of the Subspace Criterion|subspace criterion]] then places $(x_1 + \cdots + x_r) + x_{r+1} \in \operatorname{span}(B)$, giving $r + 1 \in E_1$. By [[Proof that Induction Works|mathematical induction]], $E_1 = \mathbb{N}$.

   Now let $v \in V = V_1 \oplus \cdots \oplus V_m$ be arbitrary, and write $v = v_1 + \cdots + v_m$ with $v_j \in V_j \subseteq \operatorname{span}(B)$ for each $j \in \{1, \dots, m\}$. Specializing $E_1 = \mathbb{N}$ to $r = m$ yields $v = v_1 + \cdots + v_m \in \operatorname{span}(B)$. Thus $V \subseteq \operatorname{span}(B)$, establishing:
$$
\begin{gather}
\operatorname{span}(B) = V \tag{4}
\end{gather}
$$
2. **Linear Independence:** Suppose scalars $a_{j,k} \in \mathbb{F}$ ($j \in J$, $1 \le k \le n_j$) yield a vanishing linear combination of $B$:
$$
\begin{gather}
\sum_{j \in J} \left(\sum_{k=1}^{n_j} a_{j,k} v_{j,k}\right) = 0_V \tag{5}
\end{gather}
$$
For each $j \in J$, define $u_j := \sum_{k=1}^{n_j} a_{j,k} v_{j,k} \in \operatorname{span}(B_j) = V_j$; for each $j \in \{1, \dots, m\} \setminus J$, define $u_j := 0_V \in V_j$ by the [[Proof of the Subspace Criterion|subspace criterion]]. By repeated application of associativity and the additive identity axiom in $V$ (inducting across the $m$ blocks via [[Proof that Induction Works|mathematical induction]]), step 5 rewrites as:
$$
\begin{gather}
u_1 + \cdots + u_m = 0_V \quad \text{with } u_j \in V_j \text{ for every } j \in \{1, \dots, m\} \tag{6}
\end{gather}
$$
Because $V_1 + \cdots + V_m$ is a direct sum, applying the [[Proof of Zero-Representation Criterion for Direct Sums|zero-representation criterion for direct sums]] to step 6 forces $u_j = 0_V$ for every $j \in \{1, \dots, m\}$. In particular, for every $j \in J$:
$$
\begin{gather}
\sum_{k=1}^{n_j} a_{j,k} v_{j,k} = u_j = 0_V \tag{7}
\end{gather}
$$
Because each $B_j = v_{j,1}, \dots, v_{j,n_j}$ ($j \in J$) is linearly independent in $V_j$ (and hence in $V$), step 7 forces $a_{j,k} = 0_{\mathbb{F}}$ for all $k \in \{1, \dots, n_j\}$ and every $j \in J$. Therefore $B$ is linearly independent.

Combining step 4 with linear independence proves that $B$ is a basis of $V$.
$$\textbf{Q.E.D.}$$
