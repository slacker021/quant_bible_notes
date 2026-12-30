---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and dimension $n := \dim V \ge 0$ ([[Chapter 3 - Dimension]]), and let $N \in \mathcal{L}(V)$ be a nilpotent operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]), meaning there exists an integer $m \ge 1$ such that $N^m = 0_{\mathcal{L}(V)}$ (with the convention $N^0 := I_V$). Taking $V = \mathbb{F}^3$ ($n = 3$) over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $N(x_1, x_2, x_3) := (x_2, 0_{\mathbb{F}}, 0_{\mathbb{F}})$ supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously: for all $(x_1, x_2, x_3), (y_1, y_2, y_3) \in \mathbb{F}^3$ and $a, b \in \mathbb{F}$, $N\big(a(x_1, x_2, x_3) + b(y_1, y_2, y_3)\big) = (ax_2 + by_2, 0_{\mathbb{F}}, 0_{\mathbb{F}}) = aN(x_1, x_2, x_3) + bN(y_1, y_2, y_3)$, while $N^2(x_1, x_2, x_3) = N(x_2, 0_{\mathbb{F}}, 0_{\mathbb{F}}) = 0_{\mathbb{F}^3}$ gives $N^2 = 0_{\mathcal{L}(V)}$ with $N \neq 0_{\mathcal{L}(V)}$ (since $w_1 := (0_{\mathbb{F}}, 1_{\mathbb{F}}, 0_{\mathbb{F}})$ satisfies $N w_1 = (1_{\mathbb{F}}, 0_{\mathbb{F}}, 0_{\mathbb{F}}) \neq 0_{\mathbb{F}^3}$, and setting $w_2 := (0_{\mathbb{F}}, 0_{\mathbb{F}}, 1_{\mathbb{F}})$, $k_1 := 2$, $k_2 := 1$ yields the standard basis $(N w_1, w_1, w_2)$ of $\mathbb{F}^3$).

First, induction on $n := \dim V \ge 0$ (strong form) establishes the existence of an integer $q \ge 0$ (with $q \ge 1$ whenever $n \ge 1$), integers $k_1 \ge k_2 \ge \cdots \ge k_q \ge 1$ satisfying $\sum_{i=1}^q k_i = n$, and nonzero vectors $w_1, \dots, w_q \in V \setminus \{0_V\}$ such that:
- $N^{k_i} w_i = 0_V$ and $N^{k_i - 1} w_i \neq 0_V$ for every $i \in \{1, \dots, q\}$;
- defining $\mathcal{C}_i := \big(N^{k_i - 1} w_i, \dots, N w_i, w_i\big)$ for each $i \in \{1, \dots, q\}$, the concatenated list
$$
\begin{gather}
\mathcal{B} := (\mathcal{C}_1, \dots, \mathcal{C}_q) = \big(N^{k_1 - 1} w_1, \dots, N w_1, w_1, \;\dots,\; N^{k_q - 1} w_q, \dots, N w_q, w_q\big) \tag{1}
\end{gather}
$$
is a basis of $V$; and
- the terminal chain list $\big(N^{k_1 - 1} w_1, \dots, N^{k_q - 1} w_q\big)$ is a basis of $\operatorname{null} N$ (so $q = \dim \operatorname{null} N$).

The direct-sum and Jordan-block matrix conclusions then follow directly from this chain basis when $V \neq \{0_V\}$.

---
# Base Case
If $n = 0$, then $V = \{0_V\} = \operatorname{null} N$ ([[Chapter 3 - Dimension]]). Taking $q := 0$, the empty sum satisfies $\sum_{i=1}^0 k_i = 0 = n$, and the empty list ($q = 0$) serves simultaneously as a basis of $V$ and of $\operatorname{null} N$ (with $q = 0 = \dim \operatorname{null} N$), satisfying all conditions vacuously.

---
# Inductive Step
Assume that $n \ge 1$ and that the inductive claim holds for every nilpotent operator on any finite-dimensional $\mathbb{F}$-vector space of dimension strictly less than $n$.

If $N = 0_{\mathcal{L}(V)}$, let $(w_1, \dots, w_n)$ be any basis of $V$ ([[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces]]). Set $q := n \ge 1$ and $k_1 = \cdots = k_n := 1$, so that $k_1 \ge \cdots \ge k_q \ge 1$ and $\sum_{i=1}^q k_i = n$. Because a basis is linearly independent, $w_i \neq 0_V$ for every $i \in \{1, \dots, n\}$ ([[Chapter 2 - Bases]]); moreover, $N^{k_i} w_i = N w_i = 0_V$ and $N^{k_i - 1} w_i = N^0 w_i = w_i \neq 0_V$. Both $\mathcal{B}$ in step 1 and $\big(N^{k_1 - 1} w_1, \dots, N^{k_q - 1} w_q\big)$ equal $(w_1, \dots, w_n)$, which is a basis of $V = \operatorname{null} N$, and hence $q = n = \dim \operatorname{null} N$.

Assume henceforth that $N \neq 0_{\mathcal{L}(V)}$, and set $U := \operatorname{range} N$. By [[Proof that the Range Is a Subspace]] and [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional]], $U$ is a finite-dimensional subspace of $V$; likewise, $\operatorname{null} N$ is a finite-dimensional subspace of $V$ by [[Proof that the Null Space Is a Subspace]]. Because $N \neq 0_{\mathcal{L}(V)}$, $U \neq \{0_V\}$, so $\dim U \ge 1$. Moreover, by [[Proof of Dimension Bound on Nilpotency Index]], the index of nilpotency $m_0$ of $N$ satisfies $1 \le m_0 \le n$, and since $N \neq 0_{\mathcal{L}(V)}$, one has $m_0 \ge 2$. Minimality of $m_0$ gives $N^{m_0 - 1} \neq 0_{\mathcal{L}(V)}$, so there exists $x \in V$ with $N^{m_0 - 1} x \neq 0_V$; since $N(N^{m_0 - 1} x) = N^{m_0} x = 0_V$, one has $N^{m_0 - 1} x \in \operatorname{null} N \setminus \{0_V\}$ and therefore $\dim \operatorname{null} N \ge 1$. Applying [[Proof of the Fundamental Theorem of Linear Maps]] gives
$$
\begin{gather}
\dim U = \dim \operatorname{range} N = n - \dim \operatorname{null} N < n. \tag{2}
\end{gather}
$$
For every $u \in U$, $Nu \in \operatorname{range} N = U$, so $U$ is $N$-invariant ([[Chapter 1 - Invariant Subspaces]]) and the restriction $N|_U \in \mathcal{L}(U)$ is well-defined. Induction on $\ell \ge 0$ shows that $(N|_U)^\ell u = N^\ell u$ for all $u \in U$ (the base case $\ell = 0$ gives $I_U u = u = I_V u$, and if $(N|_U)^\ell u = N^\ell u \in U$, then $(N|_U)^{\ell+1} u = N|_U(N^\ell u) = N^{\ell+1} u$). In particular, $(N|_U)^m u = N^m u = 0_V = 0_U$ for all $u \in U$, so $N|_U$ is nilpotent on $U$.

Because $1 \le \dim U < n$ by step 2, the induction hypothesis applied to $N|_U \in \mathcal{L}(U)$ furnishes an integer $s \ge 1$, integers $p_1 \ge p_2 \ge \cdots \ge p_s \ge 1$ satisfying $\sum_{j=1}^s p_j = \dim U$, and nonzero vectors $u_1, \dots, u_s \in U \setminus \{0_V\}$ such that $N^{p_j} u_j = (N|_U)^{p_j} u_j = 0_V$ and $N^{p_j - 1} u_j = (N|_U)^{p_j - 1} u_j \neq 0_V$ for each $j \in \{1, \dots, s\}$, and such that
$$
\begin{gather}
\mathcal{B}_U := \big(N^{p_1 - 1} u_1, \dots, N u_1, u_1, \;\dots,\; N^{p_s - 1} u_s, \dots, N u_s, u_s\big) \tag{3}
\end{gather}
$$
is a basis of $U = \operatorname{range} N$.

For each $j \in \{1, \dots, s\}$, because $u_j \in \operatorname{range} N$, there exists $w_j \in V$ such that $N w_j = u_j$. Consequently,
$$
\begin{gather}
N^{p_j + 1} w_j = N^{p_j} u_j = 0_V \qquad \text{and} \qquad N^{p_j} w_j = N^{p_j - 1} u_j \neq 0_V \qquad (1 \le j \le s), \tag{4}
\end{gather}
$$
where the case $p_j = 1$ holds because $N^0 u_j = u_j \neq 0_V$. Since $N^{p_j}(0_V) = 0_V$, step 4 ensures $w_j \neq 0_V$ for all $j \in \{1, \dots, s\}$, and $N(N^{p_j} w_j) = N^{p_j + 1} w_j = 0_V$ places each $N^{p_j} w_j$ in $\operatorname{null} N$. Because $p_j \ge 1$ for every $j$, the vectors $N^{p_1} w_1 = N^{p_1 - 1} u_1, \dots, N^{p_s} w_s = N^{p_s - 1} u_s$ occupy distinct leading positions (one in each chain) within the basis $\mathcal{B}_U$ in step 3; thus $\big(N^{p_1} w_1, \dots, N^{p_s} w_s\big)$ is linearly independent in $V$ ([[Chapter 1 - Span and Linear Independence]]) and hence in $\operatorname{null} N$. By [[Proof that Every Linearly Independent List Extends to a Basis]] applied to the finite-dimensional space $\operatorname{null} N$, there exist $t \ge 0$ vectors $z_1, \dots, z_t \in \operatorname{null} N$ (with $t = 0$ if $\big(N^{p_1} w_1, \dots, N^{p_s} w_s\big)$ already spans $\operatorname{null} N$) such that
$$
\begin{gather}
\big(N^{p_1} w_1, \dots, N^{p_s} w_s, z_1, \dots, z_t\big) \tag{5}
\end{gather}
$$
is a basis of $\operatorname{null} N$. Because each $z_i$ belongs to a basis of $\operatorname{null} N$, $z_i \neq 0_V$ and $N z_i = 0_V$ for every $i \in \{1, \dots, t\}$.

Set $q := s + t \ge s \ge 1$, define $k_j := p_j + 1$ for $j \in \{1, \dots, s\}$, and define $w_{s+i} := z_i$ and $k_{s+i} := 1$ for $i \in \{1, \dots, t\}$. From $p_1 \ge \cdots \ge p_s \ge 1$, it follows that $k_1 \ge \cdots \ge k_s \ge 2$, and when $t \ge 1$, $k_s \ge 2 > 1 = k_{s+1} = \cdots = k_q$; hence $k_1 \ge k_2 \ge \cdots \ge k_q \ge 1$. Every $i \in \{1, \dots, q\}$ satisfies $w_i \neq 0_V$, $N^{k_i} w_i = 0_V$, and $N^{k_i - 1} w_i \neq 0_V$ (by step 4 for $1 \le i \le s$, and because $N z_{i-s} = 0_V$ and $N^0 z_{i-s} = z_{i-s} \neq 0_V$ for $s + 1 \le i \le q$). Moreover, the terminal chain list $\big(N^{k_1 - 1} w_1, \dots, N^{k_q - 1} w_q\big)$ coincides with the list in step 5, which is a basis of $\operatorname{null} N$, giving $q = s + t = \dim \operatorname{null} N$.

Form the concatenated list in step 1:
$$
\begin{gather}
\mathcal{B} := \big(N^{p_1} w_1, \dots, N w_1, w_1, \;\dots,\; N^{p_s} w_s, \dots, N w_s, w_s, \; z_1, \dots, z_t\big). \tag{6}
\end{gather}
$$
To verify linear independence of $\mathcal{B}$, suppose that scalars $a_{j,\ell}, b_i \in \mathbb{F}$ satisfy
$$
\begin{gather}
\sum_{j=1}^s \sum_{\ell=0}^{p_j} a_{j,\ell} N^\ell w_j + \sum_{i=1}^t b_i z_i = 0_V. \tag{7}
\end{gather}
$$
Applying $N$ to step 7 and using $N(N^{p_j} w_j) = 0_V$ (step 4), $N z_i = 0_V$, and $N w_j = u_j$ yields
$$
\begin{gather}
\sum_{j=1}^s \sum_{\ell=0}^{p_j - 1} a_{j,\ell} N^{\ell + 1} w_j = \sum_{j=1}^s \sum_{\ell=0}^{p_j - 1} a_{j,\ell} N^\ell u_j = 0_V. \tag{8}
\end{gather}
$$
Because $\mathcal{B}_U$ in step 3 is a basis of $U$, it is linearly independent ([[Chapter 2 - Bases]]), so step 8 forces $a_{j,\ell} = 0_{\mathbb{F}}$ for all $j \in \{1, \dots, s\}$ and $\ell \in \{0, \dots, p_j - 1\}$. Substituting these zeros into step 7 leaves
$$
\begin{gather}
\sum_{j=1}^s a_{j, p_j} N^{p_j} w_j + \sum_{i=1}^t b_i z_i = 0_V. \tag{9}
\end{gather}
$$
Because the list in step 5 is a basis of $\operatorname{null} N$, it is linearly independent, so step 9 forces $a_{j, p_j} = 0_{\mathbb{F}}$ for all $j \in \{1, \dots, s\}$ and $b_i = 0_{\mathbb{F}}$ for all $i \in \{1, \dots, t\}$. Hence $\mathcal{B}$ is linearly independent.

Counting the vectors in step 6 via $\sum_{j=1}^s p_j = \dim U = \dim \operatorname{range} N$, $s + t = \dim \operatorname{null} N$, and [[Proof of the Fundamental Theorem of Linear Maps]] gives
$$
\begin{gather}
\sum_{i=1}^q k_i = \sum_{j=1}^s (p_j + 1) + t = \sum_{j=1}^s p_j + (s + t) = \dim \operatorname{range} N + \dim \operatorname{null} N = \dim V = n. \tag{10}
\end{gather}
$$
Since $\mathcal{B}$ is a linearly independent list of length $\dim V$ in $V$, [[Proof that a Linearly Independent List of Full Dimension is a Basis]] guarantees that $\mathcal{B}$ is a basis of $V$, completing the induction.

---
# Jordan-Block and Direct-Sum Structure
Now let $V \neq \{0_V\}$ (so $n = \dim V \ge 1$). The completed induction furnishes an integer $q \ge 1$, positive integers $k_1 \ge k_2 \ge \cdots \ge k_q \ge 1$ with $\sum_{i=1}^q k_i = \dim V$, and nonzero vectors $w_1, \dots, w_q \in V$ such that $N^{k_i} w_i = 0_V$ and $N^{k_i - 1} w_i \neq 0_V$, the concatenated list $\mathcal{B} = (\mathcal{C}_1, \dots, \mathcal{C}_q)$ in step 1 is a basis of $V$, and $\big(N^{k_1 - 1} w_1, \dots, N^{k_q - 1} w_q\big)$ is a basis of $\operatorname{null} N$ with $q = \dim \operatorname{null} N$. This directly establishes the kernel saturation claim (item 3).

For each $i \in \{1, \dots, q\}$, define $W_i := \operatorname{span}(\mathcal{C}_i)$ and write $\mathcal{C}_i = (c_{i,1}, \dots, c_{i,k_i})$, where $c_{i,r} := N^{k_i - r} w_i$ for $1 \le r \le k_i$. Because $\mathcal{C}_i$ is a sublist of the basis $\mathcal{B}$, it is linearly independent ([[Chapter 1 - Span and Linear Independence]]) and spans $W_i$ by definition; hence $\mathcal{C}_i$ is a basis of $W_i$ and $\dim W_i = k_i$. Applying $N$ to each vector of $\mathcal{C}_i$ gives
$$
\begin{gather}
N c_{i,1} = N^{k_i} w_i = 0_V \in W_i \qquad \text{and} \qquad N c_{i,r} = N^{k_i - r + 1} w_i = c_{i,r-1} \in W_i \quad (2 \le r \le k_i). \tag{11}
\end{gather}
$$
Since $N$ maps every vector of the basis $\mathcal{C}_i$ into the subspace $W_i$, linearity of $N$ ensures that $W_i$ is $N$-invariant ([[Chapter 1 - Invariant Subspaces]]). By the definition of the matrix of a linear map ([[Chapter 3 - Matrices]]), step 11 gives $\mathcal{M}(N|_{W_i}, \mathcal{C}_i) = (0_{\mathbb{F}}) = J_1(0_{\mathbb{F}})$ when $k_i = 1$, and for $k_i \ge 2$ yields the $k_i \times k_i$ matrix whose entry in row $r - 1$, column $r$ equals $1_{\mathbb{F}}$ for $2 \le r \le k_i$ and whose remaining entries all equal $0_{\mathbb{F}}$, namely $\mathcal{M}(N|_{W_i}, \mathcal{C}_i) = J_{k_i}(0_{\mathbb{F}})$. This establishes the nilpotent chain structure (item 1).

Finally, because $\mathcal{B} = (\mathcal{C}_1, \dots, \mathcal{C}_q)$ spans $V$ and each vector of $\mathcal{C}_i$ lies in $W_i$, every vector of $V$ belongs to $W_1 + \cdots + W_q$, so $V = W_1 + \cdots + W_q$. If $x_1 + \cdots + x_q = 0_V$ with $x_i \in W_i$, expanding each $x_i = \sum_{r=1}^{k_i} \alpha_{i,r} c_{i,r}$ ($\alpha_{i,r} \in \mathbb{F}$) yields $\sum_{i=1}^q \sum_{r=1}^{k_i} \alpha_{i,r} c_{i,r} = 0_V$; linear independence of $\mathcal{B}$ forces $\alpha_{i,r} = 0_{\mathbb{F}}$ for all $i$ and $r$, and hence $x_i = 0_V$ for every $i \in \{1, \dots, q\}$. Therefore $V = W_1 \oplus W_2 \oplus \cdots \oplus W_q$ ([[Chapter 3 - Subspaces, Sums, and Direct Sums]]). By [[Proof of the Unique Representation Criterion for a Basis]] and [[Chapter 3 - Matrices]], step 11 implies that for each basis vector $c_{i,r}$ of $\mathcal{B}$, the image $N c_{i,r} \in W_i$ has coordinate $0_{\mathbb{F}}$ along every vector in $\mathcal{C}_{i'}$ for $i' \neq i$, while its coordinates along $\mathcal{C}_i$ form column $r$ of $J_{k_i}(0_{\mathbb{F}})$. Consequently,
$$
\begin{gather}
\mathcal{M}(N, \mathcal{B}) = \begin{pmatrix} J_{k_1}(0_{\mathbb{F}}) & & 0 \\ & \ddots & \\ 0 & & J_{k_q}(0_{\mathbb{F}}) \end{pmatrix}, \tag{12}
\end{gather}
$$
showing that $\mathcal{B}$ is a Jordan basis of $V$ for $N$ (item 2).
$$\textbf{Q.E.D.}$$
