---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and dimension $n := \dim V \ge 0$ ([[Chapter 3 - Dimension]]), and let $N \in \mathcal{L}(V)$ be a nilpotent operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]), meaning there exists an integer $m \ge 1$ such that $N^m = 0_{\mathcal{L}(V)}$. Taking $V = \mathbb{F}^3$ ($n = 3$) over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $N(x_1, x_2, x_3) := (x_2, 0_{\mathbb{F}}, 0_{\mathbb{F}})$—where $N^2 = 0_{\mathcal{L}(V)}$, $v_1 := (0_{\mathbb{F}}, 1, 0_{\mathbb{F}})$ with $m_1 := 2$, $v_2 := (0_{\mathbb{F}}, 0_{\mathbb{F}}, 1)$ with $m_2 := 1$, and $(N v_1, v_1, v_2)$ is the standard basis of $\mathbb{F}^3$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

The proof proceeds by strong induction on $n := \dim V \ge 0$ to establish the existence of an integer $r \ge 0$, vectors $v_1, \dots, v_r \in V \setminus \{0_V\}$, and integers $m_1, \dots, m_r \ge 1$ such that $N^{m_j} v_j = 0_V$ and $N^{m_j - 1} v_j \neq 0_V$ for all $j \in \{1, \dots, r\}$, and such that the concatenated list
$$
\begin{gather}
\mathcal{B} := \big(N^{m_1 - 1} v_1, \dots, N v_1, v_1, \;\dots,\; N^{m_r - 1} v_r, \dots, N v_r, v_r\big) \tag{1}
\end{gather}
$$
is a basis of $V$ (with $N^0 := I_V$).

---
### Base Case ($n = 0$)
If $n = 0$, then $V = \{0_V\}$ ([[Chapter 3 - Dimension]]), and the empty list ($r = 0$) is a basis of $V$ satisfying the decomposition vacuously.

---
### Inductive Step ($n \ge 1$)
Assume that $n \ge 1$ and that the claim holds for every nilpotent operator on any finite-dimensional $\mathbb{F}$-vector space of dimension strictly less than $n$.

If $N = 0_{\mathcal{L}(V)}$, let $(v_1, \dots, v_n)$ be any basis of $V$ ([[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces]]). Setting $r := n$ and $m_j := 1$ for every $j \in \{1, \dots, n\}$ yields $N^{m_j} v_j = N v_j = 0_V$ and $N^{m_j - 1} v_j = v_j \neq 0_V$, while the list in step 1 is $(v_1, \dots, v_n)$, which is a basis of $V$.

Assume henceforth that $N \neq 0_{\mathcal{L}(V)}$, and set $U := \operatorname{range} N \subseteq V$. Because $N \neq 0_{\mathcal{L}(V)}$, $U \neq \{0_V\}$, so $\dim U \ge 1$. Moreover, by [[Proof of Dimension Bound on Nilpotency Index]], $N^n = 0_{\mathcal{L}(V)}$; if $\ker N = \{0_V\}$, then $N$ would be injective and hence $N^n$ would be injective ([[Chapter 4 - Invertibility and Isomorphisms]]), contradicting $N^n = 0_{\mathcal{L}(V)}$ since $n \ge 1$. Thus $\dim \ker N \ge 1$, and the Fundamental Theorem of Linear Maps ([[Chapter 2 - Null Spaces and Ranges]]) gives
$$
\begin{gather}
\dim U = \dim \operatorname{range} N = n - \dim \ker N < n. \tag{2}
\end{gather}
$$
For every $u \in U$, $Nu \in \operatorname{range} N = U$, so $U$ is $N$-invariant ([[Chapter 1 - Invariant Subspaces]]). The restriction $N|_U \in \mathcal{L}(U)$ satisfies $(N|_U)^m u = N^m u = 0_V$ for all $u \in U$, so $N|_U$ is nilpotent on $U$.

Because $1 \le \dim U < n$ by step 2, the induction hypothesis applied to $N|_U \in \mathcal{L}(U)$ furnishes an integer $s \ge 1$, vectors $u_1, \dots, u_s \in U \setminus \{0_V\}$, and integers $p_1, \dots, p_s \ge 1$ such that $(N|_U)^{p_j} u_j = 0_V$ and $(N|_U)^{p_j - 1} u_j \neq 0_V$ for each $j \in \{1, \dots, s\}$, and such that
$$
\begin{gather}
\mathcal{B}_U := \big(N^{p_1 - 1} u_1, \dots, N u_1, u_1, \;\dots,\; N^{p_s - 1} u_s, \dots, N u_s, u_s\big) \tag{3}
\end{gather}
$$
is a basis of $U = \operatorname{range} N$.

For each $j \in \{1, \dots, s\}$, because $u_j \in \operatorname{range} N$, there exists $v_j \in V$ such that $N v_j = u_j$. Consequently,
$$
\begin{gather}
N^{p_j + 1} v_j = N^{p_j} u_j = 0_V \qquad \text{and} \qquad N^{p_j} v_j = N^{p_j - 1} u_j \neq 0_V \qquad (1 \le j \le s). \tag{4}
\end{gather}
$$
In particular, $N^{p_j} v_j \in \ker N$ for every $j \in \{1, \dots, s\}$. Because $(N^{p_1} v_1, \dots, N^{p_s} v_s) = (N^{p_1 - 1} u_1, \dots, N^{p_s - 1} u_s)$ is a sublist of the basis $\mathcal{B}_U$ in step 3, it is linearly independent in $\ker N$ ([[Chapter 1 - Span and Linear Independence]]). By [[Proof that Every Linearly Independent List Extends to a Basis]], there exist $t \ge 0$ vectors $w_1, \dots, w_t \in \ker N$ (with $t = 0$ if $(N^{p_1} v_1, \dots, N^{p_s} v_s)$ already spans $\ker N$) such that
$$
\begin{gather}
\big(N^{p_1} v_1, \dots, N^{p_s} v_s, w_1, \dots, w_t\big) \tag{5}
\end{gather}
$$
is a basis of $\ker N$. Because $w_i$ belongs to a basis of $\ker N$, $w_i \neq 0_V$ and $N w_i = 0_V$ for every $i \in \{1, \dots, t\}$.

Set $r := s + t$, define $m_j := p_j + 1$ for $j \in \{1, \dots, s\}$, and define $v_{s+i} := w_i$ and $m_{s+i} := 1$ for $i \in \{1, \dots, t\}$. By step 4 and the properties of $w_i$, every $j \in \{1, \dots, r\}$ satisfies $N^{m_j} v_j = 0_V$ and $N^{m_j - 1} v_j \neq 0_V$. Form the concatenated list
$$
\begin{gather}
\mathcal{B} := \big(N^{p_1} v_1, \dots, N v_1, v_1, \;\dots,\; N^{p_s} v_s, \dots, N v_s, v_s, \; w_1, \dots, w_t\big). \tag{6}
\end{gather}
$$
To verify linear independence of $\mathcal{B}$, suppose that scalars $a_{j,\ell}, b_i \in \mathbb{F}$ satisfy
$$
\begin{gather}
\sum_{j=1}^s \sum_{\ell=0}^{p_j} a_{j,\ell} N^\ell v_j + \sum_{i=1}^t b_i w_i = 0_V. \tag{7}
\end{gather}
$$
Applying $N$ to step 7 and using $N(N^{p_j} v_j) = 0_V$, $N w_i = 0_V$, and $N v_j = u_j$ yields
$$
\begin{gather}
\sum_{j=1}^s \sum_{\ell=0}^{p_j - 1} a_{j,\ell} N^{\ell + 1} v_j = \sum_{j=1}^s \sum_{\ell=0}^{p_j - 1} a_{j,\ell} N^\ell u_j = 0_V. \tag{8}
\end{gather}
$$
Because $\mathcal{B}_U$ in step 3 is a basis of $U$, it is linearly independent ([[Chapter 2 - Bases]]), so step 8 forces $a_{j,\ell} = 0_{\mathbb{F}}$ for all $j \in \{1, \dots, s\}$ and $\ell \in \{0, \dots, p_j - 1\}$. Substituting these zeros into step 7 leaves
$$
\begin{gather}
\sum_{j=1}^s a_{j, p_j} N^{p_j} v_j + \sum_{i=1}^t b_i w_i = 0_V. \tag{9}
\end{gather}
$$
Because the list in step 5 is a basis of $\ker N$, it is linearly independent, so step 9 forces $a_{j, p_j} = 0_{\mathbb{F}}$ for all $j \in \{1, \dots, s\}$ and $b_i = 0_{\mathbb{F}}$ for all $i \in \{1, \dots, t\}$. Hence $\mathcal{B}$ is linearly independent.

Finally, count the length of $\mathcal{B}$ in step 6: the list $\mathcal{B}_U$ has length $\sum_{j=1}^s p_j = \dim U = \dim \operatorname{range} N$, and the list in step 5 has length $s + t = \dim \ker N$. By the Fundamental Theorem of Linear Maps ([[Chapter 2 - Null Spaces and Ranges]]), the total number of vectors in $\mathcal{B}$ is
$$
\begin{gather}
\sum_{j=1}^s (p_j + 1) + t = \sum_{j=1}^s p_j + (s + t) = \dim \operatorname{range} N + \dim \ker N = \dim V = n. \tag{10}
\end{gather}
$$
Because $\mathcal{B}$ is a linearly independent list of length $\dim V$ in $V$, [[Proof that a Linearly Independent List of Full Dimension is a Basis]] guarantees that $\mathcal{B}$ is a basis of $V$, completing the induction.
$$\textbf{Q.E.D.}$$
