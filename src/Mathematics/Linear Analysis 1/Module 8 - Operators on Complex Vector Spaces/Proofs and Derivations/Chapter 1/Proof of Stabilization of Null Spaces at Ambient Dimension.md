---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be a finite-dimensional vector space over $\mathbb{F}$ of dimension $n := \dim V \ge 0$ ([[Chapter 3 - Dimension]]) with unique additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), and let $T \in \mathcal{L}(V)$ be a linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]). Taking $V = \mathbb{F}^2$ ($n = 2$) over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $T(x_1, x_2) := (x_2, 0_{\mathbb{F}})$—where $\operatorname{null} T^2 = \mathbb{F}^2 = \operatorname{null} T^k$ for every $k \ge 2$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

First address the boundary case $n = 0$. If $\dim V = 0$, then $V = \{0_V\}$ ([[Chapter 3 - Dimension]]), so every subspace of $V$ equals $\{0_V\}$. For every integer $k \ge 0$, $T^k \in \mathcal{L}(V)$ ([[Proof of Exponent Laws for Linear Operators]]), so $\operatorname{null} T^k$ is a subspace of $V$ ([[Proof that the Null Space Is a Subspace]]) and therefore $\operatorname{null} T^k = \{0_V\}$. Hence $\operatorname{null} T^0 = \operatorname{null} T^1 = \operatorname{null} T^2 = \cdots = \operatorname{null} T^k$ for all $k \ge 0$, establishing part 2, and $m = 0 \in \{0\}$ is the smallest nonnegative integer satisfying $\operatorname{null} T^m = \operatorname{null} T^{m+1}$ with $\operatorname{null} T^k = \operatorname{null} T^m$ for all $k \ge m$, establishing part 1.

Assume henceforth that $n \ge 1$, and suppose for the sake of contradiction that $\operatorname{null} T^n \neq \operatorname{null} T^{n+1}$. Because $n \ge 1$, applying item 2 of [[Proof of Strict Inclusion Until Stabilization of Null Spaces]] directly yields a strictly increasing chain of $n + 2$ subspaces of $V$:
$$
\begin{gather}
\{0_V\} = \operatorname{null} T^0 \subsetneq \operatorname{null} T^1 \subsetneq \operatorname{null} T^2 \subsetneq \dots \subsetneq \operatorname{null} T^n \subsetneq \operatorname{null} T^{n+1}. \tag{1}
\end{gather}
$$
For every $k \in \{0, \dots, n + 1\}$, $T^k \in \mathcal{L}(V)$ ([[Proof of Exponent Laws for Linear Operators]]), so $\operatorname{null} T^k$ is a subspace of $V$ ([[Proof that the Null Space Is a Subspace]]) and is finite-dimensional ([[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional]]). For any $k \in \{0, \dots, n\}$, because $\operatorname{null} T^k$ and $\operatorname{null} T^{k+1}$ are subspaces of $V$ with $\operatorname{null} T^k \subsetneq \operatorname{null} T^{k+1}$, $\operatorname{null} T^k$ is a subspace of $\operatorname{null} T^{k+1}$ ([[Proof of the Subspace Criterion]]). Thus [[Proof of Monotonicity of Subspace Dimension]] gives $\dim \operatorname{null} T^k \le \dim \operatorname{null} T^{k+1}$; equality $\dim \operatorname{null} T^k = \dim \operatorname{null} T^{k+1}$ would force $\operatorname{null} T^k = \operatorname{null} T^{k+1}$ by [[Proof that a Subspace of Full Dimension Equals the Ambient Space]], contradicting step 1. Consequently,
$$
\begin{gather}
\dim \operatorname{null} T^k + 1 \le \dim \operatorname{null} T^{k+1} \quad \text{for every } k \in \{0, \dots, n\}. \tag{2}
\end{gather}
$$
Because $\dim \operatorname{null} T^0 = \dim \{0_V\} = 0$ ([[Chapter 3 - Dimension]]), summing the $n + 1$ integer inequalities of step 2 from $k = 0$ to $k = n$ yields
$$
\begin{gather}
n + 1 \le \dim \operatorname{null} T^{n+1}. \tag{3}
\end{gather}
$$
On the other hand, $\operatorname{null} T^{n+1}$ is a subspace of $V$, so [[Proof of Monotonicity of Subspace Dimension]] implies $\dim \operatorname{null} T^{n+1} \le \dim V = n$. Combining this bound with step 3 produces $n + 1 \le n$, a contradiction.

Therefore, $\operatorname{null} T^n = \operatorname{null} T^{n+1}$. Invoking item 1 of [[Proof of Strict Inclusion Until Stabilization of Null Spaces]] with exponent $n$ yields $\operatorname{null} T^k = \operatorname{null} T^n$ for every integer $k \ge n$, that is, $\operatorname{null} T^n = \operatorname{null} T^{n+1} = \operatorname{null} T^{n+2} = \cdots$, establishing part 2.

Finally, define the set $S := \{j \in \{0, 1, \dots, n\} : \operatorname{null} T^j = \operatorname{null} T^{j+1}\}$. Because $n \in S$, the set $S$ is a nonempty finite subset of $\{0, 1, \dots, n\}$ and therefore has a smallest element $m := \min S \in \{0, 1, \dots, n\}$. Every nonnegative integer $j < m$ belongs to $\{0, 1, \dots, n\} \setminus S$ and thus satisfies $\operatorname{null} T^j \neq \operatorname{null} T^{j+1}$; hence $m$ is the smallest nonnegative integer such that $\operatorname{null} T^m = \operatorname{null} T^{m+1}$. Invoking item 1 of [[Proof of Strict Inclusion Until Stabilization of Null Spaces]] at $m$ yields $\operatorname{null} T^k = \operatorname{null} T^m$ for every integer $k \ge m$, establishing part 1.
$$\textbf{Q.E.D.}$$