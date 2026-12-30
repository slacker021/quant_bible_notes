---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and dimension $n := \dim V \ge 0$ ([[Chapter 3 - Dimension]]), and let $N \in \mathcal{L}(V)$ be a nilpotent operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]). Using the convention $N^0 := I_V$, nilpotence ensures that the set $S := \{k \in \mathbb{Z}_{\ge 1} : N^k = 0_{\mathcal{L}(V)}\}$ is a nonempty subset of positive integers; by well-ordering, $S$ possesses a smallest element $m \ge 1$, the index of nilpotency of $N$, satisfying $N^m = 0_{\mathcal{L}(V)}$ and $N^k \neq 0_{\mathcal{L}(V)}$ for every integer $k$ with $1 \le k < m$. Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $N(x_1, x_2) := (x_2, 0_{\mathbb{F}})$ supplies a non-degenerate witness satisfying all hypotheses simultaneously: for all $(x_1, x_2), (y_1, y_2) \in \mathbb{F}^2$ and $a, b \in \mathbb{F}$, $N\big(a(x_1, x_2) + b(y_1, y_2)\big) = (ax_2 + by_2, 0_{\mathbb{F}}) = aN(x_1, x_2) + bN(y_1, y_2)$, while $\dim V = 2$, $N(0_{\mathbb{F}}, 1_{\mathbb{F}}) = (1_{\mathbb{F}}, 0_{\mathbb{F}}) \neq 0_{\mathbb{F}^2}$ gives $N \neq 0_{\mathcal{L}(V)}$, and $N^2(x_1, x_2) = N(x_2, 0_{\mathbb{F}}) = 0_{\mathbb{F}^2}$ gives $N^2 = 0_{\mathcal{L}(V)}$ (so $m = 2$).

---
# Part 1
If $n = \dim V = 0$, then $V = \{0_V\}$. For the sole vector $0_V \in V$, $I_{\{0_V\}}(0_V) = 0_V = 0_{\mathcal{L}(\{0_V\})}(0_V)$, so $N^0 = I_{\{0_V\}} = 0_{\mathcal{L}(\{0_V\})}$.

Assume now that $n \ge 1$. Because $N^m = 0_{\mathcal{L}(V)}$, every $v \in V$ satisfies $N^m v = 0_V$, so $\operatorname{null} N^m = V$. Set $j := \max\{m, n\}$. Since $j \ge m$, induction applied to the adjacent inclusions of [[Proof of Increasing Chain of Null Spaces of Operator Powers]] yields $V = \operatorname{null} N^m \subseteq \operatorname{null} N^j \subseteq V$, whence $\operatorname{null} N^j = V$. Since $j \ge n$ as well, stabilization of null spaces at the ambient dimension ([[Proof of Stabilization of Null Spaces at Ambient Dimension]]) gives:
$$
\begin{gather}
\operatorname{null} N^n = \operatorname{null} N^j = V. \tag{1}
\end{gather}
From step 1, $N^n v = 0_V$ for every $v \in V$, and hence $N^n = 0_{\mathcal{L}(V)}$.

---
# Part 2
Assume that $n = \dim V \ge 1$. By Part 1, $N^n = 0_{\mathcal{L}(V)}$, so $n \in S$. Minimality of $m = \min S$ therefore yields $1 \le m \le n = \dim V$.

Because $\operatorname{null} N^m = V$, induction on $k \ge m$ using the increasing null-space chain ([[Proof of Increasing Chain of Null Spaces of Operator Powers]]) gives $V = \operatorname{null} N^m \subseteq \operatorname{null} N^k \subseteq V$ for every integer $k \ge m$, establishing permanent equality from index $m$ onward:
$$
\begin{gather}
\operatorname{null} N^m = \operatorname{null} N^{m+1} = \operatorname{null} N^{m+2} = \cdots = V. \tag{2}
\end{gather}
Strictness of all inclusions preceding index $m$ follows by considering the two possible ranges for $m$:
- If $m = 1$, then $n = \dim V \ge 1$ ensures that $V$ contains a nonzero vector (so $V \neq \{0_V\}$). Because $N^0 = I_V$ satisfies $\operatorname{null} N^0 = \{0_V\}$, combining this with step 2 yields $\{0_V\} = \operatorname{null} N^0 \subsetneq \operatorname{null} N^1 = \operatorname{null} N^2 = \cdots = V$.
- If $m \ge 2$, then minimality of $m$ ensures $N^{m-1} \neq 0_{\mathcal{L}(V)}$, so there exists $v \in V$ with $N^{m-1} v \neq 0_V$, placing $v \notin \operatorname{null} N^{m-1}$. Hence $\operatorname{null} N^{m-1} \subsetneq V = \operatorname{null} N^m$, and in particular $\operatorname{null} N^{m-1} \neq \operatorname{null} N^m$. Since $m - 1 \ge 1$, pre-stabilization strictness ([[Proof of Strict Inclusion Until Stabilization of Null Spaces]]) forces every preceding inclusion in the chain to be strict: $\{0_V\} = \operatorname{null} N^0 \subsetneq \operatorname{null} N^1 \subsetneq \cdots \subsetneq \operatorname{null} N^{m-1} \subsetneq \operatorname{null} N^m$.

Merging the strict prefix with step 2 yields the full stabilized chain:
$$
\begin{gather}
\{0_V\} = \operatorname{null} N^0 \subsetneq \operatorname{null} N^1 \subsetneq \cdots \subsetneq \operatorname{null} N^{m-1} \subsetneq \operatorname{null} N^m = \operatorname{null} N^{m+1} = \cdots = V. \tag{3}
\end{gather}
By step 3, $\operatorname{null} N^k \subsetneq \operatorname{null} N^{k+1}$ holds for every integer $k \in \{0, 1, \dots, m - 1\}$, whereas $\operatorname{null} N^m = \operatorname{null} N^{m+1}$. Thus $m$ is the smallest nonnegative integer satisfying $\operatorname{null} N^k = \operatorname{null} N^{k+1}$, so $m$ coincides with the ascent of $N$. Finally, if any integer $m' \in \{1, \dots, n\}$ also satisfies the strict-then-constant chain of step 3, then $m'$ is likewise the smallest nonnegative integer with $\operatorname{null} N^{m'} = \operatorname{null} N^{m'+1}$, forcing $m' = m$ by uniqueness of the minimum.
$$\textbf{Q.E.D.}$$
