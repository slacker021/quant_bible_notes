---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be a finite-dimensional vector space over $\mathbb{F}$ of dimension $n := \dim V \ge 0$ ([[Chapter 3 - Dimension]]) with unique additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), and let $T \in \mathcal{L}(V)$ be a linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]). Taking $V = \mathbb{F}^2$ ($n = 2$) over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $T(x_1, x_2) := (x_2, 0_{\mathbb{F}})$—where $\operatorname{null} T^2 = \mathbb{F}^2 = \operatorname{null} T^k$ for every $k \ge 2$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

First address the boundary case $n = 0$. If $\dim V = 0$, then $V = \{0_V\}$ ([[Chapter 3 - Dimension]]), so every subspace of $V$ equals $\{0_V\}$. Because $\operatorname{null} T^k$ is a subspace of $V$ for every $k \ge 0$ ([[Proof that the Null Space Is a Subspace]]), $\operatorname{null} T^k = \{0_V\}$ for all $k \ge 0$; in particular, $\operatorname{null} T^0 = \operatorname{null} T^1 = \operatorname{null} T^2 = \dots$.

Assume henceforth that $n \ge 1$, and suppose for the sake of contradiction that $\operatorname{null} T^n \neq \operatorname{null} T^{n+1}$. By [[Proof of Increasing Chain of Null Spaces of Operator Powers]], $\operatorname{null} T^n \subseteq \operatorname{null} T^{n+1}$, so the inequality forces the strict inclusion $\operatorname{null} T^n \subsetneq \operatorname{null} T^{n+1}$. Applying the contrapositive of [[Proof of Strict Inclusion Until Stabilization of Null Spaces]] yields a strictly increasing chain of $n + 2$ subspaces of $V$:
$$
\begin{gather}
\{0_V\} = \operatorname{null} T^0 \subsetneq \operatorname{null} T^1 \subsetneq \operatorname{null} T^2 \subsetneq \dots \subsetneq \operatorname{null} T^n \subsetneq \operatorname{null} T^{n+1}. \tag{1}
\end{gather}
$$
By [[Proof that the Null Space Is a Subspace]], each $\operatorname{null} T^k$ ($0 \le k \le n + 1$) is a subspace of $V$, and by [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional]], each $\operatorname{null} T^k$ is finite-dimensional. For any $k \in \{0, \dots, n\}$, [[Proof of Monotonicity of Subspace Dimension]] applied to $\operatorname{null} T^k \subsetneq \operatorname{null} T^{k+1}$ gives $\dim \operatorname{null} T^k \le \dim \operatorname{null} T^{k+1}$; equality $\dim \operatorname{null} T^k = \dim \operatorname{null} T^{k+1}$ would force $\operatorname{null} T^k = \operatorname{null} T^{k+1}$ by [[Proof that a Subspace of Full Dimension Equals the Ambient Space]], contradicting step 1. Consequently,
$$
\begin{gather}
\dim \operatorname{null} T^k + 1 \le \dim \operatorname{null} T^{k+1} \quad \text{for every } k \in \{0, \dots, n\}. \tag{2}
\end{gather}
$$
Because $\dim \operatorname{null} T^0 = \dim \{0_V\} = 0$ ([[Chapter 3 - Dimension]]), summing the $n + 1$ integer inequalities of step 2 from $k = 0$ to $k = n$ (equivalently, applying induction on $k$) yields
$$
\begin{gather}
n + 1 \le \dim \operatorname{null} T^{n+1}. \tag{3}
\end{gather}
$$
On the other hand, $\operatorname{null} T^{n+1}$ is a subspace of $V$, so [[Proof of Monotonicity of Subspace Dimension]] implies $\dim \operatorname{null} T^{n+1} \le \dim V = n$. Combining this bound with step 3 produces $n + 1 \le n$, a contradiction.

Therefore, $\operatorname{null} T^n = \operatorname{null} T^{n+1}$. Invoking [[Proof of Strict Inclusion Until Stabilization of Null Spaces]] with $m = n$ yields $\operatorname{null} T^k = \operatorname{null} T^n$ for every integer $k \ge n$, that is, $\operatorname{null} T^n = \operatorname{null} T^{n+1} = \operatorname{null} T^{n+2} = \dots$.
$$\textbf{Q.E.D.}$$