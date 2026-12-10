---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, let $u_1, \dots, u_m$ be a linearly independent list of length $m \ge 0$ in $V$, and let $w_1, \dots, w_n$ be a spanning list of length $n \ge 0$ in $V$ (meaning $\operatorname{span}(w_1, \dots, w_n) = V$). Taking [[Proof of Algebraic Properties of Fn|$V = \mathbb{F}^2$]] over $\mathbb{F}$ with $u_1 = (1_{\mathbb{F}}, 1_{\mathbb{F}})$ ($m = 1$) and $w_1 = (1_{\mathbb{F}}, 0_{\mathbb{F}})$, $w_2 = (0_{\mathbb{F}}, 1_{\mathbb{F}})$ ($n = 2$) confirms non-vacuity and exemplifies $m = 1 \le 2 = n$.

---
### Boundary Cases ($m = 0$ or $n = 0$)
1. **Case $m = 0$:** Because $n \ge 0$ is a nonnegative integer, $m = 0 \le n$ holds immediately.
2. **Case $n = 0$:** Here the spanning list is the empty list $()$, so [[Proof that Span is the Smallest Containing Subspace|the smallest containing subspace characterization of span]] gives $V = \operatorname{span}(()) = \{0_V\}$. If $m \ge 1$, then $u_1 \in V = \{0_V\}$ forces $u_1 = 0_V$. Yet by [[Proof of Elementary Characterizations of Linear Independence|the sublist property of linear independence]], the length-$1$ sublist $(u_1)$ of $u_1, \dots, u_m$ is linearly independent, which [[Proof of Elementary Characterizations of Linear Independence|requires]] $u_1 \neq 0_V$, a contradiction. Thus $m = 0 = n$, satisfying $m \le n$.

---
### Finite Exchange Induction ($m \ge 1$ and $n \ge 1$)
Assume now that $m \ge 1$ and $n \ge 1$. Define the subset $E \subseteq \mathbb{N}$ of positive integers $k \in \mathbb{N}$ satisfying the condition that either $k > m$, or $k \le m$ implies both $k \le n$ and the existence of a list $B_k$ of length $n$ in $V$ such that:
$$
\begin{gather}
B_k = (u_1, \dots, u_k, \tilde{w}_1, \dots, \tilde{w}_{n-k}) \quad \text{and} \quad \operatorname{span}(B_k) = V \tag{1}
\end{gather}
$$
where $\tilde{w}_1, \dots, \tilde{w}_{n-k}$ are $n - k$ vectors chosen from $\{w_1, \dots, w_n\}$ (with the trailing block empty if $k = n$).

- **Base Case ($k = 1$):** Here $1 \le m$ and $1 \le n$ hold by hypothesis. Form the list $L_1 := (u_1, w_1, \dots, w_n)$ of length $n + 1$. Because $\operatorname{span}(w_1, \dots, w_n) = V$, $u_1$ writes as $u_1 = c_1 w_1 + \cdots + c_n w_n$ for scalars $c_1, \dots, c_n \in \mathbb{F}$. Adding [[Proof of Elementary Arithmetic Properties of Vector Spaces|$(-1_{\mathbb{F}})u_1 = -u_1$]] gives:
$$
\begin{gather}
(-1_{\mathbb{F}})u_1 + c_1 w_1 + \cdots + c_n w_n = 0_V \tag{2}
\end{gather}
$$
Because $-1_{\mathbb{F}} \neq 0_{\mathbb{F}}$, step 2 shows that $L_1$ is linearly dependent. Moreover, since $w_1, \dots, w_n$ appear in $L_1$, [[Proof that Span is the Smallest Containing Subspace|monotonicity of span]] yields $V = \operatorname{span}(w_1, \dots, w_n) \subseteq \operatorname{span}(L_1) \subseteq V$, so $\operatorname{span}(L_1) = V$. Applying [[Proof of the Linear Dependence Lemma|the linear dependence lemma]] to $L_1$ furnishes an index $p \in \{1, \dots, n + 1\}$ such that the $p$-th entry of $L_1$ belongs to the span of the preceding entries and removing it yields a list $B_1$ of length $n$ with $\operatorname{span}(B_1) = \operatorname{span}(L_1) = V$. If $p = 1$, [[Proof of the Linear Dependence Lemma|the linear dependence lemma]] would force $u_1 = 0_V$, contradicting [[Proof of Elementary Characterizations of Linear Independence|the linear independence of the sublist]] $(u_1)$ of $u_1, \dots, u_m$. Therefore $p \ge 2$, so the removed entry is $w_{p-1}$, leaving a spanning list $B_1$ of length $n$ starting with $u_1$ followed by $n - 1$ entries from $\{w_1, \dots, w_n\}$. Thus $1 \in E$.

- **Inductive Step:** Fix $k \in E$. If $k + 1 > m$, then $k + 1 \in E$ holds immediately by definition of $E$. Suppose instead that $k + 1 \le m$. Then $k < m$, so $k \in E$ guarantees $k \le n$ and provides a spanning list $B_k = (u_1, \dots, u_k, \tilde{w}_1, \dots, \tilde{w}_{n-k})$ satisfying step 1.

First verify that $n - k \ge 1$ (so at least one vector $\tilde{w}_j$ remains in $B_k$ and $k + 1 \le n$). If $n - k = 0$, then $B_k = (u_1, \dots, u_k)$ spans $V$, placing $u_{k+1} \in V = \operatorname{span}(u_1, \dots, u_k)$. However, by [[Proof of Elementary Characterizations of Linear Independence|the sublist property]], both $(u_1, \dots, u_k)$ and $(u_1, \dots, u_{k+1})$ are sublists of the linearly independent list $u_1, \dots, u_m$ and are therefore linearly independent, whence [[Proof of Elementary Characterizations of Linear Independence|the span-exclusion characterization of linear independence]] forces $u_{k+1} \notin \operatorname{span}(u_1, \dots, u_k)$, a contradiction. Consequently, $n - k \ge 1$, meaning $k + 1 \le n$ and the trailing block $\tilde{w}_1, \dots, \tilde{w}_{n-k}$ is non-empty.

Next, insert $u_{k+1}$ immediately after $u_k$ to form the list of length $n + 1$:
$$
\begin{gather}
L_{k+1} := (u_1, \dots, u_k, u_{k+1}, \tilde{w}_1, \dots, \tilde{w}_{n-k}) \tag{3}
\end{gather}
$$
Because $\operatorname{span}(B_k) = V$, $u_{k+1} \in \operatorname{span}(B_k)$ admits scalars $a_1, \dots, a_k, b_1, \dots, b_{n-k} \in \mathbb{F}$ such that $u_{k+1} = \sum_{j=1}^k a_j u_j + \sum_{r=1}^{n-k} b_r \tilde{w}_r$. Adding [[Proof of Elementary Arithmetic Properties of Vector Spaces|$(-1_{\mathbb{F}})u_{k+1} = -u_{k+1}$]] gives:
$$
\begin{gather}
a_1 u_1 + \cdots + a_k u_k + (-1_{\mathbb{F}})u_{k+1} + b_1 \tilde{w}_1 + \cdots + b_{n-k} \tilde{w}_{n-k} = 0_V \tag{4}
\end{gather}
$$
Since $-1_{\mathbb{F}} \neq 0_{\mathbb{F}}$, step 4 demonstrates that $L_{k+1}$ is linearly dependent, and because every entry of $B_k$ appears in $L_{k+1}$, [[Proof that Span is the Smallest Containing Subspace|monotonicity of span]] yields $V = \operatorname{span}(B_k) \subseteq \operatorname{span}(L_{k+1}) \subseteq V$, so $\operatorname{span}(L_{k+1}) = V$.

Applying [[Proof of the Linear Dependence Lemma|the linear dependence lemma]] to $L_{k+1}$ produces an entry of $L_{k+1}$ lying in the span of its predecessors in step 3, such that removing that entry leaves a list $B_{k+1}$ of length $n$ with $\operatorname{span}(B_{k+1}) = \operatorname{span}(L_{k+1}) = V$. The removed entry cannot be $u_j$ for any $j \in \{1, \dots, k + 1\}$:
  - If the removed entry were $u_1$, [[Proof of the Linear Dependence Lemma|the linear dependence lemma]] would force $u_1 = 0_V$, contradicting [[Proof of Elementary Characterizations of Linear Independence|the linear independence of]] $(u_1)$.
  - If the removed entry were $u_j$ for some $j \in \{2, \dots, k + 1\}$, [[Proof of the Linear Dependence Lemma|the linear dependence lemma]] would force $u_j \in \operatorname{span}(u_1, \dots, u_{j-1})$. Yet [[Proof of Elementary Characterizations of Linear Independence|the sublist property]] implies that both $(u_1, \dots, u_{j-1})$ and $(u_1, \dots, u_j)$ are linearly independent sublists of $u_1, \dots, u_m$, so [[Proof of Elementary Characterizations of Linear Independence|the span-exclusion characterization]] requires $u_j \notin \operatorname{span}(u_1, \dots, u_{j-1})$, a contradiction.

Therefore the removed vector must be one of the remaining vectors $\tilde{w}_1, \dots, \tilde{w}_{n-k}$ (at least one of which is guaranteed to exist because $n - k \ge 1$). Removing that entry leaves a spanning list $B_{k+1}$ of length $n$ beginning with $u_1, \dots, u_{k+1}$ followed by $n - (k + 1)$ entries from $\{w_1, \dots, w_n\}$. Combined with $k + 1 \le n$, this places $k + 1 \in E$.

By [[Proof that Induction Works|mathematical induction]], $E = \mathbb{N}$. Specializing $E = \mathbb{N}$ to $k = m \in \mathbb{N}$ establishes $m \le n$.
$$\textbf{Q.E.D.}$$