---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, and let $V$ be a vector space over $\mathbb{F}$ with unique additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]). Taking $V = \mathcal{P}(\mathbb{F})$ over $\mathbb{F}$ ([[Proof of Structure and Dimensionality of Polynomial Spaces]]) together with the monomial sequence $v_k(z) := z^{k-1}$ for $k \in \mathbb{N}$ furnishes an explicit non-degenerate witness: $\mathcal{P}(\mathbb{F})$ is infinite-dimensional by Proposition 3 of [[Proof of Structure and Dimensionality of Polynomial Spaces]], and $v_1, \dots, v_m$ is linearly independent for every $m \in \mathbb{N}$ by Proposition 2 of [[Proof of Structure and Dimensionality of Polynomial Spaces]].

---
# Forward Direction
Assume that $V$ is infinite-dimensional. In particular, $V \neq \{0_V\}$, because $\{0_V\} = \operatorname{span}(())$ by [[Proof that Span is the Smallest Containing Subspace]] and would otherwise be spanned by the empty list $()$ of length $0$.

Select a nonzero vector $v_1 \in V \setminus \{0_V\}$. Recursively, once vectors $v_1, \dots, v_m \in V$ have been chosen for a given $m \in \mathbb{N}$ so that $v_1, \dots, v_m$ is linearly independent, the hypothesis that $V$ is infinite-dimensional ensures $\operatorname{span}(v_1, \dots, v_m) \neq V$. Because $\operatorname{span}(v_1, \dots, v_m) \subseteq V$ ([[Proof that Span is the Smallest Containing Subspace]]), the complement $V \setminus \operatorname{span}(v_1, \dots, v_m)$ is non-empty, allowing the selection of a vector:
$$
\begin{gather}
v_{m+1} \in V \setminus \operatorname{span}(v_1, \dots, v_m) \tag{1}
\end{gather}
$$
To verify that the resulting sequence $v_1, v_2, \dots$ satisfies linear independence on every finite initial segment, define the subset $E \subseteq \mathbb{N}$ by:
$$
\begin{gather}
E := \{m \in \mathbb{N} : v_1, \dots, v_m \text{ is linearly independent}\} \tag{2}
\end{gather}
$$
- **Base Case ($m = 1$):** Because $v_1 \neq 0_V$, Proposition 2 of [[Proof of Elementary Characterizations of Linear Independence]] ensures that $(v_1)$ is linearly independent, placing $1 \in E$.
- **Inductive Step:** Fix $m \in E$, so that $v_1, \dots, v_m$ is linearly independent. By step 1, $v_{m+1} \notin \operatorname{span}(v_1, \dots, v_m)$, whence Proposition 5 of [[Proof of Elementary Characterizations of Linear Independence]] implies that $v_1, \dots, v_m, v_{m+1}$ is linearly independent, placing $m + 1 \in E$.

By [[Proof that Induction Works]], step 2 equals $\mathbb{N}$, proving that $v_1, \dots, v_m$ is linearly independent for every $m \in \mathbb{N}$.

---
# Converse Direction
Conversely, assume that there exists an infinite sequence $v_1, v_2, \dots$ in $V$ such that $v_1, \dots, v_m$ is linearly independent for every $m \in \mathbb{N}$. Proceed by contradiction and assume that $V$ is finite-dimensional. Then there exists a finite list $w_1, \dots, w_n$ of length $n \ge 0$ in $V$ such that $\operatorname{span}(w_1, \dots, w_n) = V$.

Because $n \ge 0$ is a nonnegative integer, $m := n + 1 \in \mathbb{N}$ satisfies $m \ge 1$. By hypothesis, the initial segment $v_1, \dots, v_{n+1}$ is a linearly independent list of length $n + 1$ in $V$ (note that in the boundary case $n = 0$, $V = \operatorname{span}(()) = \{0_V\}$ by [[Proof that Span is the Smallest Containing Subspace]], forcing $v_1 = 0_V$ in contradiction to Proposition 2 of [[Proof of Elementary Characterizations of Linear Independence]]). In general, applying [[Proof that Length of Linearly Independent List is at Most Length of Spanning List]] to the linearly independent list $v_1, \dots, v_{n+1}$ and the spanning list $w_1, \dots, w_n$ yields:
$$
\begin{gather}
n + 1 \le n \tag{3}
\end{gather}
$$
Step 3 is a contradiction. Therefore no finite list spans $V$, proving that $V$ is infinite-dimensional.
$$\textbf{Q.E.D.}$$