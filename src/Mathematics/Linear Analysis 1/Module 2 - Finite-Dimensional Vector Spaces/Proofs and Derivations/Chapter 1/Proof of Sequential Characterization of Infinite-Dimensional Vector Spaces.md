---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, and let $V$ be a vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$. Taking $V = \mathcal{P}(\mathbb{F})$ over $\mathbb{F}$ together with the monomial sequence $v_k(z) := z^{k-1}$ for $k \in \mathbb{N}$ furnishes an explicit non-degenerate witness: $\mathcal{P}(\mathbb{F})$ is [[Proof of Structure and Dimensionality of Polynomial Spaces|infinite-dimensional]], and $v_1, \dots, v_m$ is [[Proof of Structure and Dimensionality of Polynomial Spaces|linearly independent]] for every $m \in \mathbb{N}$.

---
# Forward Direction
Assume that $V$ is infinite-dimensional. In particular, $V \neq \{0_V\}$, because $\{0_V\} = \operatorname{span}(())$ as [[Proof that Span is the Smallest Containing Subspace|span is the smallest containing subspace]] and would otherwise be spanned by the empty list $()$ of length $0$.

By [[Chapter 2 - Naive Set Theory|the Axiom of Choice]], fix a choice function $f$ that selects one element from each non-empty subset of $V$. Because $0_V \in V$ and $V \neq \{0_V\}$, the complement $V \setminus \{0_V\}$ is non-empty; set $v_1 := f(V \setminus \{0_V\})$. Recursively, given any finite tuple $v_1, \dots, v_m \in V$ ($m \in \mathbb{N}$), the hypothesis that $V$ is infinite-dimensional ensures $\operatorname{span}(v_1, \dots, v_m) \neq V$, and because [[Proof that Span is the Smallest Containing Subspace|span is a subspace of]] $V$ ($\operatorname{span}(v_1, \dots, v_m) \subseteq V$), the complement $V \setminus \operatorname{span}(v_1, \dots, v_m)$ is non-empty. Define:
$$
\begin{gather}
v_{m+1} := f\big(V \setminus \operatorname{span}(v_1, \dots, v_m)\big) \in V \setminus \operatorname{span}(v_1, \dots, v_m) \tag{1}
\end{gather}
$$
To verify that the resulting sequence $v_1, v_2, \dots$ satisfies linear independence on every finite initial segment, define the subset $E \subseteq \mathbb{N}$ by:
$$
\begin{gather}
E := \{m \in \mathbb{N} : v_1, \dots, v_m \text{ is linearly independent}\} \tag{2}
\end{gather}
$$
- **Base Case ($m = 1$):** Because $v_1 \neq 0_V$, [[Proof of Elementary Characterizations of Linear Independence|the elementary characterization of linear independence]] ensures that $(v_1)$ is linearly independent, placing $1 \in E$.
- **Inductive Step:** Fix $m \in E$, so that $v_1, \dots, v_m$ is linearly independent. By step 1, $v_{m+1} \notin \operatorname{span}(v_1, \dots, v_m)$, whence [[Proof of Elementary Characterizations of Linear Independence|the elementary characterization of linear independence]] implies that $v_1, \dots, v_m, v_{m+1}$ is linearly independent, placing $m + 1 \in E$.

By [[Proof that Induction Works|induction]], step 2 equals $\mathbb{N}$, proving that $v_1, \dots, v_m$ is linearly independent for every $m \in \mathbb{N}$.

---
# Converse Direction
Conversely, assume that there exists an infinite sequence $v_1, v_2, \dots$ in $V$ such that $v_1, \dots, v_m$ is linearly independent for every $m \in \mathbb{N}$. Proceed by contradiction and assume that $V$ is finite-dimensional. Then there exists a finite list $w_1, \dots, w_n$ of length $n \ge 0$ in $V$ such that $\operatorname{span}(w_1, \dots, w_n) = V$.

Because $n \ge 0$ is a nonnegative integer, $m := n + 1 \in \mathbb{N}$ satisfies $m \ge 1$. By hypothesis, the initial segment $v_1, \dots, v_{n+1}$ is a linearly independent list of length $n + 1$ in $V$ (note that in the boundary case $n = 0$, $V = \operatorname{span}(()) = \{0_V\}$, forcing $v_1 = 0_V$ in contradiction to [[Proof of Elementary Characterizations of Linear Independence|the linear independence of]] $(v_1)$). In general, comparing the linearly independent list $v_1, \dots, v_{n+1}$ against the spanning list $w_1, \dots, w_n$ via [[Proof that Length of Linearly Independent List is at Most Length of Spanning List|the length comparison theorem]] yields:
$$
\begin{gather}
n + 1 \le n \tag{3}
\end{gather}
$$
Step 3 is a contradiction. Therefore no finite list spans $V$, proving that $V$ is infinite-dimensional.
$$\textbf{Q.E.D.}$$