---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, and let $v_1, \dots, v_n$ be a finite list of length $n \ge 0$ in $V$ satisfying $\operatorname{span}(v_1, \dots, v_n) = V$ (where $n = 0$ denotes the empty list $()$). [[Proof of Algebraic Properties of Fn|Taking $V = \mathbb{F}^2$ over $\mathbb{F}$]] with the spanning list $(1_{\mathbb{F}}, 0_{\mathbb{F}}), (1_{\mathbb{F}} + 1_{\mathbb{F}}, 0_{\mathbb{F}}), (0_{\mathbb{F}}, 1_{\mathbb{F}})$—which reduces upon deleting $(1_{\mathbb{F}} + 1_{\mathbb{F}}, 0_{\mathbb{F}})$ to the basis $(1_{\mathbb{F}}, 0_{\mathbb{F}}), (0_{\mathbb{F}}, 1_{\mathbb{F}})$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Case: The Empty Spanning List ($n = 0$)
When $n = 0$, the spanning list is the empty list $()$. Because $()$ is linearly independent by definition and $\operatorname{span}(()) = V$ holds by hypothesis (so $V = \{0_V\}$ since [[Proof that Span is the Smallest Containing Subspace|span is the smallest containing subspace]]), deleting zero vectors from $()$ leaves $()$ itself, which is a basis of $V$.

---
### Sequential Pruning Algorithm ($n \ge 1$)
Assume now that $n \ge 1$. Initialize $B_0 := ()$, the empty list, and construct lists $B_1, \dots, B_n$ recursively for each $k \in \{1, \dots, n\}$ by inspecting $v_k$:
$$
\begin{gather}
B_k := \begin{cases} B_{k-1}, & \text{if } v_k \in \operatorname{span}(B_{k-1}) \\ B_{k-1},\; v_k, & \text{if } v_k \notin \operatorname{span}(B_{k-1}) \end{cases} \tag{1}
\end{gather}
$$
where $B_{k-1},\; v_k$ denotes the list obtained by appending $v_k$ to the end of $B_{k-1}$ (which yields the length-$1$ list $v_k$ when $B_{k-1} = ()$). Notice in particular that if $V = \{0_V\}$, then $v_k = 0_V$ for all $k \in \{1, \dots, n\}$, so every vector $v_k$ belongs to $\{0_V\} = \operatorname{span}(B_{k-1})$ and is deleted at step 1, leaving $B_n = ()$, which is a basis of $\{0_V\}$.

To verify that $B_n$ is a basis of $V$ contained in $v_1, \dots, v_n$ in full generality, define the subset $E \subseteq \mathbb{N}$ consisting of all positive integers $k \in \mathbb{N}$ such that either $k > n$, or $k \le n$ and the list $B_k$ produced by step 1 satisfies all three invariants:
1. $B_k$ is a sublist obtained by removing zero or more vectors from $v_1, \dots, v_k$ (preserving relative order);
2. $\operatorname{span}(B_k) = \operatorname{span}(v_1, \dots, v_k)$;
3. $B_k$ is linearly independent.

##### Base Case ($k = 1$)
Here $1 \le n$, and $B_0 = ()$ satisfies $\operatorname{span}(B_0) = \operatorname{span}(()) = \{0_V\}$ since [[Proof that Span is the Smallest Containing Subspace|span is the smallest containing subspace]].

- If $v_1 \in \operatorname{span}(B_0) = \{0_V\}$, then $v_1 = 0_V$, and step 1 deletes $v_1$ to set $B_1 := B_0 = ()$. Thus $B_1$ is obtained from the length-$1$ list $v_1$ by removing $v_1$; $B_1 = ()$ is linearly independent by definition; and by [[Proof of Elementary Arithmetic Properties of Vector Spaces|Proposition 2 of the elementary arithmetic properties of vector spaces]] ($a_1 0_V = 0_V$ for all $a_1 \in \mathbb{F}$), $\operatorname{span}(v_1) = \{0_V\} = \operatorname{span}(B_1)$.
- If $v_1 \notin \operatorname{span}(B_0) = \{0_V\}$, then $v_1 \neq 0_V$, and step 1 retains $v_1$ to set $B_1 := v_1$. Thus $B_1$ is a sublist of $v_1$ (removing zero vectors), $\operatorname{span}(B_1) = \operatorname{span}(v_1)$ identically, and $B_1$ is linearly independent by [[Proof of Elementary Characterizations of Linear Independence|Proposition 2 (equivalently Proposition 5 applied to $()$) of the elementary characterizations of linear independence]].

In both cases, all three invariants hold at $k = 1$, placing $1 \in E$.

##### Inductive Step
Fix $k \in E$. If $k + 1 > n$, then $k + 1 \in E$ by definition of $E$. Assume instead that $k + 1 \le n$; then $1 \le k < n$, so $k \in E$ guarantees that $B_k$ satisfies invariants 1, 2, and 3. Evaluate step 1 at $k + 1$:

- **Subcase A ($v_{k+1} \in \operatorname{span}(B_k)$):** Step 1 deletes $v_{k+1}$ and sets $B_{k+1} := B_k$. Because $B_k$ is a sublist of $v_1, \dots, v_k$, it is also a sublist of $v_1, \dots, v_k, v_{k+1}$ (with $v_{k+1}$ removed), and $B_{k+1} = B_k$ remains linearly independent. To verify span equality, note first that every entry of $B_k$ appears in $v_1, \dots, v_{k+1} \in \operatorname{span}(v_1, \dots, v_{k+1})$ (vacuously if $B_k = ()$, for which $\operatorname{span}(()) = \{0_V\} \subseteq \operatorname{span}(v_1, \dots, v_{k+1})$), so [[Proof that Span is the Smallest Containing Subspace|span being the smallest containing subspace]] yields:
$$
\begin{gather}
\operatorname{span}(B_{k+1}) = \operatorname{span}(B_k) \subseteq \operatorname{span}(v_1, \dots, v_{k+1}) \tag{2}
\end{gather}
$$
Conversely, since [[Proof that Span is the Smallest Containing Subspace|span is the smallest containing subspace]], $\operatorname{span}(B_k)$ is a subspace of $V$; by invariant 2 at index $k$, $\operatorname{span}(B_k) = \operatorname{span}(v_1, \dots, v_k)$, which [[Proof that Span is the Smallest Containing Subspace|contains]] $v_1, \dots, v_k$. Combined with the subcase condition $v_{k+1} \in \operatorname{span}(B_k)$, $\operatorname{span}(B_k)$ is a subspace of $V$ containing all vectors $v_1, \dots, v_{k+1}$, so [[Proof that Span is the Smallest Containing Subspace|minimality of the span]] forces:
$$
\begin{gather}
\operatorname{span}(v_1, \dots, v_{k+1}) \subseteq \operatorname{span}(B_k) = \operatorname{span}(B_{k+1}) \tag{3}
\end{gather}
$$
Combining step 2 and step 3 gives $\operatorname{span}(B_{k+1}) = \operatorname{span}(v_1, \dots, v_{k+1})$.

- **Subcase B ($v_{k+1} \notin \operatorname{span}(B_k)$):** Step 1 retains $v_{k+1}$ and sets $B_{k+1} := B_k,\; v_{k+1}$. Because $B_k$ is a sublist of $v_1, \dots, v_k$, appending $v_{k+1}$ yields a sublist of $v_1, \dots, v_k, v_{k+1}$. Every entry of $B_{k+1}$ appears in $v_1, \dots, v_{k+1}$, so [[Proof that Span is the Smallest Containing Subspace|span being the smallest containing subspace]] yields:
$$
\begin{gather}
\operatorname{span}(B_{k+1}) \subseteq \operatorname{span}(v_1, \dots, v_{k+1}) \tag{4}
\end{gather}
$$
Conversely, since [[Proof that Span is the Smallest Containing Subspace|span is the smallest containing subspace]], $\operatorname{span}(B_{k+1})$ is a subspace of $V$ containing $v_{k+1}$ as well as every entry of $B_k$ (vacuously if $B_k = ()$). By [[Proof that Span is the Smallest Containing Subspace|minimality of the span]] and invariant 2 at index $k$, $\operatorname{span}(v_1, \dots, v_k) = \operatorname{span}(B_k) \subseteq \operatorname{span}(B_{k+1})$, whence $v_1, \dots, v_k \in \operatorname{span}(B_{k+1})$. Thus $\operatorname{span}(B_{k+1})$ is a subspace containing $v_1, \dots, v_k, v_{k+1}$, so [[Proof that Span is the Smallest Containing Subspace|minimality]] forces:
$$
\begin{gather}
\operatorname{span}(v_1, \dots, v_{k+1}) \subseteq \operatorname{span}(B_{k+1}) \tag{5}
\end{gather}
$$
Step 4 and step 5 yield $\operatorname{span}(B_{k+1}) = \operatorname{span}(v_1, \dots, v_{k+1})$. Finally, because $B_k$ is linearly independent (of length $0$ if $B_k = ()$, or positive length otherwise) and $v_{k+1} \notin \operatorname{span}(B_k)$, [[Proof of Elementary Characterizations of Linear Independence|Proposition 5 of the elementary characterizations of linear independence]] establishes that $B_{k+1}$ is linearly independent.

In both subcases, invariants 1, 2, and 3 hold for $B_{k+1}$, placing $k + 1 \in E$.

By [[Proof that Induction Works|the principle of mathematical induction]], $E = \mathbb{N}$. Specializing $E = \mathbb{N}$ to $k = n \in \mathbb{N}$ yields a sublist $B_n$ of $v_1, \dots, v_n$ that is linearly independent and satisfies $\operatorname{span}(B_n) = \operatorname{span}(v_1, \dots, v_n) = V$. Therefore $B_n$ is a basis of $V$ obtained by reducing the spanning list $v_1, \dots, v_n$.
$$\textbf{Q.E.D.}$$
