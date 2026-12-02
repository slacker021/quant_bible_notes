---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, and let $V$ be an arbitrary vector space over $\mathbb{F}$ (not assumed to be finite-dimensional) with unique additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]). Note that in either field $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$, the scalar $\lambda := 1_{\mathbb{F}} + 1_{\mathbb{F}}$ satisfies $\lambda \neq 0_{\mathbb{F}}$ and $\lambda \neq 1_{\mathbb{F}}$: in $\mathbb{R}$, $1 > 0$ ([[Chapter 1 - Basic Properties of Real Numbers]]) implies $1 + 1 > 1 > 0$; in $\mathbb{C}$, $1_{\mathbb{C}} = 1 + 0i$ ([[Chapter 5 - Complex Numbers and Elementary Functions]]) yields $1_{\mathbb{C}} + 1_{\mathbb{C}} = (1 + 1) + 0i$, whose real part $1 + 1 > 1 > 0$ differs from both $0$ and $1$. Both the zero space $V = \{0_{\mathbb{F}}\}$ (admitting the unique basis $()$) and the non-degenerate space $V = \mathbb{F}$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]], admitting distinct bases $1_{\mathbb{F}}$ and $1_{\mathbb{F}} + 1_{\mathbb{F}}$) confirm that the premises are non-vacuous and non-degenerate.

---
# Forward Direction
Assume that $V = \{0_V\}$. First, the empty list $()$ is linearly independent by definition, and [[Proof that Span is the Smallest Containing Subspace]] yields $\operatorname{span}(()) = \{0_V\} = V$, confirming that $()$ is a basis of $V$.

To establish uniqueness, let $B$ be an arbitrary basis of $V$, written as $v_1, \dots, v_n$ for some integer $n \ge 0$ (recalling that every basis is a finite list of vectors in $V$). Suppose for contradiction that $n \ge 1$. Because $v_1 \in V = \{0_V\}$, necessarily $v_1 = 0_V$. However, by Proposition 3 of [[Proof of Elementary Characterizations of Linear Independence]], the length-$1$ sublist $v_1$ of the linearly independent list $v_1, \dots, v_n$ is linearly independent, contradicting Proposition 2 of [[Proof of Elementary Characterizations of Linear Independence]], which requires $v_1 \neq 0_V$. Therefore $n = 0$, forcing $B = ()$. Thus $()$ is the unique basis of $V$.

---
# Converse Direction
Proceed by contraposition: assume that $V \neq \{0_V\}$, and demonstrate that $V$ cannot possess a unique basis.

Under the law of excluded middle, either $V$ has zero bases (as occurs whenever $V$ is infinite-dimensional, because every basis is by definition a finite spanning list, requiring no use of Zorn's Lemma), or $V$ possesses at least one basis $v_1, \dots, v_n$ of length $n \ge 0$. In the former case, $V$ already fails to have a unique basis.

Assume therefore that $V$ possesses a basis $v_1, \dots, v_n$ of length $n \ge 0$. If $n = 0$, then $V = \operatorname{span}(()) = \{0_V\}$ by [[Proof that Span is the Smallest Containing Subspace]], contradicting $V \neq \{0_V\}$. Hence $n \ge 1$. By Propositions 3 and 2 of [[Proof of Elementary Characterizations of Linear Independence]] applied to the length-$1$ sublist $v_1$ of the linearly independent list $v_1, \dots, v_n$, the first entry satisfies:
$$
\begin{gather}
v_1 \neq 0_V \tag{1}
\end{gather}
$$
Set $\lambda := 1_{\mathbb{F}} + 1_{\mathbb{F}} \in \mathbb{F} \setminus \{0_{\mathbb{F}}, 1_{\mathbb{F}}\}$, and form a second list $B'$ of length $n$ in $V$ defined by $v_1', v_2, \dots, v_n$ (reducing to the length-$1$ list $v_1'$ when $n = 1$), where:
$$
\begin{gather}
v_1' := \lambda v_1 = (1_{\mathbb{F}} + 1_{\mathbb{F}}) v_1 \tag{2}
\end{gather}
$$
1. **Distinctness from the Original Basis:** Suppose for contradiction that $v_1' = v_1$. By step 2, scalar distributivity, and the multiplicative identity axiom in $V$, $v_1 + v_1 = 1_{\mathbb{F}} v_1 + 1_{\mathbb{F}} v_1 = (1_{\mathbb{F}} + 1_{\mathbb{F}}) v_1 = v_1$. Adding $-v_1$ to both sides yields $v_1 = 0_V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), contradicting step 1. Thus $v_1' \neq v_1$, so the list $B'$ differs from $v_1, \dots, v_n$ in its first entry.
2. **Linear Independence of $B'$:** Set $\lambda_1 := \lambda = 1_{\mathbb{F}} + 1_{\mathbb{F}} \in \mathbb{F} \setminus \{0_{\mathbb{F}}\}$, and (when $n \ge 2$) set $\lambda_k := 1_{\mathbb{F}} \in \mathbb{F} \setminus \{0_{\mathbb{F}}\}$ for every $k \in \{2, \dots, n\}$. Applying Proposition 4 of [[Proof of Elementary Characterizations of Linear Independence]] to the linearly independent list $v_1, \dots, v_n$ and the nonzero scalars $\lambda_1, \dots, \lambda_n$ guarantees that $B' = \lambda_1 v_1, \lambda_2 v_2, \dots, \lambda_n v_n$ is linearly independent.
3. **Spanning Property of $B'$:** Because every entry of $B'$ belongs to $V$, [[Proof that Span is the Smallest Containing Subspace]] yields $\operatorname{span}(B') \subseteq V$. Conversely, [[Proof that Span is the Smallest Containing Subspace]] guarantees that $\operatorname{span}(B')$ is a subspace of $V$ containing $v_1'$ (and $v_2, \dots, v_n$ when $n \ge 2$). Since $\lambda \neq 0_{\mathbb{F}}$, its multiplicative inverse $\lambda^{-1} \in \mathbb{F}$ exists; by [[Proof of the Subspace Criterion]], the multiplicative identity axiom, and scalar associativity in $V$:
$$
\begin{gather}
v_1 = (\lambda^{-1} \lambda) v_1 = \lambda^{-1}(\lambda v_1) = \lambda^{-1} v_1' \in \operatorname{span}(B') \tag{3}
\end{gather}
$$
Step 3 ensures that $\operatorname{span}(B')$ contains all vectors $v_1, \dots, v_n$. Applying minimality in [[Proof that Span is the Smallest Containing Subspace]] yields:
$$
\begin{gather}
V = \operatorname{span}(v_1, \dots, v_n) \subseteq \operatorname{span}(B') \tag{4}
\end{gather}
$$
Step 4 establishes $\operatorname{span}(B') = V$.

Because $B'$ is linearly independent and spans $V$, $B'$ is a basis of $V$ strictly distinct from $v_1, \dots, v_n$. Hence $V$ possesses at least two distinct bases whenever it has any basis at all, and therefore $V$ does not possess a unique basis. By contraposition, if $V$ has a unique basis, then $V = \{0_V\}$.
$$\textbf{Q.E.D.}$$
