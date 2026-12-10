---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, and let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$. Taking [[Proof of Algebraic Properties of Fn|$V = \mathbb{F}^2$ over $\mathbb{F}$]] (spanned by $(1_{\mathbb{F}}, 0_{\mathbb{F}}), (0_{\mathbb{F}}, 1_{\mathbb{F}})$) supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Case: The Zero Space ($V = \{0_V\}$)
When $V = \{0_V\}$, [[Proof that Span is the Smallest Containing Subspace|the span of the empty list]] is $\operatorname{span}(()) = \{0_V\} = V$, so the empty list $()$ spans $V$. Because $()$ is also linearly independent by definition, $()$ is a basis of $V = \{0_V\}$.

---
### General Finite-Dimensional Case
Because $V$ is finite-dimensional, there exists a finite list $v_1, \dots, v_n$ of length $n \ge 0$ in $V$ satisfying:
$$
\begin{gather}
\operatorname{span}(v_1, \dots, v_n) = V \tag{1}
\end{gather}
$$
(When $V \neq \{0_V\}$, necessarily $n \ge 1$, because [[Proof that Span is the Smallest Containing Subspace|$\operatorname{span}(()) = \{0_V\}$]].) Since [[Proof that Every Spanning List Contains a Basis|every spanning list contains a basis]], we can extract a sublist $B$ from the spanning list $v_1, \dots, v_n$ of step 1 (obtained by removing zero or more vectors from $v_1, \dots, v_n$) that is linearly independent and satisfies $\operatorname{span}(B) = V$. Therefore $B$ is a basis of $V$.
$$\textbf{Q.E.D.}$$
