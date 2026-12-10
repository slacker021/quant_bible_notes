---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$ and dimension $n := \dim V \ge 0$ (well-defined by [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|existence of a basis]] and [[Proof of Invariance of Basis Length|invariance of basis length]]), and let $L$ be a linearly independent list of length $n$ in $V$ (denoting $()$ when $n = 0$, and $v_1, \dots, v_n$ when $n \ge 1$). Taking [[Proof of Algebraic Properties of Fn|$V = \mathbb{F}^2$ over $\mathbb{F}$]] ($\dim V = 2$) with the linearly independent list $(1_{\mathbb{F}}, 0_{\mathbb{F}}), (1_{\mathbb{F}}, 1_{\mathbb{F}})$ of length $2$ supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Case ($n = 0$)
When $n = \dim V = 0$, [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|existence of a basis]] and [[Proof of Invariance of Basis Length|invariance of basis length]] ensure that every basis of $V$ has length $0$, so the empty list $()$ spans $V$. Because [[Proof that Span is the Smallest Containing Subspace|the span is the smallest containing subspace]], $V = \operatorname{span}(()) = \{0_V\}$. Meanwhile, because $L$ has length $n = 0$, necessarily $L = ()$, which is linearly independent by definition and spans $\{0_V\} = V$. Therefore $L = ()$ is a basis of $V$.

---
### General Case ($n \ge 1$)
Assume henceforth that $n \ge 1$, so $L$ is the list $v_1, \dots, v_n$ of length $n$ in $V$. Because $V$ is finite-dimensional and $v_1, \dots, v_n$ is linearly independent in $V$, [[Proof that Every Linearly Independent List Extends to a Basis|every linearly independent list extends to a basis]], so $v_1, \dots, v_n$ can be extended to a basis $B$ of $V$ by adjoining $r \ge 0$ vectors $w_1, \dots, w_r \in V$ (adjoining zero vectors when $r = 0$, and forming $v_1, \dots, v_n, w_1, \dots, w_r$ when $r \ge 1$).

The resulting basis $B$ has length $n + r$. On the other hand, [[Proof of Invariance of Basis Length|invariance of basis length]] requires every basis of $V$ to have length equal to $\dim V = n$. Equating the lengths yields:
$$
\begin{gather}
n + r = n \tag{1}
\end{gather}
$$
Step 1 forces $r = 0$, meaning zero vectors are adjoined to $v_1, \dots, v_n$ to form $B$. Hence $v_1, \dots, v_n$ coincides with the basis $B$, establishing that $v_1, \dots, v_n$ is a basis of $V$.
$$\textbf{Q.E.D.}$$