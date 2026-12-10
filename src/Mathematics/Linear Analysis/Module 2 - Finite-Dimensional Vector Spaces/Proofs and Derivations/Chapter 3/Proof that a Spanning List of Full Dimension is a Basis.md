---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$ and dimension $n := \dim V \ge 0$ (well-defined since [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|every finite-dimensional vector space has a basis]] and [[Proof of Invariance of Basis Length|all bases have the same length]]), and let $L$ be a spanning list of length $n$ in $V$ (denoting $()$ when $n = 0$, and $v_1, \dots, v_n$ when $n \ge 1$). Taking the vector space [[Proof of Algebraic Properties of Fn|$V = \mathbb{F}^2$]] over $\mathbb{F}$ ($\dim V = 2$) with the spanning list $(1_{\mathbb{F}}, 0_{\mathbb{F}}), (1_{\mathbb{F}}, 1_{\mathbb{F}})$ of length $2$ supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Case ($n = 0$)
When $n = \dim V = 0$, the list $L$ has length $0$ and is therefore the empty list $()$. Because $()$ spans $V$ by hypothesis, the fact that [[Proof that Span is the Smallest Containing Subspace|span is the smallest containing subspace]] yields $V = \operatorname{span}(()) = \{0_V\}$. Meanwhile, $()$ is linearly independent by definition. Hence $L = ()$ is a basis of $V$.

---
### General Case ($n \ge 1$)
Assume henceforth that $n \ge 1$, so $L$ is the spanning list $v_1, \dots, v_n$ of length $n$ in $V$. Since [[Proof that Every Spanning List Contains a Basis|every spanning list contains a basis]], $v_1, \dots, v_n$ can be reduced to a basis $B$ of $V$ by deleting $r \ge 0$ vectors from $v_1, \dots, v_n$.

The resulting basis $B$ has length $n - r$. On the other hand, [[Proof of Invariance of Basis Length|invariance of basis length]] requires every basis of $V$ to have length equal to $\dim V = n$. Equating the lengths yields:
$$
\begin{gather}
n - r = n \tag{1}
\end{gather}
$$
Step 1 forces $r = 0$, meaning zero vectors are deleted from $v_1, \dots, v_n$ to form $B$. Hence $v_1, \dots, v_n$ coincides with the basis $B$, proving that $v_1, \dots, v_n$ is a basis of $V$.
$$\textbf{Q.E.D.}$$