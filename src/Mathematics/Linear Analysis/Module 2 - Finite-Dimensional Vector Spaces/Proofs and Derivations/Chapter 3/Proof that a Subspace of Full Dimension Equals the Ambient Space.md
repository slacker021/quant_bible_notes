---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with unique additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and dimension $n := \dim V \ge 0$ (well-defined by [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces]] and [[Proof of Invariance of Basis Length]]), and let $U$ be a subspace of $V$ (hence finite-dimensional by [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional]]) satisfying $\dim U = \dim V = n$. Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]], $\dim V = 2$) and $U = \operatorname{span}((1_{\mathbb{F}}, 1_{\mathbb{F}}), (1_{\mathbb{F}}, 0_{\mathbb{F}}))$ (a subspace by [[Proof that Span is the Smallest Containing Subspace]] with linearly independent generators of length $2$, giving $\dim U = 2 = \dim V$) supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Case ($n = 0$)
When $n = \dim V = 0$, [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces]] and [[Proof of Invariance of Basis Length]] ensure that $V$ admits a basis of length $0$, which must be the empty list $()$. By [[Proof that Span is the Smallest Containing Subspace]], $V = \operatorname{span}(()) = \{0_V\}$. Because $U$ is a subspace of $V$, [[Proof of the Subspace Criterion]] gives $0_V \in U$, while $U \subseteq V = \{0_V\}$, forcing $U = \{0_V\} = V$.

---
### General Case ($n \ge 1$)
Assume henceforth that $n \ge 1$. Because $U$ is finite-dimensional with $\dim U = n$, [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces]] and [[Proof of Invariance of Basis Length]] furnish a basis $u_1, \dots, u_n$ of $U$ of length $n$. By definition of a basis, $u_1, \dots, u_n$ is linearly independent in $U$ and spans $U$, giving:
$$
\begin{gather}
\operatorname{span}(u_1, \dots, u_n) = U \tag{1}
\end{gather}
$$
Because $U$ is a subspace of $V$, its addition, scalar multiplication, and additive identity $0_V$ coincide with the restrictions of those on $V$. Consequently, $u_1, \dots, u_n$ is also a linearly independent list of length $n = \dim V$ in $V$. Applying [[Proof that a Linearly Independent List of Full Dimension is a Basis]] to $u_1, \dots, u_n$ in $V$ establishes that $u_1, \dots, u_n$ is a basis of $V$, and in particular spans $V$:
$$
\begin{gather}
\operatorname{span}(u_1, \dots, u_n) = V \tag{2}
\end{gather}
$$
Equivalently, because $U$ is a subspace of $V$ containing $u_1, \dots, u_n$, [[Proof that Span is the Smallest Containing Subspace]] guarantees $\operatorname{span}(u_1, \dots, u_n) \subseteq U \subseteq V$, which together with step 2 (or directly comparing step 1 and step 2) yields $U = V$.
$$\textbf{Q.E.D.}$$