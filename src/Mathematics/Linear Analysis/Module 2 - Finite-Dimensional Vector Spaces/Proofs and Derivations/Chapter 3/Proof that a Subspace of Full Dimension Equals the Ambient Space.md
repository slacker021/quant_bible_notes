---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$ and dimension $n := \dim V \ge 0$ (well-defined by the [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|existence of a basis]] and [[Proof of Invariance of Basis Length|invariance of basis length]]), and let $U$ be a subspace of $V$ (hence [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional|finite-dimensional]]) satisfying $\dim U = \dim V = n$. Taking $V = \mathbb{F}^2$ [[Proof of Algebraic Properties of Fn|over $\mathbb{F}$]] ($\dim V = 2$) and $U = \operatorname{span}((1_{\mathbb{F}}, 1_{\mathbb{F}}), (1_{\mathbb{F}}, 0_{\mathbb{F}}))$ (a [[Proof that Span is the Smallest Containing Subspace|subspace]] with linearly independent generators of length $2$, giving $\dim U = 2 = \dim V$) supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Case ($n = 0$)
When $n = \dim V = 0$, the [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|existence of a basis]] and [[Proof of Invariance of Basis Length|invariance of basis length]] ensure that $V$ admits a basis of length $0$, which must be the empty list $()$. Since [[Proof that Span is the Smallest Containing Subspace|span is the smallest containing subspace]], $V = \operatorname{span}(()) = \{0_V\}$. Because $U$ is a subspace of $V$, the [[Proof of the Subspace Criterion|subspace criterion]] gives $0_V \in U$, while $U \subseteq V = \{0_V\}$, forcing $U = \{0_V\} = V$.

---
### General Case ($n \ge 1$)
Assume henceforth that $n \ge 1$. Because $U$ is finite-dimensional with $\dim U = n$, the [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|existence of a basis]] and [[Proof of Invariance of Basis Length|invariance of basis length]] furnish a basis $u_1, \dots, u_n$ of $U$ of length $n$. By definition of a basis, $u_1, \dots, u_n$ is linearly independent in $U$ and spans $U$, giving:
$$
\begin{gather}
\operatorname{span}(u_1, \dots, u_n) = U \tag{1}
\end{gather}
$$
Because $U$ is a subspace of $V$, its addition, scalar multiplication, and additive identity $0_V$ coincide with the restrictions of those on $V$. Consequently, $u_1, \dots, u_n$ is also a linearly independent list of length $n = \dim V$ in $V$. Because [[Proof that a Linearly Independent List of Full Dimension is a Basis|a linearly independent list of full dimension is a basis]], $u_1, \dots, u_n$ is a basis of $V$, and in particular spans $V$:
$$
\begin{gather}
\operatorname{span}(u_1, \dots, u_n) = V \tag{2}
\end{gather}
$$
Equivalently, because $U$ is a subspace of $V$ containing $u_1, \dots, u_n$ and [[Proof that Span is the Smallest Containing Subspace|span is the smallest containing subspace]], $\operatorname{span}(u_1, \dots, u_n) \subseteq U \subseteq V$, which together with step 2 (or directly comparing step 1 and step 2) yields $U = V$.
$$\textbf{Q.E.D.}$$