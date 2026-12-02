---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with unique additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), and let $U$ be a subspace of $V$. Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with basis $(1_{\mathbb{F}}, 0_{\mathbb{F}}), (0_{\mathbb{F}}, 1_{\mathbb{F}})$ ($\dim V = 2$) and the subspace $U = \{(x, 0_{\mathbb{F}}) : x \in \mathbb{F}\}$ ([[Proof of the Subspace Criterion]], having basis $(1_{\mathbb{F}}, 0_{\mathbb{F}})$ and $\dim U = 1 \le 2$) supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Finite-Dimensionality of $U$ and Well-Definedness of Dimension
Because $V$ is finite-dimensional and $U$ is a subspace of $V$, [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional]] guarantees that $U$ is finite-dimensional. By [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces]] and [[Proof of Invariance of Basis Length]], both $U$ and $V$ possess bases and all bases of a given finite-dimensional space share the same nonnegative integer length, so $\dim U \ge 0$ and $\dim V \ge 0$ are well-defined.

---
### Boundary Cases ($V = \{0_V\}$ and $U = \{0_V\}$)
1. **Boundary Case $V = \{0_V\}$:** Because $U$ is a subspace of $V$, [[Proof of the Subspace Criterion]] gives $0_V \in U$, while $U \subseteq V = \{0_V\}$, forcing $U = \{0_V\}$. By [[Proof of Uniqueness of Basis Classification]], the empty list $()$ of length $0$ is the unique basis of $\{0_V\}$, yielding $\dim U = 0 \le 0 = \dim V$.
2. **Boundary Case $U = \{0_V\}$ (with $V \neq \{0_V\}$):** Again [[Proof of Uniqueness of Basis Classification]] establishes $\dim U = 0$. Meanwhile, because $\operatorname{span}(()) = \{0_V\} \neq V$ by [[Proof that Span is the Smallest Containing Subspace]], any basis of $V$ (guaranteed to exist by [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces]]) has positive length $\dim V \ge 1$, yielding $\dim U = 0 < 1 \le \dim V$.

---
### General Case ($U \neq \{0_V\}$, hence $V \neq \{0_V\}$)
Assume henceforth that $U \neq \{0_V\}$, which implies $V \neq \{0_V\}$. By [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces]] and [[Proof of Invariance of Basis Length]], $U$ possesses a basis $u_1, \dots, u_m$ of length $m = \dim U$ and $V$ possesses a basis $v_1, \dots, v_n$ of length $n = \dim V$. Because $\operatorname{span}(()) = \{0_V\}$ by [[Proof that Span is the Smallest Containing Subspace]] while $U \neq \{0_V\}$ and $V \neq \{0_V\}$, necessarily $m \ge 1$ and $n \ge 1$.

Because $U$ is a subspace of $V$, its addition, scalar multiplication, and additive identity $0_V$ coincide with the restrictions of those operations on $V$. Consequently, any scalars $a_1, \dots, a_m \in \mathbb{F}$ satisfying $a_1 u_1 + \cdots + a_m u_m = 0_V$ in $V$ satisfy the identical relation in $U$, forcing $a_1 = \cdots = a_m = 0_{\mathbb{F}}$; thus $u_1, \dots, u_m$ is linearly independent in $V$. On the other hand, because $v_1, \dots, v_n$ is a basis of $V$, it spans $V$. Applying [[Proof that Length of Linearly Independent List is at Most Length of Spanning List]] in the finite-dimensional space $V$ yields:
$$
\begin{gather}
\dim U = m \le n = \dim V \tag{1}
\end{gather}
$$
Step 1 establishes $\dim U \le \dim V$.
$$\textbf{Q.E.D.}$$