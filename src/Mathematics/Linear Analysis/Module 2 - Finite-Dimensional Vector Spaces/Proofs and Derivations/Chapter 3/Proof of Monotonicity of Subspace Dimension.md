---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, and let $U$ be a subspace of $V$. Taking $V = \mathbb{F}^2$ [[Proof of Algebraic Properties of Fn|over $\mathbb{F}$]] with basis $(1_{\mathbb{F}}, 0_{\mathbb{F}}), (0_{\mathbb{F}}, 1_{\mathbb{F}})$ ($\dim V = 2$) and the [[Proof of the Subspace Criterion|subspace]] $U = \{(x, 0_{\mathbb{F}}) : x \in \mathbb{F}\}$ (having basis $(1_{\mathbb{F}}, 0_{\mathbb{F}})$ and $\dim U = 1 \le 2$) supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Finite-Dimensionality of $U$ and Well-Definedness of Dimension
Because $V$ is finite-dimensional and $U$ is a subspace of $V$, $U$ is [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional|finite-dimensional]]. Since every finite-dimensional vector space [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|possesses a basis]] and all bases of a given space [[Proof of Invariance of Basis Length|share the same nonnegative integer length]], both $U$ and $V$ possess bases and $\dim U \ge 0$ and $\dim V \ge 0$ are well-defined.

---
### Boundary Cases ($V = \{0_V\}$ and $U = \{0_V\}$)
1. **Boundary Case $V = \{0_V\}$:** Because $U$ is a subspace of $V$, the [[Proof of the Subspace Criterion|subspace criterion]] gives $0_V \in U$, while $U \subseteq V = \{0_V\}$, forcing $U = \{0_V\}$. By [[Proof of Uniqueness of Basis Classification|the uniqueness of basis classification]], the empty list $()$ of length $0$ is the unique basis of $\{0_V\}$, yielding $\dim U = 0 \le 0 = \dim V$.
2. **Boundary Case $U = \{0_V\}$ (with $V \neq \{0_V\}$):** Again, [[Proof of Uniqueness of Basis Classification|the uniqueness of basis classification]] establishes $\dim U = 0$. Meanwhile, because [[Proof that Span is the Smallest Containing Subspace|$\operatorname{span}(()) = \{0_V\}$]] $\neq V$, any basis of $V$ (which [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|exists]] since $V$ is finite-dimensional) has positive length $\dim V \ge 1$, yielding $\dim U = 0 < 1 \le \dim V$.

---
### General Case ($U \neq \{0_V\}$, hence $V \neq \{0_V\}$)
Assume henceforth that $U \neq \{0_V\}$, which implies $V \neq \{0_V\}$. By [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|existence of a basis]] and [[Proof of Invariance of Basis Length|invariance of basis length]], $U$ possesses a basis $u_1, \dots, u_m$ of length $m = \dim U$ and $V$ possesses a basis $v_1, \dots, v_n$ of length $n = \dim V$. Because [[Proof that Span is the Smallest Containing Subspace|$\operatorname{span}(()) = \{0_V\}$]] while $U \neq \{0_V\}$ and $V \neq \{0_V\}$, necessarily $m \ge 1$ and $n \ge 1$.

Because $U$ is a subspace of $V$, its addition, scalar multiplication, and additive identity $0_V$ coincide with the restrictions of those operations on $V$. Consequently, any scalars $a_1, \dots, a_m \in \mathbb{F}$ satisfying $a_1 u_1 + \cdots + a_m u_m = 0_V$ in $V$ satisfy the identical relation in $U$, forcing $a_1 = \cdots = a_m = 0_{\mathbb{F}}$; thus $u_1, \dots, u_m$ is linearly independent in $V$. On the other hand, because $v_1, \dots, v_n$ is a basis of $V$, it spans $V$. Since [[Proof that Length of Linearly Independent List is at Most Length of Spanning List|every linearly independent list is at most as long as any spanning list]] in the finite-dimensional space $V$, we obtain:
$$
\begin{gather}
\dim U = m \le n = \dim V \tag{1}
\end{gather}
$$
Step 1 establishes $\dim U \le \dim V$.
$$\textbf{Q.E.D.}$$