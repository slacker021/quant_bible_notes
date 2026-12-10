---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, and let $U$ and $W$ be subspaces of $V$ satisfying $U + W = V$. Taking [[Proof of Algebraic Properties of Fn|$V = \mathbb{F}^2$]] over $\mathbb{F}$ with $U = \{(x, 0_{\mathbb{F}}) : x \in \mathbb{F}\}$ and $W = \{(x, x) : x \in \mathbb{F}\}$ (both [[Proof of the Subspace Criterion|subspaces]] satisfying $U + W = V$, with $(1_{\mathbb{F}}, 0_{\mathbb{F}}), (1_{\mathbb{F}}, 1_{\mathbb{F}}) \in U \cup W$ forming a basis of $V$) supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Cases ($V = \{0_V\}$, $U = \{0_V\}$, and $W = \{0_V\}$)
1. **Boundary Case $V = \{0_V\}$:** The empty list $()$ is linearly independent by definition and satisfies [[Proof that Span is the Smallest Containing Subspace|$\operatorname{span}(()) = \{0_V\} = V$]], so $()$ is a basis of $V$ whose entries vacuously belong to $U \cup W$.
2. **Boundary Case $U = \{0_V\}$ (with $V \neq \{0_V\}$):** By [[Proof of Algebraic Properties of Subspace Addition|additive identity of subspace addition]], $V = U + W = \{0_V\} + W = W$. Applying [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|existence of a basis in finite-dimensional vector spaces]] to $V = W$ produces a basis of $V$ whose vectors all belong to $W \subseteq U \cup W$.
3. **Boundary Case $W = \{0_V\}$ (with $V \neq \{0_V\}$):** Symmetrically, [[Proof of Algebraic Properties of Subspace Addition|additive identity of subspace addition]] gives $V = U + \{0_V\} = U$, and [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|existence of a basis in finite-dimensional vector spaces]] yields a basis of $V$ whose vectors all belong to $U \subseteq U \cup W$.

---
### General Case ($U \neq \{0_V\}$ and $W \neq \{0_V\}$)
Assume henceforth that $U \neq \{0_V\}$ and $W \neq \{0_V\}$ (whence $V \neq \{0_V\}$ as well). Because $V$ is finite-dimensional and $U$ and $W$ are subspaces of $V$, [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional|every subspace of a finite-dimensional vector space is finite-dimensional]], so both $U$ and $W$ are finite-dimensional.

Applying [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|existence of a basis in finite-dimensional vector spaces]] separately to $U$ and $W$ provides a basis $u_1, \dots, u_m$ of $U$ and a basis $w_1, \dots, w_n$ of $W$. Because $U \neq \{0_V\}$ and $W \neq \{0_V\}$, neither basis can be empty (otherwise [[Proof that Span is the Smallest Containing Subspace|$\operatorname{span}(()) = \{0_V\}$]]), requiring $m \ge 1$ and $n \ge 1$. Note that $u_1, \dots, u_m \in U \subseteq U \cup W$ and $w_1, \dots, w_n \in W \subseteq U \cup W$.

Form the concatenated list $L$ of length $m + n$ in $V$ given by:
$$
\begin{gather}
u_1, \dots, u_m, w_1, \dots, w_n \tag{1}
\end{gather}
$$
Verify that $L$ spans $V$:
- Because every entry of $L$ lies in $U \cup W \subseteq V$, [[Proof that Span is the Smallest Containing Subspace|span is the smallest containing subspace]], yielding $\operatorname{span}(L) \subseteq V$.
- Conversely, let $v \in V$ be arbitrary. Because $V = U + W$, there exist $u \in U$ and $w \in W$ such that $v = u + w$. Since $u \in U = \operatorname{span}(u_1, \dots, u_m)$ and $w \in W = \operatorname{span}(w_1, \dots, w_n)$, there exist scalars $a_1, \dots, a_m, b_1, \dots, b_n \in \mathbb{F}$ such that $u = a_1 u_1 + \cdots + a_m u_m$ and $w = b_1 w_1 + \cdots + b_n w_n$. Associativity of addition in $V$ gives:
$$
\begin{gather}
v = u + w = a_1 u_1 + \cdots + a_m u_m + b_1 w_1 + \cdots + b_n w_n \in \operatorname{span}(L) \tag{2}
\end{gather}
$$
Because $v \in V$ was arbitrary, step 2 establishes $V \subseteq \operatorname{span}(L)$, and hence $\operatorname{span}(L) = V$.

Applying [[Proof that Every Spanning List Contains a Basis|every spanning list contains a basis]] to the spanning list $L$ of step 1 extracts a sublist $B$ obtained by deleting zero or more vectors from $L$ such that $B$ is a basis of $V$. Because every vector in $L$ belongs to $U \cup W$, every vector in the sublist $B$ belongs to $U \cup W$, completing the proof.
$$\textbf{Q.E.D.}$$
