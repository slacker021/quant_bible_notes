---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, and let $u_1, \dots, u_m$ be a linearly independent list of length $m \ge 0$ in $V$ (where $m = 0$ denotes the empty list $()$). Because $V$ is finite-dimensional, there exists a finite spanning list $w_1, \dots, w_n$ of length $n \ge 0$ in $V$ satisfying $\operatorname{span}(w_1, \dots, w_n) = V$. Taking [[Proof of Algebraic Properties of Fn|$V = \mathbb{F}^2$]] over $\mathbb{F}$ with $u_1 = (1_{\mathbb{F}}, 1_{\mathbb{F}})$ (linearly independent by [[Proof of Elementary Characterizations of Linear Independence|the elementary characterization of linear independence]]) and spanning list $w_1 = (1_{\mathbb{F}}, 0_{\mathbb{F}}), w_2 = (0_{\mathbb{F}}, 1_{\mathbb{F}})$ confirms non-vacuity and non-degeneracy.

---
### Boundary Cases ($V = \{0_V\}$ and $m = 0$)
1. **Boundary Case $V = \{0_V\}$:** If $m \ge 1$, then $u_1 \in V = \{0_V\}$ forces $u_1 = 0_V$. Yet by [[Proof of Elementary Characterizations of Linear Independence|the sublist property of linear independence]], the length-$1$ sublist $u_1$ of $u_1, \dots, u_m$ is linearly independent, contradicting [[Proof of Elementary Characterizations of Linear Independence|the nonzero requirement for linearly independent lists]] (which requires $u_1 \neq 0_V$). Hence $m = 0$, so the given list is the empty list $()$. Because $()$ is linearly independent by definition and [[Proof that Span is the Smallest Containing Subspace|$\operatorname{span}(()) = \{0_V\} = V$]], $()$ is already a basis of $V$, extending itself by adjoining zero vectors.
2. **Boundary Case $m = 0$ (with $V \neq \{0_V\}$):** Here the given linearly independent list is the empty list $()$. By [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|the existence of a basis in finite-dimensional vector spaces]], $V$ possesses a basis $B$. Appending all entries of $B$ to $()$ yields $B$ itself, extending $()$ to a basis of $V$.

---
### General Extension via Sequential Pruning ($m \ge 1$)
Assume henceforth that $m \ge 1$. Because $u_1$ is a length-$1$ sublist of $u_1, \dots, u_m$, [[Proof of Elementary Characterizations of Linear Independence|the elementary characterizations of linear independence]] guarantee $u_1 \neq 0_V$, so $V \neq \{0_V\}$. Consequently, the spanning list $w_1, \dots, w_n$ of $V$ cannot be empty (otherwise $V = \operatorname{span}(()) = \{0_V\}$ by [[Proof that Span is the Smallest Containing Subspace|the span of the empty list]]), forcing $n \ge 1$.

Form the concatenated list $L$ of length $m + n$ given by:
$$
\begin{gather}
u_1, \dots, u_m, w_1, \dots, w_n \tag{1}
\end{gather}
$$
Because every entry of $L$ lies in $V$, [[Proof that Span is the Smallest Containing Subspace|the minimality of span]] gives $\operatorname{span}(L) \subseteq V$. Conversely, because $\operatorname{span}(L)$ is a subspace of $V$ containing $w_1, \dots, w_n$, [[Proof that Span is the Smallest Containing Subspace|minimality]] yields:
$$
\begin{gather}
V = \operatorname{span}(w_1, \dots, w_n) \subseteq \operatorname{span}(L) \tag{2}
\end{gather}
$$
Step 2 establishes $\operatorname{span}(L) = V$, so $L$ spans $V$.

Apply [[Proof that Every Spanning List Contains a Basis|the sequential pruning algorithm]] to the spanning list $L$ of step 1. Let $z_1, \dots, z_{m+n}$ denote the entries of $L$ (with $z_k := u_k$ for $1 \le k \le m$ and $z_{m+j} := w_j$ for $1 \le j \le n$), and let $B_0 := (), B_1, \dots, B_{m+n}$ be the lists constructed recursively by retaining $z_k$ if $z_k \notin \operatorname{span}(B_{k-1})$ and removing $z_k$ if $z_k \in \operatorname{span}(B_{k-1})$. By [[Proof that Every Spanning List Contains a Basis|the spanning list pruning theorem]], $B_{m+n}$ is a basis of $V$.

It remains to prove that none of $u_1, \dots, u_m$ is removed during the first $m$ steps. Define $E \subseteq \mathbb{N}$ to be the set of positive integers $k \in \mathbb{N}$ such that either $k > m$, or $k \le m$ and $B_k$ equals the intact prefix $u_1, \dots, u_k$:

- **Base Case ($k = 1$):** By [[Proof of Elementary Characterizations of Linear Independence|the elementary characterizations of linear independence]], $u_1 \neq 0_V$. Since $B_0 = ()$ satisfies [[Proof that Span is the Smallest Containing Subspace|$\operatorname{span}(B_0) = \operatorname{span}(()) = \{0_V\}$]], $u_1 \notin \operatorname{span}(B_0)$. The algorithm therefore retains $u_1$, yielding $B_1 = u_1$ and placing $1 \in E$.
- **Inductive Step:** Fix $k \in E$. If $k + 1 > m$, then $k + 1 \in E$ directly. Suppose instead that $k + 1 \le m$, so $1 \le k < m$ and $k \in E$ gives $B_k = u_1, \dots, u_k$. By [[Proof of Elementary Characterizations of Linear Independence|the sublist property of linear independence]], both $u_1, \dots, u_k$ and $u_1, \dots, u_k, u_{k+1}$ are sublists of the linearly independent list $u_1, \dots, u_m$, and hence both are linearly independent. Applying [[Proof of Elementary Characterizations of Linear Independence|the linear dependence lemma]] forces:
$$
\begin{gather}
u_{k+1} \notin \operatorname{span}(u_1, \dots, u_k) = \operatorname{span}(B_k) \tag{3}
\end{gather}
$$
By step 3, the algorithm retains $u_{k+1}$, yielding $B_{k+1} = u_1, \dots, u_k, u_{k+1}$ and placing $k + 1 \in E$.

By [[Proof that Induction Works|mathematical induction]], $E = \mathbb{N}$. Specializing $E = \mathbb{N}$ to $k = m \in \mathbb{N}$ establishes $B_m = u_1, \dots, u_m$. Because the subsequent steps $k = m + 1, \dots, m + n$ only append a sublist $\tilde{w}_1, \dots, \tilde{w}_r$ ($0 \le r \le n$) of $w_1, \dots, w_n$ after $B_m$ without altering $B_m$, the terminal basis $B_{m+n}$ of $V$ takes the form $u_1, \dots, u_m, \tilde{w}_1, \dots, \tilde{w}_r$, extending $u_1, \dots, u_m$ to a basis of $V$.
$$\textbf{Q.E.D.}$$
