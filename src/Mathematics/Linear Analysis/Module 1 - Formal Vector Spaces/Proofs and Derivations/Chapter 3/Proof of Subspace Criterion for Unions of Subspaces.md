---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative [[Proof of Uniqueness of Additive Identity and Inverses|identity]] $1_{\mathbb{F}}$, and let $V$ be a vector space over $\mathbb{F}$ with unique additive identity $0_V \in V$. Taking $V = \mathbb{F}$ [[Proof of Algebraic Properties of Fn|over]] $\mathbb{F}$ with subspaces $U_1 = \{0_{\mathbb{F}}\}$ and $U_2 = U_3 = \mathbb{F}$ provides a non-degenerate witness satisfying the hypotheses of both propositions simultaneously.

---
# Proposition 1
Let $U_1$ and $U_2$ be subspaces of $V$, and set $U := U_1 \cup U_2$.

### Forward Direction
Assume that $U = U_1 \cup U_2$ is a subspace of $V$. Suppose, for the sake of contradiction, that neither $U_1 \subseteq U_2$ nor $U_2 \subseteq U_1$ holds. Then the set differences $U_1 \setminus U_2$ and $U_2 \setminus U_1$ are both non-empty, allowing the selection of vectors:
$$
\begin{gather}
u_1 \in U_1 \setminus U_2 \quad \text{and} \quad u_2 \in U_2 \setminus U_1 \tag{1}
\end{gather}
$$
Because $u_1, u_2 \in U_1 \cup U_2 = U$ and $U$ [[Proof of the Subspace Criterion|is a subspace]] of $V$, it follows that $u_1 + u_2 \in U = U_1 \cup U_2$. Consequently, at least one of $u_1 + u_2 \in U_1$ or $u_1 + u_2 \in U_2$ must hold:
- If $u_1 + u_2 \in U_1$, then since $u_1 \in U_1$ and $U_1$ is a subspace of $V$, the [[Proof of the Subspace Criterion|subspace criterion]] together with Proposition 3 of [[Proof of Elementary Arithmetic Properties of Vector Spaces|vector space arithmetic properties]] yields $-u_1 = (-1_{\mathbb{F}})u_1 \in U_1$. Additive closure in $U_1$ then gives:
$$
\begin{gather}
u_2 = (u_1 + u_2) + (-u_1) \in U_1 \tag{2}
\end{gather}
$$
Step 2 contradicts $u_2 \notin U_1$ in step 1.
- If $u_1 + u_2 \in U_2$, the symmetric argument yields $-u_2 = (-1_{\mathbb{F}})u_2 \in U_2$, and additive closure in $U_2$ gives:
$$
\begin{gather}
u_1 = (u_1 + u_2) + (-u_2) \in U_2 \tag{3}
\end{gather}
$$
Step 3 contradicts $u_1 \notin U_2$ in step 1.

Both alternatives lead to a contradiction; hence $U_1 \subseteq U_2$ or $U_2 \subseteq U_1$.

### Converse Direction
Conversely, assume that $U_1 \subseteq U_2$ or $U_2 \subseteq U_1$. If $U_1 \subseteq U_2$, then $U_1 \cup U_2 = U_2$; if $U_2 \subseteq U_1$, then $U_1 \cup U_2 = U_1$. Because both $U_1$ and $U_2$ are subspaces of $V$ by hypothesis, $U_1 \cup U_2$ is a subspace of $V$ in either case.

---
# Proposition 2
Let $U_1, U_2, U_3$ be subspaces of $V$, and set $U := U_1 \cup U_2 \cup U_3$.

### Forward Direction
Assume that $U = U_1 \cup U_2 \cup U_3$ is a subspace of $V$. Suppose, for the sake of contradiction, that no single subspace among $U_1, U_2, U_3$ contains both of the other two.

First, no subspace among $U_1, U_2, U_3$ is contained in the union of the other two. Indeed, if $U_1 \subseteq U_2 \cup U_3$, then $U = U_1 \cup U_2 \cup U_3 = U_2 \cup U_3$. Because $U$ is a subspace of $V$, Proposition 1 implies that either $U_2 \subseteq U_3$ (whence $U_1 \subseteq U_2 \cup U_3 = U_3$, so $U_3$ contains both $U_1$ and $U_2$) or $U_3 \subseteq U_2$ (whence $U_1 \subseteq U_2 \cup U_3 = U_2$, so $U_2$ contains both $U_1$ and $U_3$), contradicting the assumption. By symmetry of the indices, neither $U_2 \subseteq U_1 \cup U_3$ nor $U_3 \subseteq U_1 \cup U_2$ can hold either.

Consequently, the difference sets $U_1 \setminus (U_2 \cup U_3)$ and $U_2 \setminus (U_1 \cup U_3)$ are non-empty, so there exist vectors:
$$
\begin{gather}
u_1 \in U_1 \setminus (U_2 \cup U_3) \quad \text{and} \quad u_2 \in U_2 \setminus (U_1 \cup U_3) \tag{4}
\end{gather}
$$
Because $u_1, u_2 \in U$ and $U$ [[Proof of the Subspace Criterion|is a subspace of]] $V$ and Proposition 3 of [[Proof of Elementary Arithmetic Properties of Vector Spaces|vector space arithmetic properties]] ensure that $-u_2 = (-1_{\mathbb{F}})u_2 \in U$, and therefore both $u_1 + u_2 \in U$ and $u_1 - u_2 \in U$: 
1. **Exclusion of $u_1 + u_2$ from $U_1$ and $U_2$:** If $u_1 + u_2 \in U_1$, then since $-u_1 \in U_1$, additive closure in $U_1$ gives $u_2 = (u_1 + u_2) + (-u_1) \in U_1$, contradicting step 4. If $u_1 + u_2 \in U_2$, then since $-u_2 \in U_2$, additive closure in $U_2$ gives $u_1 = (u_1 + u_2) + (-u_2) \in U_2$, contradicting step 4. Because $u_1 + u_2 \in U = U_1 \cup U_2 \cup U_3$, it follows that $u_1 + u_2 \in U_3$.
2. **Exclusion of $u_1 - u_2$ from $U_1$ and $U_2$:** If $u_1 - u_2 \in U_1$, then since $u_1 \in U_1$ and $-(u_1 - u_2) = (-1_{\mathbb{F}})(u_1 - u_2) \in U_1$, additive closure in $U_1$ gives $u_2 = u_1 + (-(u_1 - u_2)) \in U_1$, contradicting step 4. If $u_1 - u_2 \in U_2$, then since $u_2 \in U_2$, additive closure in $U_2$ gives $u_1 = (u_1 - u_2) + u_2 \in U_2$, contradicting step 4. Because $u_1 - u_2 \in U = U_1 \cup U_2 \cup U_3$, it follows that $u_1 - u_2 \in U_3$.

Because $U_3$ [[Proof of the Subspace Criterion|is a subspace of]] $V$ containing both $u_1 + u_2$ and $u_1 - u_2$, the vector space axioms, and Proposition 3 of [[Proof of Elementary Arithmetic Properties of Vector Spaces|vector space arithmetic]] yield:
$$
\begin{align}
(u_1 + u_2) + (u_1 - u_2) &= (u_1 + u_1) + (u_2 + (-u_2)) \\[2mm]
&= (1_{\mathbb{F}} u_1 + 1_{\mathbb{F}} u_1) + 0_V \\[2mm]
&= (1_{\mathbb{F}} + 1_{\mathbb{F}})u_1 \in U_3 \tag{5}
\end{align}
$$
Set $2 := 1_{\mathbb{F}} + 1_{\mathbb{F}} \in \mathbb{F}$. Because $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$, the characteristic condition $1_{\mathbb{F}} + 1_{\mathbb{F}} \neq 0_{\mathbb{F}}$ holds, so $2$ possesses a multiplicative inverse $2^{-1} \in \mathbb{F}$. Applying scalar closure in $U_3$ to step 5 with scalar $2^{-1}$ produces:
$$
\begin{gather}
u_1 = 1_{\mathbb{F}} u_1 = (2^{-1} \cdot 2)u_1 = 2^{-1}(2u_1) \in U_3 \tag{6}
\end{gather}
$$
Step 6 contradicts $u_1 \notin U_2 \cup U_3$ in step 4. Therefore, at least one of $U_1, U_2, U_3$ contains the other two.

### Converse Direction
Conversely, assume that some subspace $U_k$ ($k \in \{1, 2, 3\}$) contains both of the remaining two subspaces. Then every element of $U_1 \cup U_2 \cup U_3$ belongs to $U_k$, giving $U_1 \cup U_2 \cup U_3 = U_k$, which is a subspace of $V$ by hypothesis.
$$\textbf{Q.E.D.}$$