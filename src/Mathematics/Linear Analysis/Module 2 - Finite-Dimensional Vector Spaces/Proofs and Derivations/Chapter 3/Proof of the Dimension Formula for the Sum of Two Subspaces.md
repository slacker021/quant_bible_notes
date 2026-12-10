---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, and let $V_1$ and $V_2$ be subspaces of $V$. Taking $V = \mathbb{F}^3$ as a [[Proof of Algebraic Properties of Fn|vector space over $\mathbb{F}$]] with $V_1 = \{(x, y, 0_{\mathbb{F}}) : x, y \in \mathbb{F}\}$ and $V_2 = \{(0_{\mathbb{F}}, y, z) : y, z \in \mathbb{F}\}$ ([[Proof of the Subspace Criterion|subspaces]] satisfying $V_1 \cap V_2 = \{(0_{\mathbb{F}}, y, 0_{\mathbb{F}}) : y \in \mathbb{F}\}$ and $V_1 + V_2 = \mathbb{F}^3$, so $3 = 2 + 2 - 1$) supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Subspace Verification and Finite-Dimensionality
By [[Proof of Arbitrary Intersections of Subspaces|the intersection property of subspaces]] (with non-empty index set $\{1, 2\}$), $V_1 \cap V_2$ is a subspace of $V$. By [[Proof that Sum of Subspaces is the Smallest Containing Subspace|the subspace property of sums]], $V_1 + V_2$ is a subspace of $V$. Because $V$ is finite-dimensional and $V_1$, $V_2$, $V_1 \cap V_2$, and $V_1 + V_2$ are subspaces of $V$, [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional|every subspace of a finite-dimensional vector space is finite-dimensional]], so all four are finite-dimensional. Consequently, by [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|the existence of bases]] and [[Proof of Invariance of Basis Length|invariance of basis length]], $\dim V_1$, $\dim V_2$, $\dim(V_1 \cap V_2)$, and $\dim(V_1 + V_2)$ are well-defined nonnegative integers.

---
### Boundary Cases
1. **Boundary Case $V_1 = \{0_V\}$ (including $V = \{0_V\}$):** Because $V_2$ is a subspace of $V$, the [[Proof of the Subspace Criterion|subspace criterion]] gives $0_V \in V_2$, so $V_1 \cap V_2 = \{0_V\} \cap V_2 = \{0_V\}$. By [[Proof of Algebraic Properties of Subspace Addition|Proposition 4 of the algebraic properties of subspace addition]], $V_1 + V_2 = \{0_V\} + V_2 = V_2$. By [[Proof of Uniqueness of Basis Classification|the dimension of the zero subspace]], $\dim\{0_V\} = 0$, whence:
$$
\begin{gather}
\dim(V_1 + V_2) = \dim V_2 = 0 + \dim V_2 - 0 = \dim V_1 + \dim V_2 - \dim(V_1 \cap V_2) \tag{1}
\end{gather}
$$
2. **Boundary Case $V_2 = \{0_V\}$:** Symmetrically, $V_1 \cap V_2 = \{0_V\}$ and [[Proof of Algebraic Properties of Subspace Addition|Proposition 4 of the algebraic properties of subspace addition]] yields $V_1 + V_2 = V_1$, giving $\dim(V_1 + V_2) = \dim V_1 = \dim V_1 + 0 - 0 = \dim V_1 + \dim V_2 - \dim(V_1 \cap V_2)$.
3. **Boundary Case $V_1 \cap V_2 = \{0_V\}$ (with $V_1 \neq \{0_V\}$ and $V_2 \neq \{0_V\}$):** Because $V_1$ and $V_2$ are subspaces of the subspace $W := V_1 + V_2$ satisfying $V_1 + V_2 = W$ and $V_1 \cap V_2 = \{0_V\}$, the [[Proof of Intersection Criterion for Direct Sums of Two Subspaces|intersection criterion for direct sums]] establishes $W = V_1 \oplus V_2$. By [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|the existence of bases]], select a basis $B_1$ of $V_1$ of length $\dim V_1$ and a basis $B_2$ of $V_2$ of length $\dim V_2$. By [[Proof of Concatenation of Bases for Direct Sums|concatenation of bases for direct sums]] applied in $W = V_1 \oplus V_2$, the concatenated list $B_1, B_2$ of length $\dim V_1 + \dim V_2$ is a basis of $W = V_1 + V_2$. Combining [[Proof of Invariance of Basis Length|invariance of basis length]] with [[Proof of Uniqueness of Basis Classification|$\dim(V_1 \cap V_2) = \dim\{0_V\} = 0$]] yields:
$$
\begin{gather}
\dim(V_1 + V_2) = \dim V_1 + \dim V_2 = \dim V_1 + \dim V_2 - \dim(V_1 \cap V_2) \tag{2}
\end{gather}
$$
4. **Boundary Cases $V_1 \subseteq V_2$ or $V_2 \subseteq V_1$ (with $V_1 \cap V_2 \neq \{0_V\}$):** If $V_1 \subseteq V_2$, then $V_1 \cap V_2 = V_1$, and because $V_2$ is a subspace of $V$ containing both $V_1$ and $V_2$, the [[Proof that Sum of Subspaces is the Smallest Containing Subspace|minimality of the sum of subspaces]] yields $V_1 + V_2 \subseteq V_2 \subseteq V_1 + V_2$, so $V_1 + V_2 = V_2$; hence $\dim(V_1 + V_2) = \dim V_2 = \dim V_1 + \dim V_2 - \dim V_1 = \dim V_1 + \dim V_2 - \dim(V_1 \cap V_2)$. Symmetrically, if $V_2 \subseteq V_1$, then $V_1 \cap V_2 = V_2$ and $V_1 + V_2 = V_1$, giving $\dim(V_1 + V_2) = \dim V_1 = \dim V_1 + \dim V_2 - \dim(V_1 \cap V_2)$.

---
### General Case ($V_1 \cap V_2 \neq \{0_V\}$, $V_1 \nsubseteq V_2$, and $V_2 \nsubseteq V_1$)
Assume henceforth that $V_1 \cap V_2 \neq \{0_V\}$, $V_1 \nsubseteq V_2$, and $V_2 \nsubseteq V_1$. By [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|the existence of bases]], choose a basis $u_1, \dots, u_m$ of $V_1 \cap V_2$, where $m := \dim(V_1 \cap V_2)$. Because [[Proof that Span is the Smallest Containing Subspace|$\operatorname{span}(()) = \{0_V\}$]] $\neq V_1 \cap V_2$, necessarily $m \ge 1$.

Because $V_1 \cap V_2$ is a subspace of $V_1$ and of $V_2$, its operations and additive identity $0_V$ coincide with the restrictions from $V_1$ and $V_2$, so $u_1, \dots, u_m$ is linearly independent in both $V_1$ and $V_2$.
- By [[Proof that Every Linearly Independent List Extends to a Basis|basis extension]] applied in $V_1$, $u_1, \dots, u_m$ extends to a basis $u_1, \dots, u_m, v_1, \dots, v_j$ of $V_1$. Because $\operatorname{span}(u_1, \dots, u_m) = V_1 \cap V_2 \subsetneq V_1$ (since $V_1 \nsubseteq V_2$), at least one vector is adjoined, forcing $j \ge 1$. By [[Proof of Invariance of Basis Length|invariance of basis length]], $\dim V_1 = m + j$.
- Symmetrically, by [[Proof that Every Linearly Independent List Extends to a Basis|basis extension]] applied in $V_2$, $u_1, \dots, u_m$ extends to a basis $u_1, \dots, u_m, w_1, \dots, w_k$ of $V_2$ with $k \ge 1$ (since $V_2 \nsubseteq V_1$) and $\dim V_2 = m + k$.

Form the combined list $B$ of length $m + j + k$ in $V_1 + V_2$:
$$
\begin{gather}
u_1, \dots, u_m, v_1, \dots, v_j, w_1, \dots, w_k \tag{3}
\end{gather}
$$
Verify that $B$ is a basis of $V_1 + V_2$:

1. **Spanning Property:** Because every entry of $B$ lies in $V_1$ or $V_2$, and [[Proof that Sum of Subspaces is the Smallest Containing Subspace|the sum of subspaces contains each summand]] ($V_1 \subseteq V_1 + V_2$ and $V_2 \subseteq V_1 + V_2$), [[Proof that Span is the Smallest Containing Subspace|the minimality of span]] yields $\operatorname{span}(B) \subseteq V_1 + V_2$. Conversely, because $\operatorname{span}(B)$ is a subspace of $V$ containing $u_1, \dots, u_m, v_1, \dots, v_j$ and $u_1, \dots, u_m, w_1, \dots, w_k$, [[Proof that Span is the Smallest Containing Subspace|minimality of span]] implies $V_1 \subseteq \operatorname{span}(B)$ and $V_2 \subseteq \operatorname{span}(B)$; [[Proof that Sum of Subspaces is the Smallest Containing Subspace|minimality of the sum of subspaces]] then gives $V_1 + V_2 \subseteq \operatorname{span}(B)$. Thus $\operatorname{span}(B) = V_1 + V_2$.
2. **Linear Independence:** Suppose scalars $a_1, \dots, a_m, b_1, \dots, b_j, c_1, \dots, c_k \in \mathbb{F}$ satisfy:
$$
\begin{gather}
a_1 u_1 + \cdots + a_m u_m + b_1 v_1 + \cdots + b_j v_j + c_1 w_1 + \cdots + c_k w_k = 0_V \tag{4}
\end{gather}
$$
Define $x := a_1 u_1 + \cdots + a_m u_m + b_1 v_1 + \cdots + b_j v_j \in V_1$ and $y := c_1 w_1 + \cdots + c_k w_k \in V_2$. Step 4 reads $x + y = 0_V$, so adding [[Proof of Elementary Arithmetic Properties of Vector Spaces|$-x = (-1_{\mathbb{F}})x$]] (which lies in $V_1$ by the [[Proof of the Subspace Criterion|subspace criterion]]) gives $y = -x \in V_1$. Hence $y \in V_1 \cap V_2 = \operatorname{span}(u_1, \dots, u_m)$, providing scalars $d_1, \dots, d_m \in \mathbb{F}$ such that $c_1 w_1 + \cdots + c_k w_k = y = d_1 u_1 + \cdots + d_m u_m$. Adding $-y = (-d_1)u_1 + \cdots + (-d_m)u_m$ yields:
$$
\begin{gather}
(-d_1)u_1 + \cdots + (-d_m)u_m + c_1 w_1 + \cdots + c_k w_k = 0_V \tag{5}
\end{gather}
$$
Because $u_1, \dots, u_m, w_1, \dots, w_k$ is a basis of $V_2$ (and hence linearly independent), step 5 forces $c_1 = \cdots = c_k = 0_{\mathbb{F}}$ (and $-d_1 = \cdots = -d_m = 0_{\mathbb{F}}$). Applying [[Proof of Elementary Arithmetic Properties of Vector Spaces|the zero-scalar property]] eliminates the $w$-terms from step 4, leaving:
$$
\begin{gather}
a_1 u_1 + \cdots + a_m u_m + b_1 v_1 + \cdots + b_j v_j = 0_V \tag{6}
\end{gather}
$$
Because $u_1, \dots, u_m, v_1, \dots, v_j$ is a basis of $V_1$ (and hence linearly independent), step 6 forces $a_1 = \cdots = a_m = 0_{\mathbb{F}}$ and $b_1 = \cdots = b_j = 0_{\mathbb{F}}$. Thus $B$ is linearly independent.

Because $B$ in step 3 is a basis of $V_1 + V_2$ of length $m + j + k$, [[Proof of Invariance of Basis Length|invariance of basis length]] establishes:
$$
\begin{gather}
\dim(V_1 + V_2) = m + j + k = (m + j) + (m + k) - m = \dim V_1 + \dim V_2 - \dim(V_1 \cap V_2) \tag{7}
\end{gather}
$$
Step 1, step 2, the nested inclusion cases, and step 7 establish the dimension formula in all cases.
$$\textbf{Q.E.D.}$$