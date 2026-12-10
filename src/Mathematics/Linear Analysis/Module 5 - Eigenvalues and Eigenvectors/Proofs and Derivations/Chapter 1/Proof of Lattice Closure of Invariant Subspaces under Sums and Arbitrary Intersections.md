---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]], let $V$ be a vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|additive identity]] $0_V \in V$, and let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]] on $V$. Taking $V = \mathbb{F}^3$ [[Proof of Algebraic Properties of Fn|over $\mathbb{F}$]] with $T(x_1, x_2, x_3) := (x_1, 2x_2, 0_{\mathbb{F}})$, $V_1 := \operatorname{span}(e_1)$, $V_2 := \operatorname{span}(e_2)$, and $\{U_\alpha\}_{\alpha \in \{1, 2\}} := \{\operatorname{span}(e_1, e_2),\, \operatorname{span}(e_2, e_3)\}$—where $V_1 + V_2 = \operatorname{span}(e_1, e_2)$ and $U_1 \cap U_2 = \operatorname{span}(e_2)$ are both $T$-invariant—supplies an explicit non-degenerate witness satisfying the hypotheses of both parts simultaneously.

---
### Part 1 (Closure under Finite Sums)
Let $m \ge 1$ be a positive integer and let $V_1, \dots, V_m$ be subspaces of $V$ that are invariant under $T$. By the [[Proof that Sum of Subspaces is the Smallest Containing Subspace|subspace property of sums]] and [[Proof of Algebraic Properties of Subspace Addition|algebraic properties of subspace addition]], the sum $W := V_1 + \cdots + V_m$ is a subspace of $V$.

Let $w \in W$ be arbitrary. By the [[Chapter 3 - Subspaces, Sums, and Direct Sums|definition of subspace addition]], there exist vectors $v_1 \in V_1, \dots, v_m \in V_m$ such that:
$$
\begin{gather}
w = v_1 + \cdots + v_m. \tag{1}
\end{gather}
$$
Applying $T$ to step 1 and invoking [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of linear combinations by linear maps]] gives:
$$
\begin{gather}
Tw = T(v_1 + \cdots + v_m) = Tv_1 + \cdots + Tv_m. \tag{2}
\end{gather}
$$
Because each $V_k$ is invariant under $T$ and $v_k \in V_k$, it follows that $Tv_k \in V_k$ for every $k \in \{1, \dots, m\}$. Therefore the right-hand side of step 2 is a sum of vectors drawn from $V_1, \dots, V_m$, placing $Tw \in V_1 + \cdots + V_m = W$. Hence $V_1 + \cdots + V_m$ is invariant under $T$.

---
### Part 2 (Closure under Arbitrary Intersections)
Let $A$ be a nonempty index set and let $\{U_\alpha\}_{\alpha \in A}$ be a collection of subspaces of $V$ each invariant under $T$. Because [[Proof of Arbitrary Intersections of Subspaces|arbitrary intersections of subspaces are subspaces]], the intersection $U := \bigcap_{\alpha \in A} U_\alpha$ is a subspace of $V$.

Let $u \in U$ be arbitrary. By definition of set intersection, $u \in U_\alpha$ for every $\alpha \in A$. Because each $U_\alpha$ is invariant under $T$, this implies:
$$
\begin{gather}
Tu \in U_\alpha \qquad \text{for every } \alpha \in A. \tag{3}
\end{gather}
$$
Step 3 places $Tu$ in every member of the collection $\{U_\alpha\}_{\alpha \in A}$, whence $Tu \in \bigcap_{\alpha \in A} U_\alpha = U$. Because $u \in U$ was arbitrary, $U = \bigcap_{\alpha \in A} U_\alpha$ is invariant under $T$.
$$\textbf{Q.E.D.}$$