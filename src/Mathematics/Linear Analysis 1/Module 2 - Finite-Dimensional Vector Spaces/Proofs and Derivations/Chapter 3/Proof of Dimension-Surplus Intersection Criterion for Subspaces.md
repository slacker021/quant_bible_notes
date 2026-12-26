---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, and let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$. Taking $V = \mathbb{F}^4$ as a [[Proof of Algebraic Properties of Fn|vector space]] over $\mathbb{F}$ ($\dim V = 4$) with $U = V_1 = \{(x_1, x_2, x_3, 0_{\mathbb{F}}) : x_1, x_2, x_3 \in \mathbb{F}\}$, $W = V_2 = \{(x_1, x_2, 0_{\mathbb{F}}, x_4) : x_1, x_2, x_4 \in \mathbb{F}\}$, and $V_3 = \{(x_1, 0_{\mathbb{F}}, x_3, x_4) : x_1, x_3, x_4 \in \mathbb{F}\}$ (each a subspace by the [[Proof of the Subspace Criterion|subspace criterion]], with dimension $3$ from its length-$3$ sublist of the standard basis of $\mathbb{F}^4$; giving $\dim U + \dim W = 6 > 4 = \dim V$, $\dim V_1 + \dim V_2 + \dim V_3 = 9 > 8 = 2\dim V$, and $V_1 \cap V_2 \cap V_3 = \{(x_1, 0_{\mathbb{F}}, 0_{\mathbb{F}}, 0_{\mathbb{F}}) : x_1 \in \mathbb{F}\} \neq \{0_{\mathbb{F}^4}\}$) supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
# 1. Two-Subspace Surplus Bound
Let $U$ and $W$ be arbitrary subspaces of $V$. By [[Proof of Arbitrary Intersections of Subspaces|arbitrary intersections of subspaces]] (non-empty index set $\{1, 2\}$) and the [[Proof that Sum of Subspaces is the Smallest Containing Subspace|sum of subspaces is a subspace]], both $U \cap W$ and $U + W$ are subspaces of $V$. Because $V$ is finite-dimensional, [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional|every subspace of a finite-dimensional vector space is finite-dimensional]], and the [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|existence of a basis]] together with [[Proof of Invariance of Basis Length|invariance of basis length]] ensures that $\dim V$, $\dim U$, $\dim W$, $\dim(U \cap W)$, and $\dim(U + W)$ are well-defined nonnegative integers.

Applying the [[Proof of the Dimension Formula for the Sum of Two Subspaces|dimension formula for the sum of two subspaces]] to $U$ and $W$ gives:
$$
\begin{gather}
\dim(U \cap W) = \dim U + \dim W - \dim(U + W) \tag{1}
\end{gather}
$$
Because $U + W$ is a subspace of $V$, [[Proof of Monotonicity of Subspace Dimension|monotonicity of subspace dimension]] yields $\dim(U + W) \le \dim V$. Substituting this bound into step 1 gives (including the boundary case $\dim V = 0$, where $0 \ge 0 + 0 - 0$):
$$
\begin{gather}
\dim(U \cap W) \ge \dim U + \dim W - \dim V \tag{2}
\end{gather}
$$

Suppose further that $\dim U + \dim W > \dim V$. Because $\dim U, \dim W, \dim V$ are integers, $\dim U + \dim W - \dim V \ge 1$ (which also rules out $\dim V = 0$, since monotonicity would force $0 + 0 > 0$). Step 2 then gives $\dim(U \cap W) \ge 1$. Because the [[Proof of Uniqueness of Basis Classification|empty list is the unique basis]] of $\{0_V\}$, giving $\dim\{0_V\} = 0$, this forces $U \cap W \neq \{0_V\}$ (and since $0_V \in U \cap W$, $U \cap W$ contains a nonzero vector).

---
# 2. Three-Subspace Surplus Bound
Let $V_1, V_2, V_3$ be arbitrary subspaces of $V$. By [[Proof of Arbitrary Intersections of Subspaces|arbitrary intersections of subspaces]] (non-empty index sets $\{1, 2\}$ and $\{1, 2, 3\}$), $V_1 \cap V_2$ and $V_1 \cap V_2 \cap V_3 = (V_1 \cap V_2) \cap V_3$ are subspaces of $V$. As in Part 1, all of $V, V_1, V_2, V_3, V_1 \cap V_2, V_1 \cap V_2 \cap V_3$ are finite-dimensional with well-defined nonnegative integer dimensions.

Applying step 2 of Part 1 to $U = V_1$ and $W = V_2$ yields:
$$
\begin{gather}
\dim(V_1 \cap V_2) \ge \dim V_1 + \dim V_2 - \dim V \tag{3}
\end{gather}
$$
Next, applying step 2 of Part 1 to the two subspaces $U = V_1 \cap V_2$ and $W = V_3$ and combining with step 3 yields (including the boundary case $\dim V = 0$, where $0 \ge 0 + 0 + 0 - 2(0)$):
$$
\begin{align}
\dim(V_1 \cap V_2 \cap V_3) &= \dim\big((V_1 \cap V_2) \cap V_3\big) \\[2mm]
&\ge \dim(V_1 \cap V_2) + \dim V_3 - \dim V \\[2mm]
&\ge (\dim V_1 + \dim V_2 - \dim V) + \dim V_3 - \dim V \\[2mm]
&= \dim V_1 + \dim V_2 + \dim V_3 - 2\dim V \tag{4}
\end{align}
$$

Suppose further that $\dim V_1 + \dim V_2 + \dim V_3 > 2\dim V$. Because $\dim V_1, \dim V_2, \dim V_3, \dim V$ are integers, their difference satisfies $\dim V_1 + \dim V_2 + \dim V_3 - 2\dim V \ge 1$ (which rules out $\dim V = 0$, since monotonicity would force $0 > 0$). Step 4 yields:
$$
\begin{gather}
\dim(V_1 \cap V_2 \cap V_3) \ge \dim V_1 + \dim V_2 + \dim V_3 - 2\dim V \ge 1 \tag{5}
\end{gather}
$$
Because the [[Proof of Uniqueness of Basis Classification|empty list is the unique basis]] of $\{0_V\}$, giving $\dim\{0_V\} = 0$, step 5 forces $V_1 \cap V_2 \cap V_3 \neq \{0_V\}$ (and since $0_V \in V_1 \cap V_2 \cap V_3$, $V_1 \cap V_2 \cap V_3$ contains at least one nonzero vector).
$$\textbf{Q.E.D.}$$
