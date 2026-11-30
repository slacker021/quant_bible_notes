---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with unique additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), and let $U$ be a subspace of $V$. Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) and $U = \{(x, 0_{\mathbb{F}}) : x \in \mathbb{F}\}$ (a subspace by [[Proof of the Subspace Criterion]], admitting the complementary subspace $W = \{(0_{\mathbb{F}}, y) : y \in \mathbb{F}\}$) supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Cases ($V = \{0_V\}$, $U = \{0_V\}$, and $U = V$)
1. **Boundary Case $V = \{0_V\}$:** Because $U$ is a subspace of $V$, [[Proof of the Subspace Criterion]] gives $0_V \in U \subseteq \{0_V\}$, forcing $U = \{0_V\}$. Setting $W := \{0_V\}$ (a subspace of $V$ by [[Proof of the Subspace Criterion]]) gives $U + W = \{0_V\} + \{0_V\} = \{0_V\} = V$ (Proposition 4 of [[Proof of Algebraic Properties of Subspace Addition]]) and $U \cap W = \{0_V\}$, so [[Proof of Intersection Criterion for Direct Sums of Two Subspaces]] yields $V = U \oplus W$.
2. **Boundary Case $U = \{0_V\}$:** Set $W := V$, which is a subspace of $V$ by [[Proof of the Subspace Criterion]]. By Proposition 4 of [[Proof of Algebraic Properties of Subspace Addition]], $U + W = \{0_V\} + V = V$, and $U \cap W = \{0_V\} \cap V = \{0_V\}$. Applying [[Proof of Intersection Criterion for Direct Sums of Two Subspaces]] establishes $V = U \oplus W$.
3. **Boundary Case $U = V$:** Set $W := \{0_V\}$, which is a subspace of $V$ by [[Proof of the Subspace Criterion]]. By Proposition 4 of [[Proof of Algebraic Properties of Subspace Addition]], $U + W = V + \{0_V\} = V$, and $U \cap W = V \cap \{0_V\} = \{0_V\}$. Applying [[Proof of Intersection Criterion for Direct Sums of Two Subspaces]] establishes $V = U \oplus W$.

---
### General Case ($\{0_V\} \subsetneq U \subsetneq V$)
Assume now that $U \neq \{0_V\}$ and $U \neq V$. Because $V$ is finite-dimensional and $U$ is a subspace of $V$, [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional]] ensures that $U$ is finite-dimensional. Applying [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces]] to $U$ yields a basis $u_1, \dots, u_m$ of $U$; because $U \neq \{0_V\}$ and $\operatorname{span}(()) = \{0_V\}$ ([[Proof that Span is the Smallest Containing Subspace]]), necessarily $m \ge 1$.

Because $U$ is a subspace of $V$, its addition, scalar multiplication, and additive identity $0_V$ coincide with the restrictions of those on $V$, so $u_1, \dots, u_m$ is also linearly independent in $V$. By [[Proof that Every Linearly Independent List Extends to a Basis]], $u_1, \dots, u_m$ extends to a basis $u_1, \dots, u_m, w_1, \dots, w_n$ of $V$. Because $\operatorname{span}(u_1, \dots, u_m) = U \neq V$, at least one vector must be adjoined, forcing $n \ge 1$. Define:
$$
\begin{gather}
W := \operatorname{span}(w_1, \dots, w_n) \tag{1}
\end{gather}
$$
By [[Proof that Span is the Smallest Containing Subspace]], step 1 defines a subspace $W$ of $V$.

1. **Verification that $V = U + W$:** Because $U$ and $W$ are subspaces of $V$, closure under addition gives $U + W \subseteq V$ ([[Proof that Sum of Subspaces is the Smallest Containing Subspace]]). Conversely, let $v \in V$ be arbitrary. Because $u_1, \dots, u_m, w_1, \dots, w_n$ spans $V$, there exist scalars $a_1, \dots, a_m, b_1, \dots, b_n \in \mathbb{F}$ such that:
$$
\begin{gather}
v = (a_1 u_1 + \cdots + a_m u_m) + (b_1 w_1 + \cdots + b_n w_n) \tag{2}
\end{gather}
$$
Here $u := a_1 u_1 + \cdots + a_m u_m \in \operatorname{span}(u_1, \dots, u_m) = U$ and $w := b_1 w_1 + \cdots + b_n w_n \in \operatorname{span}(w_1, \dots, w_n) = W$ (by step 1), so step 2 gives $v = u + w \in U + W$. Thus $V \subseteq U + W$, proving $V = U + W$.
2. **Verification that $U \cap W = \{0_V\}$:** Because $U$ and $W$ are subspaces of $V$, [[Proof of the Subspace Criterion]] gives $0_V \in U \cap W$, so $\{0_V\} \subseteq U \cap W$. Conversely, let $v \in U \cap W$ be arbitrary. Because $v \in U = \operatorname{span}(u_1, \dots, u_m)$ and $v \in W = \operatorname{span}(w_1, \dots, w_n)$, there exist scalars $a_1, \dots, a_m, b_1, \dots, b_n \in \mathbb{F}$ such that $v = a_1 u_1 + \cdots + a_m u_m$ and $v = b_1 w_1 + \cdots + b_n w_n$. Adding $-v = (-b_1)w_1 + \cdots + (-b_n)w_n$ (Proposition 3 of [[Proof of Elementary Arithmetic Properties of Vector Spaces]]) yields:
$$
\begin{gather}
a_1 u_1 + \cdots + a_m u_m + (-b_1)w_1 + \cdots + (-b_n)w_n = v - v = 0_V \tag{3}
\end{gather}
$$
Because $u_1, \dots, u_m, w_1, \dots, w_n$ is linearly independent, step 3 forces $a_1 = \cdots = a_m = 0_{\mathbb{F}}$ (as well as $-b_1 = \cdots = -b_n = 0_{\mathbb{F}}$). Applying Proposition 1 of [[Proof of Elementary Arithmetic Properties of Vector Spaces]] ($0_{\mathbb{F}} u_k = 0_V$) yields $v = 0_{\mathbb{F}} u_1 + \cdots + 0_{\mathbb{F}} u_m = 0_V$. Thus $U \cap W = \{0_V\}$.

By [[Proof of Intersection Criterion for Direct Sums of Two Subspaces]], $U + W$ is a direct sum, establishing $V = U \oplus W$.
$$\textbf{Q.E.D.}$$
