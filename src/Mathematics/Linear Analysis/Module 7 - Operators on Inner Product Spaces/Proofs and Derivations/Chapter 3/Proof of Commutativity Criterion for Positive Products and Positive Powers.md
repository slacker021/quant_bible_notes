---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field, let $V$ be a nonzero finite-dimensional inner product space over $\mathbb{F}$ with [[Chapter 1 - Inner Products and Norms|inner product]] $\langle \cdot, \cdot \rangle$, and let $S, T \in \mathcal{L}(V)$ be [[Chapter 3 - Positive Operators|positive operators]] on $V$. Taking $V = \mathbb{F}^2$ with the Euclidean inner product, $S(x_1, x_2) := (2x_1, x_2)$, and $T(x_1, x_2) := (3x_1, 4x_2)$ yields two commuting positive operators whose product $ST(x_1, x_2) = (6x_1, 4x_2)$ and powers $T^k(x_1, x_2) = (3^k x_1, 4^k x_2)$ ($k \in \mathbb{Z}_{\ge 1}$) are positive operators, providing an explicit **Non-Vacuity Witness** satisfying all hypotheses simultaneously.

---
### Commutativity Criterion for Positive Products ($ST$ Positive $\iff ST = TS$)

#### Forward Direction ($ST$ Positive $\implies ST = TS$)
Suppose $ST$ is a positive operator on $V$. By definition of a [[Chapter 3 - Positive Operators|positive operator]], $ST$ is self-adjoint, so $(ST)^* = ST$. Likewise, because $S$ and $T$ are positive operators on $V$, both are self-adjoint: $S^* = S$ and $T^* = T$. Applying the [[Proof of Algebraic Properties of the Adjoint|algebraic properties of the adjoint]] gives:
$$
ST = (ST)^* = T^* S^* = TS.
$$
Thus $S$ and $T$ commute.

#### Reverse Direction ($ST = TS \implies ST$ Positive)
Suppose $ST = TS$. Because $S$ and $T$ are positive operators on $V$, both $S$ and $T$ are self-adjoint ($S^* = S$ and $T^* = T$), and when $\mathbb{F} = \mathbb{C}$, self-adjointness implies normality ($S^* S = S^2 = S S^*$ and $T^* T = T^2 = T T^*$). Since $V$ is a nonzero finite-dimensional inner product space over $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ and $\{S, T\}$ is a commuting family of self-adjoint (hence also normal) operators, [[Proof of Simultaneous Orthonormal Diagonalization of Commuting Families|simultaneous orthonormal diagonalization of commuting families]] guarantees the existence of an orthonormal basis $(e_1, \dots, e_n)$ of $V$ ($n := \dim V \ge 1$) consisting of simultaneous eigenvectors of $S$ and $T$.

Let $\alpha_1, \dots, \alpha_n \in \mathbb{F}$ and $\beta_1, \dots, \beta_n \in \mathbb{F}$ denote the eigenvalues corresponding to $e_1, \dots, e_n$ for $S$ and $T$, respectively, so that:
$$
\begin{gather}
S e_j = \alpha_j e_j \qquad \text{and} \qquad T e_j = \beta_j e_j \qquad \forall j \in \{1, \dots, n\}. \tag{1}
\end{gather}
Because $S$ and $T$ are positive operators on $V$, the [[Chapter 3 - Positive Operators|Characterization of Positive Operators]] implies that all eigenvalues of $S$ and $T$ are nonnegative real numbers:
$$
\begin{gather}
\alpha_j \ge 0 \qquad \text{and} \qquad \beta_j \ge 0 \qquad \forall j \in \{1, \dots, n\}. \tag{2}
\end{gather}
From step 1, for every $j \in \{1, \dots, n\}$:
$$
(ST) e_j = S(T e_j) = S(\beta_j e_j) = \alpha_j \beta_j e_j.
$$
Consequently, with respect to the orthonormal basis $(e_1, \dots, e_n)$, the matrix of $ST$ is $\operatorname{diag}(\alpha_1 \beta_1, \dots, \alpha_n \beta_n)$. By step 2, $\alpha_j \beta_j \ge 0$ for every $j \in \{1, \dots, n\}$, so $\mathcal{M}(ST, (e_1, \dots, e_n))$ is a diagonal matrix with only nonnegative real numbers on the diagonal. By the [[Chapter 3 - Positive Operators|Characterization of Positive Operators]], $ST$ is a positive operator on $V$.

---
### Positivity of Positive Integer Powers ($T^k$ Positive for Every $k \in \mathbb{Z}_{\ge 1}$)
Proceed by mathematical induction on $k \in \mathbb{Z}_{\ge 1}$.

#### Base Case ($k = 1$)
$T^1 = T$ is a positive operator on $V$ by hypothesis.

#### Inductive Step
Assume $T^k$ is a positive operator on $V$ for some integer $k \ge 1$. Then $T$ and $T^k$ are both positive operators on $V$, and they commute because:
$$
T \cdot T^k = T^{k+1} = T^k \cdot T.
$$
Applying the Commutativity Criterion for Positive Products established above to the commuting positive operators $T$ and $T^k$ shows that $T^{k+1} = T \cdot T^k$ is a positive operator on $V$.

By mathematical induction, $T^k$ is a positive operator on $V$ for every positive integer $k$.
$$\textbf{Q.E.D.}$$
