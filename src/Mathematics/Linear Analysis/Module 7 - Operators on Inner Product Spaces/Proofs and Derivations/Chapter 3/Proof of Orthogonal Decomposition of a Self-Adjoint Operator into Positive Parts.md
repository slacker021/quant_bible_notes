---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field, let $V$ be a nonzero finite-dimensional inner product space over $\mathbb{F}$ with [[Chapter 1 - Inner Products and Norms|inner product]] $\langle \cdot, \cdot \rangle$, and let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Self-Adjoint and Normal Operators|self-adjoint operator]] ($T^* = T$). Taking $V = \mathbb{F}^2$ with the Euclidean inner product and $T(x_1, x_2) := (2x_1, -3x_2)$ yields a self-adjoint operator for which $A(x_1, x_2) := (2x_1, 0)$ and $B(x_1, x_2) := (0, 3x_2)$ are positive operators satisfying $T = A - B$, $\sqrt{T^* T}(x_1, x_2) = (2x_1, 3x_2) = (A + B)(x_1, x_2)$, and $AB = BA = 0$, providing an explicit **Non-Vacuity Witness** satisfying all hypotheses simultaneously.

---
### Spectral Representation of $\sqrt{T^* T}$
First, $(T^* T)^* = T^* (T^*)^* = T^* T$ by [[Proof of Algebraic Properties of the Adjoint|algebraic properties of the adjoint]], and $\langle T^* T v, v \rangle = \langle Tv, Tv \rangle = \|Tv\|^2 \ge 0$ for every $v \in V$. Hence $T^* T$ is a positive operator on $V$, and its [[Chapter 3 - Positive Operators|unique positive square root]] $\sqrt{T^* T} \in \mathcal{L}(V)$ is well-defined.

Because $T$ is self-adjoint on the nonzero finite-dimensional inner product space $V$ over $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$, the [[Proof of The Real Spectral Theorem|Real Spectral Theorem]] when $\mathbb{F} = \mathbb{R}$, or the [[Proof of The Complex Spectral Theorem|Complex Spectral Theorem]] when $\mathbb{F} = \mathbb{C}$, guarantees the existence of an orthonormal basis $(e_1, \dots, e_n)$ of $V$ ($n := \dim V \ge 1$) consisting of eigenvectors of $T$, with corresponding [[Proof of Reality of Eigenvalues of Self-Adjoint Operators|real eigenvalues]] $\lambda_1, \dots, \lambda_n \in \mathbb{R}$:
$$
\begin{gather}
T e_j = \lambda_j e_j \qquad \forall j \in \{1, \dots, n\}. \tag{1}
\end{gather}
Because $T^* = T$, step 1 gives:
$$
(T^* T) e_j = T^2 e_j = \lambda_j^2 e_j \qquad \forall j \in \{1, \dots, n\}.
$$
By the Linear Map Lemma, there exists a unique operator $R \in \mathcal{L}(V)$ such that $R e_j = |\lambda_j| e_j$ for every $j \in \{1, \dots, n\}$. With respect to the orthonormal basis $(e_1, \dots, e_n)$, the matrix of $R$ is $\operatorname{diag}(|\lambda_1|, \dots, |\lambda_n|)$, which is a diagonal matrix with nonnegative real entries on the diagonal; by the [[Chapter 3 - Positive Operators|Characterization of Positive Operators]], $R$ is a positive operator on $V$. Moreover, for every $j \in \{1, \dots, n\}$:
$$
R^2 e_j = |\lambda_j|^2 e_j = \lambda_j^2 e_j = (T^* T) e_j,
$$
so $R^2 = T^* T$ because $(e_1, \dots, e_n)$ is a basis of $V$. By [[Chapter 3 - Positive Operators|uniqueness of the positive square root]] of $T^* T$, $\sqrt{T^* T} = R$, whence:
$$
\begin{gather}
\sqrt{T^* T}\, e_j = |\lambda_j| e_j \qquad \forall j \in \{1, \dots, n\}. \tag{2}
\end{gather}
$$

---
### Construction and Verification of $A$ and $B$
Define $A, B \in \mathcal{L}(V)$ by:
$$
\begin{gather}
A := \frac{1}{2}\left(\sqrt{T^* T} + T\right) \qquad \text{and} \qquad B := \frac{1}{2}\left(\sqrt{T^* T} - T\right). \tag{3}
\end{gather}
$$
Directly from step 3:
$$
A - B = \frac{1}{2}\left(\sqrt{T^* T} + T\right) - \frac{1}{2}\left(\sqrt{T^* T} - T\right) = T,
$$
and:
$$
A + B = \frac{1}{2}\left(\sqrt{T^* T} + T\right) + \frac{1}{2}\left(\sqrt{T^* T} - T\right) = \sqrt{T^* T}.
$$

Applying step 1, step 2, and step 3 to each basis vector $e_j$ ($j \in \{1, \dots, n\}$) yields:
$$
\begin{gather}
A e_j = \frac{|\lambda_j| + \lambda_j}{2} e_j = \max(\lambda_j, 0) e_j \qquad \text{and} \qquad B e_j = \frac{|\lambda_j| - \lambda_j}{2} e_j = \max(-\lambda_j, 0) e_j. \tag{4}
\end{gather}
$$
Because $\max(\lambda_j, 0) \ge 0$ and $\max(-\lambda_j, 0) \ge 0$ for every $j \in \{1, \dots, n\}$, the matrices of $A$ and $B$ with respect to the orthonormal basis $(e_1, \dots, e_n)$ are diagonal matrices with only nonnegative real numbers on the diagonal. By the [[Chapter 3 - Positive Operators|Characterization of Positive Operators]], both $A$ and $B$ are positive operators on $V$.

Finally, for every $j \in \{1, \dots, n\}$, step 4 and the identity $|\lambda_j|^2 - \lambda_j^2 = 0$ give:
$$
(AB) e_j = A\left(\frac{|\lambda_j| - \lambda_j}{2} e_j\right) = \frac{|\lambda_j|^2 - \lambda_j^2}{4} e_j = 0_V,
$$
and:
$$
(BA) e_j = B\left(\frac{|\lambda_j| + \lambda_j}{2} e_j\right) = \frac{|\lambda_j|^2 - \lambda_j^2}{4} e_j = 0_V.
$$
Because $(e_1, \dots, e_n)$ is a basis of $V$, it follows that $AB = 0$ and $BA = 0$.
$$\textbf{Q.E.D.}$$
