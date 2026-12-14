---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], let $V$ be a finite-dimensional [[Chapter 1 - Inner Products and Norms|inner product space]] over $\mathbb{F}$ with additive identity $0_V \in V$ and inner product $\langle \cdot, \cdot \rangle : V \times V \to \mathbb{F}$, and let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|positive operator]]. Taking $V = \mathbb{R}^2$ with the Euclidean inner product and $T(x_1, x_2) := (4x_1, 9x_2)$—which is self-adjoint and satisfies $\langle T(x_1, x_2), (x_1, x_2) \rangle = 4x_1^2 + 9x_2^2 \ge 0$, with positive square root $R(x_1, x_2) := (2x_1, 3x_2)$—supplies an explicit **Non-Vacuity Witness** satisfying all hypotheses.

---
### Boundary Case ($\dim V = 0$)
If $\dim V = 0$, then [[Proof of Uniqueness of Basis Classification|$V = \{0_V\}$]] and $\mathcal{L}(V) = \{0_{\mathcal{L}(\{0_V\})}\}$ is a singleton. Thus $0_{\mathcal{L}(\{0_V\})}$ is the unique positive square root of $T$. Assume henceforth that $n := \dim V \ge 1$.

---
### Existence of a Positive Square Root
Because $T$ is a positive operator on the finite-dimensional inner product space $V$, the [[Proof of Equivalent Characterizations of Positive Operators|equivalent characterizations of positive operators]] ((a) $\implies$ (d)) guarantee that $T$ has at least one positive square root $R \in \mathcal{L}(V)$.

---
### Action of Any Positive Square Root on Eigenvectors of $T$
Let $R \in \mathcal{L}(V)$ be any positive square root of $T$, so $R$ is positive and $R^2 = T$. Let $v \in V \setminus \{0_V\}$ be an arbitrary eigenvector of $T$, with corresponding eigenvalue $\lambda \in \mathbb{F}$ ($Tv = \lambda v$). Because $T$ is positive, the [[Proof of Equivalent Characterizations of Positive Operators|equivalent characterizations of positive operators]] ((a) $\implies$ (b)) ensure that $\lambda \in \mathbb{R}$ and $\lambda \ge 0$, so $\sqrt{\lambda} \in \mathbb{R}$ is well-defined and nonnegative.

Because $R$ is positive, $R$ is self-adjoint ($R^* = R$) and every eigenvalue of $R$ is a [[Proof of Equivalent Characterizations of Positive Operators|nonnegative real number]]. When $\mathbb{F} = \mathbb{R}$, the [[Proof of The Real Spectral Theorem|Real Spectral Theorem]] applies to the self-adjoint operator $R$; when $\mathbb{F} = \mathbb{C}$, $R^* = R$ implies $R$ is normal, so the [[Proof of The Complex Spectral Theorem|Complex Spectral Theorem]] applies to $R$. In either case, there exists an orthonormal basis $(e_1, \dots, e_n)$ of $V$ consisting of eigenvectors of $R$. Let $\mu_1, \dots, \mu_n \ge 0$ be the corresponding nonnegative real eigenvalues of $R$, and set $\lambda_k := \mu_k^2 \ge 0$ for each $k \in \{1, \dots, n\}$, so that $\mu_k = \sqrt{\lambda_k}$ and:
$$
\begin{gather}
Re_k = \sqrt{\lambda_k} e_k \qquad \forall k \in \{1, \dots, n\}. \tag{1}
\end{gather}
$$
Because $(e_1, \dots, e_n)$ is a basis of $V$, there exist unique scalars $a_1, \dots, a_n \in \mathbb{F}$ such that $v = \sum_{k=1}^n a_k e_k$. Applying $R$ and $T = R^2$ to $v$ and using step 1 gives:
$$
\begin{gather}
Rv = \sum_{k=1}^n a_k \sqrt{\lambda_k} e_k, \qquad \lambda v = Tv = R^2 v = \sum_{k=1}^n a_k \lambda_k e_k. \tag{2}
\end{gather}
$$
Expanding $\lambda v = \sum_{k=1}^n a_k \lambda e_k$ and subtracting from the second identity in step 2 yields:
$$
\sum_{k=1}^n a_k (\lambda - \lambda_k) e_k = 0_V.
$$
By [[Chapter 2 - Orthonormal Bases|linear independence of the orthonormal basis]] $(e_1, \dots, e_n)$, $a_k (\lambda - \lambda_k) = 0$ for every $k \in \{1, \dots, n\}$. Consequently, $a_k = 0$ whenever $\lambda_k \neq \lambda$, and therefore:
$$
\begin{gather}
v = \sum_{\substack{1 \le k \le n \\ \lambda_k = \lambda}} a_k e_k. \tag{3}
\end{gather}
$$
Substituting step 3 into the expression for $Rv$ in step 2 and using $\sqrt{\lambda_k} = \sqrt{\lambda}$ whenever $\lambda_k = \lambda$ yields:
$$
\begin{gather}
Rv = \sum_{\substack{1 \le k \le n \\ \lambda_k = \lambda}} a_k \sqrt{\lambda_k} e_k = \sqrt{\lambda} \sum_{\substack{1 \le k \le n \\ \lambda_k = \lambda}} a_k e_k = \sqrt{\lambda} v. \tag{4}
\end{gather}
$$

---
### Uniqueness via an Orthonormal Eigenbasis of $T$
Because $T$ is positive, $T$ is self-adjoint (and hence normal when $\mathbb{F} = \mathbb{C}$). Applying the [[Proof of The Real Spectral Theorem|Real Spectral Theorem]] (when $\mathbb{F} = \mathbb{R}$) or the [[Proof of The Complex Spectral Theorem|Complex Spectral Theorem]] (when $\mathbb{F} = \mathbb{C}$) to $T$ yields an orthonormal basis $(u_1, \dots, u_n)$ of $V$ consisting of eigenvectors of $T$, with corresponding [[Proof of Equivalent Characterizations of Positive Operators|nonnegative eigenvalues]] $\nu_1, \dots, \nu_n \ge 0$.

Let $R_1, R_2 \in \mathcal{L}(V)$ be any two positive square roots of $T$. Applying step 4 to both $R_1$ and $R_2$ at each eigenvector $u_j$ gives:
$$
R_1 u_j = \sqrt{\nu_j} u_j = R_2 u_j \qquad \forall j \in \{1, \dots, n\}.
$$
Because $R_1$ and $R_2$ agree on every vector of the basis $(u_1, \dots, u_n)$ of $V$, the [[Chapter 1 - Vector Space of Linear Maps|linear map lemma]] implies $R_1 = R_2$. Thus $T$ has a unique positive square root $\sqrt{T} \in \mathcal{L}(V)$.
$$\textbf{Q.E.D.}$$