---
dg-publish: true
---
Let $V$ be a finite-dimensional [[Chapter 1 - Inner Products and Norms|complex inner product space]] ($\mathbb{F} = \mathbb{C}$) with $n := \dim V \ge 0$ and additive identity $0_V \in V$, and let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Self-Adjoint and Normal Operators|normal operator]], meaning $T^*T = TT^*$, with spectrum $\operatorname{spec}(T) \subseteq \mathbb{C}$ denoting the set of all eigenvalues of $T$. Taking $V = \mathbb{C}^2$ with the standard Euclidean inner product and $T(z_1, z_2) := (iz_1, -iz_2)$ gives a normal operator with $\operatorname{spec}(T) = \{i, -i\}$ that is invertible ($\{i, -i\} \subseteq \mathbb{C} \setminus \{0\}$), skew-adjoint ($\operatorname{Re}(\pm i) = 0$), and unitary ($|\pm i| = 1$), while failing self-adjointness, positivity, orthogonal projection, and $\|T\|_{\mathrm{op}} < 1$, providing an explicit **Non-Vacuity Witness**.

---
### Boundary Case ($n = 0$)
If $n = \dim V = 0$, then $V = \{0_V\}$ by [[Proof of Uniqueness of Basis Classification|uniqueness of basis classification]] and $\operatorname{spec}(T) = \emptyset$, which is vacuously contained in every subset of $\mathbb{C}$. Simultaneously, $T = 0_{\mathcal{L}(V)} = I_V$ satisfies $T^* = T = -T$, $T^2 = T$, $T^*T = I_V$, $\langle T0_V, 0_V \rangle_V = 0 \ge 0$, and $\|T\|_{\mathrm{op}} = 0 < 1$, so all seven equivalences hold. Assume henceforth that $n \ge 1$.

---
### Spectral Diagonalization and Adjoint Action
Because $\mathbb{F} = \mathbb{C}$, $V$ is finite-dimensional, and $T \in \mathcal{L}(V)$ is normal, all preconditions of [[Proof of The Complex Spectral Theorem|the Complex Spectral Theorem]] hold, yielding an orthonormal basis $(e_1, \dots, e_n)$ of $V$ consisting of eigenvectors of $T$ with corresponding eigenvalues $\lambda_1, \dots, \lambda_n \in \mathbb{C}$:
$$
\begin{gather}
Te_k = \lambda_k e_k \qquad \forall k \in \{1, \dots, n\}. \tag{1}
\end{gather}
$$
By [[Proof of Null Space, Range, Shift, and Eigenvector Properties of Normal Operators|the eigenvector properties of normal operators]] (since $T$ is normal), every eigenvector $e_k$ of $T$ with eigenvalue $\lambda_k$ is an eigenvector of $T^*$ with eigenvalue $\overline{\lambda_k}$:
$$
\begin{gather}
T^* e_k = \overline{\lambda_k} e_k \qquad \forall k \in \{1, \dots, n\}. \tag{2}
\end{gather}
$$
Moreover, $\operatorname{spec}(T) = \{\lambda_1, \dots, \lambda_n\}$: every $\lambda_k$ is an eigenvalue of $T$ because $e_k \neq 0_V$, and if $\lambda \in \operatorname{spec}(T)$ with eigenvector $v \neq 0_V$, then $\sum_{k=1}^n |\langle v, e_k \rangle_V|^2 = \|v\|_V^2 > 0$ implies $\langle v, e_j \rangle_V \neq 0$ for some $j \in \{1, \dots, n\}$, whence step 2 yields
$$
\lambda \langle v, e_j \rangle_V = \langle Tv, e_j \rangle_V = \langle v, T^* e_j \rangle_V = \lambda_j \langle v, e_j \rangle_V,
$$
forcing $\lambda = \lambda_j$. Thus $\operatorname{spec}(T) \subseteq \Omega$ holds for a subset $\Omega \subseteq \mathbb{C}$ if and only if $\lambda_k \in \Omega$ for every $k \in \{1, \dots, n\}$.

---
### Row 1: Invertibility $\iff \operatorname{spec}(T) \subseteq \mathbb{C} \setminus \{0\}$
Because $V$ is finite-dimensional, $T$ is invertible if and only if $T$ is injective, i.e., $\operatorname{null} T = \{0_V\}$. Equivalently, there does not exist $v \in V \setminus \{0_V\}$ with $Tv = 0 \cdot v$, which holds if and only if $0 \notin \operatorname{spec}(T)$, i.e., $\operatorname{spec}(T) \subseteq \mathbb{C} \setminus \{0\}$. (This equivalence holds for every $T \in \mathcal{L}(V)$ without requiring normality.)

---
### Row 2: Self-Adjointness $\iff \operatorname{spec}(T) \subseteq \mathbb{R}$
Because $(e_1, \dots, e_n)$ is a basis of $V$, two operators in $\mathcal{L}(V)$ are equal if and only if they agree on every $e_k$. By step 1 and step 2,
$$
T^* = T \iff \forall k \in \{1, \dots, n\},\ \overline{\lambda_k} e_k = \lambda_k e_k \iff \forall k \in \{1, \dots, n\},\ \overline{\lambda_k} = \lambda_k \iff \operatorname{spec}(T) \subseteq \mathbb{R}.
$$

---
### Row 3: Skew-Adjointness $\iff \operatorname{spec}(T) \subseteq \{\lambda \in \mathbb{C} : \operatorname{Re} \lambda = 0\}$
By the same basis-agreement criterion applied to step 1 and step 2,
$$
T^* = -T \iff \forall k \in \{1, \dots, n\},\ \overline{\lambda_k} e_k = -\lambda_k e_k \iff \forall k \in \{1, \dots, n\},\ \overline{\lambda_k} = -\lambda_k \iff \operatorname{spec}(T) \subseteq \{\lambda \in \mathbb{C} : \operatorname{Re} \lambda = 0\},
$$
because $\overline{\lambda_k} + \lambda_k = 2 \operatorname{Re} \lambda_k = 0$ if and only if $\operatorname{Re} \lambda_k = 0$.

---
### Row 4: Orthogonal Projection $\iff \operatorname{spec}(T) \subseteq \{0, 1\}$
By [[Proof of Characterization of Orthogonal Projections via Self-Adjoint and Normal Idempotents|the characterization of orthogonal projections via self-adjoint and normal idempotents]], $T$ is an orthogonal projection if and only if $T^2 = T$ and $T^* = T$. By step 1 and step 2, $T^2 e_k = \lambda_k^2 e_k$, so
$$
(T^2 = T \text{ and } T^* = T) \iff \forall k \in \{1, \dots, n\},\ (\lambda_k^2 = \lambda_k \text{ and } \overline{\lambda_k} = \lambda_k).
$$
Because $\lambda_k^2 = \lambda_k$ holds if and only if $\lambda_k(\lambda_k - 1) = 0$ (i.e., $\lambda_k \in \{0, 1\} \subset \mathbb{R}$, which automatically implies $\overline{\lambda_k} = \lambda_k$), this condition holds if and only if $\operatorname{spec}(T) \subseteq \{0, 1\}$.

---
### Row 5: Positivity $\iff \operatorname{spec}(T) \subseteq [0, \infty)$
If $T$ is positive, then $T$ is self-adjoint, so $\operatorname{spec}(T) \subseteq \mathbb{R}$ by Row 2, and for every $k \in \{1, \dots, n\}$, step 1 gives $\lambda_k = \langle \lambda_k e_k, e_k \rangle_V = \langle Te_k, e_k \rangle_V \ge 0$, whence $\operatorname{spec}(T) \subseteq [0, \infty)$.

Conversely, suppose $\operatorname{spec}(T) \subseteq [0, \infty)$. Because $[0, \infty) \subseteq \mathbb{R}$, Row 2 implies $T^* = T$. For any $v \in V$, [[Proof of Fourier Expansion, Parseval's Identity, and Inner-Product Coordinates|Fourier expansion]] yields $v = \sum_{k=1}^n \langle v, e_k \rangle_V e_k$, so step 1 and orthonormality of $(e_1, \dots, e_n)$ give
$$
\langle Tv, v \rangle_V = \left\langle \sum_{k=1}^n \lambda_k \langle v, e_k \rangle_V e_k, \sum_{j=1}^n \langle v, e_j \rangle_V e_j \right\rangle_V = \sum_{k=1}^n \lambda_k |\langle v, e_k \rangle_V|^2 \ge 0.
$$
Thus $T$ is positive.

---
### Row 6: Unitarity $\iff \operatorname{spec}(T) \subseteq \{\lambda \in \mathbb{C} : |\lambda| = 1\}$
By [[Proof of Equivalent Characterizations of Unitary Operators|the equivalent characterizations of unitary operators]], $T$ is unitary if and only if $T^*T = I_V$. Applying step 1 and step 2 to each basis vector $e_k$ gives $T^*T e_k = \lambda_k T^* e_k = \lambda_k \overline{\lambda_k} e_k = |\lambda_k|^2 e_k$, whence
$$
T^*T = I_V \iff \forall k \in \{1, \dots, n\},\ |\lambda_k|^2 e_k = e_k \iff \forall k \in \{1, \dots, n\},\ |\lambda_k| = 1,
$$
using $|\lambda_k| \ge 0$. Thus $T$ is unitary if and only if $\operatorname{spec}(T) \subseteq \{\lambda \in \mathbb{C} : |\lambda| = 1\}$.

---
### Row 7: Strict Contraction ($\|T\|_{\mathrm{op}} < 1$) $\iff \operatorname{spec}(T) \subseteq \{\lambda \in \mathbb{C} : |\lambda| < 1\}$
For every $v \in V$, Fourier expansion in $(e_1, \dots, e_n)$, step 1, and Parseval's identity yield
$$
\|Tv\|_V^2 = \left\|\sum_{k=1}^n \lambda_k \langle v, e_k \rangle_V e_k\right\|_V^2 = \sum_{k=1}^n |\lambda_k|^2 |\langle v, e_k \rangle_V|^2 \le \left(\max_{1 \le k \le n} |\lambda_k|\right)^2 \|v\|_V^2,
$$
so $\|T\|_{\mathrm{op}} \le \max_{1 \le k \le n} |\lambda_k|$. Choosing $j \in \{1, \dots, n\}$ such that $|\lambda_j| = \max_{1 \le k \le n} |\lambda_k|$ and evaluating at the unit vector $e_j$ gives $\|T\|_{\mathrm{op}} \ge \|Te_j\|_V = |\lambda_j| = \max_{1 \le k \le n} |\lambda_k|$, whence
$$
\|T\|_{\mathrm{op}} = \max_{1 \le k \le n} |\lambda_k|.
$$
(Equivalently, this follows from [[Proof of Singular Values of Adjoints, Inverses, and Normal Operators|the singular values of normal operators]] and the equality of $\|T\|_{\mathrm{op}}$ with the largest singular value of $T$.) Consequently, $\|T\|_{\mathrm{op}} < 1$ if and only if $|\lambda_k| < 1$ for every $k \in \{1, \dots, n\}$, i.e., $\operatorname{spec}(T) \subseteq \{\lambda \in \mathbb{C} : |\lambda| < 1\}$.
$$\textbf{Q.E.D.}$$
