---
dg-publish: true
---
Let $\mathbb{F} = \mathbb{C}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|complex scalar field]], let $V$ be a finite-dimensional complex inner product space with additive identity $0_V \in V$, inner product $\langle \cdot, \cdot \rangle : V \times V \to \mathbb{C}$, and [[Chapter 1 - Inner Products and Norms|induced norm]] $\|\cdot\|$, let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Self-Adjoint and Normal Operators|normal operator]] ($T^*T = TT^*$), and let $\sigma(T) \subseteq \mathbb{C}$ denote the set of [[Chapter 1 - Invariant Subspaces|eigenvalues]] of $T$. Taking $V = \mathbb{C}^2$ with the standard Euclidean inner product:
- $T_1(z_1, z_2) := (z_1, 0)$ is normal with $\sigma(T_1) = \{0, 1\} \subseteq \mathbb{R}$, $T_1^* = T_1$, and $T_1 = P_U$ for $U = \operatorname{span}((1, 0))$;
- $T_2(z_1, z_2) := (2z_1, 2z_2) = 2I_{\mathbb{C}^2}$ is normal with single eigenvalue $\sigma(T_2) = \{2\}$;
- $T_3(z_1, z_2) := (iz_1, -iz_2)$ is normal and skew-adjoint ($T_3^* = -T_3$) with $\sigma(T_3) = \{i, -i\} \subseteq i\mathbb{R}$,
providing an explicit **Non-Vacuity Witness** for all four characterizations.

---
### Self-Adjointness Characterization ($T = T^* \iff \sigma(T) \subseteq \mathbb{R}$)
1. **Forward Implication ($T = T^* \implies \sigma(T) \subseteq \mathbb{R}$):** Suppose $T$ is self-adjoint ($T = T^*$). If $\dim V = 0$, then $\sigma(T) = \varnothing \subseteq \mathbb{R}$. If $\dim V \ge 1$, then the [[Proof of Reality of Eigenvalues of Self-Adjoint Operators|reality of eigenvalues of self-adjoint operators]] implies that every eigenvalue of $T$ belongs to $\mathbb{R}$, so $\sigma(T) \subseteq \mathbb{R}$.
2. **Converse Implication ($\sigma(T) \subseteq \mathbb{R} \implies T = T^*$):** Suppose $\sigma(T) \subseteq \mathbb{R}$. If $\dim V = 0$, then $V = \{0_V\}$ and $T = 0_{\mathcal{L}(\{0_V\})} = T^*$. Assume $n := \dim V \ge 1$. Because $T$ is normal on the finite-dimensional complex inner product space $V$, the [[Proof of The Complex Spectral Theorem|Complex Spectral Theorem]] yields an orthonormal basis $(e_1, \dots, e_n)$ of $V$ with respect to which $D := \mathcal{M}(T, (e_1, \dots, e_n))$ is diagonal, say with diagonal entries $\lambda_1, \dots, \lambda_n \in \mathbb{C}$. For each $k \in \{1, \dots, n\}$, $Te_k = \lambda_k e_k$ with $e_k \neq 0_V$ implies $\lambda_k \in \sigma(T) \subseteq \mathbb{R}$, so $\overline{\lambda_k} = \lambda_k$. By the [[Proof of Matrix Representation of the Adjoint in Orthonormal Bases|matrix representation of the adjoint in orthonormal bases]],
$$
\begin{gather}
\mathcal{M}(T^*, (e_1, \dots, e_n)) = D^* = D = \mathcal{M}(T, (e_1, \dots, e_n)). \tag{1}
\end{gather}
$$
[[Chapter 3 - Matrices|Injectivity of the matrix representation map]] and step 1 give $T^* = T$.

---
### Single-Eigenvalue Characterization (for $V \neq \{0_V\}$, $|\sigma(T)| = 1 \iff \exists \lambda \in \mathbb{C} \text{ such that } T = \lambda I_V$)
Assume $V \neq \{0_V\}$, so $n := \dim V \ge 1$.
1. **Forward Implication ($|\sigma(T)| = 1 \implies T = \lambda I_V$):** Suppose $T$ has exactly one eigenvalue $\lambda \in \mathbb{C}$, so $\sigma(T) = \{\lambda\}$. By the [[Proof of The Complex Spectral Theorem|Complex Spectral Theorem]], there exists an orthonormal basis $(e_1, \dots, e_n)$ of $V$ consisting of eigenvectors of $T$. For each $k \in \{1, \dots, n\}$, the eigenvalue corresponding to $e_k$ belongs to $\sigma(T) = \{\lambda\}$, so $Te_k = \lambda e_k = (\lambda I_V)e_k$. Because $T$ and $\lambda I_V$ agree on a basis of $V$, the [[Proof of the Linear Map Lemma|Linear Map Lemma]] implies $T = \lambda I_V$.
2. **Converse Implication ($T = \lambda I_V \implies |\sigma(T)| = 1$):** Suppose $T = \lambda I_V$ for some $\lambda \in \mathbb{C}$. Because $V \neq \{0_V\}$, there exists $v \in V \setminus \{0_V\}$, and $Tv = \lambda v$, so $\lambda \in \sigma(T)$. Conversely, for any $\mu \in \sigma(T)$, there exists $w \in V \setminus \{0_V\}$ such that $\lambda w = Tw = \mu w$, whence $(\lambda - \mu)w = 0_V$ and $\mu = \lambda$. Thus $\sigma(T) = \{\lambda\}$, so $|\sigma(T)| = 1$.

---
### Orthogonal Projection Characterization ($\sigma(T) \subseteq \{0, 1\} \iff \exists \text{ subspace } U \subseteq V \text{ such that } T = P_U$)
1. **Forward Implication ($\sigma(T) \subseteq \{0, 1\} \implies T = P_U$):** Suppose $\sigma(T) \subseteq \{0, 1\}$. If $\dim V = 0$, taking $U := \{0_V\}$ gives $T = 0_{\mathcal{L}(\{0_V\})} = P_U$. Assume $n := \dim V \ge 1$. Because $\sigma(T) \subseteq \{0, 1\} \subseteq \mathbb{R}$, the self-adjointness characterization above implies $T^* = T$. By the [[Proof of The Complex Spectral Theorem|Complex Spectral Theorem]], there exists an orthonormal basis $(e_1, \dots, e_n)$ of $V$ consisting of eigenvectors of $T$, with $Te_k = \lambda_k e_k$ and $\lambda_k \in \sigma(T) \subseteq \{0, 1\}$ for each $k \in \{1, \dots, n\}$. Because $\lambda_k^2 = \lambda_k$ for $\lambda_k \in \{0, 1\}$,
$$
\begin{gather}
T^2 e_k = \lambda_k^2 e_k = \lambda_k e_k = Te_k \qquad \forall k \in \{1, \dots, n\}. \tag{2}
\end{gather}
$$
By the [[Proof of the Linear Map Lemma|Linear Map Lemma]], step 2 yields $T^2 = T$. Because $T$ is both self-adjoint and idempotent ($T^2 = T$) on the finite-dimensional inner product space $V$, the [[Proof of Characterization of Orthogonal Projections via Self-Adjoint and Normal Idempotents|characterization of orthogonal projections via self-adjoint and normal idempotents]] implies that $T = P_U$ for the subspace $U := \operatorname{range}(T)$.
2. **Converse Implication ($T = P_U \implies \sigma(T) \subseteq \{0, 1\}$):** Suppose $T = P_U$ for some subspace $U$ of $V$. By the [[Proof of Algebraic and Metric Properties of Orthogonal Projections|algebraic and metric properties of orthogonal projections]], $P_U^2 = P_U$, so $T^2 = T$. Let $\lambda \in \sigma(T)$ and let $v \in V \setminus \{0_V\}$ satisfy $Tv = \lambda v$. Then $\lambda^2 v = T^2 v = Tv = \lambda v$, so $\lambda(\lambda - 1)v = 0_V$. Because $v \neq 0_V$, $\lambda(\lambda - 1) = 0$, forcing $\lambda \in \{0, 1\}$. Thus $\sigma(T) \subseteq \{0, 1\}$.

---
### Skew-Adjointness Characterization ($T^* = -T \iff \sigma(T) \subseteq i\mathbb{R}$)
1. **Forward Implication ($T^* = -T \implies \sigma(T) \subseteq i\mathbb{R}$):** Suppose $T^* = -T$. Let $\lambda \in \sigma(T)$ and let $v \in V \setminus \{0_V\}$ satisfy $Tv = \lambda v$. Because $v \neq 0_V$, positive-definiteness of the inner product gives $\|v\|^2 = \langle v, v \rangle > 0$. Using homogeneity in the first slot, the defining property of $T^*$, $T^* = -T$, and conjugate homogeneity in the second slot:
$$
\begin{gather}
\lambda \|v\|^2 = \langle \lambda v, v \rangle = \langle Tv, v \rangle = \langle v, T^*v \rangle = \langle v, -Tv \rangle = \langle v, -\lambda v \rangle = -\overline{\lambda}\|v\|^2. \tag{3}
\end{gather}
$$
Dividing step 3 by $\|v\|^2 > 0$ yields $\lambda = -\overline{\lambda}$, whence $\lambda + \overline{\lambda} = 2\operatorname{Re}(\lambda) = 0$. Therefore $\operatorname{Re}(\lambda) = 0$, so $\lambda \in i\mathbb{R}$.
2. **Converse Implication ($\sigma(T) \subseteq i\mathbb{R} \implies T^* = -T$):** Suppose $\sigma(T) \subseteq i\mathbb{R}$. If $\dim V = 0$, then $T = 0_{\mathcal{L}(\{0_V\})} = -T = T^*$. Assume $n := \dim V \ge 1$. By the [[Proof of The Complex Spectral Theorem|Complex Spectral Theorem]], there exists an orthonormal basis $(e_1, \dots, e_n)$ of $V$ with respect to which $D := \mathcal{M}(T, (e_1, \dots, e_n))$ is diagonal, with diagonal entries $\lambda_1, \dots, \lambda_n \in \sigma(T) \subseteq i\mathbb{R}$. Because $\overline{\lambda_k} = -\lambda_k$ for every $\lambda_k \in i\mathbb{R}$, the [[Proof of Matrix Representation of the Adjoint in Orthonormal Bases|matrix representation of the adjoint in orthonormal bases]] gives:
$$
\begin{gather}
\mathcal{M}(T^*, (e_1, \dots, e_n)) = D^* = -D = \mathcal{M}(-T, (e_1, \dots, e_n)). \tag{4}
\end{gather}
$$
[[Chapter 3 - Matrices|Injectivity of the matrix representation map]] and step 4 yield $T^* = -T$.
$$\textbf{Q.E.D.}$$
