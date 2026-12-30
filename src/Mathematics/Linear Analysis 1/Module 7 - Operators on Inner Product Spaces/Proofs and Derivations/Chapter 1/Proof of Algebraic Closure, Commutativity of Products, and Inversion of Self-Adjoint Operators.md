---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field, and let $V$ be a nonzero finite-dimensional inner product space over $\mathbb{F}$ of dimension $n := \dim V \ge 1$ with [[Chapter 1 - Inner Products and Norms|inner product]] $\langle \cdot, \cdot \rangle : V \times V \to \mathbb{F}$. Taking $V = \mathbb{R}^2$ with the Euclidean inner product and $S, T \in \mathcal{L}(\mathbb{R}^2)$ defined by $S(x_1, x_2) := (2x_1, 3x_2)$ and $T(x_1, x_2) := (5x_1, -x_2)$—two commuting self-adjoint operators for which $ST$ is self-adjoint, $T$ is invertible with self-adjoint inverse $T^{-1}(x_1, x_2) = (\frac{1}{5}x_1, -x_2)$, and the real self-adjoint operators on $\mathbb{R}^2$ form a subspace of $\mathcal{L}(\mathbb{R}^2)$ of dimension $\frac{2(2 + 1)}{2} = 3$—supplies an explicit **Non-Vacuity Witness** satisfying all hypotheses.

---
### Commutativity of Products of Self-Adjoint Operators
Suppose $S, T \in \mathcal{L}(V)$ are [[Chapter 1 - Self-Adjoint and Normal Operators|self-adjoint]], so $S^* = S$ and $T^* = T$. By the [[Chapter 1 - Self-Adjoint and Normal Operators|product rule for adjoints]],
$$
\begin{gather}
(ST)^* = T^*S^* = TS. \tag{1}
\end{gather}
$$
By definition of self-adjointness and step 1:
$$
ST \text{ is self-adjoint} \iff (ST)^* = ST \iff TS = ST.
$$
Thus $ST$ is self-adjoint if and only if $S$ and $T$ commute.

---
### Inversion of Self-Adjoint Operators
Suppose $T \in \mathcal{L}(V)$ is invertible. By the [[Chapter 1 - Self-Adjoint and Normal Operators|inverse-adjoint identity]], $T^*$ is invertible and $(T^*)^{-1} = (T^{-1})^*$.
- **Forward Implication ($T$ self-adjoint $\implies T^{-1}$ self-adjoint):** If $T^* = T$, then $(T^{-1})^* = (T^*)^{-1} = T^{-1}$, so $T^{-1}$ is self-adjoint.
- **Converse Implication ($T^{-1}$ self-adjoint $\implies T$ self-adjoint):** If $(T^{-1})^* = T^{-1}$, then $(T^*)^{-1} = T^{-1}$. Taking the inverse of both sides (which is valid because both $T^*$ and $T^{-1}$ are invertible) yields $T^* = T$, so $T$ is self-adjoint.

---
### Real Subspace of Self-Adjoint Operators and Its Dimension
Assume $\mathbb{F} = \mathbb{R}$, and define
$$
\mathcal{S}(V) := \{T \in \mathcal{L}(V) : T^* = T\} \subseteq \mathcal{L}(V).
$$

1. **Subspace Verification:** The three conditions of the [[Proof of the Subspace Criterion|subspace criterion]] are verified for $\mathcal{S}(V)$ inside $\mathcal{L}(V)$:
   - *Additive identity:* For all $v, w \in V$, $\langle 0_{\mathcal{L}(V)}v, w \rangle = 0 = \langle v, 0_{\mathcal{L}(V)}w \rangle$, so $0_{\mathcal{L}(V)}^* = 0_{\mathcal{L}(V)}$, whence $0_{\mathcal{L}(V)} \in \mathcal{S}(V)$.
   - *Closure under addition:* For any $S, T \in \mathcal{S}(V)$, [[Chapter 1 - Self-Adjoint and Normal Operators|additivity of the adjoint]] gives $(S + T)^* = S^* + T^* = S + T$, so $S + T \in \mathcal{S}(V)$.
   - *Closure under scalar multiplication:* For any $c \in \mathbb{R}$ and $T \in \mathcal{S}(V)$, [[Chapter 1 - Self-Adjoint and Normal Operators|conjugate homogeneity of the adjoint]] together with $\bar{c} = c$ (since $c \in \mathbb{R}$) gives $(cT)^* = \bar{c}T^* = cT$, so $cT \in \mathcal{S}(V)$.
   Therefore $\mathcal{S}(V)$ is a subspace of $\mathcal{L}(V)$.

2. **Dimension Formula ($\dim \mathcal{S}(V) = \frac{n(n + 1)}{2}$):** Because $V$ is a finite-dimensional inner product space, the [[Proof of Existence of an Orthonormal Basis in Finite-Dimensional Spaces|existence of an orthonormal basis in finite-dimensional spaces]] yields an orthonormal basis $e_1, \dots, e_n$ of $V$. The coordinate-matrix map $\Phi : \mathcal{L}(V) \to \mathbb{R}^{n \times n}$ defined by $\Phi(T) := \mathcal{M}(T, (e_1, \dots, e_n))$ is a vector space isomorphism. By the [[Chapter 1 - Self-Adjoint and Normal Operators|matrix representation of the adjoint with respect to an orthonormal basis]] over $\mathbb{R}$,
$$
T^* = T \iff \mathcal{M}(T^*, (e_1, \dots, e_n)) = \mathcal{M}(T, (e_1, \dots, e_n)) \iff \Phi(T)^t = \Phi(T).
$$
   Thus $\Phi$ restricts to a vector space isomorphism from $\mathcal{S}(V)$ onto the subspace $\operatorname{Sym}_n(\mathbb{R}) := \{A \in \mathbb{R}^{n \times n} : A^t = A\}$ of real symmetric $n \times n$ matrices. For each pair $(j, k) \in \{1, \dots, n\}^2$ with $j \le k$, define $E^{(j,k)} \in \mathbb{R}^{n \times n}$ entrywise by:
$$
\begin{gather}
(E^{(j,k)})_{p,q} := \begin{cases} 1 & \text{if } (p,q) = (j,k) \text{ or } (p,q) = (k,j), \\ 0 & \text{otherwise.} \end{cases} \tag{2}
\end{gather}
$$
   Each $E^{(j,k)}$ belongs to $\operatorname{Sym}_n(\mathbb{R})$ by symmetry of the defining condition in $p$ and $q$. Moreover, every $A \in \operatorname{Sym}_n(\mathbb{R})$ satisfies
$$
\begin{gather}
A = \sum_{1 \le j \le k \le n} A_{j,k} E^{(j,k)}, \tag{3}
\end{gather}
$$
   because for $p \le q$ the $(p,q)$-entry of the right-hand side of step 3 is $A_{p,q}$, and for $p > q$ it is $A_{q,p} = A_{p,q}$. If $\sum_{1 \le j \le k \le n} c_{j,k} E^{(j,k)} = 0$ for scalars $c_{j,k} \in \mathbb{R}$, evaluating the $(p,q)$-entry for each $1 \le p \le q \le n$ yields $c_{p,q} = 0$. Hence $\{E^{(j,k)} : 1 \le j \le k \le n\}$ is a basis of $\operatorname{Sym}_n(\mathbb{R})$. Counting the basis elements gives
$$
\dim \mathcal{S}(V) = \dim \operatorname{Sym}_n(\mathbb{R}) = \sum_{k=1}^n k = \frac{n(n + 1)}{2}.
$$

3. **Failure Over $\mathbb{C}$:** Assume $\mathbb{F} = \mathbb{C}$, and recall $n = \dim V \ge 1$. The identity operator $I_V \in \mathcal{L}(V)$ is nonzero and self-adjoint ($I_V^* = I_V$). By conjugate homogeneity of the adjoint,
$$
(iI_V)^* = \overline{i}\,I_V^* = -iI_V.
$$
Because $iI_V - (-iI_V) = 2iI_V \neq 0_{\mathcal{L}(V)}$, it follows that $(iI_V)^* \neq iI_V$, so $iI_V$ is not self-adjoint. Hence the set of self-adjoint operators on $V$ is not closed under complex scalar multiplication and is therefore not a subspace of $\mathcal{L}(V)$.
$$\textbf{Q.E.D.}$$