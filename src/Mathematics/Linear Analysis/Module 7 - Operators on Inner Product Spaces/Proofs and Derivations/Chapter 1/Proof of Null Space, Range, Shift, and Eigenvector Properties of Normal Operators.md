---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field, let $V$ be a nonzero finite-dimensional inner product space over $\mathbb{F}$ with inner product $\langle \cdot, \cdot \rangle : V \times V \to \mathbb{F}$ and [[Chapter 1 - Inner Products and Norms|induced norm]] $\|v\| := \sqrt{\langle v, v \rangle}$, and let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Self-Adjoint and Normal Operators|normal operator]], so $TT^* = T^*T$. Taking $V = \mathbb{R}^3$ with the Euclidean inner product and $T \in \mathcal{L}(\mathbb{R}^3)$ defined by $T(x_1, x_2, x_3) := (-x_2, x_1, 0)$—a normal operator with $T^*(x_1, x_2, x_3) = (x_2, -x_1, 0)$, $\operatorname{null} T = \operatorname{null} T^* = \operatorname{span}((0, 0, 1))$, $\operatorname{range} T = \operatorname{range} T^* = \operatorname{span}((1, 0, 0), (0, 1, 0))$, and $\mathbb{R}^3 = \operatorname{null} T \oplus \operatorname{range} T$—supplies an explicit **Non-Vacuity Witness** satisfying all hypotheses.

---
### Equality of Null Spaces ($\operatorname{null} T = \operatorname{null} T^*$)
Because $T$ is normal on the nonzero finite-dimensional inner product space $V$, the [[Proof of Norm-Equality Characterization of Normal Operators|norm-equality characterization of normal operators]] gives $\|Tv\| = \|T^*v\|$ for every $v \in V$. Combining this with [[Chapter 1 - Inner Products and Norms|definiteness of the norm]] yields, for every $v \in V$:
$$
v \in \operatorname{null} T \iff Tv = 0_V \iff \|Tv\| = 0 \iff \|T^*v\| = 0 \iff T^*v = 0_V \iff v \in \operatorname{null} T^*.
$$
Hence $\operatorname{null} T = \operatorname{null} T^*$.

---
### Equality of Ranges ($\operatorname{range} T = \operatorname{range} T^*$)
By the [[Chapter 1 - Self-Adjoint and Normal Operators|orthogonal complement relations between null spaces and ranges of adjoints]] together with $\operatorname{null} T = \operatorname{null} T^*$ established above:
$$
\operatorname{range} T = (\operatorname{null} T^*)^\perp = (\operatorname{null} T)^\perp = \operatorname{range} T^*.
$$

---
### Orthogonal Direct-Sum Decomposition ($V = \operatorname{null} T \oplus \operatorname{range} T$)
Because $\operatorname{null} T$ is a subspace of the finite-dimensional inner product space $V$, $\operatorname{null} T$ is finite-dimensional, so [[Proof of Direct-Sum Decomposition of a Subspace and Its Orthogonal Complement|the orthogonal complement direct-sum decomposition]] applies. Combining that decomposition with the [[Chapter 1 - Self-Adjoint and Normal Operators|adjoint relation]] $(\operatorname{null} T)^\perp = \operatorname{range} T^*$ and $\operatorname{range} T^* = \operatorname{range} T$ established above yields:
$$
V = \operatorname{null} T \oplus (\operatorname{null} T)^\perp = \operatorname{null} T \oplus \operatorname{range} T^* = \operatorname{null} T \oplus \operatorname{range} T.
$$

---
### Normality of Spectral Shifts ($T - \lambda I$ is normal for all $\lambda \in \mathbb{F}$)
Let $\lambda \in \mathbb{F}$ be arbitrary. Using [[Chapter 1 - Self-Adjoint and Normal Operators|additivity, conjugate homogeneity, and $I^* = I$ for the adjoint]], together with $TT^* = T^*T$:
$$
\begin{align}
(T - \lambda I)(T - \lambda I)^* &= (T - \lambda I)(T^* - \bar{\lambda}I) \\
&= TT^* - \bar{\lambda}T - \lambda T^* + \lambda\bar{\lambda}I \\
&= T^*T - \lambda T^* - \bar{\lambda}T + \bar{\lambda}\lambda I \\
&= (T^* - \bar{\lambda}I)(T - \lambda I) \\
&= (T - \lambda I)^*(T - \lambda I).
\end{align}
$$
Thus $T - \lambda I$ commutes with its adjoint and is therefore normal.

---
### Shared Eigenvectors with Conjugate Eigenvalues ($Tv = \lambda v \iff T^*v = \bar{\lambda}v$)
Let $v \in V$ and $\lambda \in \mathbb{F}$ be arbitrary. By the preceding part, $T - \lambda I$ is normal, so the [[Proof of Norm-Equality Characterization of Normal Operators|norm-equality characterization of normal operators]] applies to $T - \lambda I$ and gives:
$$
\|(T - \lambda I)v\| = \|(T - \lambda I)^*v\| = \|(T^* - \bar{\lambda}I)v\|.
$$
By definiteness of the norm, $\|(T - \lambda I)v\| = 0$ if and only if $\|(T^* - \bar{\lambda}I)v\| = 0$, which means $(T - \lambda I)v = 0_V$ if and only if $(T^* - \bar{\lambda}I)v = 0_V$; equivalently, $Tv = \lambda v$ if and only if $T^*v = \bar{\lambda}v$.

---
### Stabilization of Iterated Null Spaces and Ranges ($\operatorname{null} T^k = \operatorname{null} T$ and $\operatorname{range} T^k = \operatorname{range} T$ for all $k \ge 1$)
Proceed by mathematical induction on the integer $k \ge 1$.

1. **Base Case ($k = 1$):** Since $T^1 = T$, $\operatorname{null} T^1 = \operatorname{null} T$ and $\operatorname{range} T^1 = \operatorname{range} T$ hold identically.
2. **Inductive Step for Null Spaces:** Assume $\operatorname{null} T^k = \operatorname{null} T$ for some integer $k \ge 1$.
   - If $v \in \operatorname{null} T$, then $Tv = 0_V$, so $T^{k+1}v = T^k(Tv) = T^k(0_V) = 0_V$, whence $\operatorname{null} T \subseteq \operatorname{null} T^{k+1}$.
   - Conversely, let $v \in \operatorname{null} T^{k+1}$. Then $T^k(Tv) = T^{k+1}v = 0_V$, so $Tv \in \operatorname{null} T^k = \operatorname{null} T$ by the inductive hypothesis. Thus $Tv \in \operatorname{null} T \cap \operatorname{range} T$. Because $V = \operatorname{null} T \oplus \operatorname{range} T$ (established above), the [[Proof of Intersection Criterion for Direct Sums of Two Subspaces|intersection criterion for direct sums of two subspaces]] gives $\operatorname{null} T \cap \operatorname{range} T = \{0_V\}$. Consequently, $Tv = 0_V$, i.e., $v \in \operatorname{null} T$.
   Therefore $\operatorname{null} T^{k+1} = \operatorname{null} T$, completing the induction for null spaces.
3. **Range Equality for All $k \ge 1$:** Fix any integer $k \ge 1$. For every $v \in V$, $T^k v = T(T^{k-1}v) \in \operatorname{range} T$, so $\operatorname{range} T^k$ is a subspace of $\operatorname{range} T$. By the Fundamental Theorem of Linear Maps (Rank-Nullity) applied to $T^k$ and $T$ on the finite-dimensional space $V$, together with $\operatorname{null} T^k = \operatorname{null} T$:
$$
\dim \operatorname{range} T^k = \dim V - \dim \operatorname{null} T^k = \dim V - \dim \operatorname{null} T = \dim \operatorname{range} T.
$$
   Because $\operatorname{range} T^k$ is a subspace of the finite-dimensional space $\operatorname{range} T$ with $\dim \operatorname{range} T^k = \dim \operatorname{range} T$, $\operatorname{range} T^k = \operatorname{range} T$.
$$\textbf{Q.E.D.}$$