---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be an arbitrary (not necessarily finite-dimensional) inner product space over $\mathbb{F}$ with unique additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), inner product $\langle \cdot, \cdot \rangle : V \times V \to \mathbb{F}$, and induced norm $\|\cdot\|$ ([[Chapter 1 - Inner Products and Norms]]), and let $U$ be a finite-dimensional subspace of $V$ with $m := \dim U \ge 0$ ([[Chapter 3 - Subspaces, Sums, and Direct Sums]], [[Chapter 3 - Orthogonal Complements and Minimization Problems]]). By [[Proof of Direct-Sum Decomposition of a Subspace and Its Orthogonal Complement]], $V = U \oplus U^\perp$, so every $v \in V$ decomposes uniquely as $v = u + w$ with $u \in U$ and $w \in U^\perp$, defining the orthogonal projection $P_U : V \to V$ via $P_U v := u$ ([[Chapter 3 - Orthogonal Complements and Minimization Problems]]). Part (j) additionally assumes $V$ is finite-dimensional, and part (k) lets $X$ and $Y$ be finite-dimensional subspaces of $V$. Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with the Euclidean inner product, $U = X := \operatorname{span}((1_{\mathbb{F}}, 0_{\mathbb{F}}))$, and $Y := \operatorname{span}((0_{\mathbb{F}}, 1_{\mathbb{F}}))$—where $P_U(z_1, z_2) = (z_1, 0_{\mathbb{F}})$, $P_{U^\perp}(z_1, z_2) = (0_{\mathbb{F}}, z_2) = (I_V - P_U)(z_1, z_2)$, and $P_X P_Y = 0_{\mathcal{L}(V)}$—supplies an explicit **Non-Vacuity Witness** satisfying all twelve parts simultaneously.

---
### Boundary Case ($\dim U = 0$, $U = \{0_V\}$)
Suppose $\dim U = 0$. By [[Proof of Uniqueness of Basis Classification]], $U = \{0_V\}$, and by part (b) of [[Proof of Elementary Properties of Orthogonal Complements]], $U^\perp = \{0_V\}^\perp = V$. Hence every $v \in V$ uniquely decomposes as $v = 0_V + v$ with $0_V \in U$ and $v \in U^\perp$, so $P_U v = 0_V$ for all $v \in V$, meaning $P_U = 0_{\mathcal{L}(V)}$. Then:
- $0_{\mathcal{L}(V)} \in \mathcal{L}(V)$ (part (a));
- $P_U 0_V = 0_V$ (part (b)) and $P_U w = 0_V$ for all $w \in V = U^\perp$ (part (c));
- $\operatorname{range} P_U = \{0_V\} = U$ (part (d)) and $\operatorname{null} P_U = V = U^\perp$ (part (e));
- $v - P_U v = v \in V = U^\perp$ (part (f)) and $P_U^2 = 0_{\mathcal{L}(V)} = P_U$ (part (g));
- $\|P_U v\| = \|0_V\| = 0 \le \|v\|$ by [[Proof of Elementary Properties of the Induced Norm]] (part (h));
- the sole orthonormal basis of $U = \{0_V\}$ is the empty list $()$ ($m = 0$), whose empty sum equals $0_V = P_U v$ (part (i));
- when $V$ is finite-dimensional, $P_{U^\perp} = P_V = I_V = I_V - 0_{\mathcal{L}(V)} = I_V - P_U$ (part (j));
- for $v \in V$, the sole element of $U = \{0_V\}$ is $w = 0_V = P_U v$, which satisfies $\langle 0_V, v \rangle = 0_{\mathbb{F}} = \langle 0_V, 0_V \rangle$ (part (l)).

(These assertions likewise cover $V = \{0_V\}$, where $U = X = Y = \{0_V\}$.) Assume henceforth that $U$ is any finite-dimensional subspace of $V$ (with $m \ge 1$ in part (i)).

---
### Linearity, Values, Range, Null Space, and Residual (Parts (a)–(f))
Let $v, v_1, v_2 \in V$ and $\lambda \in \mathbb{F}$.

- **Part (a) ($P_U \in \mathcal{L}(V)$):** Write $v_1 = u_1 + w_1$ and $v_2 = u_2 + w_2$ with $u_1, u_2 \in U$ and $w_1, w_2 \in U^\perp$, so $P_U v_1 = u_1$ and $P_U v_2 = u_2$. Then $v_1 + v_2 = (u_1 + u_2) + (w_1 + w_2)$. Because $U$ and $U^\perp$ are subspaces of $V$ (part (a) of [[Proof of Elementary Properties of Orthogonal Complements]]), $u_1 + u_2 \in U$ and $w_1 + w_2 \in U^\perp$, so uniqueness of the direct-sum decomposition $V = U \oplus U^\perp$ gives:
$$
\begin{gather}
P_U(v_1 + v_2) = u_1 + u_2 = P_U v_1 + P_U v_2. \tag{1}
\end{gather}
$$
  Similarly, writing $v = u + w$ with $u \in U$ and $w \in U^\perp$ gives $\lambda v = \lambda u + \lambda w$ with $\lambda u \in U$ and $\lambda w \in U^\perp$, so uniqueness gives:
$$
\begin{gather}
P_U(\lambda v) = \lambda u = \lambda P_U v. \tag{2}
\end{gather}
$$
  Steps 1 and 2 verify additivity and homogeneity of $P_U$, proving $P_U \in \mathcal{L}(V)$ ([[Chapter 1 - Vector Space of Linear Maps]]).
- **Part (b) ($P_U u = u$ for $u \in U$):** For any $u \in U$, $0_V \in U^\perp$ (part (a) of [[Proof of Elementary Properties of Orthogonal Complements]]) allows writing $u = u + 0_V$ with $u \in U$ and $0_V \in U^\perp$. Uniqueness yields $P_U u = u$.
- **Part (c) ($P_U w = 0_V$ for $w \in U^\perp$):** For any $w \in U^\perp$, $0_V \in U$ ([[Proof of the Subspace Criterion]]) allows writing $w = 0_V + w$ with $0_V \in U$ and $w \in U^\perp$. Uniqueness yields $P_U w = 0_V$.
- **Part (d) ($\operatorname{range} P_U = U$):** By definition of $P_U$, $P_U v \in U$ for every $v \in V$, so $\operatorname{range} P_U \subseteq U$. Conversely, for every $u \in U$, part (b) yields $u = P_U u \in \operatorname{range} P_U$, giving $U \subseteq \operatorname{range} P_U$. Hence $\operatorname{range} P_U = U$.
- **Part (e) ($\operatorname{null} P_U = U^\perp$):** Part (c) shows $U^\perp \subseteq \operatorname{null} P_U$. Conversely, if $v \in \operatorname{null} P_U$, write $v = u + w$ with $u \in U$ and $w \in U^\perp$; then $u = P_U v = 0_V$, so $v = 0_V + w = w \in U^\perp$. Thus $\operatorname{null} P_U \subseteq U^\perp$, giving $\operatorname{null} P_U = U^\perp$.
- **Part (f) ($v - P_U v \in U^\perp$):** Writing $v = u + w$ with $u \in U$ and $w \in U^\perp$ gives $P_U v = u$, whence $v - P_U v = v - u = w \in U^\perp$.

---
### Idempotency, Contraction, and Orthonormal Basis Formula (Parts (g)–(i))
- **Part (g) ($P_U^2 = P_U$):** Let $v \in V$. By part (d), $P_U v \in U$, so applying part (b) to the vector $P_U v \in U$ gives $(P_U^2)v = P_U(P_U v) = P_U v$ ([[Proof of Algebraic Properties of Products of Linear Maps]]). Because this equality holds for all $v \in V$, $P_U^2 = P_U$ (consistent with [[Proof of Direct-Sum Decomposition Induced by Idempotent Operators]]).
- **Part (h) ($\|P_U v\| \le \|v\|$):** Let $v \in V$, and set $u := P_U v \in U$ and $w := v - P_U v \in U^\perp$ (using parts (d) and (f)). Then $v = u + w$, and because $u \in U$ and $w \in U^\perp$, $\langle u, w \rangle = 0_{\mathbb{F}}$, i.e., $u \perp w$. Applying [[Proof of the Pythagorean Theorem in Inner Product Spaces]] and nonnegativity of the induced norm ([[Proof of Elementary Properties of the Induced Norm]]) gives:
$$
\begin{gather}
\|P_U v\|^2 = \|u\|^2 \le \|u\|^2 + \|w\|^2 = \|u + w\|^2 = \|v\|^2. \tag{3}
\end{gather}
$$
  Taking nonnegative square roots of both sides of step 3 yields $\|P_U v\| \le \|v\|$.
- **Part (i) (Orthonormal Basis Formula):** Let $e_1, \dots, e_m$ ($m \ge 1$) be an orthonormal basis of $U$, and let $v \in V$. Because $P_U v \in U$ (part (d)), [[Proof of Fourier Expansion, Parseval's Identity, and Inner-Product Coordinates]] applied to the inner product space $U$ yields:
$$
\begin{gather}
P_U v = \sum_{k=1}^m \langle P_U v, e_k \rangle e_k. \tag{4}
\end{gather}
$$
  For each $k \in \{1, \dots, m\}$, $e_k \in U$ and $v - P_U v \in U^\perp$ (part (f)), so $\langle e_k, v - P_U v \rangle = 0_{\mathbb{F}}$. By conjugate symmetry ([[Chapter 1 - Inner Products and Norms]]) and additivity in the first slot ([[Chapter 1 - Inner Products and Norms]]), $\langle v - P_U v, e_k \rangle = 0_{\mathbb{F}}$, whence $\langle v, e_k \rangle - \langle P_U v, e_k \rangle = 0_{\mathbb{F}}$, i.e., $\langle P_U v, e_k \rangle = \langle v, e_k \rangle$. Substituting this into step 4 yields:
$$
\begin{gather}
P_U v = \sum_{k=1}^m \langle v, e_k \rangle e_k. \tag{5}
\end{gather}
$$

---
### Complementary Projection, Orthogonal Composition, and Riesz Characterization (Parts (j)–(l))
- **Part (j) ($P_{U^\perp} = I_V - P_U$ when $V$ Is Finite-Dimensional):** Assume $V$ is finite-dimensional. By part (a) of [[Proof of Elementary Properties of Orthogonal Complements]] and [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional]], $U^\perp$ is a finite-dimensional subspace of $V$, so $P_{U^\perp} \in \mathcal{L}(V)$ is defined. Moreover, [[Proof of Double Orthogonal Complement Recovery]] gives $(U^\perp)^\perp = U$. For any $v \in V$, write $v = u + w$ with $u = P_U v \in U = (U^\perp)^\perp$ and $w = v - P_U v \in U^\perp$. Because $v = w + u$ with $w \in U^\perp$ and $u \in (U^\perp)^\perp$, the definition of $P_{U^\perp}$ (applied to the finite-dimensional subspace $U^\perp$) gives:
$$
\begin{gather}
P_{U^\perp} v = w = v - P_U v = (I_V - P_U)v \tag{6}
\end{gather}
$$
  (using vector space operations in $\mathcal{L}(V)$, [[Proof of Vector Space Structure of the Space of Linear Maps]]). Because step 6 holds for all $v \in V$, $P_{U^\perp} = I_V - P_U$.
- **Part (k) (Vanishing Product $P_X P_Y = 0_{\mathcal{L}(V)}$):** Let $X$ and $Y$ be finite-dimensional subspaces of $V$ (covering $X = \{0_V\}$ or $Y = \{0_V\}$ as well). By definition of composition and null spaces ([[Chapter 2 - Null Spaces and Ranges]], [[Proof of Algebraic Properties of Products of Linear Maps]]), $P_X P_Y = 0_{\mathcal{L}(V)}$ holds if and only if $P_X(P_Y v) = 0_V$ for all $v \in V$, which holds if and only if $\operatorname{range} P_Y \subseteq \operatorname{null} P_X$. Applying part (d) to $Y$ and part (e) to $X$ gives $\operatorname{range} P_Y = Y$ and $\operatorname{null} P_X = X^\perp$, so:
$$
\begin{gather}
P_X P_Y = 0_{\mathcal{L}(V)} \iff Y \subseteq X^\perp. \tag{7}
\end{gather}
$$
  By definition of $X^\perp$ ([[Chapter 3 - Orthogonal Complements and Minimization Problems]]), $Y \subseteq X^\perp$ holds if and only if $\langle x, y \rangle = 0_{\mathbb{F}}$ for all $x \in X$ and all $y \in Y$. Combining this equivalence with step 7 proves that $P_X P_Y = 0_{\mathcal{L}(V)}$ if and only if $\langle x, y \rangle = 0_{\mathbb{F}}$ for all $x \in X$ and all $y \in Y$.
- **Part (l) (Riesz Representation Characterization of $P_U v$):** Fix $v \in V$, and define $\varphi : U \to \mathbb{F}$ by $\varphi(u) := \langle u, v \rangle$ for all $u \in U$. By part (a) of [[Proof of Elementary Algebraic Properties of an Inner Product]], $u \mapsto \langle u, v \rangle$ lies in $\mathcal{L}(V, \mathbb{F})$, so its restriction $\varphi$ to the subspace $U$ belongs to $U' = \mathcal{L}(U, \mathbb{F})$ ([[Chapter 3 - Subspaces, Sums, and Direct Sums]]). Because $U$ is a finite-dimensional inner product space under the restricted inner product ([[Chapter 1 - Inner Products and Norms]]), [[Proof of the Riesz Representation Theorem]] applied to $U$ guarantees a unique vector $w \in U$ such that $\varphi(u) = \langle u, w \rangle$ for every $u \in U$.

  Now $P_U v \in U$ by part (d), and $v - P_U v \in U^\perp$ by part (f), so $\langle u, v - P_U v \rangle = 0_{\mathbb{F}}$ for every $u \in U$. Using additivity in the second slot (part (d) of [[Proof of Elementary Algebraic Properties of an Inner Product]]) gives, for every $u \in U$:
$$
\begin{gather}
\varphi(u) = \langle u, v \rangle = \langle u, P_U v + (v - P_U v) \rangle = \langle u, P_U v \rangle + \langle u, v - P_U v \rangle = \langle u, P_U v \rangle. \tag{8}
\end{gather}
$$
  Because $P_U v \in U$ satisfies step 8 for every $u \in U$, uniqueness of the Riesz representing vector $w \in U$ from [[Proof of the Riesz Representation Theorem]] forces $w = P_U v$.
$$\textbf{Q.E.D.}$$