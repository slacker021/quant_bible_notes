---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be an arbitrary (not necessarily finite-dimensional) inner product space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, inner product $\langle \cdot, \cdot \rangle : V \times V \to \mathbb{F}$, and [[Chapter 1 - Inner Products and Norms|induced norm]] $\|\cdot\|$, and let $U$ be a [[Chapter 3 - Subspaces, Sums, and Direct Sums|finite-dimensional subspace]] of $V$ with $m := \dim U \ge 0$. By the [[Proof of Direct-Sum Decomposition of a Subspace and Its Orthogonal Complement|direct-sum decomposition of a subspace and its orthogonal complement]], $V = U \oplus U^\perp$, so every $v \in V$ decomposes uniquely as $v = u + w$ with $u \in U$ and $w \in U^\perp$, defining the [[Chapter 3 - Orthogonal Complements and Minimization Problems|orthogonal projection]] $P_U : V \to V$ via $P_U v := u$. Part (j) additionally assumes $V$ is finite-dimensional, and part (k) lets $X$ and $Y$ be finite-dimensional subspaces of $V$. Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ with its [[Proof of Algebraic Properties of Fn|standard coordinate structure]] and the Euclidean inner product, $U = X := \operatorname{span}((1_{\mathbb{F}}, 0_{\mathbb{F}}))$, and $Y := \operatorname{span}((0_{\mathbb{F}}, 1_{\mathbb{F}}))$—where $P_U(z_1, z_2) = (z_1, 0_{\mathbb{F}})$, $P_{U^\perp}(z_1, z_2) = (0_{\mathbb{F}}, z_2) = (I_V - P_U)(z_1, z_2)$, and $P_X P_Y = 0_{\mathcal{L}(V)}$—supplies an explicit **Non-Vacuity Witness** satisfying all twelve parts simultaneously.

---
### Boundary Case ($\dim U = 0$, $U = \{0_V\}$)
Suppose $\dim U = 0$. By [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|existence of a basis]] and [[Proof of Invariance of Basis Length|invariance of basis length]], the empty list $()$ is a basis of $U$, so [[Proof that Span is the Smallest Containing Subspace|the span characterization]] yields $U = \operatorname{span}(()) = \{0_V\}$; by [[Proof of Elementary Properties of Orthogonal Complements|elementary properties of orthogonal complements]], $U^\perp = \{0_V\}^\perp = V$. Hence every $v \in V$ uniquely decomposes as $v = 0_V + v$ with $0_V \in U$ and $v \in U^\perp$, so $P_U v = 0_V$ for all $v \in V$, meaning $P_U = 0_{\mathcal{L}(V)}$. Then:
- $0_{\mathcal{L}(V)} \in \mathcal{L}(V)$ (part (a));
- $P_U 0_V = 0_V$ (part (b)) and $P_U w = 0_V$ for all $w \in V = U^\perp$ (part (c));
- $\operatorname{range} P_U = \{0_V\} = U$ (part (d)) and $\operatorname{null} P_U = V = U^\perp$ (part (e));
- $v - P_U v = v \in V = U^\perp$ (part (f)) and $P_U^2 = 0_{\mathcal{L}(V)} = P_U$ (part (g));
- $\|P_U v\| = \|0_V\| = 0 \le \|v\|$ by [[Proof of Elementary Properties of the Induced Norm|elementary properties of the induced norm]] (part (h));
- the sole orthonormal basis of $U = \{0_V\}$ is the empty list $()$ ($m = 0$), whose empty sum equals $0_V = P_U v$ (part (i));
- when $V$ is finite-dimensional, $P_{U^\perp} = P_V = I_V = I_V - 0_{\mathcal{L}(V)} = I_V - P_U$ (part (j));
- for $v \in V$, the sole element of $U = \{0_V\}$ is $w = 0_V = P_U v$, which satisfies $\langle 0_V, v \rangle = 0_{\mathbb{F}} = \langle 0_V, 0_V \rangle$ (part (l)).

(These assertions likewise cover $V = \{0_V\}$, where $U = X = Y = \{0_V\}$.) Assume henceforth that $U$ is any finite-dimensional subspace of $V$ (with $m \ge 1$ in part (i)).

---
### Linearity, Values, Range, Null Space, and Residual (Parts (a)–(f))
Let $v, v_1, v_2 \in V$ and $\lambda \in \mathbb{F}$.

- **Part (a) ($P_U \in \mathcal{L}(V)$):** Write $v_1 = u_1 + w_1$ and $v_2 = u_2 + w_2$ with $u_1, u_2 \in U$ and $w_1, w_2 \in U^\perp$, so $P_U v_1 = u_1$ and $P_U v_2 = u_2$. Then $v_1 + v_2 = (u_1 + u_2) + (w_1 + w_2)$. Because $U$ is a subspace of $V$ by hypothesis and $U^\perp$ is a subspace of $V$ by [[Proof of Elementary Properties of Orthogonal Complements|elementary properties of orthogonal complements]], $u_1 + u_2 \in U$ and $w_1 + w_2 \in U^\perp$, so uniqueness of the direct-sum decomposition $V = U \oplus U^\perp$ gives:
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
  Steps 1 and 2 verify additivity and homogeneity of $P_U$, proving that $P_U$ belongs to the [[Chapter 1 - Vector Space of Linear Maps|vector space of linear maps]] $\mathcal{L}(V)$.
- **Part (b) ($P_U u = u$ for $u \in U$):** For any $u \in U$, $0_V \in U^\perp$ by [[Proof of Elementary Properties of Orthogonal Complements|elementary properties of orthogonal complements]], which allows writing $u = u + 0_V$ with $u \in U$ and $0_V \in U^\perp$. Uniqueness yields $P_U u = u$.
- **Part (c) ($P_U w = 0_V$ for $w \in U^\perp$):** For any $w \in U^\perp$, $0_V \in U$ by the [[Proof of the Subspace Criterion|subspace criterion]], which allows writing $w = 0_V + w$ with $0_V \in U$ and $w \in U^\perp$. Uniqueness yields $P_U w = 0_V$.
- **Part (d) ($\operatorname{range} P_U = U$):** By definition of $P_U$, $P_U v \in U$ for every $v \in V$, so $\operatorname{range} P_U \subseteq U$. Conversely, for every $u \in U$, part (b) yields $u = P_U u \in \operatorname{range} P_U$, giving $U \subseteq \operatorname{range} P_U$. Hence $\operatorname{range} P_U = U$.
- **Part (e) ($\operatorname{null} P_U = U^\perp$):** Part (c) shows $U^\perp \subseteq \operatorname{null} P_U$. Conversely, if $v \in \operatorname{null} P_U$, write $v = u + w$ with $u \in U$ and $w \in U^\perp$; then $u = P_U v = 0_V$, so $v = 0_V + w = w \in U^\perp$. Thus $\operatorname{null} P_U \subseteq U^\perp$, giving $\operatorname{null} P_U = U^\perp$.
- **Part (f) ($v - P_U v \in U^\perp$):** Writing $v = u + w$ with $u \in U$ and $w \in U^\perp$ gives $P_U v = u$, whence $v - P_U v = v - u = w \in U^\perp$.

---
### Idempotency, Contraction, and Orthonormal Basis Formula (Parts (g)–(i))
- **Part (g) ($P_U^2 = P_U$):** Let $v \in V$. By part (d), $P_U v \in U$, so applying part (b) to the vector $P_U v \in U$ gives $(P_U^2)v = P_U(P_U v) = P_U v$ by [[Proof of Algebraic Properties of Products of Linear Maps|algebraic properties of products of linear maps]]. Because this equality holds for all $v \in V$, $P_U^2 = P_U$, consistent with the [[Proof of Direct-Sum Decomposition Induced by Idempotent Operators|direct-sum decomposition induced by idempotent operators]].
- **Part (h) ($\|P_U v\| \le \|v\|$):** Let $v \in V$, and set $u := P_U v \in U$ and $w := v - P_U v \in U^\perp$ (using parts (d) and (f)). Then $v = u + w$, and because $u \in U$ and $w \in U^\perp$, $\langle u, w \rangle = 0_{\mathbb{F}}$, i.e., $u \perp w$. Applying the [[Proof of the Pythagorean Theorem in Inner Product Spaces|Pythagorean theorem]] and [[Proof of Elementary Properties of the Induced Norm|nonnegativity of the induced norm]] gives:
$$
\begin{gather}
\|P_U v\|^2 = \|u\|^2 \le \|u\|^2 + \|w\|^2 = \|u + w\|^2 = \|v\|^2. \tag{3}
\end{gather}
$$
  Taking nonnegative square roots of both sides of step 3 yields $\|P_U v\| \le \|v\|$.
- **Part (i) (Orthonormal Basis Formula):** Let $e_1, \dots, e_m$ ($m \ge 1$) be an orthonormal basis of $U$, and let $v \in V$. Because $P_U v \in U$ (part (d)), the [[Proof of Fourier Expansion, Parseval's Identity, and Inner-Product Coordinates|Fourier expansion]] applied to the inner product space $U$ yields:
$$
\begin{gather}
P_U v = \sum_{k=1}^m \langle P_U v, e_k \rangle e_k. \tag{4}
\end{gather}
$$
  For each $k \in \{1, \dots, m\}$, $e_k \in U$ and $v - P_U v \in U^\perp$ (part (f)), so $\langle e_k, v - P_U v \rangle = 0_{\mathbb{F}}$. By [[Chapter 1 - Inner Products and Norms|conjugate symmetry, additivity, and homogeneity in the first slot]], $\langle v - P_U v, e_k \rangle = 0_{\mathbb{F}}$, whence $\langle v, e_k \rangle - \langle P_U v, e_k \rangle = 0_{\mathbb{F}}$, i.e., $\langle P_U v, e_k \rangle = \langle v, e_k \rangle$. Substituting this into step 4 yields:
$$
\begin{gather}
P_U v = \sum_{k=1}^m \langle v, e_k \rangle e_k. \tag{5}
\end{gather}
$$

---
### Complementary Projection, Orthogonal Composition, and Riesz Characterization (Parts (j)–(l))
- **Part (j) ($P_{U^\perp} = I_V - P_U$ when $V$ Is Finite-Dimensional):** Assume $V$ is finite-dimensional. By [[Proof of Elementary Properties of Orthogonal Complements|elementary properties of orthogonal complements]] and the fact that [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional|every subspace of a finite-dimensional vector space is finite-dimensional]], $U^\perp$ is a finite-dimensional subspace of $V$, so $P_{U^\perp} \in \mathcal{L}(V)$ is defined. Moreover, [[Proof of Double Orthogonal Complement Recovery|double orthogonal complement recovery]] gives $(U^\perp)^\perp = U$. For any $v \in V$, write $v = u + w$ with $u = P_U v \in U = (U^\perp)^\perp$ and $w = v - P_U v \in U^\perp$. Because $v = w + u$ with $w \in U^\perp$ and $u \in (U^\perp)^\perp$, the definition of $P_{U^\perp}$ (applied to the finite-dimensional subspace $U^\perp$) gives:
$$
\begin{gather}
P_{U^\perp} v = w = v - P_U v = (I_V - P_U)v \tag{6}
\end{gather}
$$
  using the [[Proof of Vector Space Structure of the Space of Linear Maps|vector space operations]] in $\mathcal{L}(V)$. Because step 6 holds for all $v \in V$, $P_{U^\perp} = I_V - P_U$.
- **Part (k) (Vanishing Product $P_X P_Y = 0_{\mathcal{L}(V)}$):** Let $X$ and $Y$ be finite-dimensional subspaces of $V$ (covering $X = \{0_V\}$ or $Y = \{0_V\}$ as well). By the [[Proof of Algebraic Properties of Products of Linear Maps|definition of composition]] and [[Chapter 2 - Null Spaces and Ranges|null spaces]], $P_X P_Y = 0_{\mathcal{L}(V)}$ holds if and only if $P_X(P_Y v) = 0_V$ for all $v \in V$, which holds if and only if $\operatorname{range} P_Y \subseteq \operatorname{null} P_X$. Applying part (d) to $Y$ and part (e) to $X$ gives $\operatorname{range} P_Y = Y$ and $\operatorname{null} P_X = X^\perp$, so:
$$
\begin{gather}
P_X P_Y = 0_{\mathcal{L}(V)} \iff Y \subseteq X^\perp. \tag{7}
\end{gather}
$$
  By the [[Chapter 3 - Orthogonal Complements and Minimization Problems|definition]] of $X^\perp$, $Y \subseteq X^\perp$ holds if and only if $\langle x, y \rangle = 0_{\mathbb{F}}$ for all $x \in X$ and all $y \in Y$. Combining this equivalence with step 7 proves that $P_X P_Y = 0_{\mathcal{L}(V)}$ if and only if $\langle x, y \rangle = 0_{\mathbb{F}}$ for all $x \in X$ and all $y \in Y$.
- **Part (l) (Riesz Representation Characterization of $P_U v$):** Fix $v \in V$, and define $\varphi : U \to \mathbb{F}$ by $\varphi(u) := \langle u, v \rangle$ for all $u \in U$. By [[Proof of Elementary Algebraic Properties of an Inner Product|elementary algebraic properties of an inner product]], $u \mapsto \langle u, v \rangle$ lies in $\mathcal{L}(V, \mathbb{F})$, so its restriction $\varphi$ to the subspace $U$ belongs to $U' = \mathcal{L}(U, \mathbb{F})$ as a [[Chapter 3 - Subspaces, Sums, and Direct Sums|subspace restriction]]. Because $U$ is a finite-dimensional inner product space under the [[Chapter 1 - Inner Products and Norms|restricted inner product]], the [[Proof of the Riesz Representation Theorem|Riesz representation theorem]] applied to $U$ guarantees a unique vector $w \in U$ such that $\varphi(u) = \langle u, w \rangle$ for every $u \in U$.

  Now $P_U v \in U$ by part (d), and $v - P_U v \in U^\perp$ by part (f), so $\langle u, v - P_U v \rangle = 0_{\mathbb{F}}$ for every $u \in U$. Using [[Proof of Elementary Algebraic Properties of an Inner Product|additivity in the second slot]] gives, for every $u \in U$:
$$
\begin{gather}
\varphi(u) = \langle u, v \rangle = \langle u, P_U v + (v - P_U v) \rangle = \langle u, P_U v \rangle + \langle u, v - P_U v \rangle = \langle u, P_U v \rangle. \tag{8}
\end{gather}
$$
  Because $P_U v \in U$ satisfies step 8 for every $u \in U$, uniqueness of the Riesz representing vector $w \in U$ from the [[Proof of the Riesz Representation Theorem|Riesz representation theorem]] forces $w = P_U v$.
$$\textbf{Q.E.D.}$$