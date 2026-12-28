---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional inner product space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, inner product $\langle \cdot, \cdot \rangle$, and [[Chapter 1 - Inner Products and Norms|induced norm]] $\|\cdot\|$, let $W$ be an arbitrary inner product space over $\mathbb{F}$ (not necessarily finite-dimensional, except in Part (g) where $W$ is assumed finite-dimensional) with additive identity $0_W \in W$, and let $T \in \mathcal{L}(V, W)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear map]]. Taking $V = \mathbb{F}^2$ and $W = \mathbb{F}^2$ with the [[Proof of Algebraic Properties of Fn|Euclidean inner product]] ([[Chapter 1 - Inner Products and Norms|normed inner product space]]) together with $T(x_1, x_2) := (x_1, 0_{\mathbb{F}})$ (for which $T^\dagger(y_1, y_2) = (y_1, 0_{\mathbb{F}})$ satisfies (b)–(h)) alongside the invertible operator $I_{\mathbb{F}^2}$ (satisfying (a)) supplies explicit non-degenerate **Non-Vacuity Witnesses** covering all hypotheses and parts.

---
### Well-Definedness of the Pseudoinverse $T^\dagger$ (Including Infinite-Dimensional $W$)
Even when $W$ is infinite-dimensional, the orthogonal projection $P_{\operatorname{range} T} \in \mathcal{L}(W)$ is well-defined because $V$ is finite-dimensional: by the [[Proof of the Fundamental Theorem of Linear Maps|Fundamental Theorem of Linear Maps]], $\operatorname{range} T$ is a finite-dimensional [[Proof that the Range Is a Subspace|subspace]] of $W$ of dimension $\dim(\operatorname{range} T) = \dim V - \dim(\operatorname{null} T) < \infty$. Hence the [[Chapter 3 - Orthogonal Complements and Minimization Problems|theory of orthogonal complements]] and the [[Proof of Algebraic and Metric Properties of Orthogonal Projections|algebraic and metric properties of orthogonal projections]] ensure that $P_{\operatorname{range} T} \in \mathcal{L}(W)$ exists with $\operatorname{range} P_{\operatorname{range} T} = \operatorname{range} T$ and $\operatorname{null} P_{\operatorname{range} T} = (\operatorname{range} T)^\perp$, and the [[Proof of Direct-Sum Decomposition of a Subspace and Its Orthogonal Complement|direct-sum decomposition]] gives $W = \operatorname{range} T \oplus (\operatorname{range} T)^\perp$.

Simultaneously, by the [[Proof of Bijective Restriction of a Linear Map to the Orthogonal Complement of Its Null Space|bijective restriction of a linear map to the orthogonal complement of its null space]] and the [[Proof of Equivalence of Invertibility and Bijectivity for Linear Maps|equivalence of invertibility and bijectivity]], the restriction
$$
S := T|_{(\operatorname{null} T)^\perp} : (\operatorname{null} T)^\perp \to \operatorname{range} T \tag{1}
$$
is an invertible linear map with inverse $S^{-1} \in \mathcal{L}(\operatorname{range} T, (\operatorname{null} T)^\perp)$. Viewing $P_{\operatorname{range} T}$ as a linear map from $W$ to $\operatorname{range} T$ and $S^{-1}$ as a linear map from $\operatorname{range} T$ into $V$ (since $(\operatorname{null} T)^\perp \subseteq V$), the pseudoinverse $T^\dagger \in \mathcal{L}(W, V)$ is well-defined as the [[Proof of Algebraic Properties of Products of Linear Maps|composition]]
$$
T^\dagger w := (T|_{(\operatorname{null} T)^\perp})^{-1} P_{\operatorname{range} T} w = S^{-1}(P_{\operatorname{range} T} w) \qquad (w \in W). \tag{2}
$$
In particular, if $w \in (\operatorname{range} T)^\perp$, then $P_{\operatorname{range} T} w = 0_W$ by the [[Proof of Algebraic and Metric Properties of Orthogonal Projections|properties of orthogonal projections]], which implies $T^\dagger w = S^{-1}(0_W) = 0_V$ since [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|linear maps preserve zero]], whereas if $w \in \operatorname{range} T$, then $P_{\operatorname{range} T} w = w$ implies $T^\dagger w = S^{-1} w \in (\operatorname{null} T)^\perp$.

---
### Boundary Cases ($\dim V = 0$ or $T = 0_{\mathcal{L}(V, W)}$)
- If $\dim V = 0$ ($V = \{0_V\}$) or $T = 0_{\mathcal{L}(V, W)}$, then $\operatorname{null} T = V$, $(\operatorname{null} T)^\perp = \{0_V\}$ by the [[Proof of Elementary Properties of Orthogonal Complements|elementary properties of orthogonal complements]], $\operatorname{range} T = \{0_W\}$, $P_{\operatorname{range} T} = 0_{\mathcal{L}(W)}$, and $T^\dagger = 0_{\mathcal{L}(W, V)}$. Direct substitution verifies (b)–(f), (g) when $W$ is finite-dimensional (as $(0_{\mathcal{L}(W, V)})^\dagger = 0_{\mathcal{L}(V, W)} = T$), and (h) when $U = \{0_V\}$ gives $P_{\{0_V\}} = 0_{\mathcal{L}(V)}$. For (a), $T = 0_{\mathcal{L}(V, W)}$ is invertible if and only if $\dim V = 0$ and $\dim W = 0$ (since injectivity forces $V = \operatorname{null} T = \{0_V\}$ and surjectivity forces $W = \operatorname{range} T = \{0_W\}$), in which case $T^{-1} = 0_{\mathcal{L}(\{0_W\}, \{0_V\})} = T^\dagger$.

Assume henceforth that $\dim V \ge 1$ and $T \neq 0_{\mathcal{L}(V, W)}$ (except in Part (h) where $U = \{0_V\}$ is included seamlessly).

---
### Part (a): Invertible $T$ Implies $T^\dagger = T^{-1}$
Suppose $T \in \mathcal{L}(V, W)$ is [[Chapter 4 - Invertibility and Isomorphisms|invertible]]. By the [[Proof of Equivalence of Invertibility and Bijectivity for Linear Maps|equivalence of invertibility and bijectivity]], $T$ is both injective and surjective. Hence $\operatorname{null} T = \{0_V\}$ by the [[Proof of Null-Space Criterion for Injectivity|null-space criterion for injectivity]], and $\operatorname{range} T = W$. By the [[Proof of Elementary Properties of Orthogonal Complements|elementary properties of orthogonal complements]], $(\operatorname{null} T)^\perp = \{0_V\}^\perp = V$, so $S = T|_{(\operatorname{null} T)^\perp} = T$. Because $\operatorname{range} T = W$ is finite-dimensional, the [[Proof of Algebraic and Metric Properties of Orthogonal Projections|properties of orthogonal projections]] give $P_{\operatorname{range} T} = P_W = I_W$. Equation 2 therefore yields
$$
T^\dagger w = T^{-1}(I_W w) = T^{-1} w \qquad (w \in W), \tag{3}
$$
establishing $T^\dagger = T^{-1}$.

---
### Part (b): $T T^\dagger = P_{\operatorname{range} T}$
By the [[Proof of Direct-Sum Decomposition of a Subspace and Its Orthogonal Complement|direct-sum decomposition]], $W = \operatorname{range} T \oplus (\operatorname{range} T)^\perp$. Let $w \in W$ be arbitrary, and write $w = w_1 + w_2$ with $w_1 \in \operatorname{range} T$ and $w_2 \in (\operatorname{range} T)^\perp$. On $\operatorname{range} T$, equation 2 and the [[Proof of Algebraic and Metric Properties of Orthogonal Projections|properties of orthogonal projections]] give
$$
(T T^\dagger) w_1 = T(S^{-1}(P_{\operatorname{range} T} w_1)) = S(S^{-1} w_1) = w_1 = P_{\operatorname{range} T} w_1. \tag{4}
$$
On $(\operatorname{range} T)^\perp$, $T^\dagger w_2 = 0_V$ gives $(T T^\dagger) w_2 = T(0_V) = 0_W = P_{\operatorname{range} T} w_2$ since [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|linear maps preserve zero]]. By linearity of $T T^\dagger$ and $P_{\operatorname{range} T}$, $(T T^\dagger) w = (T T^\dagger) w_1 + (T T^\dagger) w_2 = P_{\operatorname{range} T} w_1 + P_{\operatorname{range} T} w_2 = P_{\operatorname{range} T} w$, proving $T T^\dagger = P_{\operatorname{range} T}$.

---
### Part (c): $T^\dagger T = P_{(\operatorname{null} T)^\perp}$
Because $\operatorname{null} T$ is [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional|finite-dimensional]], the [[Proof of Direct-Sum Decomposition of a Subspace and Its Orthogonal Complement|direct-sum decomposition]] yields $V = \operatorname{null} T \oplus (\operatorname{null} T)^\perp$, and [[Proof of Double Orthogonal Complement Recovery|double orthogonal complement recovery]] yields $((\operatorname{null} T)^\perp)^\perp = \operatorname{null} T$. Thus, by the [[Proof of Algebraic and Metric Properties of Orthogonal Projections|properties of orthogonal projections]], $P_{(\operatorname{null} T)^\perp} v_1 = v_1$ for all $v_1 \in (\operatorname{null} T)^\perp$ and $P_{(\operatorname{null} T)^\perp} v_2 = 0_V$ for all $v_2 \in \operatorname{null} T$.

For any $v_1 \in (\operatorname{null} T)^\perp$, $T v_1 \in \operatorname{range} T$, so $P_{\operatorname{range} T}(T v_1) = T v_1 = S v_1$, whence equation 2 gives
$$
(T^\dagger T) v_1 = S^{-1}(P_{\operatorname{range} T}(T v_1)) = S^{-1}(S v_1) = v_1 = P_{(\operatorname{null} T)^\perp} v_1. \tag{5}
$$
For any $v_2 \in \operatorname{null} T$, $T v_2 = 0_W$, so $(T^\dagger T) v_2 = T^\dagger(0_W) = 0_V = P_{(\operatorname{null} T)^\perp} v_2$. Decomposing an arbitrary $v \in V$ as $v = v_1 + v_2$ with $v_1 \in (\operatorname{null} T)^\perp$ and $v_2 \in \operatorname{null} T$ and applying linearity gives $(T^\dagger T) v = P_{(\operatorname{null} T)^\perp} v$, proving $T^\dagger T = P_{(\operatorname{null} T)^\perp}$.

---
### Part (d): $T = T P_{(\operatorname{null} T)^\perp} = P_{\operatorname{range} T} T$
For every $v \in V$, $Tv \in \operatorname{range} T$, so the [[Proof of Algebraic and Metric Properties of Orthogonal Projections|properties of orthogonal projections]] give $(P_{\operatorname{range} T} T) v = P_{\operatorname{range} T}(Tv) = Tv$, proving $T = P_{\operatorname{range} T} T$.

Next, let $v \in V$ be arbitrary, and write $v = u + x$ with $u \in \operatorname{null} T$ and $x \in (\operatorname{null} T)^\perp$ using the [[Proof of Direct-Sum Decomposition of a Subspace and Its Orthogonal Complement|direct-sum decomposition]]. Because $u \in \operatorname{null} T = ((\operatorname{null} T)^\perp)^\perp$ by [[Proof of Double Orthogonal Complement Recovery|double orthogonal complement recovery]], the [[Proof of Algebraic and Metric Properties of Orthogonal Projections|properties of orthogonal projections]] give $P_{(\operatorname{null} T)^\perp} u = 0_V$ and $P_{(\operatorname{null} T)^\perp} x = x$, so $P_{(\operatorname{null} T)^\perp} v = x$. Since $Tu = 0_W$, linearity of $T$ yields
$$
(T P_{(\operatorname{null} T)^\perp}) v = T(x) = T(v - u) = Tv - Tu = Tv - 0_W = Tv. \tag{6}
$$
Thus $T = T P_{(\operatorname{null} T)^\perp} = P_{\operatorname{range} T} T$.

---
### Part (e): $\operatorname{null} T^\dagger = (\operatorname{range} T)^\perp$ and $\operatorname{range} T^\dagger = (\operatorname{null} T)^\perp$
Let $w \in W$ be arbitrary. Because $S^{-1} : \operatorname{range} T \to (\operatorname{null} T)^\perp$ is invertible and hence [[Proof of Equivalence of Invertibility and Bijectivity for Linear Maps|injective]], the [[Proof of Null-Space Criterion for Injectivity|null-space criterion for injectivity]] implies that $T^\dagger w = S^{-1}(P_{\operatorname{range} T} w) = 0_V$ holds if and only if $P_{\operatorname{range} T} w = 0_W$, i.e., if and only if $w \in \operatorname{null} P_{\operatorname{range} T}$. By the [[Proof of Algebraic and Metric Properties of Orthogonal Projections|properties of orthogonal projections]], $\operatorname{null} P_{\operatorname{range} T} = (\operatorname{range} T)^\perp$, proving $\operatorname{null} T^\dagger = (\operatorname{range} T)^\perp$.

Next, by the [[Proof of Algebraic and Metric Properties of Orthogonal Projections|properties of orthogonal projections]], $\operatorname{range} P_{\operatorname{range} T} = \operatorname{range} T$, and by surjectivity of $S^{-1} : \operatorname{range} T \to (\operatorname{null} T)^\perp$,
$$
\operatorname{range} T^\dagger = \{S^{-1}(P_{\operatorname{range} T} w) : w \in W\} = \{S^{-1}(y) : y \in \operatorname{range} T\} = (\operatorname{null} T)^\perp. \tag{7}
$$

---
### Part (f): $T T^\dagger T = T$ and $T^\dagger T T^\dagger = T^\dagger$
Using [[Proof of Algebraic Properties of Products of Linear Maps|associativity of composition of linear maps]] together with Part (b) and Part (d) yields
$$
T T^\dagger T = (T T^\dagger) T = P_{\operatorname{range} T} T = T. \tag{8}
$$
Likewise, for any $w \in W$, Part (e) gives $T^\dagger w \in \operatorname{range} T^\dagger = (\operatorname{null} T)^\perp$, so the [[Proof of Algebraic and Metric Properties of Orthogonal Projections|properties of orthogonal projections]] give $P_{(\operatorname{null} T)^\perp}(T^\dagger w) = T^\dagger w$. Combining this with Part (c) yields, for every $w \in W$,
$$
(T^\dagger T T^\dagger) w = (T^\dagger T)(T^\dagger w) = P_{(\operatorname{null} T)^\perp}(T^\dagger w) = T^\dagger w, \tag{9}
$$
proving $T^\dagger T T^\dagger = T^\dagger$.

---
### Part (g): $(T^\dagger)^\dagger = T$ When $W$ Is Finite-Dimensional
Assume now that $W$ is finite-dimensional. Then $T^\dagger \in \mathcal{L}(W, V)$ has finite-dimensional domain $W$, so $(T^\dagger)^\dagger \in \mathcal{L}(V, W)$ is well-defined. Because $\operatorname{range} T$ is finite-dimensional, Part (e) and [[Proof of Double Orthogonal Complement Recovery|double orthogonal complement recovery]] give
$$
(\operatorname{null} T^\dagger)^\perp = ((\operatorname{range} T)^\perp)^\perp = \operatorname{range} T, \qquad \operatorname{range} T^\dagger = (\operatorname{null} T)^\perp. \tag{10}
$$
Let $R := T^\dagger|_{(\operatorname{null} T^\dagger)^\perp} = T^\dagger|_{\operatorname{range} T} : \operatorname{range} T \to (\operatorname{null} T)^\perp$. For every $y \in \operatorname{range} T$, equation 2 and $P_{\operatorname{range} T} y = y$ give $Ry = T^\dagger y = S^{-1} y$, so $R = S^{-1}$. By the [[Proof of Uniqueness and Algebraic Laws of Operator Inverses|algebraic laws of operator inverses]], $R^{-1} = (S^{-1})^{-1} = S = T|_{(\operatorname{null} T)^\perp}$. Applying equation 2 to $T^\dagger$, substituting equation 10, and invoking Part (d) produces, for every $v \in V$,
$$
(T^\dagger)^\dagger v = R^{-1} P_{\operatorname{range} T^\dagger} v = T|_{(\operatorname{null} T)^\perp} P_{(\operatorname{null} T)^\perp} v = T P_{(\operatorname{null} T)^\perp} v = T v. \tag{11}
$$
Hence $(T^\dagger)^\dagger = T$.

---
### Part (h): $P_U^\dagger = P_U$ for Any Subspace $U \subseteq V$
Let $U \subseteq V$ be any [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional|finite-dimensional subspace]], and set $P := P_U \in \mathcal{L}(V)$. By the [[Proof of Algebraic and Metric Properties of Orthogonal Projections|properties of orthogonal projections]], $\operatorname{range} P = U$, $\operatorname{null} P = U^\perp$, and $Pu = u$ for every $u \in U$. By [[Proof of Double Orthogonal Complement Recovery|double orthogonal complement recovery]], $(\operatorname{null} P)^\perp = (U^\perp)^\perp = U$. Therefore $P|_{(\operatorname{null} P)^\perp} = P|_U = I_U$, whose inverse is $(P|_U)^{-1} = I_U$. Applying equation 2 to $P$ yields, for every $v \in V$,
$$
P^\dagger v = (P|_{(\operatorname{null} P)^\perp})^{-1} P_{\operatorname{range} P} v = I_U(P_U v) = P_U v = P v. \tag{12}
$$
Hence $P_U^\dagger = P_U$.
$$\textbf{Q.E.D.}$$