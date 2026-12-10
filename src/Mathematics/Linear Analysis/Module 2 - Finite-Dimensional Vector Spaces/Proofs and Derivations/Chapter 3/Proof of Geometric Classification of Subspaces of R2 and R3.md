---
dg-publish: true
---
Let $\mathbb{R}$ denote the [[Chapter 1 - Basic Properties of Real Numbers|real scalar field]], and consider the [[Proof of Algebraic Properties of Fn|real coordinate spaces]] $\mathbb{R}^2$ and $\mathbb{R}^3$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identities]] $0_{\mathbb{R}^2} = (0, 0)$ and $0_{\mathbb{R}^3} = (0, 0, 0)$. A *line through the origin* in $\mathbb{R}^2$ (respectively, in $\mathbb{R}^3$) is a set of the form $\operatorname{span}(v) = \{tv : t \in \mathbb{R}\}$ for some nonzero vector $v \in \mathbb{R}^2 \setminus \{0_{\mathbb{R}^2}\}$ (respectively, $v \in \mathbb{R}^3 \setminus \{0_{\mathbb{R}^3}\}$), and a *plane through the origin* in $\mathbb{R}^3$ is a set of the form $\operatorname{span}(u, w) = \{su + tw : s, t \in \mathbb{R}\}$ for some linearly independent pair $u, w \in \mathbb{R}^3$. Taking $U_1 := \operatorname{span}((1, 2))$ in $\mathbb{R}^2$ (a non-degenerate line through the origin) and $U_2 := \operatorname{span}((1, 0, 1), (0, 1, 1))$ in $\mathbb{R}^3$ (a non-degenerate plane through the origin, as neither generator is a scalar multiple of the other by [[Proof of Elementary Characterizations of Linear Independence|the elementary characterizations of linear independence]]) provides explicit non-degenerate witnesses satisfying both propositions simultaneously.

---
# Proposition 1
First determine $\dim \mathbb{R}^2$. Every $(x, y) \in \mathbb{R}^2$ satisfies $(x, y) = x(1, 0) + y(0, 1)$, so the standard list $(1, 0), (0, 1)$ spans $\mathbb{R}^2$. Moreover, $a_1(1, 0) + a_2(0, 1) = (a_1, a_2) = (0, 0)$ forces $a_1 = a_2 = 0$, confirming linear independence. Thus $(1, 0), (0, 1)$ is a basis of $\mathbb{R}^2$ of length $2$, whence [[Proof of Invariance of Basis Length|invariance of basis length]] establishes $\dim \mathbb{R}^2 = 2$.

##### Forward Direction
Let $U$ be an arbitrary subspace of $\mathbb{R}^2$. By [[Proof of Monotonicity of Subspace Dimension|monotonicity of subspace dimension]], $U$ is finite-dimensional and satisfies:
$$
\begin{gather}
0 \le \dim U \le \dim \mathbb{R}^2 = 2 \tag{1}
\end{gather}
$$
Because $\dim U$ is a nonnegative integer (by [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|existence of a basis in finite-dimensional vector spaces]] and [[Proof of Invariance of Basis Length|invariance of basis length]]), step 1 restricts $\dim U$ to three possible values:

- **Case $\dim U = 0$:** By [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|existence of a basis]] and [[Proof of Invariance of Basis Length|invariance of basis length]], $U$ admits a basis of length $0$, which must be the empty list $()$. Since [[Proof that Span is the Smallest Containing Subspace|span is the smallest containing subspace]], this yields $U = \operatorname{span}(()) = \{0_{\mathbb{R}^2}\}$.
- **Case $\dim U = 1$:** By [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|existence of a basis]] and [[Proof of Invariance of Basis Length|invariance of basis length]], $U$ possesses a basis $v$ of length $1$. Because $v$ is linearly independent in $U$ (and hence in $\mathbb{R}^2$), [[Proof of Elementary Characterizations of Linear Independence|the elementary characterizations of linear independence]] force $v \neq 0_{\mathbb{R}^2}$. Because $v$ spans $U$, $U = \operatorname{span}(v) = \{tv : t \in \mathbb{R}\}$, which is a line through the origin in $\mathbb{R}^2$.
- **Case $\dim U = 2$:** Here $\dim U = 2 = \dim \mathbb{R}^2$, so [[Proof that a Subspace of Full Dimension Equals the Ambient Space|a subspace of full dimension equals the ambient space]], forcing $U = \mathbb{R}^2$.

Hence every subspace of $\mathbb{R}^2$ is $\{0_{\mathbb{R}^2}\}$, a line through the origin, or $\mathbb{R}^2$ itself.

##### Converse Direction
Verify that every listed subset is a subspace of $\mathbb{R}^2$:

1. **The Zero Subspace $\{0_{\mathbb{R}^2}\}$:** Because $0_{\mathbb{R}^2} \in \{0_{\mathbb{R}^2}\}$, $0_{\mathbb{R}^2} + 0_{\mathbb{R}^2} = 0_{\mathbb{R}^2} \in \{0_{\mathbb{R}^2}\}$, and [[Proof of Elementary Arithmetic Properties of Vector Spaces|elementary arithmetic properties of vector spaces]] yield $c\,0_{\mathbb{R}^2} = 0_{\mathbb{R}^2} \in \{0_{\mathbb{R}^2}\}$ for every $c \in \mathbb{R}$, [[Proof of the Subspace Criterion|the subspace criterion]] establishes that $\{0_{\mathbb{R}^2}\}$ is a subspace of $\mathbb{R}^2$.
2. **Lines Through the Origin:** For any $v \in \mathbb{R}^2 \setminus \{0_{\mathbb{R}^2}\}$, the fact that [[Proof that Span is the Smallest Containing Subspace|span is the smallest containing subspace]] directly guarantees that $\operatorname{span}(v)$ is a subspace of $\mathbb{R}^2$. Moreover, this coincides with the homogeneous linear equation description $L := \{(x, y) \in \mathbb{R}^2 : ax + by = 0\}$ for $(a, b) \neq (0, 0)$: $L$ satisfies [[Proof of the Subspace Criterion|the subspace criterion]] directly ($a(0) + b(0) = 0$, $a(x_1 + x_2) + b(y_1 + y_2) = (ax_1 + by_1) + (ax_2 + by_2) = 0$, and $a(cx) + b(cy) = c(ax + by) = 0$); setting $v := (-b, a) \neq (0, 0)$ yields $L = \operatorname{span}(v)$ because every $t(-b, a)$ satisfies $a(-tb) + b(ta) = 0$, while for $(x, y) \in L$, if $a \neq 0$ then $x = -\frac{b}{a}y$ gives $(x, y) = \frac{y}{a}(-b, a)$, and if $b \neq 0$ then $y = -\frac{a}{b}x$ gives $(x, y) = -\frac{x}{b}(-b, a)$. Conversely, any $\operatorname{span}(v)$ with $v = (v_1, v_2) \neq (0, 0)$ equals $\{(x, y) \in \mathbb{R}^2 : (-v_2)x + v_1 y = 0\}$ by the same coordinate identity with $(a, b) := (-v_2, v_1) \neq (0, 0)$.
3. **The Ambient Space $\mathbb{R}^2$:** Because $\mathbb{R}^2$ is a vector space over $\mathbb{R}$, it contains $0_{\mathbb{R}^2}$ and is closed under addition and scalar multiplication, so [[Proof of the Subspace Criterion|the subspace criterion]] confirms that $\mathbb{R}^2$ is a subspace of itself.

---
# Proposition 2
First determine $\dim \mathbb{R}^3$. Every $(x, y, z) \in \mathbb{R}^3$ satisfies $(x, y, z) = x(1, 0, 0) + y(0, 1, 0) + z(0, 0, 1)$, and $a_1(1, 0, 0) + a_2(0, 1, 0) + a_3(0, 0, 1) = (a_1, a_2, a_3) = (0, 0, 0)$ forces $a_1 = a_2 = a_3 = 0$. Thus $(1, 0, 0), (0, 1, 0), (0, 0, 1)$ is a basis of $\mathbb{R}^3$ of length $3$, whence [[Proof of Invariance of Basis Length|invariance of basis length]] establishes $\dim \mathbb{R}^3 = 3$.

##### Forward Direction
Let $U$ be an arbitrary subspace of $\mathbb{R}^3$. By [[Proof of Monotonicity of Subspace Dimension|monotonicity of subspace dimension]], $U$ is finite-dimensional and satisfies:
$$
\begin{gather}
0 \le \dim U \le \dim \mathbb{R}^3 = 3 \tag{2}
\end{gather}
$$
Step 2 restricts the nonnegative integer $\dim U$ to four cases:

- **Case $\dim U = 0$:** By [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|existence of a basis]] and [[Proof of Invariance of Basis Length|invariance of basis length]], $U$ admits a basis of length $0$, which is the empty list $()$, so since [[Proof that Span is the Smallest Containing Subspace|span is the smallest containing subspace]], $U = \operatorname{span}(()) = \{0_{\mathbb{R}^3}\}$.
- **Case $\dim U = 1$:** By [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|existence of a basis]] and [[Proof of Invariance of Basis Length|invariance of basis length]], $U$ has a basis $v$ of length $1$. By [[Proof of Elementary Characterizations of Linear Independence|the elementary characterizations of linear independence]], $v \neq 0_{\mathbb{R}^3}$, so $U = \operatorname{span}(v)$ is a line through the origin in $\mathbb{R}^3$.
- **Case $\dim U = 2$:** By [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|existence of a basis]] and [[Proof of Invariance of Basis Length|invariance of basis length]], $U$ possesses a basis $u, w$ of length $2$. Because $u, w$ is linearly independent in $U$ (and hence in $\mathbb{R}^3$) and spans $U$, $U = \operatorname{span}(u, w)$ is a plane through the origin in $\mathbb{R}^3$.
- **Case $\dim U = 3$:** Here $\dim U = 3 = \dim \mathbb{R}^3$, so [[Proof that a Subspace of Full Dimension Equals the Ambient Space|a subspace of full dimension equals the ambient space]], forcing $U = \mathbb{R}^3$.

Hence every subspace of $\mathbb{R}^3$ is $\{0_{\mathbb{R}^3}\}$, a line through the origin, a plane through the origin, or $\mathbb{R}^3$ itself.

##### Converse Direction
Verify that every listed subset is a subspace of $\mathbb{R}^3$:

1. **The Zero Subspace $\{0_{\mathbb{R}^3}\}$ and Ambient Space $\mathbb{R}^3$:** Both satisfy the three conditions of [[Proof of the Subspace Criterion|the subspace criterion]] (invoking [[Proof of Elementary Arithmetic Properties of Vector Spaces|elementary arithmetic properties of vector spaces]] for scalar closure of $\{0_{\mathbb{R}^3}\}$).
2. **Lines Through the Origin:** For any $v \in \mathbb{R}^3 \setminus \{0_{\mathbb{R}^3}\}$, the fact that [[Proof that Span is the Smallest Containing Subspace|span is the smallest containing subspace]] guarantees that $\operatorname{span}(v)$ is a subspace of $\mathbb{R}^3$.
3. **Planes Through the Origin:** For any linearly independent pair $u, w \in \mathbb{R}^3$, the fact that [[Proof that Span is the Smallest Containing Subspace|span is the smallest containing subspace]] guarantees that $\operatorname{span}(u, w)$ is a subspace of $\mathbb{R}^3$. Moreover, planes defined parametrically coincide with homogeneous linear equation planes $H := \{(x, y, z) \in \mathbb{R}^3 : ax + by + cz = 0\}$ for $(a, b, c) \neq (0, 0, 0)$ without invoking inner products, cross products, or determinants:
   - Given $H = \{(x, y, z) \in \mathbb{R}^3 : ax + by + cz = 0\}$ with $(a, b, c) \neq (0, 0, 0)$, [[Proof of the Subspace Criterion|the subspace criterion]] confirms immediately that $H$ is a subspace of $\mathbb{R}^3$: $a(0) + b(0) + c(0) = 0$, $a(x_1 + x_2) + b(y_1 + y_2) + c(z_1 + z_2) = 0$, and $a(\lambda x) + b(\lambda y) + c(\lambda z) = \lambda(ax + by + cz) = 0$. Without loss of generality (permuting coordinates if needed), if $a \neq 0$, then every $(x, y, z) \in H$ satisfies $x = -\frac{b}{a}y - \frac{c}{a}z$, yielding $(x, y, z) = \frac{y}{a}(-b, a, 0) + \frac{z}{a}(-c, 0, a)$, while $(-b, a, 0), (-c, 0, a) \in H$ are linearly independent by [[Proof of Elementary Characterizations of Linear Independence|the elementary characterizations of linear independence]] (neither is a scalar multiple of the other because $a \neq 0$ appears in different coordinate slots against $0$), giving $H = \operatorname{span}((-b, a, 0), (-c, 0, a))$ (and analogously when $b \neq 0$ or $c \neq 0$).
   - Conversely, given a linearly independent pair $u = (u_1, u_2, u_3)$ and $w = (w_1, w_2, w_3)$ in $\mathbb{R}^3$, define the scalars:
$$
\begin{gather}
a := u_2 w_3 - u_3 w_2, \qquad b := u_3 w_1 - u_1 w_3, \qquad c := u_1 w_2 - u_2 w_1 \tag{3}
\end{gather}
$$
   Assume for contradiction that $a = b = c = 0$. By [[Proof of Elementary Characterizations of Linear Independence|the elementary characterizations of linear independence]], $u \neq (0, 0, 0)$, so at least one coordinate of $u$ is nonzero. If $u_1 \neq 0$, then $c = 0$ and $b = 0$ yield $w_2 = \frac{w_1}{u_1} u_2$ and $w_3 = \frac{w_1}{u_1} u_3$, forcing $w = \frac{w_1}{u_1} u$ and contradicting [[Proof of Elementary Characterizations of Linear Independence|linear independence]]; identical contradictions arise if $u_2 \neq 0$ or $u_3 \neq 0$. Thus $(a, b, c) \neq (0, 0, 0)$, so $H := \{(x, y, z) \in \mathbb{R}^3 : ax + by + cz = 0\}$ is a subspace of $\mathbb{R}^3$ by [[Proof of the Subspace Criterion|the subspace criterion]]. Because at least one of $a, b, c$ is nonzero, at least one of $(1, 0, 0), (0, 1, 0), (0, 0, 1)$ fails to lie in $H$, so $H \neq \mathbb{R}^3$. By [[Proof of Monotonicity of Subspace Dimension|monotonicity of subspace dimension]] and [[Proof that a Subspace of Full Dimension Equals the Ambient Space|the characterization of full-dimensional subspaces]], $\dim H \le 2$. Direct substitution of step 3 gives $au_1 + bu_2 + cu_3 = 0$ and $aw_1 + bw_2 + cw_3 = 0$, placing $u, w \in H$. Since [[Proof that Span is the Smallest Containing Subspace|span is the smallest containing subspace]], $\operatorname{span}(u, w) \subseteq H$. Because $u, w$ is a basis of $\operatorname{span}(u, w)$ of length $2$, [[Proof of Monotonicity of Subspace Dimension|monotonicity of subspace dimension]] yields $2 = \dim \operatorname{span}(u, w) \le \dim H \le 2$, forcing $\dim H = 2$. Since [[Proof that a Subspace of Full Dimension Equals the Ambient Space|a subspace of full dimension equals the ambient space]], applying this to $\operatorname{span}(u, w) \subseteq H$ concludes $\operatorname{span}(u, w) = H$.
$$\textbf{Q.E.D.}$$