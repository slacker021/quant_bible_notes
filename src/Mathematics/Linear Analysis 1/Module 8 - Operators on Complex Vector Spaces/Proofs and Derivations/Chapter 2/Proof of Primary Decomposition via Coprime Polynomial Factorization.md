---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a vector space over $\mathbb{F}$ (not assumed finite-dimensional unless explicitly stated) with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]] on $V$, and let $p \in \mathcal{P}(\mathbb{F})$ be a nonconstant polynomial satisfying $p(T) = 0_{\mathcal{L}(V)}$ with a factorization $p = q_1 q_2 \cdots q_k$ ($k \ge 1$) into pairwise coprime nonconstant polynomials $q_1, \dots, q_k \in \mathcal{P}(\mathbb{F})$ (meaning $q_i$ and $q_j$ share no common nonconstant polynomial divisor whenever $i \neq j$). Set $W_j := \operatorname{null} q_j(T)$ for each $j \in \{1, \dots, k\}$. Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $T(x_1, x_2) := (x_1, 2x_2)$ and $p(z) = p_T(z) = (z - 1_{\mathbb{F}})(z - 2_{\mathbb{F}})$—where the monic nonconstant factors $q_1(z) = z - 1_{\mathbb{F}}$ and $q_2(z) = z - 2_{\mathbb{F}}$ are coprime, $W_1 = \operatorname{span}((1_{\mathbb{F}}, 0_{\mathbb{F}}))$ and $W_2 = \operatorname{span}((0_{\mathbb{F}}, 1_{\mathbb{F}}))$ are nonzero $T$-invariant subspaces with $\mathbb{F}^2 = W_1 \oplus W_2$ and $p_{T|_{W_j}} = q_j$, and the projections $P_1(x_1, x_2) = (x_1, 0_{\mathbb{F}})$ and $P_2(x_1, x_2) = (0_{\mathbb{F}}, x_2)$ satisfy $P_1 = (-1_{\mathbb{F}})(T - 2_{\mathbb{F}} I_{\mathbb{F}^2})$ and $P_2 = (T - I_{\mathbb{F}^2})$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously over both $\mathbb{R}$ and $\mathbb{C}$.

Two preliminary observations over arbitrary $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ support the proof:
1. **Bézout's Identity over $\mathbb{F}$:** Let $f, g \in \mathcal{P}(\mathbb{F})$ be coprime nonconstant polynomials. The set $\mathcal{I} := \{af + bg : a, b \in \mathcal{P}(\mathbb{F})\} \setminus \{0_{\mathcal{P}(\mathbb{F})}\}$ is nonempty (since $f = 1_{\mathbb{F}} f + 0_{\mathcal{P}(\mathbb{F})} g \in \mathcal{I}$), so the set of degrees $\{\deg h : h \in \mathcal{I}\}$ is a nonempty subset of nonnegative integers and therefore contains a minimum attained by some $d = a_0 f + b_0 g \in \mathcal{I}$. Dividing $f$ by $d \neq 0_{\mathcal{P}(\mathbb{F})}$ via the [[Proof of the Division Algorithm for Polynomials|division algorithm for polynomials]] produces $s, r \in \mathcal{P}(\mathbb{F})$ with $f = ds + r$ and $\deg r < \deg d$. Because $r = f - (a_0 f + b_0 g)s = (1_{\mathbb{F}} - a_0 s)f + (-b_0 s)g$, assuming $r \neq 0_{\mathcal{P}(\mathbb{F})}$ would place $r \in \mathcal{I}$ with $\deg r < \deg d$, contradicting minimality. Thus $r = 0_{\mathcal{P}(\mathbb{F})}$, so $d$ divides $f$; by symmetry, $d$ divides $g$. Because $f$ and $g$ share no common nonconstant divisor, $\deg d = 0$, meaning $d = c \in \mathbb{F} \setminus \{0_{\mathbb{F}}\}$ is a nonzero constant. Setting $a := c^{-1} a_0$ and $b := c^{-1} b_0$ in $\mathcal{P}(\mathbb{F})$ yields:
$$
\begin{gather}
a f + b g = 1_{\mathbb{F}}. \tag{1}
\end{gather}
$$
   Furthermore, for any fixed $j \in \{1, \dots, k\}$ and any nonempty subset $J \subseteq \{1, \dots, k\} \setminus \{j\}$, induction on $|J|$ yields polynomials $a, b \in \mathcal{P}(\mathbb{F})$ satisfying $a q_j + b \prod_{i \in J} q_i = 1_{\mathbb{F}}$: the base case $|J| = 1$ is step 1 applied to $(q_j, q_i)$, and if $u_1 q_j + v_1 f_1 = 1_{\mathbb{F}}$ and $u_2 q_j + v_2 f_2 = 1_{\mathbb{F}}$, multiplying gives $(u_1 u_2 q_j + u_1 v_2 f_2 + v_1 u_2 f_1) q_j + (v_1 v_2)(f_1 f_2) = 1_{\mathbb{F}}$. In particular, $q_j$ and $\prod_{i \in J} q_i$ are coprime, because any common polynomial divisor divides $a q_j + b \prod_{i \in J} q_i = 1_{\mathbb{F}}$ and must therefore be constant (by [[Proof of Degree Arithmetic and Integral-Domain Property of Polynomials|degree arithmetic]]).
2. **Restriction of Operator Polynomials:** If $U \subseteq V$ is a $T$-invariant subspace and $S := T|_U \in \mathcal{L}(U)$, then induction on $m \ge 0$ gives $S^m u = T^m u$ for every $u \in U$ (for $m = 0$, $S^0 u = I_U u = u = I_V u = T^0 u$; if $S^m u = T^m u \in U$, then $S^{m+1} u = S(T^m u) = T(T^m u) = T^{m+1} u$). By linearity, $f(S) u = f(T) u$ for every $f \in \mathcal{P}(\mathbb{F})$ and $u \in U$, and in particular $\operatorname{null} f(S) = U \cap \operatorname{null} f(T)$ (since $0_U = 0_V$).

Note also that when $k = 1$, $q_1 = p$ implies $q_1(T) = p(T) = 0_{\mathcal{L}(V)}$, so $W_1 = \operatorname{null} q_1(T) = V$.

---
# Part 1
When $k = 1$, $W_1 = V$ gives $V = W_1$ directly. For $k \ge 2$, the decomposition $V = \operatorname{null} q_1(T) \oplus \cdots \oplus \operatorname{null} q_k(T)$ is proved by induction on $k \ge 2$, quantified universally over all vector spaces $V$ over $\mathbb{F}$, all operators $T \in \mathcal{L}(V)$, and all nonconstant annihilating polynomials $p = q_1 \cdots q_k$ factored into $k$ pairwise coprime nonconstant polynomials in $\mathcal{P}(\mathbb{F})$.

For the base case $k = 2$, $p = q_1 q_2$ with $q_1, q_2$ coprime and nonconstant. Step 1 furnishes $a, b \in \mathcal{P}(\mathbb{F})$ with $a q_1 + b q_2 = 1_{\mathbb{F}}$. By [[Proof of Algebraic Properties of Operator Polynomial Evaluation|linearity and multiplicativity of operator polynomial evaluation]] (together with $1_{\mathbb{F}}(T) = T^0 = I_V$),
$$
\begin{gather}
a(T) q_1(T) + b(T) q_2(T) = I_V. \tag{2}
\end{gather}
$$
For any $v \in V$, step 2 gives $v = b(T) q_2(T) v + a(T) q_1(T) v$. Using [[Proof of Algebraic Properties of Operator Polynomial Evaluation|commutativity and multiplicativity of operator polynomial evaluation]], $p(T) = 0_{\mathcal{L}(V)}$, and [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]],
$$
\begin{align}
q_1(T)\big(b(T) q_2(T) v\big) &= b(T) (q_1 q_2)(T) v = b(T) p(T) v = b(T)(0_V) = 0_V, \nonumber \\[2mm]
q_2(T)\big(a(T) q_1(T) v\big) &= a(T) (q_1 q_2)(T) v = a(T) p(T) v = a(T)(0_V) = 0_V, \tag{3}
\end{align}
$$
placing $b(T) q_2(T) v \in W_1$ and $a(T) q_1(T) v \in W_2$. Hence $V = W_1 + W_2$. Moreover, if $v \in W_1 \cap W_2$, then step 2 and [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]] yield $v = a(T)(0_V) + b(T)(0_V) = 0_V$, so $W_1 \cap W_2 = \{0_V\}$. By the [[Proof of Intersection Criterion for Direct Sums of Two Subspaces|intersection criterion for direct sums of two subspaces]], $V = W_1 \oplus W_2$.

For the inductive step, let $k \ge 3$ and assume the claim holds for $k - 1$ pairwise coprime nonconstant factors on every vector space over $\mathbb{F}$ and every linear operator on it. Set $\widehat{q}_1 := q_2 \cdots q_k \in \mathcal{P}(\mathbb{F})$, so $p = q_1 \widehat{q}_1$. By preliminary observation 1 (with $J = \{2, \dots, k\}$), $q_1$ and $\widehat{q}_1$ are coprime; moreover, [[Proof of Degree Arithmetic and Integral-Domain Property of Polynomials|degree arithmetic]] gives $\deg \widehat{q}_1 = \sum_{j=2}^k \deg q_j \ge k - 1 \ge 2$, so $\widehat{q}_1$ is nonconstant. Applying the $k = 2$ case to $p = q_1 \widehat{q}_1$ yields:
$$
\begin{gather}
V = W_1 \oplus U, \qquad \text{where } U := \operatorname{null} \widehat{q}_1(T). \tag{4}
\end{gather}
$$
By Part 1 of [[Proof of Invariance of Null Spaces, Ranges, and Subspaces under Operator Polynomials|invariance of null spaces under operator polynomials]], $U$ is a $T$-invariant subspace of $V$. Let $S := T|_U \in \mathcal{L}(U)$. By preliminary observation 2, $\widehat{q}_1(S) u = \widehat{q}_1(T) u = 0_V = 0_U$ for every $u \in U$, so $\widehat{q}_1(S) = 0_{\mathcal{L}(U)}$. Applying the inductive hypothesis to $(U, S)$ and the $k - 1$ pairwise coprime nonconstant factors $q_2, \dots, q_k$ of $\widehat{q}_1$ yields:
$$
\begin{gather}
U = \operatorname{null} q_2(S) \oplus \cdots \oplus \operatorname{null} q_k(S). \tag{5}
\end{gather}
$$
For each $j \in \{2, \dots, k\}$, $q_j$ divides $\widehat{q}_1$ (write $\widehat{q}_1 = r_j q_j$ for some $r_j \in \mathcal{P}(\mathbb{F})$), so any $w \in W_j = \operatorname{null} q_j(T)$ satisfies $\widehat{q}_1(T) w = r_j(T) q_j(T) w = r_j(T)(0_V) = 0_V$, giving $W_j \subseteq U$. Preliminary observation 2 therefore implies $\operatorname{null} q_j(S) = U \cap W_j = W_j$, turning step 5 into $U = W_2 \oplus \cdots \oplus W_k$.

To combine step 4 and step 5, note that every $v \in V$ writes as $v = w_1 + u$ with $w_1 \in W_1$ and $u \in U$, and $u = \sum_{j=2}^k w_j$ with $w_j \in W_j$, so $V = W_1 + W_2 + \cdots + W_k$. If $w_1 + w_2 + \cdots + w_k = 0_V$ with $w_j \in W_j$, setting $u := \sum_{j=2}^k w_j \in U$ gives $w_1 + u = 0_V$; by the [[Proof of Zero-Representation Criterion for Direct Sums|zero-representation criterion for direct sums]] applied to step 4, $w_1 = 0_V$ and $u = 0_V$, and applying the same criterion to $U = W_2 \oplus \cdots \oplus W_k$ forces $w_2 = \cdots = w_k = 0_V$. Hence, again by the [[Proof of Zero-Representation Criterion for Direct Sums|zero-representation criterion for direct sums]],
$$
\begin{gather}
V = W_1 \oplus W_2 \oplus \cdots \oplus W_k. \tag{6}
\end{gather}
$$

---
# Part 2
For each $j \in \{1, \dots, k\}$, $W_j = \operatorname{null} q_j(T)$ is a $T$-invariant subspace of $V$ by Part 1 of [[Proof of Invariance of Null Spaces, Ranges, and Subspaces under Operator Polynomials|invariance of null spaces under operator polynomials]].

Assume further that $V$ is [[Chapter 3 - Dimension|finite-dimensional]] and nonzero, that $p = p_T$ is the minimal polynomial of $T$, and that $q_1, \dots, q_k$ are monic. For each $j \in \{1, \dots, k\}$, define $\widehat{q}_j := \prod_{i \in \{1, \dots, k\} \setminus \{j\}} q_i \in \mathcal{P}(\mathbb{F})$ (interpreted as the empty product $1_{\mathbb{F}}$ when $k = 1$). Because each $q_i$ is monic with $\deg q_i \ge 1$, $\widehat{q}_j$ is monic (hence nonzero) and satisfies $p_T = q_j \widehat{q}_j$ with $\deg \widehat{q}_j = \deg p_T - \deg q_j < \deg p_T$ by [[Proof of Degree Arithmetic and Integral-Domain Property of Polynomials|degree arithmetic]].

1. **Each $W_j$ is nonzero:** When $k = 1$, $W_1 = V \neq \{0_V\}$ by hypothesis. When $k \ge 2$, suppose for contradiction that $W_j = \{0_V\}$. By Part 1 (and step 6 for $k \ge 3$), every $v \in V$ decomposes as $v = \sum_{i \neq j} w_i$ with $w_i \in W_i$. For each $i \in \{1, \dots, k\} \setminus \{j\}$, $q_i$ divides $\widehat{q}_j$ (write $\widehat{q}_j = t_i q_i$ with $t_i \in \mathcal{P}(\mathbb{F})$), so $\widehat{q}_j(T) w_i = t_i(T) q_i(T) w_i = t_i(T)(0_V) = 0_V$. By [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|linearity]] of $\widehat{q}_j(T)$, $\widehat{q}_j(T) v = \sum_{i \neq j} \widehat{q}_j(T) w_i = 0_V$ for every $v \in V$, so $\widehat{q}_j(T) = 0_{\mathcal{L}(V)}$. Because $\widehat{q}_j$ is monic of degree strictly smaller than $\deg p_T$, this contradicts the definition of $p_T$ ([[Proof of Existence, Uniqueness, and Degree Bound of the Minimal Polynomial]]). Hence $W_j \neq \{0_V\}$ for every $j \in \{1, \dots, k\}$.
2. **Minimal-polynomial alignment ($p_{T|_{W_j}} = q_j$):** Fix $j \in \{1, \dots, k\}$, and let $T_j := T|_{W_j} \in \mathcal{L}(W_j)$. Since $W_j$ is a finite-dimensional nonzero subspace of $V$, $T_j$ possesses a unique monic minimal polynomial $p_{T_j} \in \mathcal{P}(\mathbb{F})$ ([[Proof of Existence, Uniqueness, and Degree Bound of the Minimal Polynomial]]). By preliminary observation 2, $q_j(T_j) w = q_j(T) w = 0_V = 0_{W_j}$ for all $w \in W_j$, so $q_j(T_j) = 0_{\mathcal{L}(W_j)}$. By the [[Proof of Divisibility Characterization of Annihilating Polynomials|divisibility characterization of annihilating polynomials]] applied to $T_j$, there exists $f_j \in \mathcal{P}(\mathbb{F})$ such that $q_j = p_{T_j} f_j$.

   Conversely, consider $g_j := p_{T_j} \widehat{q}_j \in \mathcal{P}(\mathbb{F})$. For any $v \in V$, write $v = \sum_{i=1}^k w_i$ with $w_i \in W_i$ via Part 1. For $i = j$, preliminary observation 2 gives $p_{T_j}(T) w_j = p_{T_j}(T_j) w_j = 0_{W_j} = 0_V$, so $g_j(T) w_j = \widehat{q}_j(T) p_{T_j}(T) w_j = 0_V$. For any $i \in \{1, \dots, k\} \setminus \{j\}$, $q_i$ divides $\widehat{q}_j$, so $\widehat{q}_j(T) w_i = 0_V$ and hence $g_j(T) w_i = p_{T_j}(T) \widehat{q}_j(T) w_i = 0_V$. By linearity, $g_j(T) v = \sum_{i=1}^k g_j(T) w_i = 0_V$ for all $v \in V$, yielding $g_j(T) = 0_{\mathcal{L}(V)}$. By the [[Proof of Divisibility Characterization of Annihilating Polynomials|divisibility characterization of annihilating polynomials]] applied to $T$, $p_T = q_j \widehat{q}_j$ divides $g_j = p_{T_j} \widehat{q}_j$, so there exists $c_j \in \mathcal{P}(\mathbb{F})$ such that $(p_{T_j} - c_j q_j) \widehat{q}_j = 0_{\mathcal{P}(\mathbb{F})}$. Because $\widehat{q}_j \neq 0_{\mathcal{P}(\mathbb{F})}$, the [[Proof of Degree Arithmetic and Integral-Domain Property of Polynomials|integral-domain property of polynomials]] forces $p_{T_j} = c_j q_j$. Substituting $q_j = p_{T_j} f_j$ yields $p_{T_j}(1_{\mathbb{F}} - c_j f_j) = 0_{\mathcal{P}(\mathbb{F})}$; since $p_{T_j}$ is monic (hence nonzero), $c_j f_j = 1_{\mathbb{F}}$. By degree arithmetic, $\deg c_j + \deg f_j = \deg 1_{\mathbb{F}} = 0$, so $c_j \in \mathbb{F} \setminus \{0_{\mathbb{F}}\}$ is a nonzero constant. Because both $p_{T_j}$ and $q_j$ are monic, comparing leading coefficients in $p_{T_j} = c_j q_j$ forces $c_j = 1_{\mathbb{F}}$, establishing $p_{T|_{W_j}} = q_j$.

---
# Part 3
By Part 1, every $v \in V$ decomposes uniquely as $v = \sum_{i=1}^k w_i$ with $w_i \in W_i$. For each $j \in \{1, \dots, k\}$, the projection $P_j \in \mathcal{L}(V)$ onto $W_j$ along $\bigoplus_{i \neq j} W_i$ (with empty direct sum $\{0_V\}$ when $k = 1$) satisfies $P_j v = w_j$. For every $v = \sum_{i=1}^k w_i \in V$:
- $\big(\sum_{j=1}^k P_j\big) v = \sum_{j=1}^k P_j v = \sum_{j=1}^k w_j = v = I_V v$, so $P_1 + P_2 + \cdots + P_k = I_V$;
- $P_j^2 v = P_j(P_j v) = P_j w_j = w_j = P_j v$ (since $w_j \in W_j$), so $P_j^2 = P_j$;
- for $i \neq j$, $P_i P_j v = P_i w_j = 0_V$ (since $w_j \in W_j \subseteq \bigoplus_{\ell \neq i} W_\ell$), so $P_i P_j = 0_{\mathcal{L}(V)}$.

Finally, let $\widehat{q}_j := \prod_{i \in \{1, \dots, k\} \setminus \{j\}} q_i \in \mathcal{P}(\mathbb{F})$ (empty product $1_{\mathbb{F}}$ when $k = 1$). When $k = 1$, $u_1 = 1_{\mathbb{F}}$ satisfies $u_1 \widehat{q}_1 \equiv 1_{\mathbb{F}} \pmod{q_1}$, and for any $u_1 \in \mathcal{P}(\mathbb{F})$ satisfying $u_1 \widehat{q}_1 \equiv 1_{\mathbb{F}} \pmod{q_1}$, there exists $s_1 \in \mathcal{P}(\mathbb{F})$ with $u_1 = 1_{\mathbb{F}} - s_1 q_1$; evaluating at $T$ gives $(u_1 \widehat{q}_1)(T) = I_V - s_1(T) q_1(T) = I_V - s_1(T) p(T) = I_V = P_1$.

When $k \ge 2$, preliminary observation 1 (with $J = \{1, \dots, k\} \setminus \{j\}$) guarantees the existence of $u_j \in \mathcal{P}(\mathbb{F})$ satisfying $u_j \widehat{q}_j \equiv 1_{\mathbb{F}} \pmod{q_j}$. For any $u_j \in \mathcal{P}(\mathbb{F})$ satisfying $u_j \widehat{q}_j \equiv 1_{\mathbb{F}} \pmod{q_j}$, there exists $s_j \in \mathcal{P}(\mathbb{F})$ such that $u_j \widehat{q}_j = 1_{\mathbb{F}} - s_j q_j$. By [[Proof of Algebraic Properties of Operator Polynomial Evaluation|linearity and multiplicativity of operator polynomial evaluation]],
$$
\begin{gather}
(u_j \widehat{q}_j)(T) = u_j(T) \widehat{q}_j(T) = I_V - s_j(T) q_j(T). \tag{7}
\end{gather}
$$
For any $w_j \in W_j = \operatorname{null} q_j(T)$, step 7 and [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]] give $(u_j \widehat{q}_j)(T) w_j = w_j - s_j(T)(0_V) = w_j$. For any $i \in \{1, \dots, k\} \setminus \{j\}$ and $w_i \in W_i = \operatorname{null} q_i(T)$, $q_i$ divides $\widehat{q}_j$ (write $\widehat{q}_j = r_i q_i$ with $r_i \in \mathcal{P}(\mathbb{F})$), so step 7 yields $(u_j \widehat{q}_j)(T) w_i = u_j(T) r_i(T) q_i(T) w_i = u_j(T) r_i(T)(0_V) = 0_V$. Therefore, for every $v = \sum_{i=1}^k w_i \in V$ ($w_i \in W_i$), linearity yields:
$$
\begin{gather}
(u_j \widehat{q}_j)(T) v = \sum_{i=1}^k (u_j \widehat{q}_j)(T) w_i = w_j = P_j v,
\end{gather}
$$
proving $P_j = (u_j \widehat{q}_j)(T)$.
$$\textbf{Q.E.D.}$$
