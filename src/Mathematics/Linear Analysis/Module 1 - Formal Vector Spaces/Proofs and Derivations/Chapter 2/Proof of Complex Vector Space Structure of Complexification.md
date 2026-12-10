---
dg-publish: true
---
Let $V$ be a real vector space over $\mathbb{R}$, with vector additive identity $0_V \in V$, real scalar additive identity $0 \in \mathbb{R}$, and real scalar multiplicative identity $1 \in \mathbb{R}$. Define the *complexification* of $V$ to be the Cartesian product $V_{\mathbb{C}} := V \times V$, writing each ordered pair $(u, v) \in V \times V$ formally as $u + iv$. By the [[Proof of the Fundamental Contract of Ordered Coordinates|ordered pair equality criterion]], two elements $u_1 + iv_1, u_2 + iv_2 \in V_{\mathbb{C}}$ satisfy $u_1 + iv_1 = u_2 + iv_2$ if and only if $u_1 = u_2$ and $v_1 = v_2$ in $V$.

Because $0_V \in V$, the set $V_{\mathbb{C}}$ is non-empty, as witnessed by $0_V + i0_V = (0_V, 0_V) \in V_{\mathbb{C}}$. [[Proof of Algebraic Properties of Fn|Moreover]], taking $V = \mathbb{R}$ over $\mathbb{R}$, provides a non-degenerate witness in which $1 + i0 \neq 0 + i0$.

Every complex scalar $\lambda \in \mathbb{C}$ [[Chapter 5 - Complex Numbers and Elementary Functions|admits a unique decomposition]] $\lambda = a + bi$ with $a, b \in \mathbb{R}$.  Let $z = u + iv$, $z_1 = u_1 + iv_1$, $z_2 = u_2 + iv_2$, and $z_3 = u_3 + iv_3$ be arbitrary elements of $V_{\mathbb{C}}$ (with $u, v, u_k, v_k \in V$), and let $\lambda = a + bi$, $\lambda_1 = a_1 + b_1 i$, $\lambda_2 = a_2 + b_2 i$, and $\mu = c + di$ be arbitrary scalars in $\mathbb{C}$ (with $a, b, c, d, a_k, b_k \in \mathbb{R}$). Addition and complex scalar multiplication on $V_{\mathbb{C}}$ are defined by:
$$
\begin{gather}
(u_1 + iv_1) + (u_2 + iv_2) := (u_1 + u_2) + i(v_1 + v_2) \tag{1} \\[2mm]
(a + bi)(u + iv) := (au - bv) + i(av + bu) \tag{2}
\end{gather}
$$
where $x - y := x + (-y)$ denotes vector subtraction in $V$.

---
# Closure of Operations
Because $V$ is closed under addition, $u_1 + u_2 \in V$ and $v_1 + v_2 \in V$, so step 1 yields a well-defined element of $V_{\mathbb{C}}$. Likewise, because $V$ is closed under real scalar multiplication, additive inverses, and addition, $au - bv \in V$ and $av + bu \in V$; since the real and imaginary parts $a, b \in \mathbb{R}$ of $\lambda \in \mathbb{C}$ are unique, step 2 defines a single-valued scalar multiplication $\mathbb{C} \times V_{\mathbb{C}} \to V_{\mathbb{C}}$.

### Verification of Complex Vector Space Axioms

1. **Commutativity of Addition:** Applying step 1 and commutativity of addition in $V$:
$$
\begin{align}
z_1 + z_2 &= (u_1 + u_2) + i(v_1 + v_2) \\[2mm]
&= (u_2 + u_1) + i(v_2 + v_1) \\[2mm]
&= z_2 + z_1 \tag{3}
\end{align}
$$

2. **Associativity of Addition:** Applying step 1 twice and addition associativity in $V$:
$$
\begin{align}
(z_1 + z_2) + z_3 &= ((u_1 + u_2) + i(v_1 + v_2)) + (u_3 + iv_3) \\[2mm]
&= ((u_1 + u_2) + u_3) + i((v_1 + v_2) + v_3) \\[2mm]
&= (u_1 + (u_2 + u_3)) + i(v_1 + (v_2 + v_3)) \\[2mm]
&= (u_1 + iv_1) + ((u_2 + u_3) + i(v_2 + v_3)) \\[2mm]
&= z_1 + (z_2 + z_3) \tag{4}
\end{align}
$$

3. **Associativity of Scalar Multiplication:** Since $\lambda \mu = (a + bi)(c + di) = (ac - bd) + i(ad + bc)$ in $\mathbb{C}$, step 2 gives:
$$
\begin{gather}
(\lambda \mu)z = \big((ac - bd)u - (ad + bc)v\big) + i\big((ac - bd)v + (ad + bc)u\big) \tag{5}
\end{gather}
$$
Conversely, applying step 2 twice to compute $\lambda(\mu z)$ yields:
$$
\begin{align}
\lambda(\mu z) &= (a + bi)\big((cu - dv) + i(cv + du)\big) \\[2mm]
&= \big(a(cu - dv) - b(cv + du)\big) + i\big(a(cv + du) + b(cu - dv)\big) \tag{6}
\end{align}
$$
By Proposition 3 of [[Proof of Elementary Arithmetic Properties of Vector Spaces|the elementary arithmetic properties of vector spaces]] applied in $V$, $-w = (-1)w$ for every $w \in V$. Invoking this identity together with commutativity, associativity, scalar associativity, and both distributive laws in $V$, the first and second components of step 6 simplify to:
$$
\begin{align}
a(cu - dv) - b(cv + du) &= a(cu + (-1)(dv)) + (-1)b(cv + du) \\[2mm]
&= (ac)u + (-ad)v + (-bc)v + (-bd)u \\[2mm]
&= (ac - bd)u + (-1)(ad + bc)v \\[2mm]
&= (ac - bd)u - (ad + bc)v \tag{7} \\[3.5mm]
a(cv + du) + b(cu - dv) &= (ac)v + (ad)u + (bc)u + (-bd)v \\[2mm]
&= (ac - bd)v + (ad + bc)u \tag{8}
\end{align}
$$
Matching step 5 with steps 6, 7, and 8 gives $(\lambda \mu)z = \lambda(\mu z)$.

4. **Additive Identity:** Set $0_{V_{\mathbb{C}}} := 0_V + i0_V \in V_{\mathbb{C}}$. Applying step 1 and the additive identity property in $V$:
$$
\begin{gather}
z + 0_{V_{\mathbb{C}}} = (u + 0_V) + i(v + 0_V) = u + iv = z \tag{9}
\end{gather}
$$
Thus $0_{V_{\mathbb{C}}}$ is an additive identity of $V_{\mathbb{C}}$.

5. **Additive Inverse:** For $z = u + iv \in V_{\mathbb{C}}$, define $-z := (-u) + i(-v) \in V_{\mathbb{C}}$, where $-u, -v \in V$ are the additive inverses of $u$ and $v$ in $V$. Applying step 1 and the additive inverse axiom in $V$:
$$
\begin{gather}
z + (-z) = (u + (-u)) + i(v + (-v)) = 0_V + i0_V = 0_{V_{\mathbb{C}}} \tag{10}
\end{gather}
$$

6. **Multiplicative Identity:** The multiplicative identity of $\mathbb{C}$ is $1_{\mathbb{C}} = 1 + 0i$. Because $0_V + 0_V = 0_V$ implies $-0_V = 0_V$ by [[Proof of Uniqueness of Additive Identity and Inverses|uniqueness of the additive inverse]], applying step 2, Proposition 1 of [[Proof of Elementary Arithmetic Properties of Vector Spaces|the arithmetic properties of vector spaces]] ($0u = 0v = 0_V$), the multiplicative identity axiom ($1u = u$, $1v = v$), and the additive identity axiom in $V$ gives:
$$
\begin{align}
1_{\mathbb{C}} z = (1 + 0i)(u + iv) &= (1u - 0v) + i(1v + 0u) \\[2mm]
&= (u - 0_V) + i(v + 0_V) \\[2mm]
&= u + iv = z \tag{11}
\end{align}
$$

7. **Distributive Properties:** Using step 1, step 2, $-w = (-1)w$ in $V$, commutativity and associativity of addition in $V$, and both distributive laws in $V$:
$$
\begin{align}
\lambda(z_1 + z_2) &= (a + bi)\big((u_1 + u_2) + i(v_1 + v_2)\big) \\[2mm]
&= \big(a(u_1 + u_2) - b(v_1 + v_2)\big) + i\big(a(v_1 + v_2) + b(u_1 + u_2)\big) \\[2mm]
&= \big((au_1 - bv_1) + (au_2 - bv_2)\big) + i\big((av_1 + bu_1) + (av_2 + bu_2)\big) \\[2mm]
&= \big((au_1 - bv_1) + i(av_1 + bu_1)\big) + \big((au_2 - bv_2) + i(av_2 + bu_2)\big) \\[2mm]
&= \lambda z_1 + \lambda z_2 \tag{12} \\[3.5mm]
(\lambda_1 + \lambda_2)z &= \big((a_1 + a_2) + (b_1 + b_2)i\big)(u + iv) \\[2mm]
&= \big((a_1 + a_2)u - (b_1 + b_2)v\big) + i\big((a_1 + a_2)v + (b_1 + b_2)u\big) \\[2mm]
&= \big((a_1 u - b_1 v) + (a_2 u - b_2 v)\big) + i\big((a_1 v + b_1 u) + (a_2 v + b_2 u)\big) \\[2mm]
&= \big((a_1 u - b_1 v) + i(a_1 v + b_1 u)\big) + \big((a_2 u - b_2 v) + i(a_2 v + b_2 u)\big) \\[2mm]
&= \lambda_1 z + \lambda_2 z \tag{13}
\end{align}
$$
Thus $V_{\mathbb{C}}$ satisfies all vector space axioms over $\mathbb{C}$.

---
# Real Embedding into $V_{\mathbb{C}}$
Define the canonical map $\iota : V \to V_{\mathbb{C}}$ by $\iota(u) := u + i0_V$ for all $u \in V$. For arbitrary $u_1, u_2, u \in V$ and any real scalar $a \in \mathbb{R}$ (identified with $a + 0i \in \mathbb{C}$), applying step 1, step 2, $-0_V = 0_V$, and Propositions 1 and 2 of [[Proof of Elementary Arithmetic Properties of Vector Spaces|the arithmetic properties of vector spaces]] ($0u = 0_V$ and $a0_V = 0_V$) yields:
$$
\begin{align}
\iota(u_1 + u_2) &= (u_1 + u_2) + i0_V = (u_1 + u_2) + i(0_V + 0_V) = (u_1 + i0_V) + (u_2 + i0_V) = \iota(u_1) + \iota(u_2) \tag{14} \\[2mm]
\iota(au) &= au + i0_V = (au - 0 \cdot 0_V) + i(a0_V + 0u) = (a + 0i)(u + i0_V) = a\iota(u) \tag{15}
\end{align}
$$
Moreover, $\iota(u_1) = \iota(u_2)$ implies $(u_1, 0_V) = (u_2, 0_V)$ and thus $u_1 = u_2$, so $\iota$ is an injective map preserving addition and real scalar multiplication.
$$\textbf{Q.E.D.}$$