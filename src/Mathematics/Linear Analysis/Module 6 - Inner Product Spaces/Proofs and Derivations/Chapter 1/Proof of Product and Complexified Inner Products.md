---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote [[Chapter 1 - Scalar Fields and Coordinate Spaces|the scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$. For Part 1, let $m \in \mathbb{N}$ be a positive integer, let $V_1, \dots, V_m$ be inner product spaces over $\mathbb{F}$ with respective [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identities]] $0_{V_k} \in V_k$ and [[Chapter 1 - Inner Products and Norms|inner products]] $\langle \cdot, \cdot \rangle_k : V_k \times V_k \to \mathbb{F}$, and equip the Cartesian product $V_1 \times \cdots \times V_m$ with the componentwise vector space operations established in [[Proof of Vector Space Structure of the Product of Vector Spaces|the product vector space construction]]. For Part 2, let $V$ be a real inner product space over $\mathbb{R}$ with unique additive identity $0_V \in V$ and inner product $\langle \cdot, \cdot \rangle : V \times V \to \mathbb{R}$, and let $V_{\mathbb{C}} := \{u + iv : u, v \in V\}$ denote its complexification equipped with the complex vector space structure established in [[Proof of Complex Vector Space Structure of Complexification|the complexification construction]]. Taking $m = 2$ and $V_1 = V_2 = \mathbb{R}$ (for Part 1) and $V = \mathbb{R}$ (for Part 2), each equipped with the [[Proof of Algebraic Properties of Fn|Euclidean]] [[Chapter 1 - Inner Products and Norms|inner product]] $\langle x, y \rangle := xy$—for which $\langle (1, 0), (1, 1) \rangle = 1$ in Part 1 and $\langle 1 + i, 1 - i \rangle_{\mathbb{C}} = (1 \cdot 1 + 1 \cdot (-1)) + (1 \cdot 1 - 1 \cdot (-1))i = 2i$ with $\|1 + i\|_{\mathbb{C}}^2 = 1^2 + 1^2 = 2$ in Part 2—supplies an explicit non-degenerate witness satisfying the hypotheses of both parts simultaneously.

---
### Part 1 (Inner Product on the Finite Product $V_1 \times \cdots \times V_m$)
Define $\langle \cdot, \cdot \rangle : (V_1 \times \cdots \times V_m) \times (V_1 \times \cdots \times V_m) \to \mathbb{F}$ for $u = (u_1, \dots, u_m)$ and $v = (v_1, \dots, v_m)$ by:
$$
\begin{gather}
\langle (u_1, \dots, u_m), (v_1, \dots, v_m) \rangle := \sum_{k=1}^m \langle u_k, v_k \rangle_k. \tag{1}
\end{gather}
$$
In the boundary case $m = 1$, step 1 reduces to $\langle (u_1), (v_1) \rangle = \langle u_1, v_1 \rangle_1$, inheriting all five inner product axioms directly from $\langle \cdot, \cdot \rangle_1$. In the boundary case where $V_k = \{0_{V_k}\}$ for all $k \in \{1, \dots, m\}$, the product space is the singleton $\{(0_{V_1}, \dots, 0_{V_m})\}$, where $\langle (0_{V_1}, \dots, 0_{V_m}), (0_{V_1}, \dots, 0_{V_m}) \rangle = \sum_{k=1}^m 0_{\mathbb{F}} = 0_{\mathbb{F}}$ satisfies all five axioms identically.

For general $m \ge 1$ and arbitrary $u = (u_1, \dots, u_m)$, $v = (v_1, \dots, v_m)$, $w = (w_1, \dots, w_m) \in V_1 \times \cdots \times V_m$ and $\lambda \in \mathbb{F}$, verify the five [[Chapter 1 - Inner Products and Norms|inner product axioms]]:

1. **Positivity:** By positivity of each $\langle \cdot, \cdot \rangle_k$, each summand $\langle v_k, v_k \rangle_k$ is real and satisfies $\langle v_k, v_k \rangle_k \ge 0$. A finite sum of real nonnegative numbers is real and nonnegative, yielding:
$$
\begin{gather}
\langle v, v \rangle = \sum_{k=1}^m \langle v_k, v_k \rangle_k \ge 0. \tag{2}
\end{gather}
$$
2. **Definiteness:** By [[Proof of Vector Space Structure of the Product of Vector Spaces|the product vector space structure]], the additive identity of $V_1 \times \cdots \times V_m$ is $0_{V_1 \times \cdots \times V_m} = (0_{V_1}, \dots, 0_{V_m})$. If $v = (0_{V_1}, \dots, 0_{V_m})$, definiteness of each $\langle \cdot, \cdot \rangle_k$ gives $\langle v_k, v_k \rangle_k = 0_{\mathbb{F}}$ for all $k$, whence $\langle v, v \rangle = \sum_{k=1}^m 0_{\mathbb{F}} = 0_{\mathbb{F}}$. Conversely, suppose $\langle v, v \rangle = \sum_{k=1}^m \langle v_k, v_k \rangle_k = 0$. If $\langle v_j, v_j \rangle_j > 0$ for some index $j \in \{1, \dots, m\}$, then because $\langle v_k, v_k \rangle_k \ge 0$ for every $k \neq j$, the sum would satisfy $\sum_{k=1}^m \langle v_k, v_k \rangle_k \ge \langle v_j, v_j \rangle_j > 0$, contradicting $\langle v, v \rangle = 0$. Hence $\langle v_k, v_k \rangle_k = 0$ for every $k \in \{1, \dots, m\}$, so definiteness of each $\langle \cdot, \cdot \rangle_k$ forces $v_k = 0_{V_k}$ for all $k$, meaning $v = (0_{V_1}, \dots, 0_{V_m})$.
3. **Additivity in the First Slot:** Using componentwise addition in $V_1 \times \cdots \times V_m$ and additivity in the first slot of each $\langle \cdot, \cdot \rangle_k$:
$$
\begin{gather}
\langle u + v, w \rangle = \sum_{k=1}^m \langle u_k + v_k, w_k \rangle_k = \sum_{k=1}^m \big(\langle u_k, w_k \rangle_k + \langle v_k, w_k \rangle_k\big) = \sum_{k=1}^m \langle u_k, w_k \rangle_k + \sum_{k=1}^m \langle v_k, w_k \rangle_k = \langle u, w \rangle + \langle v, w \rangle. \tag{3}
\end{gather}
$$
4. **Homogeneity in the First Slot:** Using componentwise scalar multiplication, homogeneity in the first slot of each $\langle \cdot, \cdot \rangle_k$, and distributivity in $\mathbb{F}$:
$$
\begin{gather}
\langle \lambda u, v \rangle = \sum_{k=1}^m \langle \lambda u_k, v_k \rangle_k = \sum_{k=1}^m \lambda \langle u_k, v_k \rangle_k = \lambda \sum_{k=1}^m \langle u_k, v_k \rangle_k = \lambda \langle u, v \rangle. \tag{4}
\end{gather}
$$
5. **Conjugate Symmetry:** Using conjugate symmetry of each $\langle \cdot, \cdot \rangle_k$ together with additivity of complex conjugation (by [[Proof of Algebraic and Modulus Identities for Complex Conjugation|additivity of complex conjugation]] when $\mathbb{F} = \mathbb{C}$, and by definition when $\mathbb{F} = \mathbb{R}$):
$$
\begin{gather}
\langle u, v \rangle = \sum_{k=1}^m \langle u_k, v_k \rangle_k = \sum_{k=1}^m \overline{\langle v_k, u_k \rangle_k} = \overline{\sum_{k=1}^m \langle v_k, u_k \rangle_k} = \overline{\langle v, u \rangle}. \tag{5}
\end{gather}
$$
Steps 2–5 prove that step 1 defines an inner product on $V_1 \times \cdots \times V_m$.

---
### Part 2 (Inner Product on the Complexification $V_{\mathbb{C}}$)
For arbitrary $u + iv, w + ix \in V_{\mathbb{C}}$ ($u, v, w, x \in V$), define:
$$
\begin{gather}
\langle u + iv, w + ix \rangle_{\mathbb{C}} := \langle u, w \rangle + \langle v, x \rangle + \big(\langle v, w \rangle - \langle u, x \rangle\big)i \in \mathbb{C}. \tag{6}
\end{gather}
$$
Because each element of $V_{\mathbb{C}} = V \times V$ [[Proof of Complex Vector Space Structure of Complexification|uniquely determines its components]] in $V$, step 6 defines a single-valued map $V_{\mathbb{C}} \times V_{\mathbb{C}} \to \mathbb{C}$.

In the boundary case $V = \{0_V\}$, $V_{\mathbb{C}} = \{0_V + i0_V\}$, and step 6 gives $\langle 0_V + i0_V, 0_V + i0_V \rangle_{\mathbb{C}} = 0_{\mathbb{C}}$, which satisfies all five complex inner product axioms on $V_{\mathbb{C}}$, restricts to $\langle 0_V, 0_V \rangle = 0$, and satisfies $\|0_V + i0_V\|_{\mathbb{C}}^2 = 0 = \|0_V\|^2 + \|0_V\|^2$.

For a general real inner product space $V$, let $z = u + iv$, $z_1 = u_1 + iv_1$, $z_2 = u_2 + iv_2$, and $z_3 = w + ix$ be arbitrary elements of $V_{\mathbb{C}}$ ($u, v, u_1, v_1, u_2, v_2, w, x \in V$), and let $\lambda = a + bi \in \mathbb{C}$ ($a, b \in \mathbb{R}$). In the real inner product space $V$, conjugate symmetry is plain symmetry ($\langle p, q \rangle = \langle q, p \rangle$), and by [[Proof of Elementary Algebraic Properties of an Inner Product|the elementary algebraic properties of an inner product]] (with $\overline{a} = a$ for $a \in \mathbb{R}$), $\langle \cdot, \cdot \rangle$ is additive and homogeneous in both slots. Verify the five complex inner product axioms for $\langle \cdot, \cdot \rangle_{\mathbb{C}}$:

1. **Positivity:** Setting $w = u$ and $x = v$ in step 6 and using symmetry $\langle v, u \rangle = \langle u, v \rangle$ in $V$:
$$
\begin{gather}
\langle u + iv, u + iv \rangle_{\mathbb{C}} = \langle u, u \rangle + \langle v, v \rangle + \big(\langle v, u \rangle - \langle u, v \rangle\big)i = \langle u, u \rangle + \langle v, v \rangle + 0i = \|u\|^2 + \|v\|^2 \ge 0, \tag{7}
\end{gather}
$$
   which is real and nonnegative because $\langle u, u \rangle \ge 0$ and $\langle v, v \rangle \ge 0$ by positivity of $\langle \cdot, \cdot \rangle$ on $V$.
2. **Definiteness:** In [[Proof of Complex Vector Space Structure of Complexification|the complexification]], the additive identity is $0_{V_{\mathbb{C}}} = 0_V + i0_V$. By step 7, $\langle u + iv, u + iv \rangle_{\mathbb{C}} = 0$ if and only if $\langle u, u \rangle + \langle v, v \rangle = 0$. Because $\langle u, u \rangle \ge 0$ and $\langle v, v \rangle \ge 0$, their sum equals $0$ if and only if $\langle u, u \rangle = 0$ and $\langle v, v \rangle = 0$ (if either were strictly positive, their sum would be strictly positive). By definiteness of $\langle \cdot, \cdot \rangle$ on $V$, this holds if and only if $u = 0_V$ and $v = 0_V$, i.e., $u + iv = 0_V + i0_V = 0_{V_{\mathbb{C}}}$.
3. **Additivity in the First Slot:** Using [[Proof of Complex Vector Space Structure of Complexification|addition in the complexification]], $z_1 + z_2 = (u_1 + u_2) + i(v_1 + v_2)$, step 6, and additivity in the first slot of $\langle \cdot, \cdot \rangle$ on $V$:
$$
\begin{align}
\langle z_1 + z_2, z_3 \rangle_{\mathbb{C}} &= \langle u_1 + u_2, w \rangle + \langle v_1 + v_2, x \rangle + \big(\langle v_1 + v_2, w \rangle - \langle u_1 + u_2, x \rangle\big)i \\[2mm]
&= \big(\langle u_1, w \rangle + \langle v_1, x \rangle + (\langle v_1, w \rangle - \langle u_1, x \rangle)i\big) + \big(\langle u_2, w \rangle + \langle v_2, x \rangle + (\langle v_2, w \rangle - \langle u_2, x \rangle)i\big) \\[2mm]
&= \langle z_1, z_3 \rangle_{\mathbb{C}} + \langle z_2, z_3 \rangle_{\mathbb{C}}. \tag{8}
\end{align}
$$
4. **Homogeneity in the First Slot:** By [[Proof of Complex Vector Space Structure of Complexification|scalar multiplication in the complexification]], $\lambda z = (a + bi)(u + iv) = (au - bv) + i(av + bu)$. Applying step 6, $-bv = (-b)v$ from [[Proof of Elementary Arithmetic Properties of Vector Spaces|the elementary arithmetic properties of vector spaces]], and additivity and homogeneity in the first slot of $\langle \cdot, \cdot \rangle$ on $V$:
$$
\begin{align}
\langle \lambda z, z_3 \rangle_{\mathbb{C}} &= \langle au - bv, w \rangle + \langle av + bu, x \rangle + \big(\langle av + bu, w \rangle - \langle au - bv, x \rangle\big)i \\[2mm]
&= a\langle u, w \rangle - b\langle v, w \rangle + a\langle v, x \rangle + b\langle u, x \rangle + \big(a\langle v, w \rangle + b\langle u, w \rangle - a\langle u, x \rangle + b\langle v, x \rangle\big)i. \tag{9}
\end{align}
$$
   On the other hand, expanding $\lambda \langle z, z_3 \rangle_{\mathbb{C}}$ in $\mathbb{C}$ using $i^2 = -1$ gives:
$$
\begin{align}
\lambda \langle z, z_3 \rangle_{\mathbb{C}} &= (a + bi)\Big(\big(\langle u, w \rangle + \langle v, x \rangle\big) + \big(\langle v, w \rangle - \langle u, x \rangle\big)i\Big) \\[2mm]
&= \Big(a\big(\langle u, w \rangle + \langle v, x \rangle\big) - b\big(\langle v, w \rangle - \langle u, x \rangle\big)\Big) + \Big(a\big(\langle v, w \rangle - \langle u, x \rangle\big) + b\big(\langle u, w \rangle + \langle v, x \rangle\big)\Big)i \\[2mm]
&= a\langle u, w \rangle + a\langle v, x \rangle - b\langle v, w \rangle + b\langle u, x \rangle + \big(a\langle v, w \rangle - a\langle u, x \rangle + b\langle u, w \rangle + b\langle v, x \rangle\big)i. \tag{10}
\end{align}
$$
   Matching real and imaginary parts between step 9 and step 10 yields $\langle \lambda z, z_3 \rangle_{\mathbb{C}} = \lambda \langle z, z_3 \rangle_{\mathbb{C}}$.
5. **Conjugate Symmetry:** Applying step 6 to $(w + ix, u + iv)$, taking the complex conjugate, and using symmetry $\langle p, q \rangle = \langle q, p \rangle$ in $V$:
$$
\begin{align}
\overline{\langle w + ix, u + iv \rangle_{\mathbb{C}}} &= \overline{\langle w, u \rangle + \langle x, v \rangle + \big(\langle x, u \rangle - \langle w, v \rangle\big)i} \\[2mm]
&= \langle w, u \rangle + \langle x, v \rangle - \big(\langle x, u \rangle - \langle w, v \rangle\big)i \\[2mm]
&= \langle u, w \rangle + \langle v, x \rangle + \big(\langle v, w \rangle - \langle u, x \rangle\big)i \\[2mm]
&= \langle u + iv, w + ix \rangle_{\mathbb{C}}. \tag{11}
\end{align}
$$
   Steps 7–11 prove that $\langle \cdot, \cdot \rangle_{\mathbb{C}}$ makes $V_{\mathbb{C}}$ into a complex inner product space.

Finally, under the [[Proof of Complex Vector Space Structure of Complexification|canonical real embedding]] $\iota(u) = u + i0_V$ identifying $V$ inside $V_{\mathbb{C}}$, [[Proof of Elementary Algebraic Properties of an Inner Product|the elementary algebraic properties of an inner product]] give $\langle u, 0_V \rangle = \langle 0_V, v \rangle = \langle 0_V, 0_V \rangle = 0$ for all $u, v \in V$. Substituting into step 6 and applying the [[Chapter 1 - Inner Products and Norms|induced norm]] together with step 7 yields:
$$
\begin{align}
\langle u + i0_V, v + i0_V \rangle_{\mathbb{C}} &= \langle u, v \rangle + \langle 0_V, 0_V \rangle + \big(\langle 0_V, v \rangle - \langle u, 0_V \rangle\big)i = \langle u, v \rangle, \tag{12} \\[2mm]
\|u + iv\|_{\mathbb{C}}^2 &= \langle u + iv, u + iv \rangle_{\mathbb{C}} = \|u\|^2 + \|v\|^2. \tag{13}
\end{align}
$$
Steps 12 and 13 confirm that $\langle \cdot, \cdot \rangle_{\mathbb{C}}$ extends $\langle \cdot, \cdot \rangle$ and satisfies $\|u + iv\|_{\mathbb{C}}^2 = \|u\|^2 + \|v\|^2$ for all $u, v \in V$.
$$\textbf{Q.E.D.}$$