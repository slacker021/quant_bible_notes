---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be an arbitrary (not necessarily finite-dimensional) inner product space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$ and inner product $\langle \cdot, \cdot \rangle : V \times V \to \mathbb{F}$ inducing the [[Chapter 1 - Inner Products and Norms|norm]] $\|w\| := \sqrt{\langle w, w \rangle}$, and let $e_1, \dots, e_m$ be a finite list of length $m \ge 0$ in $V$. Taking $V = \mathbb{F}^2$ as a [[Proof of Algebraic Properties of Fn|coordinate vector space]] over $\mathbb{F}$ with the [[Chapter 1 - Inner Products and Norms|Euclidean inner product]], $e_1 = (1_{\mathbb{F}}, 0_{\mathbb{F}})$, and $e_2 = (0_{\mathbb{F}}, 1_{\mathbb{F}})$—where $\|e_1\| = \|e_2\| = 1$, $\langle e_1, e_2 \rangle = 0_{\mathbb{F}}$, and $\|a_1 e_1 + a_2 e_2\|^2 = \|(a_1, a_2)\|^2 = |a_1|^2 + |a_2|^2$ for all $a_1, a_2 \in \mathbb{F}$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Cases ($m = 0$ and $V = \{0_V\}$)
Consider first the empty list $m = 0$, denoted $()$. By [[Chapter 2 - Orthonormal Bases|definition]], $()$ is vacuously orthonormal because it contains no vectors requiring norm $1$ and no pairs of distinct vectors. On the other hand, the empty linear combination in $V$ evaluates to $0_V$, which satisfies $\|0_V\|^2 = 0$ by [[Proof of Elementary Properties of the Induced Norm|elementary properties of the induced norm]], while the empty scalar sum equals $0$. Thus both conditions hold for $m = 0$.

When $V = \{0_V\}$, every vector in $V$ equals $0_V$ and has [[Proof of Elementary Properties of the Induced Norm|norm]] $0 \neq 1$, so no list of length $m \ge 1$ in $V$ is orthonormal; simultaneously, testing $a_1 = 1_{\mathbb{F}}$ and $a_j = 0_{\mathbb{F}}$ for $2 \le j \le m$ gives $\|1_{\mathbb{F}} 0_V\|^2 = 0 \neq 1 = |1_{\mathbb{F}}|^2$, so the norm identity also fails for every $m \ge 1$. Assume henceforth that $m \ge 1$.

---
### Forward Direction (Orthonormality Implies the Norm Identity)
Assume that $e_1, \dots, e_m$ is orthonormal in $V$. Define the predicate $P(r)$ for integers $r \ge 1$ to assert that if $r \le m$, then $\left\|\sum_{k=1}^r a_k e_k\right\|^2 = \sum_{k=1}^r |a_k|^2$ for all $a_1, \dots, a_r \in \mathbb{F}$ (holding vacuously when $r > m$).

1. **Base Case ($r = 1$):** For any $a_1 \in \mathbb{F}$, [[Proof of Elementary Properties of the Induced Norm|absolute homogeneity of the induced norm]] and $\|e_1\| = 1$ give:
$$
\begin{gather}
\|a_1 e_1\|^2 = \big(|a_1|\|e_1\|\big)^2 = |a_1|^2 \cdot 1^2 = |a_1|^2. \tag{1}
\end{gather}
$$
2. **Inductive Step:** Suppose $r \ge 2$ and $P(r - 1)$ holds. If $r > m$, then $P(r)$ holds vacuously; assume $2 \le r \le m$. Fix arbitrary $a_1, \dots, a_r \in \mathbb{F}$, and set $u := \sum_{k=1}^{r-1} a_k e_k$ and $v := a_r e_r$. By [[Chapter 1 - Inner Products and Norms|additivity and homogeneity in the first slot]], [[Proof of Elementary Algebraic Properties of an Inner Product|conjugate homogeneity in the second slot]], and $\langle e_k, e_r \rangle = 0_{\mathbb{F}}$ for all $1 \le k \le r - 1$:
$$
\begin{gather}
\langle u, v \rangle = \left\langle \sum_{k=1}^{r-1} a_k e_k, a_r e_r \right\rangle = \sum_{k=1}^{r-1} a_k \overline{a_r} \langle e_k, e_r \rangle = 0_{\mathbb{F}}. \tag{2}
\end{gather}
$$
   Step 2 shows that $u \perp v$. Applying the [[Proof of the Pythagorean Theorem in Inner Product Spaces|Pythagorean theorem]] to $u$ and $v$, invoking the inductive hypothesis $P(r - 1)$ for $\|u\|^2$, and using [[Proof of Elementary Properties of the Induced Norm|absolute homogeneity]] with $\|e_r\| = 1$ for $\|v\|^2$ yields:
$$
\begin{align}
\left\|\sum_{k=1}^r a_k e_k\right\|^2 &= \|u + v\|^2 \\[2mm]
&= \|u\|^2 + \|v\|^2 \\[2mm]
&= \sum_{k=1}^{r-1} |a_k|^2 + |a_r|^2 \|e_r\|^2 \\[2mm]
&= \sum_{k=1}^r |a_k|^2. \tag{3}
\end{align}
$$

By [[Proof that Induction Works|induction]], $P(r)$ holds for all $r \ge 1$; evaluating $P(m)$ (step 1 when $m = 1$, and step 3 when $m \ge 2$) establishes the forward direction.

---
### Converse Direction (The Norm Identity Implies Orthonormality)
Conversely, assume that $\left\|\sum_{k=1}^m a_k e_k\right\|^2 = \sum_{k=1}^m |a_k|^2$ for all $a_1, \dots, a_m \in \mathbb{F}$.

1. **Unit Norms:** Fix $j \in \{1, \dots, m\}$, and choose $a_j := 1_{\mathbb{F}}$ and $a_k := 0_{\mathbb{F}}$ for every $k \in \{1, \dots, m\} \setminus \{j\}$. By [[Proof of Elementary Arithmetic Properties of Vector Spaces|the zero-scalar product property]] ($0_{\mathbb{F}} e_k = 0_V$) and the multiplicative and additive identity axioms in $V$, $\sum_{k=1}^m a_k e_k = e_j$. Applying the hypothesis gives:
$$
\begin{gather}
\|e_j\|^2 = |1_{\mathbb{F}}|^2 = 1. \tag{4}
\end{gather}
$$
   Because $\|e_j\| \ge 0$ by [[Proof of Elementary Properties of the Induced Norm|elementary properties of the induced norm]], taking the nonnegative square root in step 4 yields $\|e_j\| = 1$ for every $j \in \{1, \dots, m\}$.
2. **Pairwise Orthogonality:** When $m = 1$, there are no pairs of distinct indices in $\{1\}$, so $e_1$ is orthonormal. Assume $m \ge 2$ and fix distinct indices $j, k \in \{1, \dots, m\}$. For any $\lambda \in \mathbb{F}$ satisfying $|\lambda| = 1$, choose $a_j := 1_{\mathbb{F}}$, $a_k := \lambda$, and $a_r := 0_{\mathbb{F}}$ for all $r \in \{1, \dots, m\} \setminus \{j, k\}$. The hypothesis gives $\|e_j + \lambda e_k\|^2 = |1_{\mathbb{F}}|^2 + |\lambda|^2 = 2$. On the other hand, expanding $\langle e_j + \lambda e_k, e_j + \lambda e_k \rangle$ via [[Chapter 1 - Inner Products and Norms|additivity and homogeneity in the first slot]], [[Proof of Elementary Algebraic Properties of an Inner Product|additivity and conjugate homogeneity in the second slot]], conjugate symmetry, and $\|e_j\| = \|e_k\| = |\lambda| = 1$ produces:
$$
\begin{align}
2 = \|e_j + \lambda e_k\|^2 &= \langle e_j, e_j \rangle + \overline{\lambda}\langle e_j, e_k \rangle + \lambda\langle e_k, e_j \rangle + \lambda\overline{\lambda}\langle e_k, e_k \rangle \\[2mm]
&= 1 + \overline{\lambda}\langle e_j, e_k \rangle + \overline{\overline{\lambda}\langle e_j, e_k \rangle} + 1 \\[2mm]
&= 2 + \overline{\lambda}\langle e_j, e_k \rangle + \overline{\overline{\lambda}\langle e_j, e_k \rangle}. \tag{5}
\end{align}
$$
   Subtracting $2$ from step 5 yields:
$$
\begin{gather}
\overline{\lambda}\langle e_j, e_k \rangle + \overline{\overline{\lambda}\langle e_j, e_k \rangle} = 0 \qquad \text{for every } \lambda \in \mathbb{F} \text{ with } |\lambda| = 1. \tag{6}
\end{gather}
$$
   - **Case $\mathbb{F} = \mathbb{R}$:** Taking $\lambda = 1$ (so $\overline{\lambda} = 1$ and $\overline{\langle e_j, e_k \rangle} = \langle e_j, e_k \rangle$) in step 6 gives $2\langle e_j, e_k \rangle = 0$, whence $\langle e_j, e_k \rangle = 0_{\mathbb{R}}$.
   - **Case $\mathbb{F} = \mathbb{C}$:** Write $\langle e_j, e_k \rangle = x + iy$ with $x, y \in \mathbb{R}$. Testing $\lambda = 1$ ($|1| = 1$) in step 6 gives $(x + iy) + (x - iy) = 2x = 0$, forcing $x = 0$. Testing $\lambda = i$ ($|i| = 1$, $\overline{i} = -i$) in step 6 yields $(-i)(x + iy) + \overline{(-i)(x + iy)} = (y - ix) + (y + ix) = 2y = 0$, forcing $y = 0$. Thus $\langle e_j, e_k \rangle = 0 + 0i = 0_{\mathbb{C}}$.

Hence $\langle e_j, e_k \rangle = 0_{\mathbb{F}}$ for all $j \neq k$ and $\|e_j\| = 1$ for all $j \in \{1, \dots, m\}$, so $e_1, \dots, e_m$ is [[Chapter 2 - Orthonormal Bases|orthonormal]].
$$\textbf{Q.E.D.}$$