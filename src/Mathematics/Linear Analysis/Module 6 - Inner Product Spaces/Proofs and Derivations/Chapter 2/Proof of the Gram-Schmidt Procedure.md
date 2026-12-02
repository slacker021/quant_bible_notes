---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be an arbitrary (not necessarily finite-dimensional) inner product space over $\mathbb{F}$ with unique additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]) and inner product $\langle \cdot, \cdot \rangle : V \times V \to \mathbb{F}$ inducing the norm $\|w\| := \sqrt{\langle w, w \rangle}$ ([[Chapter 1 - Inner Products and Norms]]), and let $v_1, \dots, v_m$ be a linearly independent list of length $m \ge 0$ in $V$ ([[Chapter 1 - Span and Linear Independence]]). Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with the Euclidean inner product ([[Chapter 1 - Inner Products and Norms]]), $v_1 = (1_{\mathbb{F}}, 0_{\mathbb{F}})$, and $v_2 = (1_{\mathbb{F}}, 1_{\mathbb{F}})$—where the Gram–Schmidt recursion yields $f_1 = (1_{\mathbb{F}}, 0_{\mathbb{F}}) = e_1$, $f_2 = (0_{\mathbb{F}}, 1_{\mathbb{F}}) = e_2$, and $\operatorname{span}(v_1, \dots, v_k) = \operatorname{span}(e_1, \dots, e_k)$ for $k \in \{1, 2\}$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Case ($m = 0$, Empty List)
When $m = 0$, the linearly independent list is the empty list $()$, and the Gram–Schmidt procedure produces the empty list $()$. By definition ([[Chapter 2 - Orthonormal Bases]]), $()$ is vacuously orthonormal, and the indexed equality $\operatorname{span}(v_1, \dots, v_k) = \operatorname{span}(e_1, \dots, e_k)$ for $k \in \{1, \dots, 0\}$ holds vacuously (while $\operatorname{span}(()) = \{0_V\}$ by [[Proof that Span is the Smallest Containing Subspace]]). Assume henceforth that $m \ge 1$.

---
### Inductive Construction and Verification
Define $f_1 := v_1$, and inductively for $k = 2, \dots, m$ (while $f_1, \dots, f_{k-1}$ are nonzero) define:
$$
\begin{gather}
f_k := v_k - \sum_{j=1}^{k-1} \frac{\langle v_k, f_j \rangle}{\|f_j\|^2} f_j, \qquad e_k := \frac{1}{\|f_k\|} f_k \quad (\text{and } e_1 := \frac{1}{\|f_1\|} f_1). \tag{1}
\end{gather}
$$
For integers $k \ge 1$, let $P(k)$ denote the statement that if $k \le m$, then $f_1, \dots, f_k$ are all nonzero in $V$, $e_1, \dots, e_k$ are well-defined and form an orthonormal list in $V$, and $\operatorname{span}(v_1, \dots, v_k) = \operatorname{span}(e_1, \dots, e_k)$ (holding vacuously when $k > m$).

1. **Base Case ($k = 1$):** Here $f_1 = v_1$. Because $v_1, \dots, v_m$ is linearly independent, its length-$1$ sublist $v_1$ is linearly independent (Proposition 3 of [[Proof of Elementary Characterizations of Linear Independence]]), so $f_1 = v_1 \neq 0_V$ by Proposition 2 of [[Proof of Elementary Characterizations of Linear Independence]]. By definiteness of the induced norm ([[Proof of Elementary Properties of the Induced Norm]]), $\|f_1\| > 0$, making $e_1 = \frac{1}{\|f_1\|} f_1$ well-defined. By absolute homogeneity ([[Proof of Elementary Properties of the Induced Norm]]),
$$
\begin{gather}
\|e_1\| = \left|\frac{1}{\|f_1\|}\right|\|f_1\| = 1, \tag{2}
\end{gather}
$$
   so $e_1$ is orthonormal. Furthermore, $e_1 = \frac{1}{\|v_1\|} v_1 \in \operatorname{span}(v_1)$ and $v_1 = \|v_1\| e_1 \in \operatorname{span}(e_1)$; because both $\operatorname{span}(v_1)$ and $\operatorname{span}(e_1)$ are subspaces of $V$ ([[Proof that Span is the Smallest Containing Subspace]]), $\operatorname{span}(v_1) = \operatorname{span}(e_1)$. Hence $P(1)$ holds.

2. **Inductive Step:** Suppose $k \ge 2$ and $P(k - 1)$ holds. If $k > m$, then $P(k)$ holds vacuously; assume $2 \le k \le m$. By $P(k - 1)$, $f_1, \dots, f_{k-1}$ are all nonzero, $e_1, \dots, e_{k-1}$ is an orthonormal list in $V$, and:
$$
\begin{gather}
\operatorname{span}(v_1, \dots, v_{k-1}) = \operatorname{span}(e_1, \dots, e_{k-1}). \tag{3}
\end{gather}
$$
   Because $f_j = \|f_j\| e_j$ and $e_j = \frac{1}{\|f_j\|} f_j$ with $\|f_j\| > 0$ for every $j \in \{1, \dots, k - 1\}$, [[Proof that Span is the Smallest Containing Subspace]] yields $\operatorname{span}(e_1, \dots, e_{k-1}) = \operatorname{span}(f_1, \dots, f_{k-1})$, and for all $i, j \in \{1, \dots, k - 1\}$ with $i \neq j$, $\langle f_i, f_j \rangle = \|f_i\|\|f_j\|\langle e_i, e_j \rangle = 0_{\mathbb{F}}$.

   - **Non-Vanishing of $f_k$ and Unit Norm of $e_k$:** Suppose for contradiction that $f_k = 0_V$. Then step 1 yields $v_k = \sum_{j=1}^{k-1} \frac{\langle v_k, f_j \rangle}{\|f_j\|^2} f_j \in \operatorname{span}(f_1, \dots, f_{k-1})$, which together with step 3 places $v_k \in \operatorname{span}(v_1, \dots, v_{k-1})$. However, $v_1, \dots, v_k$ is linearly independent (Proposition 3 of [[Proof of Elementary Characterizations of Linear Independence]]), so Proposition 5 of [[Proof of Elementary Characterizations of Linear Independence]] requires $v_k \notin \operatorname{span}(v_1, \dots, v_{k-1})$, a contradiction. Therefore $f_k \neq 0_V$, so $\|f_k\| > 0$ ([[Proof of Elementary Properties of the Induced Norm]]), $e_k = \frac{1}{\|f_k\|} f_k$ is well-defined, and absolute homogeneity gives $\|e_k\| = \frac{1}{\|f_k\|}\|f_k\| = 1$.

   - **Orthogonality of $e_k$ to $e_1, \dots, e_{k-1}$:** Fix $j \in \{1, \dots, k - 1\}$. Because $\|f_k\|, \|f_j\| \in (0, \infty) \subseteq \mathbb{R}$, homogeneity in the first slot ([[Chapter 1 - Inner Products and Norms]]), conjugate homogeneity in the second slot (part (e) of [[Proof of Elementary Algebraic Properties of an Inner Product]]), $\overline{\|f_j\|} = \|f_j\|$, and $\langle f_i, f_j \rangle = 0_{\mathbb{F}}$ for $i \neq j$ give:
$$
\begin{align}
\langle e_k, e_j \rangle &= \frac{1}{\|f_k\|\|f_j\|} \langle f_k, f_j \rangle \\[2mm]
&= \frac{1}{\|f_k\|\|f_j\|} \left\langle v_k - \sum_{i=1}^{k-1} \frac{\langle v_k, f_i \rangle}{\|f_i\|^2} f_i, \, f_j \right\rangle \\[2mm]
&= \frac{1}{\|f_k\|\|f_j\|} \left( \langle v_k, f_j \rangle - \frac{\langle v_k, f_j \rangle}{\|f_j\|^2} \langle f_j, f_j \rangle \right) \\[2mm]
&= \frac{1}{\|f_k\|\|f_j\|} \big( \langle v_k, f_j \rangle - \langle v_k, f_j \rangle \big) = 0_{\mathbb{F}}. \tag{4}
\end{align}
$$
     By conjugate symmetry ([[Chapter 1 - Inner Products and Norms]]), $\langle e_j, e_k \rangle = \overline{0_{\mathbb{F}}} = 0_{\mathbb{F}}$ as well. Combining step 4, $\|e_k\| = 1$, and the inductive hypothesis that $e_1, \dots, e_{k-1}$ is orthonormal shows that $e_1, \dots, e_k$ is an orthonormal list in $V$.

   - **Equality of Spans:** Using $f_k = \|f_k\| e_k$ and $f_j = \|f_j\| e_j$ ($1 \le j \le k - 1$), rearranging step 1 yields:
$$
\begin{gather}
v_k = \|f_k\| e_k + \sum_{j=1}^{k-1} \frac{\langle v_k, f_j \rangle}{\|f_j\|^2} \|f_j\| e_j \in \operatorname{span}(e_1, \dots, e_k). \tag{5}
\end{gather}
$$
     Moreover, for each $j \in \{1, \dots, k - 1\}$, step 3 gives $v_j \in \operatorname{span}(v_1, \dots, v_{k-1}) = \operatorname{span}(e_1, \dots, e_{k-1}) \subseteq \operatorname{span}(e_1, \dots, e_k)$. Because $\operatorname{span}(e_1, \dots, e_k)$ is a subspace of $V$ containing $v_1, \dots, v_k$ (by step 5), [[Proof that Span is the Smallest Containing Subspace]] yields:
$$
\begin{gather}
U := \operatorname{span}(v_1, \dots, v_k) \subseteq \operatorname{span}(e_1, \dots, e_k) =: W. \tag{6}
\end{gather}
$$
     By [[Proof that Span is the Smallest Containing Subspace]], $U$ and $W$ are subspaces of $V$, and step 6 shows that $U$ is a subspace of $W$. The list $v_1, \dots, v_k$ is linearly independent (Proposition 3 of [[Proof of Elementary Characterizations of Linear Independence]]) and spans $U$, so $v_1, \dots, v_k$ is a basis of $U$ ([[Chapter 2 - Bases]]), giving $\dim U = k$ ([[Proof of Invariance of Basis Length]]). Likewise, $e_1, \dots, e_k$ is orthonormal and therefore linearly independent by [[Proof of Linear Independence of Orthonormal Lists]], and it spans $W$, so $e_1, \dots, e_k$ is a basis of $W$, making $W$ finite-dimensional with $\dim W = k$. Applying [[Proof that a Subspace of Full Dimension Equals the Ambient Space]] to $U \subseteq W$ with $\dim U = k = \dim W$ establishes $U = W$, i.e., $\operatorname{span}(v_1, \dots, v_k) = \operatorname{span}(e_1, \dots, e_k)$. Hence $P(k)$ holds.

By [[Proof that Induction Works]], $P(k)$ holds for all integers $k \ge 1$. Taking $k = m$ shows that $e_1, \dots, e_m$ is an orthonormal list in $V$ satisfying $\operatorname{span}(v_1, \dots, v_k) = \operatorname{span}(e_1, \dots, e_k)$ for every $k \in \{1, \dots, m\}$.
$$\textbf{Q.E.D.}$$