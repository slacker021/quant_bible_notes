---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ of dimension $n := \dim V$, let $u_1, \dots, u_n$ and $v_1, \dots, v_n$ be bases of $V$, and let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]] on $V$. Assume $n \ge 1$ so that $\mathbb{F}^{n, n}$, $\mathbb{F}^{n, 1}$, and $\mathbb{F}^{1, n}$ are defined as in [[Chapter 3 - Matrices]], and set $A := \mathcal{M}(T, (u_1, \dots, u_n), (v_1, \dots, v_n)) \in \mathbb{F}^{n, n}$. (At the degenerate boundary $n = 0$, $V = \{0_V\}$, $T = 0_{\mathcal{L}(\{0_V\})}$ is injective because $\operatorname{null} T = \{0_V\}$, and the empty list $()$ of columns or rows is vacuously linearly independent and spans $\{0\}$.) Taking $V = \mathbb{F}^2$ with [[Proof of Algebraic Properties of Fn|standard bases]] $u_1 = v_1 = (1_{\mathbb{F}}, 0_{\mathbb{F}})$, $u_2 = v_2 = (0_{\mathbb{F}}, 1_{\mathbb{F}})$ and $T(x_1, x_2) := (x_1 + x_2, x_2)$—for which $T$ is injective and $A = \begin{pmatrix} 1_{\mathbb{F}} & 1_{\mathbb{F}} \\ 0_{\mathbb{F}} & 1_{\mathbb{F}} \end{pmatrix}$ has linearly independent spanning columns in $\mathbb{F}^{2, 1}$ and linearly independent spanning rows in $\mathbb{F}^{1, 2}$—supplies an explicit non-degenerate witness satisfying all five conditions simultaneously.

---
### Coordinate Equivalence for Linear Combinations of Columns
By definition of the [[Chapter 3 - Matrices|matrix of $T$]], $A = \mathcal{M}(T, (u_1, \dots, u_n), (v_1, \dots, v_n))$, $Tu_k = \sum_{j=1}^n A_{j, k} v_j$ for each $k \in \{1, \dots, n\}$. Consequently, for any scalars $a_1, \dots, a_n \in \mathbb{F}$, additivity and homogeneity of $T$ together with distributivity and rearrangement of finite sums in $V$ give:
$$
\begin{align}
T\!\left(\sum_{k=1}^n a_k u_k\right) &= \sum_{k=1}^n a_k (Tu_k) \\[2mm]
&= \sum_{k=1}^n a_k \left(\sum_{j=1}^n A_{j, k} v_j\right) \\[2mm]
&= \sum_{j=1}^n \left(\sum_{k=1}^n a_k A_{j, k}\right) v_j \tag{1}
\end{align}
$$
Because $v_1, \dots, v_n$ is a basis of $V$, the [[Proof of the Unique Representation Criterion for a Basis|unique representation criterion for a basis]] applied to step 1 shows that for every $a_1, \dots, a_n \in \mathbb{F}$:
$$
\begin{gather}
T\!\left(\sum_{k=1}^n a_k u_k\right) = 0_V \iff \sum_{k=1}^n a_k A_{j, k} = 0_{\mathbb{F}} \;\; (1 \le j \le n) \iff \sum_{k=1}^n a_k A_{\cdot, k} = 0_{n, 1} \tag{2}
\end{gather}
$$
By the [[Proof of Vector Space Structure and Dimension of Matrix Spaces|dimension of matrix spaces]], $\mathbb{F}^{n, 1}$ and $\mathbb{F}^{1, n}$ are finite-dimensional vector spaces over $\mathbb{F}$ with $\dim \mathbb{F}^{n, 1} = n$ and $\dim \mathbb{F}^{1, n} = n$.

---
### Equivalence of (a), (b), and (c)
1. **Proof that (a) implies (b):** Assume $T$ is injective. By the [[Proof of Null-Space Criterion for Injectivity|null-space criterion for injectivity]], $\operatorname{null} T = \{0_V\}$. Suppose scalars $a_1, \dots, a_n \in \mathbb{F}$ satisfy $\sum_{k=1}^n a_k A_{\cdot, k} = 0_{n, 1}$. By step 2, $T\!\left(\sum_{k=1}^n a_k u_k\right) = 0_V$, so $\sum_{k=1}^n a_k u_k \in \operatorname{null} T = \{0_V\}$. Because $u_1, \dots, u_n$ is a basis of $V$ and hence linearly independent, $\sum_{k=1}^n a_k u_k = 0_V$ forces $a_1 = \cdots = a_n = 0_{\mathbb{F}}$. Thus $A_{\cdot, 1}, \dots, A_{\cdot, n}$ is linearly independent in $\mathbb{F}^{n, 1}$.
2. **Proof that (b) implies (c):** Assume $A_{\cdot, 1}, \dots, A_{\cdot, n}$ is linearly independent in $\mathbb{F}^{n, 1}$. Because this list has length $n = \dim \mathbb{F}^{n, 1}$, [[Proof that a Linearly Independent List of Full Dimension is a Basis|a linearly independent list of full dimension is a basis]], so $A_{\cdot, 1}, \dots, A_{\cdot, n}$ is a basis of $\mathbb{F}^{n, 1}$ and therefore spans $\mathbb{F}^{n, 1}$.
3. **Proof that (c) implies (a):** Assume $A_{\cdot, 1}, \dots, A_{\cdot, n}$ spans $\mathbb{F}^{n, 1}$. For each $j \in \{1, \dots, n\}$, let $e_j \in \mathbb{F}^{n, 1}$ be the $n$-by-$1$ column matrix with $1_{\mathbb{F}}$ in row $j$ and $0_{\mathbb{F}}$ in all other rows. Because $A_{\cdot, 1}, \dots, A_{\cdot, n}$ spans $\mathbb{F}^{n, 1}$, there exist scalars $a_1, \dots, a_n \in \mathbb{F}$ such that $\sum_{k=1}^n a_k A_{\cdot, k} = e_j$. Applying step 1 to these scalars gives:
$$
\begin{gather}
T\!\left(\sum_{k=1}^n a_k u_k\right) = \sum_{r=1}^n (e_j)_{r, 1} v_r = v_j \tag{3}
\end{gather}
$$
Step 3 places $v_1, \dots, v_n \in \operatorname{range} T$. Because $\operatorname{range} T$ is a subspace of $V$ and $v_1, \dots, v_n$ spans $V$, $\operatorname{range} T = V$, whence $\dim \operatorname{range} T = \dim V = n$. By the [[Proof of the Fundamental Theorem of Linear Maps|Fundamental Theorem of Linear Maps]], $\dim \operatorname{null} T = \dim V - \dim \operatorname{range} T = n - n = 0$. Consequently, $\operatorname{null} T = \{0_V\}$, and the [[Proof of Null-Space Criterion for Injectivity|null-space criterion for injectivity]] establishes that $T$ is injective.

Therefore (a) $\iff$ (b) $\iff$ (c). (Notice that [[Proof that a Spanning List of Full Dimension is a Basis|a spanning list of full dimension is a basis]] also yields (c) $\implies$ (b) directly because the list $A_{\cdot, 1}, \dots, A_{\cdot, n}$ has length $n = \dim \mathbb{F}^{n, 1}$.)

---
### Equivalence of (c), (d), and (e)
1. **Proof that (c) implies (d):** Assume $A_{\cdot, 1}, \dots, A_{\cdot, n}$ spans $\mathbb{F}^{n, 1}$. Then the column rank of $A$ equals $\dim \mathbb{F}^{n, 1} = n$. By the [[Proof of Equality of Column Rank and Row Rank|equality of column rank and row rank]], the row rank of $A$ equals the column rank of $A$, so $W_R := \operatorname{span}(A_{1, \cdot}, \dots, A_{n, \cdot}) \subseteq \mathbb{F}^{1, n}$ satisfies $\dim W_R = n$. Because [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|every finite-dimensional vector space has a basis]] and [[Proof of Invariance of Basis Length|basis length is invariant]], $W_R$ has a basis $y_1, \dots, y_n$ of length $n$. Because $y_1, \dots, y_n$ is linearly independent in $W_R$, it is linearly independent in $\mathbb{F}^{1, n}$; because its length equals $\dim \mathbb{F}^{1, n} = n$, [[Proof that a Linearly Independent List of Full Dimension is a Basis|a linearly independent list of full dimension is a basis]], so $y_1, \dots, y_n$ is a basis of $\mathbb{F}^{1, n}$ and hence spans $\mathbb{F}^{1, n}$. Because $W_R$ is a subspace of $\mathbb{F}^{1, n}$ containing $y_1, \dots, y_n$, $\mathbb{F}^{1, n} = \operatorname{span}(y_1, \dots, y_n) \subseteq W_R \subseteq \mathbb{F}^{1, n}$, proving that $A_{1, \cdot}, \dots, A_{n, \cdot}$ spans $\mathbb{F}^{1, n}$.
2. **Proof that (d) implies (c):** Assume $A_{1, \cdot}, \dots, A_{n, \cdot}$ spans $\mathbb{F}^{1, n}$. Then the row rank of $A$ equals $\dim \mathbb{F}^{1, n} = n$. By the [[Proof of Equality of Column Rank and Row Rank|equality of column rank and row rank]], $W_C := \operatorname{span}(A_{\cdot, 1}, \dots, A_{\cdot, n}) \subseteq \mathbb{F}^{n, 1}$ satisfies $\dim W_C = n$. Taking a basis $z_1, \dots, z_n$ of $W_C$ (which exists with length $n$ since [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|every finite-dimensional vector space has a basis]] and [[Proof of Invariance of Basis Length|basis length is invariant]]), the fact that [[Proof that a Linearly Independent List of Full Dimension is a Basis|a linearly independent list of full dimension is a basis]] applied inside $\mathbb{F}^{n, 1}$ ($\dim \mathbb{F}^{n, 1} = n$) forces $\operatorname{span}(z_1, \dots, z_n) = \mathbb{F}^{n, 1}$, whence $W_C = \mathbb{F}^{n, 1}$, so $A_{\cdot, 1}, \dots, A_{\cdot, n}$ spans $\mathbb{F}^{n, 1}$.
3. **Proof that (d) is equivalent to (e):** The list of rows $A_{1, \cdot}, \dots, A_{n, \cdot}$ in $\mathbb{F}^{1, n}$ has length $n = \dim \mathbb{F}^{1, n}$. If (d) holds, [[Proof that a Spanning List of Full Dimension is a Basis|a spanning list of full dimension is a basis]], so $A_{1, \cdot}, \dots, A_{n, \cdot}$ is a basis of $\mathbb{F}^{1, n}$ and hence linearly independent in $\mathbb{F}^{1, n}$, giving (e). Conversely, if (e) holds, [[Proof that a Linearly Independent List of Full Dimension is a Basis|a linearly independent list of full dimension is a basis]], so $A_{1, \cdot}, \dots, A_{n, \cdot}$ is a basis of $\mathbb{F}^{1, n}$ and hence spans $\mathbb{F}^{1, n}$, giving (d).

Combining both chains of equivalences establishes (a) $\iff$ (b) $\iff$ (c) $\iff$ (d) $\iff$ (e).
$$\textbf{Q.E.D.}$$