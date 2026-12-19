---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], let $n \ge 1$ be a positive integer, and let $A \in \mathbb{F}^{n,n}$ be an $n \times n$ [[Chapter 3 - Matrices|square matrix]] over $\mathbb{F}$. Let $V$ be a [[Chapter 3 - Dimension|finite-dimensional]] nonzero vector space over $\mathbb{F}$ with $\dim V = n \ge 1$, and let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]]. For the adjoint identity, assume further that $V$ is equipped with an [[Chapter 1 - Inner Products and Norms|inner product]] $\langle \cdot, \cdot \rangle$.

Taking $n = 2$, $V = \mathbb{C}^2$ with the standard inner product, and $T(z_1, z_2) := (iz_1 + 2z_2, 3z_2)$ with matrix $A = \begin{pmatrix} i & 2 \\ 0 & 3 \end{pmatrix}$ in the standard orthonormal basis supplies an explicit **Non-Vacuity Witness**: $\det A = 3i$, $\det A^{\mathrm{t}} = \det \begin{pmatrix} i & 0 \\ 2 & 3 \end{pmatrix} = 3i = \det A$, $\det T' = 3i = \det T$, and $\det(T^*) = \det \begin{pmatrix} -i & 0 \\ 2 & 3 \end{pmatrix} = -3i = \overline{\det T}$.

---
### Part (a): Determinant of the Matrix Transpose
Define $\alpha : (\mathbb{F}^n)^n \to \mathbb{F}$ by
$$
\alpha(v_1, \dots, v_n) := \det\bigl((v_1 \;\cdots\; v_n)^{\mathrm{t}}\bigr) \qquad (v_1, \dots, v_n \in \mathbb{F}^n),
$$
where $(v_1 \;\cdots\; v_n)$ denotes the $n \times n$ matrix whose $k$-th column is $v_k$. For $M := (v_1 \;\cdots\; v_n)^{\mathrm{t}}$, the $(j, k)$-entry of $M$ is $M_{j,k} = (v_j)_k$, the $k$-th coordinate of $v_j$ in the standard basis of $\mathbb{F}^n$. By the [[Chapter 3 - Determinants|permutation formula for the determinant of a matrix]],
$$
\alpha(v_1, \dots, v_n) = \sum_{(j_1, \dots, j_n) \in \operatorname{perm}_n} \operatorname{sign}(j_1, \dots, j_n)\, (v_{j_1})_1 \cdots (v_{j_n})_n. \tag{1}
$$
Fix $r \in \{1, \dots, n\}$. In each term of step 1, the permutation $(j_1, \dots, j_n) \in \operatorname{perm}_n$ contains $r$ at a unique index $p \in \{1, \dots, n\}$ (so $j_p = r$), meaning $(v_r)_p$ appears as a single linear factor while the remaining factors $(v_{j_q})_q$ ($q \neq p$) do not depend on $v_r$. By linearity of coordinate projections and finite sums, $\alpha$ is linear in the $r$-th slot. Hence $\alpha \in (\mathbb{F}^n)^{(n)}$ is a [[Chapter 2 - Alternating Multilinear Forms|multilinear form]].

Next, suppose $v_r = v_s$ for some distinct $r, s \in \{1, \dots, n\}$ (which requires $n \ge 2$). For every $B \in \mathbb{F}^{n,n}$, the $r$-th row and $s$-th row of $(v_1 \;\cdots\; v_n)^{\mathrm{t}} B$ equal $v_r^{\mathrm{t}} B$ and $v_s^{\mathrm{t}} B$, respectively, and are therefore identical; because the $r$-th and $s$-th rows of the identity matrix $I_n$ are distinct, $(v_1 \;\cdots\; v_n)^{\mathrm{t}} B \neq I_n$ for all $B \in \mathbb{F}^{n,n}$. Thus $(v_1 \;\cdots\; v_n)^{\mathrm{t}}$ is [[Chapter 4 - Invertibility and Isomorphisms|not invertible]], which implies $\alpha(v_1, \dots, v_n) = 0$ by the [[Chapter 3 - Determinants|determinant characterization of invertibility]]. Consequently, $\alpha \in (\mathbb{F}^n)^{(n)}_{\mathrm{alt}}$.

Let $(e_1, \dots, e_n)$ be the standard basis of $\mathbb{F}^n$, and let $\delta \in (\mathbb{F}^n)^{(n)}_{\mathrm{alt}}$ be the [[Chapter 3 - Determinants|column determinant form]] $\delta(v_1, \dots, v_n) := \det(v_1 \;\cdots\; v_n)$. Because $\delta(e_1, \dots, e_n) = \det I_n = 1 \neq 0$ and [[Proof of One-Dimensionality of Top-Degree Alternating Forms|$\dim (\mathbb{F}^n)^{(n)}_{\mathrm{alt}} = 1$]], $\{\delta\}$ is a basis of $(\mathbb{F}^n)^{(n)}_{\mathrm{alt}}$, so $\alpha = c\,\delta$ for some $c \in \mathbb{F}$. Evaluating at $(e_1, \dots, e_n)$ gives
$$
c = c\,\delta(e_1, \dots, e_n) = \alpha(e_1, \dots, e_n) = \det(I_n^{\mathrm{t}}) = \det I_n = 1.
$$
Thus $\alpha = \delta$. Applying both forms to the columns of $A$ establishes $\det A^{\mathrm{t}} = \det A$.

---
### Part (b): Determinant of the Dual Operator
Let $(e_1, \dots, e_n)$ be a [[Chapter 2 - Bases|basis]] of $V$, and let $(\varphi_1, \dots, \varphi_n)$ be the corresponding [[Chapter 6 - Duality|dual basis]] of $V'$. Because the [[Chapter 6 - Duality|matrix of the dual operator with respect to the dual basis]] is the transpose of the matrix of $T$,
$$
\mathcal{M}\bigl(T', (\varphi_1, \dots, \varphi_n)\bigr) = \bigl(\mathcal{M}(T, (e_1, \dots, e_n))\bigr)^{\mathrm{t}}. \tag{2}
$$
[[Proof of Equality of Operator Determinant and Matrix Determinant|Equating operator and matrix determinants]] for $T' \in \mathcal{L}(V')$, applying step 2 and Part (a), and [[Proof of Equality of Operator Determinant and Matrix Determinant|equating operator and matrix determinants]] for $T \in \mathcal{L}(V)$ yields
$$
\det T' = \det \mathcal{M}\bigl(T', (\varphi_1, \dots, \varphi_n)\bigr) = \det \Bigl(\bigl(\mathcal{M}(T, (e_1, \dots, e_n))\bigr)^{\mathrm{t}}\Bigr) = \det \mathcal{M}\bigl(T, (e_1, \dots, e_n)\bigr) = \det T.
$$

---
### Part (c): Determinant of the Adjoint Operator
Because $V$ is a finite-dimensional nonzero inner product space, Gram–Schmidt orthonormalization guarantees the existence of an [[Chapter 2 - Orthonormal Bases|orthonormal basis]] $(e_1, \dots, e_n)$ of $V$. Let $M := \mathcal{M}\bigl(T, (e_1, \dots, e_n)\bigr)$. Because $(e_1, \dots, e_n)$ is orthonormal, the [[Chapter 1 - Self-Adjoint and Normal Operators|matrix of the adjoint]] $T^* \in \mathcal{L}(V)$ with respect to $(e_1, \dots, e_n)$ is the conjugate transpose $M^* = \overline{M}^{\mathrm{t}}$. [[Proof of Equality of Operator Determinant and Matrix Determinant|Equating operator and matrix determinants]] for $T^*$ and applying Part (a) to $\overline{M}$ gives
$$
\det(T^*) = \det(M^*) = \det(\overline{M}^{\mathrm{t}}) = \det(\overline{M}). \tag{3}
$$
By the [[Chapter 3 - Determinants|permutation formula for the determinant of a matrix]], together with $\operatorname{sign}(j_1, \dots, j_n) \in \{1, -1\} \subset \mathbb{R}$ (so $\overline{\operatorname{sign}(j_1, \dots, j_n)} = \operatorname{sign}(j_1, \dots, j_n)$) and the compatibility of complex conjugation with finite sums and products,
$$
\begin{aligned}
\det(\overline{M})
&= \sum_{(j_1, \dots, j_n) \in \operatorname{perm}_n} \operatorname{sign}(j_1, \dots, j_n)\, \overline{M_{j_1, 1}} \cdots \overline{M_{j_n, n}} \\
&= \overline{\sum_{(j_1, \dots, j_n) \in \operatorname{perm}_n} \operatorname{sign}(j_1, \dots, j_n)\, M_{j_1, 1} \cdots M_{j_n, n}} \\
&= \overline{\det M} \\
&= \overline{\det T},
\end{aligned}
$$
where the final equality follows by [[Proof of Equality of Operator Determinant and Matrix Determinant|equating operator and matrix determinants]]. Substituting this identity into step 3 yields $\det(T^*) = \overline{\det T}$ (which reduces to $\det(T^*) = \det T$ when $\mathbb{F} = \mathbb{R}$).

$$
\textbf{Q.E.D.}
$$
