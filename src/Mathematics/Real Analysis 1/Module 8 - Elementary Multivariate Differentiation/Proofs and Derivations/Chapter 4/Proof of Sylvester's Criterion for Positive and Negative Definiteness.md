---
dg-publish: true
---
Let $m \in \mathbb{N}$ and let $A = (a_{ij})_{i,j=1}^m \in \mathbb{R}^{m, m}$ be a real symmetric matrix ($A^{\mathrm{t}} = A$) with [[Chapter 4 - The Basic Facts of Multivariate Differentiation|associated quadratic form]] $q_A(h) := h^{\mathrm{t}} A h = a_{ij} h^i h^j$ on $\mathbb{R}^m$. For each $k \in \{1, \dots, m\}$, denote the $k$-th leading principal submatrix of $A$ by $A_k := (a_{ij})_{i,j=1}^k \in \mathbb{R}^{k, k}$ and its $k$-th leading principal minor by $\Delta_k := \det A_k$. Equip $\mathbb{R}^k$ ($k \in \mathbb{N}$) with its [[Chapter 1 - The Linear Structure on R^m|standard orthonormal basis]] $(e_1, \dots, e_k)$ and standard Euclidean inner product $\langle \cdot, \cdot \rangle_2$.

---
# Part 1
Proceed by [[Proof that Induction Works|mathematical induction]] on the dimension $m \in \mathbb{N}$.

- **Base Case ($m = 1$):** Here $A = (a_{11}) \in \mathbb{R}^{1, 1}$, which is upper-triangular with diagonal entry $a_{11}$, so $\Delta_1 = \det A_1 = a_{11}$ by the [[Proof of Determinant of Upper-Triangular and Block Upper-Triangular Matrices|determinant formula for upper-triangular matrices]]. For every $h = (h^1) \in \mathbb{R}^1$, $q_A(h) = a_{11}(h^1)^2$. If $A$ is positive definite, evaluating at $h = (1) \neq 0$ yields $\Delta_1 = a_{11} = q_A(1) > 0$. Conversely, if $\Delta_1 = a_{11} > 0$, then every $h = (h^1) \in \mathbb{R}^1 \setminus \{0\}$ satisfies $(h^1)^2 > 0$ and hence $q_A(h) = a_{11}(h^1)^2 > 0$, so $A$ is positive definite.

- **Inductive Step ($m \ge 2$):** Fix $m \ge 2$ and assume that the criterion holds for every $(m - 1)$-by-$(m - 1)$ real symmetric matrix. Let $A = (a_{ij})_{i,j=1}^m \in \mathbb{R}^{m, m}$ satisfy $A^{\mathrm{t}} = A$, and partition $A$ in block form as:
  $$
  \begin{gather}
  A = \begin{pmatrix} A_{m-1} & b \\ b^{\mathrm{t}} & a_{mm} \end{pmatrix}, \qquad b := \begin{pmatrix} a_{1m} \\ \vdots \\ a_{m-1, m} \end{pmatrix} \in \mathbb{R}^{m-1, 1}. \tag{1}
  \end{gather}
  $$
  Because $A^{\mathrm{t}} = A$, the submatrix $A_{m-1} \in \mathbb{R}^{m-1, m-1}$ is real symmetric, and its leading principal submatrices of orders $1, \dots, m - 1$ coincide with $A_1, \dots, A_{m-1}$, having determinants $\Delta_1, \dots, \Delta_{m-1}$.

  **Forward Implication ($\Longrightarrow$):** Suppose that $A$ is positive definite on $\mathbb{R}^m$. For any non-zero vector $u \in \mathbb{R}^{m-1} \setminus \{0\}$, the embedded vector $h := (u^{\mathrm{t}},\, 0)^{\mathrm{t}} \in \mathbb{R}^m \setminus \{0\}$ satisfies, by step 1:
  $$
  \begin{gather}
  q_{A_{m-1}}(u) = u^{\mathrm{t}} A_{m-1} u = h^{\mathrm{t}} A h = q_A(h) > 0. \tag{2}
  \end{gather}
  $$
  Step 2 shows that the symmetric matrix $A_{m-1}$ is positive definite on $\mathbb{R}^{m-1}$, so the induction hypothesis guarantees $\Delta_k > 0$ for all $k \in \{1, \dots, m - 1\}$.

  To prove $\Delta_m > 0$, let $T \in \mathcal{L}(\mathbb{R}^m)$ be the [[Chapter 3 - Matrices|unique linear operator whose matrix]] in the standard orthonormal basis $(e_1, \dots, e_m)$ of $\mathbb{R}^m$ is $A$. Because $(e_1, \dots, e_m)$ is orthonormal and $A^{\mathrm{t}} = A$ is real symmetric, $T$ is [[Chapter 1 - Self-Adjoint and Normal Operators|self-adjoint]] on $(\mathbb{R}^m, \langle \cdot, \cdot \rangle_2)$ and satisfies $\langle T h, h \rangle_2 = h^{\mathrm{t}} A h = q_A(h) > 0$ for every $h \in \mathbb{R}^m \setminus \{0\}$. By the [[Proof of Strict Quadratic-Form Characterization of Positive Invertible Operators|strict quadratic-form characterization of positive invertible operators]], $T$ is a positive invertible operator. Positivity of $T$ implies $\det T \ge 0$ by the [[Proof of Determinant of Unitary and Positive Operators|non-negativity of determinants of positive operators]], while invertibility of $T$ implies $\det T \neq 0$ by the [[Proof of Invertibility Criterion and Inverse Determinant Identity|invertibility criterion for determinants]]. By the [[Chapter 3 - Determinants|definition of the matrix determinant]] and the [[Proof of Equality of Operator Determinant and Matrix Determinant|equality of operator and matrix determinants]], $\Delta_m = \det A = \det T$, forcing $\Delta_m > 0$. Thus $\Delta_k > 0$ for every $k \in \{1, \dots, m\}$.

  **Converse Implication ($\Longleftarrow$):** Conversely, suppose that $\Delta_k > 0$ for every $k \in \{1, \dots, m\}$. Since $\Delta_1, \dots, \Delta_{m-1} > 0$, the induction hypothesis implies that $A_{m-1}$ is positive definite on $\mathbb{R}^{m-1}$. Let $S \in \mathcal{L}(\mathbb{R}^{m-1})$ be the linear operator whose matrix in the standard orthonormal basis of $\mathbb{R}^{m-1}$ is $A_{m-1}$. Then $S$ is self-adjoint and satisfies $\langle S u, u \rangle_2 = u^{\mathrm{t}} A_{m-1} u > 0$ for all $u \in \mathbb{R}^{m-1} \setminus \{0\}$, so the [[Proof of Strict Quadratic-Form Characterization of Positive Invertible Operators|strict quadratic-form characterization of positive invertible operators]] ensures that $S$ is invertible. Consequently, $A_{m-1}$ is [[Chapter 4 - Invertibility and Isomorphisms|invertible]] with [[Chapter 3 - Matrices|inverse]] $A_{m-1}^{-1} = \mathcal{M}(S^{-1})$. Taking the transpose of $A_{m-1} A_{m-1}^{-1} = I_{m-1}$ yields $(A_{m-1}^{-1})^{\mathrm{t}} A_{m-1} = (A_{m-1}^{-1})^{\mathrm{t}} A_{m-1}^{\mathrm{t}} = I_{m-1}^{\mathrm{t}} = I_{m-1}$, so uniqueness of the matrix inverse gives $(A_{m-1}^{-1})^{\mathrm{t}} = A_{m-1}^{-1}$.

  Define the $m$-by-$m$ block upper-unitriangular matrix $C \in \mathbb{R}^{m, m}$ by:
  $$
  \begin{gather}
  C := \begin{pmatrix} I_{m-1} & -A_{m-1}^{-1} b \\ 0 & 1 \end{pmatrix}. \tag{3}
  \end{gather}
  $$
  Direct block multiplication shows that $C$ is invertible with inverse $C^{-1} = \begin{pmatrix} I_{m-1} & A_{m-1}^{-1} b \\ 0 & 1 \end{pmatrix}$. Using step 1, step 3, and $(A_{m-1}^{-1})^{\mathrm{t}} = A_{m-1}^{-1}$ gives the congruence factorization:
  $$
  \begin{align}
  C^{\mathrm{t}} A C &= \begin{pmatrix} I_{m-1} & 0 \\ -b^{\mathrm{t}} A_{m-1}^{-1} & 1 \end{pmatrix} \begin{pmatrix} A_{m-1} & b \\ b^{\mathrm{t}} & a_{mm} \end{pmatrix} \begin{pmatrix} I_{m-1} & -A_{m-1}^{-1} b \\ 0 & 1 \end{pmatrix} \nonumber \\[2mm]
  &= \begin{pmatrix} I_{m-1} & 0 \\ -b^{\mathrm{t}} A_{m-1}^{-1} & 1 \end{pmatrix} \begin{pmatrix} A_{m-1} & 0 \\ b^{\mathrm{t}} & a_{mm} - b^{\mathrm{t}} A_{m-1}^{-1} b \end{pmatrix} = \begin{pmatrix} A_{m-1} & 0 \\ 0 & s \end{pmatrix}, \tag{4}
  \end{align}
  $$
  where $s := a_{mm} - b^{\mathrm{t}} A_{m-1}^{-1} b \in \mathbb{R}$. Because $C$ in step 3 is block upper-triangular with square diagonal blocks $I_{m-1}$ and $(1)$, the [[Proof of Determinant of Upper-Triangular and Block Upper-Triangular Matrices|determinant formula for block upper-triangular matrices]] yields $\det C = (\det I_{m-1})(\det (1)) = 1 \cdot 1 = 1$, and the [[Proof of Determinant of Transpose, Dual, and Adjoint|determinant identity for transposes]] gives $\det C^{\mathrm{t}} = \det C = 1$. Likewise, the block diagonal matrix in step 4 is block upper-triangular with square diagonal blocks $A_{m-1}$ and $(s)$, so the [[Proof of Determinant of Upper-Triangular and Block Upper-Triangular Matrices|block upper-triangular determinant formula]] gives $\det(C^{\mathrm{t}} A C) = (\det A_{m-1})(\det (s)) = \Delta_{m-1} s$. Applying [[Proof of Multiplicativity of the Determinant for Operators and Matrices|multiplicativity of the determinant]] twice to step 4 produces:
  $$
  \begin{gather}
  \Delta_{m-1} s = \det(C^{\mathrm{t}} A C) = (\det C^{\mathrm{t}})(\det A)(\det C) = 1 \cdot \Delta_m \cdot 1 = \Delta_m. \tag{5}
  \end{gather}
  $$
  Because $\Delta_{m-1} > 0$ and $\Delta_m > 0$, step 5 forces $s = \frac{\Delta_m}{\Delta_{m-1}} > 0$.

  Now let $h = (u^{\mathrm{t}},\, h^m)^{\mathrm{t}} \in \mathbb{R}^m \setminus \{0\}$ be arbitrary ($u \in \mathbb{R}^{m-1}$, $h^m \in \mathbb{R}$), and set $y := C^{-1} h = (w^{\mathrm{t}},\, h^m)^{\mathrm{t}}$, where $w := u + h^m A_{m-1}^{-1} b \in \mathbb{R}^{m-1}$. Since $C^{-1}$ is invertible and $h \neq 0$, $y \neq 0$, so either $w \neq 0$ or $h^m \neq 0$. Substituting $h = C y$ and step 4 yields:
  $$
  \begin{gather}
  q_A(h) = h^{\mathrm{t}} A h = (C y)^{\mathrm{t}} A (C y) = y^{\mathrm{t}} (C^{\mathrm{t}} A C) y = w^{\mathrm{t}} A_{m-1} w + s\,(h^m)^2. \tag{6}
  \end{gather}
  $$
  Since $A_{m-1}$ is positive definite, $w^{\mathrm{t}} A_{m-1} w \ge 0$ with strict inequality when $w \neq 0$; since $s > 0$, $s(h^m)^2 \ge 0$ with strict inequality when $h^m \neq 0$. Because $(w, h^m) \neq (0, 0)$, at least one summand in step 6 is strictly positive, so $q_A(h) > 0$. Therefore $A$ is positive definite.

By [[Proof that Induction Works|mathematical induction]], the equivalence holds for every $m \in \mathbb{N}$.

---
# Part 2
Let $B := -A \in \mathbb{R}^{m, m}$. Because $B^{\mathrm{t}} = -A^{\mathrm{t}} = -A = B$, $B$ is a real symmetric matrix, and its quadratic form satisfies $q_B(h) = h^{\mathrm{t}}(-A)h = -q_A(h)$ for every $h \in \mathbb{R}^m$. Consequently, $A$ is negative definite ($q_A(h) < 0$ for all $h \in \mathbb{R}^m \setminus \{0\}$) if and only if $B$ is positive definite ($q_B(h) > 0$ for all $h \in \mathbb{R}^m \setminus \{0\}$).

For each $k \in \{1, \dots, m\}$, the $k$-th leading principal submatrix of $B$ is $B_k = -A_k \in \mathbb{R}^{k, k}$. Let $T_k \in \mathcal{L}(\mathbb{R}^k)$ be the unique linear operator whose matrix in the standard basis $(e_1, \dots, e_k)$ of $\mathbb{R}^k$ is $A_k$; by [[Chapter 3 - Matrices|linearity of matrix representation]], the operator whose matrix in $(e_1, \dots, e_k)$ is $B_k = (-1) A_k$ is $(-1) T_k$. Since $\dim \mathbb{R}^k = k \ge 1$, applying the [[Proof of Elementary Scaling and Eigenbasis Identities for Operator Determinants|scaling identity for operator determinants]] together with the [[Chapter 3 - Determinants|definition of the matrix determinant]] gives:
$$
\begin{gather}
\det B_k = \det\bigl((-1) T_k\bigr) = (-1)^k \det T_k = (-1)^k \det A_k = (-1)^k \Delta_k \qquad \text{for all } k \in \{1, \dots, m\}. \tag{7}
\end{gather}
$$
Applying Part 1 to the real symmetric matrix $B$ together with step 7 shows that $A$ is negative definite if and only if $(-1)^k \Delta_k > 0$ for every $k \in \{1, \dots, m\}$.
$$\textbf{Q.E.D.}$$