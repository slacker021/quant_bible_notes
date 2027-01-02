---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], and let $n \ge 1$ be a positive integer. Let $A \in \mathbb{F}^{n,n}$ be an $n$-by-$n$ [[Chapter 3 - Matrices|matrix]] with columns $v_1, \dots, v_n \in \mathbb{F}^n$, where $\mathbb{F}^n$ is equipped with the [[Chapter 1 - Inner Products and Norms|standard Euclidean inner product]] $\langle u, w \rangle := \sum_{j=1}^n u_j \overline{w_j}$ and induced norm $\|u\| := \sqrt{\langle u, u \rangle}$. For any matrix $M \in \mathbb{F}^{n,n}$, $M_{\cdot, k}$ denotes the $k$-th column of $M$.

Taking $n = 2$ and $A = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ supplies an explicit **Non-Vacuity Witness**: the columns $v_1 = (1, 0)^{\mathrm{t}}$ and $v_2 = (1, 1)^{\mathrm{t}}$ satisfy $\|v_1\| = 1$, $\|v_2\| = \sqrt{2}$, and $|\det A| = 1 < \sqrt{2} = \|v_1\|\|v_2\|$, whereas for $I_2$ the inequality is an equality $|\det I_2| = 1 = \|e_1\|\|e_2\|$.

---
### Proof of Hadamard's Inequality
Consider two exhaustive cases according to the invertibility of $A$.

1. *Case 1: $A$ is not invertible.* By the [[Chapter 3 - Determinants|invertibility characterization of the determinant]], $\det A = 0$. Since $\|v_k\| \ge 0$ for every $k \in \{1, \dots, n\}$ by [[Chapter 1 - Inner Products and Norms|nonnegativity of the norm]],
   $$
   |\det A| = 0 \le \prod_{k=1}^n \|v_k\|.
   $$

2. *Case 2: $A$ is invertible.* Because $A$ is invertible, its columns $v_1, \dots, v_n$ are [[Chapter 4 - Invertibility and Isomorphisms|linearly independent]] in $\mathbb{F}^n$. By the [[Chapter 4 - Isometries, Unitary Operators, and Matrix Factorization|QR factorization]], there exist a unitary matrix $Q \in \mathbb{F}^{n,n}$ and an upper-triangular matrix $R \in \mathbb{F}^{n,n}$ whose diagonal entries satisfy $R_{k,k} > 0$ for every $k \in \{1, \dots, n\}$ such that $A = QR$. In particular, $v_k = Q R_{\cdot, k}$ for each $k \in \{1, \dots, n\}$.

   Because $Q$ is a unitary matrix, the operator on $\mathbb{F}^n$ represented by $Q$ in the standard orthonormal basis is [[Chapter 4 - Isometries, Unitary Operators, and Matrix Factorization|unitary]], so $|\det Q| = 1$ by the [[Chapter 3 - Determinants|determinant modulus property of unitary operators]], and $Q$ preserves norms, meaning $\|Q R_{\cdot, k}\| = \|R_{\cdot, k}\|$ for every $k \in \{1, \dots, n\}$. Because $R$ is upper-triangular, $R_{j,k} = 0$ for all $j > k$, and the [[Chapter 3 - Determinants|upper-triangular determinant formula]] gives $\det R = \prod_{k=1}^n R_{k,k} > 0$. Moreover, for each $k \in \{1, \dots, n\}$,
   $$
   R_{k,k} = \sqrt{R_{k,k}^2} \le \sqrt{\sum_{j=1}^k |R_{j,k}|^2} = \sqrt{\sum_{j=1}^n |R_{j,k}|^2} = \|R_{\cdot, k}\|, \tag{1}
   $$
   with equality in step 1 if and only if $R_{j,k} = 0$ for all $1 \le j < k$.

   Applying [[Chapter 3 - Determinants|multiplicativity of the determinant]] together with step 1 yields
   $$
   |\det A| = |\det Q| \, |\det R| = \prod_{k=1}^n R_{k,k} \le \prod_{k=1}^n \|R_{\cdot, k}\| = \prod_{k=1}^n \|Q R_{\cdot, k}\| = \prod_{k=1}^n \|v_k\|. \tag{2}
   $$

In both cases, $|\det A| \le \prod_{k=1}^n \|v_k\|$.

---
### Characterization of Equality
It is now shown that $|\det A| = \prod_{k=1}^n \|v_k\|$ holds if and only if either $A$ has a zero column or the columns $v_1, \dots, v_n$ are pairwise orthogonal (that is, $\langle v_j, v_k \rangle = 0$ for all $1 \le j < k \le n$).

1. *Sufficiency ($\Leftarrow$):*
   - Suppose $A$ has a zero column, say $v_m = 0$ for some $m \in \{1, \dots, n\}$. Then $\|v_m\| = 0$, so $\prod_{k=1}^n \|v_k\| = 0$. Furthermore, a list containing the zero vector is [[Chapter 1 - Span and Linear Independence|linearly dependent]], so $A$ is not invertible and $\det A = 0$ by the [[Chapter 3 - Determinants|invertibility criterion]]. Hence $|\det A| = 0 = \prod_{k=1}^n \|v_k\|$.
   - Suppose instead that $A$ has no zero column and $v_1, \dots, v_n$ are pairwise orthogonal. Then $\|v_k\| > 0$ for every $k \in \{1, \dots, n\}$ by [[Chapter 1 - Inner Products and Norms|positive-definiteness of the norm]], and the normalized vectors $u_k := v_k / \|v_k\|$ ($k \in \{1, \dots, n\}$) form an [[Chapter 2 - Orthonormal Bases|orthonormal list]] of length $n$ in $\mathbb{F}^n$. Let $U := \begin{pmatrix} u_1 & \cdots & u_n \end{pmatrix} \in \mathbb{F}^{n,n}$ and $D := \operatorname{diag}(\|v_1\|, \dots, \|v_n\|) \in \mathbb{F}^{n,n}$. Since the columns of $U$ are orthonormal, $U^* U = I_n$, so $U$ is [[Chapter 4 - Isometries, Unitary Operators, and Matrix Factorization|unitary]] and $|\det U| = 1$ by the [[Chapter 3 - Determinants|determinant modulus property of unitary operators]]. Because $A = UD$, [[Chapter 3 - Determinants|multiplicativity of the determinant and the determinant of a diagonal matrix]] give
     $$
     |\det A| = |\det U| \, |\det D| = 1 \cdot \prod_{k=1}^n \|v_k\| = \prod_{k=1}^n \|v_k\|.
     $$

2. *Necessity ($\Rightarrow$):*
   Suppose $|\det A| = \prod_{k=1}^n \|v_k\|$.
   - If $A$ is not invertible, then $\det A = 0$ by the [[Chapter 3 - Determinants|invertibility criterion]], so $\prod_{k=1}^n \|v_k\| = 0$. Because a finite product of scalars vanishes only if at least one factor vanishes, $\|v_m\| = 0$ for some $m \in \{1, \dots, n\}$. [[Chapter 1 - Inner Products and Norms|Positive-definiteness of the norm]] implies $v_m = 0$, so $A$ has a zero column.
   - If $A$ is invertible, let $A = QR$ be the QR factorization from Case 2 above, with $Q$ unitary and $R$ upper-triangular with $R_{k,k} > 0$ for all $k \in \{1, \dots, n\}$. Combining the hypothesis $|\det A| = \prod_{k=1}^n \|v_k\|$ with step 2 gives
     $$
     \prod_{k=1}^n R_{k,k} = \prod_{k=1}^n \|R_{\cdot, k}\|. \tag{3}
     $$
     Since $0 < R_{k,k} \le \|R_{\cdot, k}\|$ for every $k \in \{1, \dots, n\}$ by step 1, if $R_{m,m} < \|R_{\cdot, m}\|$ held for any $m \in \{1, \dots, n\}$, multiplying by the remaining strictly positive factors would force $\prod_{k=1}^n R_{k,k} < \prod_{k=1}^n \|R_{\cdot, k}\|$, contradicting step 3. Therefore $R_{k,k} = \|R_{\cdot, k}\|$ for every $k \in \{1, \dots, n\}$. By the equality condition in step 1, $R_{j,k} = 0$ for all $1 \le j < k \le n$. Since $R$ is upper-triangular, $R_{j,k} = 0$ for all $j \neq k$, so $R = \operatorname{diag}(R_{1,1}, \dots, R_{n,n})$ is diagonal. Consequently, $v_k = Q R_{\cdot, k} = R_{k,k} Q_{\cdot, k}$ for each $k \in \{1, \dots, n\}$. Because $Q$ is unitary, its columns $Q_{\cdot, 1}, \dots, Q_{\cdot, n}$ are [[Chapter 4 - Isometries, Unitary Operators, and Matrix Factorization|orthonormal]], so for all $1 \le j < k \le n$,
     $$
     \langle v_j, v_k \rangle = R_{j,j} \overline{R_{k,k}} \langle Q_{\cdot, j}, Q_{\cdot, k} \rangle = 0.
     $$
     Thus the columns of $A$ are pairwise orthogonal.

---
### Entrywise Bound Deduction
Suppose $c \ge 0$ is a real number such that $|A_{j,k}| \le c$ for all $j, k \in \{1, \dots, n\}$. Then for every $k \in \{1, \dots, n\}$,
$$
\|v_k\| = \left( \sum_{j=1}^n |A_{j,k}|^2 \right)^{1/2} \le \left( \sum_{j=1}^n c^2 \right)^{1/2} = \sqrt{n c^2} = c n^{1/2}. \tag{4}
$$
Combining Hadamard's inequality (step 2, or Case 1 when $A$ is not invertible) with step 4 gives
$$
|\det A| \le \prod_{k=1}^n \|v_k\| \le \prod_{k=1}^n \left( c n^{1/2} \right) = c^n n^{n/2}.
$$

$$
\textbf{Q.E.D.}
$$
