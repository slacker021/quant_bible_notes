---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], let $n \ge 1$ be a positive integer, let $\mathbb{F}^n$ be equipped with the [[Chapter 1 - Inner Products and Norms|Euclidean inner product]] $\langle \cdot, \cdot \rangle$, and let $A \in \mathbb{F}^{n,n}$ be an $n$-by-$n$ matrix whose columns $v_1, \dots, v_n \in \mathbb{F}^n$ are linearly independent.

Taking $n = 2$, $\mathbb{F} = \mathbb{R}$, and
$$
A = \begin{pmatrix} 0 & 1 \\ 1 & 1 \end{pmatrix}
$$
(whose columns $(0, 1)$ and $(1, 1)$ are linearly independent) yields the factorization
$$
A = Q R = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix} \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix},
$$
where $Q$ is unitary and $R$ is upper triangular with positive diagonal entries $1, 1 > 0$; this supplies an explicit **Non-Vacuity Witness**.

---
### Existence of the Factorization
Because $v_1, \dots, v_n$ is a linearly independent list in the inner product space $\mathbb{F}^n$, all preconditions of the [[Proof of the Gram-Schmidt Procedure|Gram-Schmidt procedure]] are satisfied. Applying the Gram–Schmidt procedure to $v_1, \dots, v_n$ produces an orthonormal list $e_1, \dots, e_n$ in $\mathbb{F}^n$ satisfying
$$
\begin{gather}
\operatorname{span}(v_1, \dots, v_k) = \operatorname{span}(e_1, \dots, e_k) \qquad \forall k \in \{1, \dots, n\}. \tag{1}
\end{gather}
$$
Because $e_1, \dots, e_n$ is an orthonormal list of length $n = \dim \mathbb{F}^n$, the fact that [[Proof of Full-Length Orthonormal Lists Are Orthonormal Bases|full-length orthonormal lists are orthonormal bases]] implies that $(e_1, \dots, e_n)$ is an orthonormal basis of $\mathbb{F}^n$.

Define $Q \in \mathbb{F}^{n,n}$ to be the matrix whose $j$-th column is $e_j$ for each $j \in \{1, \dots, n\}$. Because the columns of $Q$ form an orthonormal list in $\mathbb{F}^n$, $Q$ is a [[Chapter 4 - Isometries, Unitary Operators, and Matrix Factorization|unitary matrix]] by definition. Define $R \in \mathbb{F}^{n,n}$ by
$$
\begin{gather}
R_{j,k} := \langle v_k, e_j \rangle \qquad \forall j, k \in \{1, \dots, n\}. \tag{2}
\end{gather}
$$
1. **Upper-Triangularity of $R$:** Suppose $j, k \in \{1, \dots, n\}$ satisfy $j > k$. By step 1, $v_k \in \operatorname{span}(v_1, \dots, v_k) = \operatorname{span}(e_1, \dots, e_k)$, so there exist scalars $c_1, \dots, c_k \in \mathbb{F}$ such that $v_k = \sum_{i=1}^k c_i e_i$. Because $j > k$ and $e_1, \dots, e_n$ is orthonormal, $\langle e_i, e_j \rangle = 0$ for every $i \in \{1, \dots, k\}$. By linearity of the inner product in the first slot and step 2,
   $$
   R_{j,k} = \langle v_k, e_j \rangle = \sum_{i=1}^k c_i \langle e_i, e_j \rangle = 0.
   $$
   Hence $R$ is upper triangular.
2. **Positivity of the Diagonal of $R$:** Because $v_1, \dots, v_n$ is linearly independent in $\mathbb{F}^n$ and $e_1, \dots, e_n$ is its Gram–Schmidt orthonormal list, Part 1 of [[Proof of Uniqueness, Positivity, and Linear-Dependence Detection of Gram-Schmidt|uniqueness, positivity, and linear-dependence detection of Gram-Schmidt]] applies directly and gives
   $$
   R_{k,k} = \langle v_k, e_k \rangle > 0 \qquad \forall k \in \{1, \dots, n\}.
   $$
   Thus every diagonal entry of $R$ is a strictly positive real number.
3. **Verification of $A = QR$:** Fix $k \in \{1, \dots, n\}$. Because $(e_1, \dots, e_n)$ is an orthonormal basis of $\mathbb{F}^n$, [[Proof of Fourier Expansion, Parseval's Identity, and Inner-Product Coordinates|Fourier expansion]] yields
   $$
   v_k = \sum_{j=1}^n \langle v_k, e_j \rangle e_j = \sum_{j=1}^n R_{j,k} e_j.
   $$
   By the [[Chapter 3 - Matrices|column-linear-combination property of matrix multiplication]], $\sum_{j=1}^n R_{j,k} e_j$ is the $k$-th column of $QR$. Because $v_k$ is the $k$-th column of $A$ and this holds for every $k \in \{1, \dots, n\}$, $A = QR$.

---
### Uniqueness of the Factorization
Suppose $A = \widehat{Q} \widehat{R}$, where $\widehat{Q} \in \mathbb{F}^{n,n}$ is unitary and $\widehat{R} \in \mathbb{F}^{n,n}$ is upper triangular with strictly positive real diagonal entries $\widehat{R}_{k,k} > 0$ for all $k \in \{1, \dots, n\}$. Let $q_1, \dots, q_n \in \mathbb{F}^n$ denote the columns of $\widehat{Q}$. Because $\widehat{Q}$ is unitary, $q_1, \dots, q_n$ is an orthonormal list in $\mathbb{F}^n$.

For each $k \in \{1, \dots, n\}$, equating the $k$-th columns of $A$ and $\widehat{Q} \widehat{R}$ and using $\widehat{R}_{j,k} = 0$ for $j > k$ yields
$$
\begin{gather}
v_k = \sum_{j=1}^n \widehat{R}_{j,k} q_j = \sum_{j=1}^k \widehat{R}_{j,k} q_j. \tag{3}
\end{gather}
$$
Fix $k \in \{1, \dots, n\}$. Step 3 shows that $v_1, \dots, v_k \in \operatorname{span}(q_1, \dots, q_k)$, so $\operatorname{span}(v_1, \dots, v_k) \subseteq \operatorname{span}(q_1, \dots, q_k)$. Because $v_1, \dots, v_k$ is a sublist of the linearly independent list $v_1, \dots, v_n$, it is linearly independent, so $\dim \operatorname{span}(v_1, \dots, v_k) = k$. Because $q_1, \dots, q_k$ is an orthonormal list, [[Proof of Linear Independence of Orthonormal Lists|orthonormal lists are linearly independent]], so $q_1, \dots, q_k$ is linearly independent and $\dim \operatorname{span}(q_1, \dots, q_k) = k$. Since a [[Chapter 2 - Dimension|$k$-dimensional subspace of a $k$-dimensional space equals the entire space]],
$$
\begin{gather}
\operatorname{span}(v_1, \dots, v_k) = \operatorname{span}(q_1, \dots, q_k) \qquad \forall k \in \{1, \dots, n\}. \tag{4}
\end{gather}
$$
Taking the inner product of step 3 with $q_k$ and using the orthonormality relation $\langle q_j, q_k \rangle = \delta_{jk}$ gives
$$
\begin{gather}
\langle v_k, q_k \rangle = \sum_{j=1}^k \widehat{R}_{j,k} \langle q_j, q_k \rangle = \widehat{R}_{k,k} > 0 \qquad \forall k \in \{1, \dots, n\}. \tag{5}
\end{gather}
$$
Because $v_1, \dots, v_n$ is linearly independent in $\mathbb{F}^n$, $q_1, \dots, q_n$ is an orthonormal list in $\mathbb{F}^n$, and steps 4 and 5 hold for every $k \in \{1, \dots, n\}$, all preconditions of Part 2 of [[Proof of Uniqueness, Positivity, and Linear-Dependence Detection of Gram-Schmidt|uniqueness, positivity, and linear-dependence detection of Gram-Schmidt]] are satisfied. Consequently, $q_k = e_k$ for every $k \in \{1, \dots, n\}$, which means $\widehat{Q} = Q$.

Finally, because $Q$ is unitary, the [[Proof of Equivalent Characterizations of Unitary Matrices|equivalent characterizations of unitary matrices]] give $Q^* Q = I$. Multiplying $Q \widehat{R} = A = QR$ on the left by $Q^*$ yields
$$
\widehat{R} = Q^* Q \widehat{R} = Q^* Q R = R.
$$
Thus $Q$ and $R$ are unique.
$$\textbf{Q.E.D.}$$
