---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $n \ge 1$ be a positive integer, let $A, B \in \mathbb{F}^{n, n}$ be [[Chapter 3 - Upper-Triangular Matrices|upper-triangular]] [[Chapter 3 - Matrices|matrices]] with main diagonal entries $\alpha_1, \dots, \alpha_n \in \mathbb{F}$ and $\beta_1, \dots, \beta_n \in \mathbb{F}$, respectively, and let $c \in \mathbb{F}$. For Part 2, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with [[Chapter 2 - Bases|basis]] $v_1, \dots, v_n$ and let $T \in \mathcal{L}(V)$ be [[Chapter 4 - Invertibility and Isomorphisms|invertible]] such that $\mathcal{M}\big(T, (v_1, \dots, v_n)\big)$ is upper triangular with main diagonal entries $\lambda_1, \dots, \lambda_n \in \mathbb{F}$. Taking $V = \mathbb{F}^2$ with the standard basis $(e_1, e_2)$, $A = \begin{pmatrix} 2 & 1_{\mathbb{F}} \\ 0_{\mathbb{F}} & 3 \end{pmatrix}$, $B = \begin{pmatrix} 4 & -1_{\mathbb{F}} \\ 0_{\mathbb{F}} & 5 \end{pmatrix}$, $c = 2$, and $T(x_1, x_2) := (2x_1 + x_2, 3x_2)$—where $cA = \begin{pmatrix} 4 & 2 \\ 0_{\mathbb{F}} & 6 \end{pmatrix}$, $A + B = \begin{pmatrix} 6 & 0_{\mathbb{F}} \\ 0_{\mathbb{F}} & 8 \end{pmatrix}$, $AB = \begin{pmatrix} 8 & 3 \\ 0_{\mathbb{F}} & 15 \end{pmatrix}$, and $\mathcal{M}(T^{-1}) = \begin{pmatrix} 1/2 & -1/6 \\ 0_{\mathbb{F}} & 1/3 \end{pmatrix}$—supplies an explicit non-degenerate witness satisfying all claims simultaneously.

---
### Part 1 (Matrix Subalgebra Closure)
1. **Scalar Multiplication ($cA$):** By definition of [[Chapter 3 - Matrices|matrix scalar multiplication]], $(cA)_{j, k} = c A_{j, k}$ for all $j, k \in \{1, \dots, n\}$. Whenever $1 \le k < j \le n$, upper-triangularity of $A$ gives $A_{j, k} = 0_{\mathbb{F}}$, so $(cA)_{j, k} = c \cdot 0_{\mathbb{F}} = 0_{\mathbb{F}}$; hence $cA$ is upper triangular. For $j = k \in \{1, \dots, n\}$, $(cA)_{k, k} = c A_{k, k} = c \alpha_k$.
2. **Matrix Addition ($A + B$):** By definition of [[Chapter 3 - Matrices|matrix addition]], $(A + B)_{j, k} = A_{j, k} + B_{j, k}$ for all $j, k \in \{1, \dots, n\}$. Whenever $1 \le k < j \le n$, upper-triangularity of $A$ and $B$ gives $(A + B)_{j, k} = 0_{\mathbb{F}} + 0_{\mathbb{F}} = 0_{\mathbb{F}}$; hence $A + B$ is upper triangular. For $j = k \in \{1, \dots, n\}$, $(A + B)_{k, k} = A_{k, k} + B_{k, k} = \alpha_k + \beta_k$.
3. **Matrix Multiplication ($AB$):** By the [[Proof of Entry of a Matrix Product as Row-Times-Column|row-times-column entry formula]], for all $j, k \in \{1, \dots, n\}$:
$$
\begin{gather}
(AB)_{j, k} = \sum_{r=1}^n A_{j, r} B_{r, k}. \tag{1}
\end{gather}
   Because $A$ is upper triangular, $A_{j, r} = 0_{\mathbb{F}}$ for all $r < j$; because $B$ is upper triangular, $B_{r, k} = 0_{\mathbb{F}}$ for all $r > k$.
   - Suppose $1 \le k < j \le n$. For every summation index $r \in \{1, \dots, n\}$, either $r < j$ (forcing $A_{j, r} = 0_{\mathbb{F}}$) or $r \ge j > k$ (forcing $B_{r, k} = 0_{\mathbb{F}}$). Hence every term $A_{j, r} B_{r, k}$ in step 1 equals $0_{\mathbb{F}}$, giving $(AB)_{j, k} = 0_{\mathbb{F}}$. Therefore $AB$ is upper triangular.
   - Suppose $j = k \in \{1, \dots, n\}$. Every term in step 1 with $r < k$ vanishes because $A_{k, r} = 0_{\mathbb{F}}$, and every term with $r > k$ vanishes because $B_{r, k} = 0_{\mathbb{F}}$, leaving only the single index $r = k$:
$$
\begin{gather}
(AB)_{k, k} = A_{k, k} B_{k, k} = \alpha_k \beta_k. \tag{2}
\end{gather}

---
### Part 2 (Operator and Matrix Inverse Closure)
Set $M := \mathcal{M}\big(T, (v_1, \dots, v_n)\big) \in \mathbb{F}^{n, n}$. By the [[Proof of Determination of Eigenvalues from an Upper-Triangular Matrix|eigenvalue determination for upper-triangular matrices]], $\sigma(T) = \{\lambda_1, \dots, \lambda_n\}$. Because $T \in \mathcal{L}(V)$ is invertible, the [[Proof of Equivalent Conditions for Eigenvalues on Finite-Dimensional Spaces|equivalent conditions for eigenvalues]] imply $0_{\mathbb{F}} \notin \sigma(T)$, so:
$$
\begin{gather}
\lambda_k \neq 0_{\mathbb{F}} \qquad \text{for every } k \in \{1, \dots, n\}. \tag{3}
\end{gather}
Note that $T^{-1} \in \mathcal{L}(V)$ is [[Proof of Uniqueness and Algebraic Laws of Operator Inverses|linear]]. Prove by finite induction on $k \in \{1, \dots, n\}$ that $T^{-1} v_k \in \operatorname{span}(v_1, \dots, v_k)$ and that the $v_k$-coordinate of $T^{-1} v_k$ with respect to the basis $v_1, \dots, v_n$ equals $\lambda_k^{-1}$:

- *Base Case ($k = 1$):* Upper-triangularity of $M$ gives $T v_1 = \lambda_1 v_1$. Applying $T^{-1}$ to both sides and using linearity of $T^{-1}$ together with step 3 ($\lambda_1 \neq 0_{\mathbb{F}}$) yields:
$$
\begin{gather}
v_1 = T^{-1}(T v_1) = T^{-1}(\lambda_1 v_1) = \lambda_1 (T^{-1} v_1) \implies T^{-1} v_1 = \lambda_1^{-1} v_1 \in \operatorname{span}(v_1), \tag{4}
\end{gather}
  so the $v_1$-coordinate of $T^{-1} v_1$ is $\lambda_1^{-1}$.
- *Inductive Step:* Fix $k \in \{2, \dots, n\}$ and assume $T^{-1} v_j \in \operatorname{span}(v_1, \dots, v_j)$ for all $j \in \{1, \dots, k-1\}$. By [[Chapter 1 - Span and Linear Independence|monotonicity of span]], $T^{-1} v_j \in \operatorname{span}(v_1, \dots, v_{k-1})$ for every $j \in \{1, \dots, k-1\}$, and hence by [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|linearity of $T^{-1}$]]:
$$
\begin{gather}
T^{-1}\big(\operatorname{span}(v_1, \dots, v_{k-1})\big) \subseteq \operatorname{span}(v_1, \dots, v_{k-1}). \tag{5}
\end{gather}
  Because $M$ is upper triangular with $M_{k, k} = \lambda_k$, the column expansion of $T v_k$ reads $T v_k = w_k + \lambda_k v_k$, where $w_k := \sum_{r=1}^{k-1} M_{r, k} v_r \in \operatorname{span}(v_1, \dots, v_{k-1})$. Applying $T^{-1}$ to $T v_k = w_k + \lambda_k v_k$ yields:
$$
\begin{gather}
v_k = T^{-1}(T v_k) = T^{-1} w_k + \lambda_k (T^{-1} v_k). \tag{6}
\end{gather}
  By step 5, $T^{-1} w_k \in \operatorname{span}(v_1, \dots, v_{k-1})$, so there exist scalars $b_1, \dots, b_{k-1} \in \mathbb{F}$ such that $T^{-1} w_k = \sum_{r=1}^{k-1} b_r v_r$. Substituting this into step 6 and dividing by $\lambda_k \neq 0_{\mathbb{F}}$ (step 3) gives:
$$
\begin{gather}
T^{-1} v_k = -\lambda_k^{-1} (T^{-1} w_k) + \lambda_k^{-1} v_k = \sum_{r=1}^{k-1} (-\lambda_k^{-1} b_r) v_r + \lambda_k^{-1} v_k \in \operatorname{span}(v_1, \dots, v_k). \tag{7}
\end{gather}
  By [[Chapter 2 - Bases|unique representation]] in the basis $v_1, \dots, v_n$, step 7 places $T^{-1} v_k \in \operatorname{span}(v_1, \dots, v_k)$ with $v_k$-coordinate $\lambda_k^{-1}$, closing the induction.

By step 4, step 7, and the [[Proof of Equivalent Flag Conditions for Upper-Triangular Matrices|equivalent flag conditions for upper-triangular matrices]] applied to $T^{-1}$, the matrix $\mathcal{M}\big(T^{-1}, (v_1, \dots, v_n)\big)$ is upper triangular with main diagonal entries $\lambda_1^{-1}, \dots, \lambda_n^{-1}$. (By the [[Proof of Matrix of an Inverse Operator|matrix of an inverse operator]], this simultaneously proves that the inverse of any invertible upper-triangular matrix in $\mathbb{F}^{n, n}$ is upper triangular with reciprocal main diagonal entries.)
$$\textbf{Q.E.D.}$$