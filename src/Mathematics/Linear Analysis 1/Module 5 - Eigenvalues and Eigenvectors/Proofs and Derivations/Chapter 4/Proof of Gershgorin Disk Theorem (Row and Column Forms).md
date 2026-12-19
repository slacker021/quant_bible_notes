---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with $n := \dim V \ge 1$ and [[Proof of Uniqueness of Additive Identity and Inverses|additive identity]] $0_V \in V$, let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]] on $V$, and let $v_1, \dots, v_n$ be a basis of $V$ with [[Chapter 3 - Upper-Triangular Matrices|matrix]] $A := \mathcal{M}\big(T, (v_1, \dots, v_n)\big) \in \mathbb{F}^{n, n}$. Taking $V = \mathbb{C}^2$ with the standard basis $(e_1, e_2)$ and $A = \begin{pmatrix} 4 & 1 \\ 0 & 1 \end{pmatrix}$—where $\sigma(T) = \{4, 1\}$, $D_1^{\mathrm{row}}(A) = \{z \in \mathbb{C} : |z - 4| \le 1\}$ contains $4$, $D_2^{\mathrm{row}}(A) = \{1\}$ contains $1$, $D_1^{\mathrm{col}}(A) = \{4\}$ contains $4$, and $D_2^{\mathrm{col}}(A) = \{z \in \mathbb{C} : |z - 1| \le 1\}$ contains $1$—supplies an explicit non-degenerate witness satisfying both parts simultaneously.

---
### Part 1 (Row Form of the Gershgorin Disk Theorem)
Let $\lambda \in \sigma(T)$ be an arbitrary eigenvalue of $T$. (If $\sigma(T) = \emptyset$, which may occur when $\mathbb{F} = \mathbb{R}$, the statement holds vacuously.) By the [[Chapter 1 - Invariant Subspaces|Eigenvalue and Eigenvector of a Linear Operator]] definition, there exists a corresponding eigenvector $w \in V \setminus \{0_V\}$ satisfying $Tw = \lambda w$. Because $v_1, \dots, v_n$ is a basis of $V$, the [[Proof of the Unique Representation Criterion for a Basis|Unique Representation Criterion for a Basis]] yields unique scalars $c_1, \dots, c_n \in \mathbb{F}$ such that:
$$
\begin{gather}
w = c_1 v_1 + c_2 v_2 + \cdots + c_n v_n. \tag{1}
\end{gather}
$$
Because $w \neq 0_V$, at least one coefficient $c_k$ is nonzero; choosing an index $j \in \{1, \dots, n\}$ maximizing $|c_k|$ across the finite set $\{1, \dots, n\}$ ensures:
$$
\begin{gather}
|c_j| = \max\big\{|c_1|, |c_2|, \dots, |c_n|\big\} > 0. \tag{2}
\end{gather}
$$
Applying $T$ to step 1 and expanding each $T v_k = \sum_{r=1}^n A_{r, k} v_r$ via the [[Chapter 3 - Upper-Triangular Matrices|Matrix of a Linear Operator]] definition yields:
$$
\begin{gather}
\lambda w = Tw = \sum_{k=1}^n c_k T v_k = \sum_{k=1}^n c_k \left(\sum_{r=1}^n A_{r, k} v_r\right) = \sum_{r=1}^n \left(\sum_{k=1}^n A_{r, k} c_k\right) v_r. \tag{3}
\end{gather}
$$
On the other hand, scaling step 1 by $\lambda$ gives $\lambda w = \sum_{r=1}^n (\lambda c_r) v_r$. Comparing the unique coefficient of $v_j$ on both sides of step 3 via the [[Proof of the Unique Representation Criterion for a Basis|Unique Representation Criterion for a Basis]] yields:
$$
\begin{gather}
\lambda c_j = \sum_{k=1}^n A_{j, k} c_k = A_{j, j} c_j + \sum_{\substack{k=1 \\ k \neq j}}^n A_{j, k} c_k, \tag{4}
\end{gather}
$$
where the sum over $k \neq j$ is empty (equal to $0_{\mathbb{F}}$) when $n = 1$. Subtracting $A_{j, j} c_j$ from both sides of step 4 and dividing by $c_j \neq 0_{\mathbb{F}}$ (by step 2) gives:
$$
\begin{gather}
\lambda - A_{j, j} = \sum_{\substack{k=1 \\ k \neq j}}^n A_{j, k} \frac{c_k}{c_j}. \tag{5}
\end{gather}
$$
Taking moduli (or absolute values when $\mathbb{F} = \mathbb{R}$, embedded in $\mathbb{C}$) in step 5 and applying multiplicativity of modulus alongside repeated application of the triangle inequality (items 8 and 9 of the [[Proof of Algebraic and Modulus Identities for Complex Conjugation|Algebraic and Modulus Identities for Complex Conjugation]]) together with $\left|\frac{c_k}{c_j}\right| = \frac{|c_k|}{|c_j|} \le 1$ from step 2 produces:
$$
\begin{gather}
|\lambda - A_{j, j}| = \left|\sum_{\substack{k=1 \\ k \neq j}}^n A_{j, k} \frac{c_k}{c_j}\right| \le \sum_{\substack{k=1 \\ k \neq j}}^n |A_{j, k}| \frac{|c_k|}{|c_j|} \le \sum_{\substack{k=1 \\ k \neq j}}^n |A_{j, k}|. \tag{6}
\end{gather}
$$
Step 6 places $\lambda \in D_j^{\mathrm{row}}(A) \subseteq \bigcup_{r=1}^n D_r^{\mathrm{row}}(A)$, proving Part 1.

---
### Part 2 (Column Form of the Gershgorin Disk Theorem)
Let $\varphi_1, \dots, \varphi_n \in V'$ be the [[Proof that the Dual Basis Is a Basis of the Dual Space|dual basis]] of the dual space $V'$ corresponding to the basis $v_1, \dots, v_n$ of $V$, and let $T' \in \mathcal{L}(V')$ be the [[Proof of Algebraic Properties of Dual Maps|dual operator]] of $T$. By the fact that [[Proof that the Matrix of the Dual Map Is the Transpose|the matrix of the dual map is the transpose]] (applied with identical domain and codomain bases), the matrix of $T'$ with respect to $\varphi_1, \dots, \varphi_n$ is the transpose of $A$:
$$
\begin{gather}
B := \mathcal{M}\big(T', (\varphi_1, \dots, \varphi_n)\big) = A^{\mathrm{t}}, \qquad \text{so } B_{k, j} = A_{j, k} \text{ for all } j, k \in \{1, \dots, n\}. \tag{7}
\end{gather}
$$
By item 2 of [[Proof of Spectral Invariance of Operator Products and Dual Operators|Spectral Invariance of Operator Products and Dual Operators]], $\sigma(T) = \sigma(T')$. Therefore, every eigenvalue $\lambda \in \sigma(T)$ also satisfies $\lambda \in \sigma(T')$. Applying Part 1 (Row Form) to the operator $T' \in \mathcal{L}(V')$ with basis $\varphi_1, \dots, \varphi_n$ and matrix $B$ from step 7 yields an index $k \in \{1, \dots, n\}$ such that:
$$
\begin{gather}
|\lambda - A_{k, k}| = |\lambda - B_{k, k}| \le \sum_{\substack{j=1 \\ j \neq k}}^n |B_{k, j}| = \sum_{\substack{j=1 \\ j \neq k}}^n |A_{j, k}|. \tag{8}
\end{gather}
$$
Step 8 places $\lambda \in D_k^{\mathrm{col}}(A) \subseteq \bigcup_{r=1}^n D_r^{\mathrm{col}}(A)$, proving Part 2.
$$\textbf{Q.E.D.}$$