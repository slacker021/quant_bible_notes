---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field, let $V$ be a nonzero finite-dimensional inner product space over $\mathbb{F}$ with [[Chapter 1 - Inner Products and Norms|inner product]] $\langle \cdot, \cdot \rangle$, and let $T \in \mathcal{L}(V)$ admit an orthonormal basis $(e_1, \dots, e_n)$ of $V$ ($n := \dim V \ge 1$) consisting of eigenvectors of $T$ with corresponding eigenvalues $\lambda_1, \dots, \lambda_n \in \mathbb{F}$, so $T e_j = \lambda_j e_j$ for all $j \in \{1, \dots, n\}$. Taking $V = \mathbb{R}^2$ with the Euclidean inner product, $e_1 = (1, 0)$, $e_2 = (0, 1)$, and $T(x_1, x_2) := (2x_1, 0)$ (with $\lambda_1 = 2 \ne 0$, $\lambda_2 = 0$, $\operatorname{null} T = \operatorname{span}(e_2)$, $\operatorname{range} T = (\operatorname{null} T)^\perp = \operatorname{span}(e_1)$, $T^\dagger e_1 = \frac{1}{2} e_1$, and $T^\dagger e_2 = (0, 0)$) supplies an explicit **Non-Vacuity Witness** satisfying all hypotheses simultaneously.

---
### Spectral Decomposition of $\operatorname{null} T$, $(\operatorname{null} T)^\perp$, $\operatorname{range} T$, and $(\operatorname{range} T)^\perp$
Partition the index set $\{1, \dots, n\}$ into $I_0 := \{j \in \{1, \dots, n\} : \lambda_j = 0\}$ and $I_1 := \{j \in \{1, \dots, n\} : \lambda_j \ne 0\}$.

For any $v \in V$, expand $v = \sum_{j=1}^n c_j e_j$ with $c_j := \langle v, e_j \rangle \in \mathbb{F}$. Applying $T$ gives:
$$
Tv = \sum_{j=1}^n c_j \lambda_j e_j = \sum_{j \in I_1} c_j \lambda_j e_j.
$$
Because $(e_1, \dots, e_n)$ is linearly independent and $\lambda_j \ne 0$ for all $j \in I_1$, $Tv = 0_V$ if and only if $c_j = 0$ for every $j \in I_1$. Hence:
$$
\begin{gather}
\operatorname{null} T = \operatorname{span}\{e_j : j \in I_0\}. \tag{1}
\end{gather}
$$
For any $u = \sum_{j=1}^n d_j e_j \in V$, orthonormality of $(e_1, \dots, e_n)$ gives $\langle u, e_j \rangle = d_j$ for every $j \in \{1, \dots, n\}$. By step 1, $u \in (\operatorname{null} T)^\perp$ if and only if $d_j = 0$ for all $j \in I_0$, which yields:
$$
\begin{gather}
(\operatorname{null} T)^\perp = \operatorname{span}\{e_j : j \in I_1\}. \tag{2}
\end{gather}
$$
Next, for every $v = \sum_{j=1}^n c_j e_j \in V$, $Tv = \sum_{j \in I_1} c_j \lambda_j e_j \in \operatorname{span}\{e_j : j \in I_1\}$, so $\operatorname{range} T \subseteq \operatorname{span}\{e_j : j \in I_1\}$. Conversely, for every $j \in I_1$, $\lambda_j \ne 0$, so $e_j = T\left(\frac{1}{\lambda_j} e_j\right) \in \operatorname{range} T$. Therefore:
$$
\begin{gather}
\operatorname{range} T = \operatorname{span}\{e_j : j \in I_1\}. \tag{3}
\end{gather}
$$
By the same orthogonality characterization applied to step 3, $w = \sum_{j=1}^n b_j e_j \in (\operatorname{range} T)^\perp$ if and only if $b_j = 0$ for all $j \in I_1$, whence:
$$
\begin{gather}
(\operatorname{range} T)^\perp = \operatorname{span}\{e_j : j \in I_0\}. \tag{4}
\end{gather}
$$

---
### Evaluation of $T^\dagger e_k$
Because $\operatorname{null} T$ and $\operatorname{range} T$ are subspaces of the finite-dimensional inner product space $V$, both are finite-dimensional, so [[Proof of Direct-Sum Decomposition of a Subspace and Its Orthogonal Complement|the direct-sum decomposition of a subspace and its orthogonal complement]] yields $V = (\operatorname{null} T)^\perp \oplus \operatorname{null} T$ and $V = \operatorname{range} T \oplus (\operatorname{range} T)^\perp$, the restriction $T|_{(\operatorname{null} T)^\perp} : (\operatorname{null} T)^\perp \to \operatorname{range} T$ is an invertible linear map, and the [[Chapter 3 - Orthogonal Complements and Minimization Problems|orthogonal projection]] $P_{\operatorname{range} T} \in \mathcal{L}(V)$ onto $\operatorname{range} T$ is well-defined. By definition, the Moore–Penrose pseudoinverse $T^\dagger \in \mathcal{L}(V)$ is given by:
$$
T^\dagger := \left(T|_{(\operatorname{null} T)^\perp}\right)^{-1} P_{\operatorname{range} T}.
$$

Fix $k \in \{1, \dots, n\}$.
1. **Case 1 ($\lambda_k \ne 0$, so $k \in I_1$):** By step 3, $e_k \in \operatorname{range} T$, so $P_{\operatorname{range} T} e_k = e_k$. By step 2, $\frac{1}{\lambda_k} e_k \in (\operatorname{null} T)^\perp$, and:
   $$
   \left(T|_{(\operatorname{null} T)^\perp}\right)\left(\frac{1}{\lambda_k} e_k\right) = T\left(\frac{1}{\lambda_k} e_k\right) = \frac{1}{\lambda_k}(\lambda_k e_k) = e_k.
   $$
   Applying $\left(T|_{(\operatorname{null} T)^\perp}\right)^{-1}$ yields:
   $$
   T^\dagger e_k = \left(T|_{(\operatorname{null} T)^\perp}\right)^{-1}(P_{\operatorname{range} T} e_k) = \left(T|_{(\operatorname{null} T)^\perp}\right)^{-1}(e_k) = \frac{1}{\lambda_k} e_k.
   $$
2. **Case 2 ($\lambda_k = 0$, so $k \in I_0$):** By step 4, $e_k \in (\operatorname{range} T)^\perp = \operatorname{null} P_{\operatorname{range} T}$, so $P_{\operatorname{range} T} e_k = 0_V$. By linearity of $\left(T|_{(\operatorname{null} T)^\perp}\right)^{-1}$:
   $$
   T^\dagger e_k = \left(T|_{(\operatorname{null} T)^\perp}\right)^{-1}(0_V) = 0_V.
   $$

Combining both cases establishes the desired formula for every $k \in \{1, \dots, n\}$.
$$\textbf{Q.E.D.}$$