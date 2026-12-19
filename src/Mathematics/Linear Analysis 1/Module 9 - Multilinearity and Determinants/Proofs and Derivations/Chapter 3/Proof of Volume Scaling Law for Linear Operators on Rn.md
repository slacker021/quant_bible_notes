---
dg-publish: true
---
Let $n \ge 1$ be a positive integer, let $\mathbb{R}^n$ be equipped with the [[Chapter 1 - Inner Products and Norms|standard Euclidean inner product]] $\langle \cdot, \cdot \rangle$ and induced norm $\|\cdot\|$, let $T \in \mathcal{L}(\mathbb{R}^n)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]] on $\mathbb{R}^n$, and let $\Omega \subseteq \mathbb{R}^n$ be a subset with well-defined $n$-dimensional volume $\operatorname{volume}(\Omega) \in [0, \infty]$ (under the standard measure-theoretic convention $0 \cdot \infty = 0$).

Taking $n = 2$, $T_0 \in \mathcal{L}(\mathbb{R}^2)$ defined by $T_0(x_1, x_2) := (2x_1, 3x_2)$, and $\Omega_0 := (0, 1) \times (0, 1)$ supplies an explicit **Non-Vacuity Witness**: $\operatorname{volume}(\Omega_0) = 1$, $T_0(\Omega_0) = (0, 2) \times (0, 3)$ has $\operatorname{volume} T_0(\Omega_0) = 6$, and $|\det T_0| = |2 \cdot 3| = 6 = |\det T_0|\,(\operatorname{volume} \Omega_0)$.

---
### Case 1: $T$ Is Not Invertible
Suppose that $T$ is not invertible. Then [[Chapter 4 - Invertibility and Isomorphisms|$\operatorname{null} T \neq \{0\}$]], so there exists a nonzero vector $v \in \mathbb{R}^n$ with $Tv = 0$, whence $T^* T v = 0$. Consequently, $0$ is an eigenvalue of $T^* T$, so at least one [[Chapter 5 - Singular Value Decomposition|singular value]] of $T$ equals $0$: $s_1 \cdots s_n = 0$. By the [[Proof of Singular-Value Product Formula for Determinant Modulus|singular-value product formula for determinant modulus]],
$$
|\det T| = s_1 \cdots s_n = 0. \tag{1}
$$
Meanwhile, $\operatorname{range} T$ is a proper subspace of $\mathbb{R}^n$ of [[Chapter 3 - Dimension|dimension]] $r := \dim(\operatorname{range} T) \le n - 1$. Choosing an [[Chapter 2 - Orthonormal Bases|orthonormal basis]] $(f_1, \dots, f_n)$ of $\mathbb{R}^n$ whose first $r$ vectors span $\operatorname{range} T$, every point of $T(\Omega) \subseteq \operatorname{range} T$ has $f_n$-coordinate equal to $0$. Because any subset of an $(n - 1)$-dimensional hyperplane in $\mathbb{R}^n$ is covered by countably many $(f_1, \dots, f_n)$-aligned orthogonal boxes of arbitrarily small total volume, $\operatorname{volume} T(\Omega) = 0$. Combining this with step 1 (and $0 \cdot \infty = 0$ if $\operatorname{volume}(\Omega) = \infty$) yields
$$
\operatorname{volume} T(\Omega) = 0 = |\det T|\,(\operatorname{volume} \Omega).
$$

---
### Case 2: $T$ Is Invertible
Suppose now that $T$ is invertible. By the [[Chapter 5 - Singular Value Decomposition|singular value decomposition]] and its [[Chapter 6 - Consequences of Singular Value Decomposition|consequences]], $T$ has positive singular values $s_1 \ge \dots \ge s_n > 0$ and a singular value decomposition
$$
Tv = \sum_{j=1}^n s_j \langle v, e_j \rangle f_j \qquad \text{for all } v \in \mathbb{R}^n,
$$
where $(e_1, \dots, e_n)$ and $(f_1, \dots, f_n)$ are orthonormal bases of $\mathbb{R}^n$.

By the [[Chapter 6 - Consequences of Singular Value Decomposition|Theorem on Image of Parallelepipeds and SVD-Aligned Boxes under Invertible Operators]], for every $u \in \mathbb{R}^n$ and every list of positive numbers $r_1, \dots, r_n > 0$,
$$
T\bigl(u + \Pi(r_1 e_1, \dots, r_n e_n)\bigr) = Tu + \Pi(r_1 s_1 f_1, \dots, r_n s_n f_n). \tag{2}
$$
Because $n$-dimensional volume on $\mathbb{R}^n$ is invariant under translation and orthogonal change of orthonormal basis, any $(e_1, \dots, e_n)$-aligned orthogonal box $B := u + \Pi(r_1 e_1, \dots, r_n e_n)$ has $\operatorname{volume}(B) = r_1 \cdots r_n$, and by step 2 its image $T(B)$ is an $(f_1, \dots, f_n)$-aligned orthogonal box with edge lengths $r_1 s_1, \dots, r_n s_n$, so
$$
\operatorname{volume} T(B) = (r_1 s_1) \cdots (r_n s_n) = (s_1 \cdots s_n)\operatorname{volume}(B). \tag{3}
$$

For any countable covering $\Omega \subseteq \bigcup_{k=1}^\infty B_k$ by $(e_1, \dots, e_n)$-aligned orthogonal boxes, $T(\Omega) \subseteq \bigcup_{k=1}^\infty T(B_k)$ is a countable covering by $(f_1, \dots, f_n)$-aligned orthogonal boxes satisfying
$$
\sum_{k=1}^\infty \operatorname{volume} T(B_k) = (s_1 \cdots s_n) \sum_{k=1}^\infty \operatorname{volume}(B_k)
$$
by step 3. Taking the infimum over all such coverings of $\Omega$ gives $\operatorname{volume} T(\Omega) \le (s_1 \cdots s_n)\operatorname{volume}(\Omega)$. Conversely, because $T$ is invertible, any countable covering $T(\Omega) \subseteq \bigcup_{k=1}^\infty \widetilde{B}_k$ by $(f_1, \dots, f_n)$-aligned orthogonal boxes pulls back under $T^{-1}$ to a covering $\Omega \subseteq \bigcup_{k=1}^\infty T^{-1}(\widetilde{B}_k)$ by $(e_1, \dots, e_n)$-aligned orthogonal boxes; applying step 3 to $B_k := T^{-1}(\widetilde{B}_k)$ gives $\operatorname{volume}(B_k) = (s_1 \cdots s_n)^{-1}\operatorname{volume}(\widetilde{B}_k)$, so taking the infimum yields $\operatorname{volume}(\Omega) \le (s_1 \cdots s_n)^{-1}\operatorname{volume} T(\Omega)$. Combining both inequalities establishes
$$
\operatorname{volume} T(\Omega) = (s_1 \cdots s_n)(\operatorname{volume} \Omega). \tag{4}
$$
Finally, the [[Proof of Singular-Value Product Formula for Determinant Modulus|singular-value product formula for determinant modulus]] states that $|\det T| = s_1 \cdots s_n$. Substituting this identity into step 4 yields
$$
\operatorname{volume} T(\Omega) = |\det T|\,(\operatorname{volume} \Omega).
$$

$$
\textbf{Q.E.D.}
$$