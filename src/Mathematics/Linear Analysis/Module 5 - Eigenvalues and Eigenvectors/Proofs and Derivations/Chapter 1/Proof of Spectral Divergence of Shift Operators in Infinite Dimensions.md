---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, and let $\mathbb{F}^\infty$ denote the [[Chapter 2 - Axiomatic Vector Spaces and Elementary Properties|vector space]] of all infinite sequences $(z_1, z_2, \dots)$ in $\mathbb{F}$ under entrywise addition and scalar multiplication, which is [[Proof of Infinite-Dimensionality of Sequence and Continuous Function Spaces|infinite-dimensional]] and has additive identity $0_{\mathbb{F}^\infty} = (0_{\mathbb{F}}, 0_{\mathbb{F}}, \dots)$. Define $R, L : \mathbb{F}^\infty \to \mathbb{F}^\infty$ by $R(z_1, z_2, \dots) := (0_{\mathbb{F}}, z_1, z_2, \dots)$ and $L(z_1, z_2, \dots) := (z_2, z_3, \dots)$. By entrywise field operations, $R$ and $L$ are [[Chapter 1 - Vector Space of Linear Maps|linear operators]] in $\mathcal{L}(\mathbb{F}^\infty)$. Taking $z := (1_{\mathbb{F}}, 1_{\mathbb{F}}, 1_{\mathbb{F}}, \dots) \in \mathbb{F}^\infty \setminus \{0_{\mathbb{F}^\infty}\}$—where $Rz = (0_{\mathbb{F}}, 1_{\mathbb{F}}, 1_{\mathbb{F}}, \dots)$ and $Lz = 1_{\mathbb{F}} z$—supplies an explicit non-degenerate witness satisfying the hypotheses of both parts simultaneously.

---
### Part 1 (Forward Shift $R$: Injective, Not Surjective, $\sigma(R) = \emptyset$)
1. **Injectivity of $R$:** Let $z = (z_1, z_2, \dots) \in \operatorname{null} R$, so $(0_{\mathbb{F}}, z_1, z_2, \dots) = R(z) = 0_{\mathbb{F}^\infty} = (0_{\mathbb{F}}, 0_{\mathbb{F}}, \dots)$. By sequence equality, $z_k = 0_{\mathbb{F}}$ for every $k \ge 1$, whence $z = 0_{\mathbb{F}^\infty}$. Thus $\operatorname{null} R = \{0_{\mathbb{F}^\infty}\}$, so $R$ is injective by the [[Proof of Null-Space Criterion for Injectivity|null-space criterion for injectivity]].
2. **Non-Surjectivity of $R$:** For every $z \in \mathbb{F}^\infty$, the first coordinate of $Rz$ equals $0_{\mathbb{F}}$. Because $e_1 := (1_{\mathbb{F}}, 0_{\mathbb{F}}, 0_{\mathbb{F}}, \dots) \in \mathbb{F}^\infty$ has first coordinate $1_{\mathbb{F}} \neq 0_{\mathbb{F}}$, there exists no $z \in \mathbb{F}^\infty$ with $Rz = e_1$. Hence $e_1 \notin \operatorname{range} R$, so $R$ is not surjective.
3. **Empty Eigenvalue Set $\sigma(R) = \emptyset$:** Suppose for the sake of contradiction that $\lambda \in \mathbb{F}$ is an eigenvalue of $R$, with corresponding eigenvector $z = (z_1, z_2, \dots) \in \mathbb{F}^\infty \setminus \{0_{\mathbb{F}^\infty}\}$ satisfying $Rz = \lambda z$. Equating coordinates in $(0_{\mathbb{F}}, z_1, z_2, \dots) = (\lambda z_1, \lambda z_2, \lambda z_3, \dots)$ yields:
$$
\begin{gather}
0_{\mathbb{F}} = \lambda z_1, \qquad z_k = \lambda z_{k+1} \quad \text{for every integer } k \ge 1. \tag{1}
\end{gather}
   - *Subcase $\lambda = 0_{\mathbb{F}}$:* The second equation in step 1 forces $z_k = 0_{\mathbb{F}} \cdot z_{k+1} = 0_{\mathbb{F}}$ for every $k \ge 1$, giving $z = 0_{\mathbb{F}^\infty}$, contradicting $z \neq 0_{\mathbb{F}^\infty}$.
   - *Subcase $\lambda \neq 0_{\mathbb{F}}$:* The first equation in step 1 forces $z_1 = 0_{\mathbb{F}}$ (because $\mathbb{F}$ has no zero divisors). Proceeding by induction on $k \ge 1$, if $z_k = 0_{\mathbb{F}}$, then $0_{\mathbb{F}} = z_k = \lambda z_{k+1}$ together with $\lambda \neq 0_{\mathbb{F}}$ forces $z_{k+1} = 0_{\mathbb{F}}$. Hence $z_k = 0_{\mathbb{F}}$ for all $k \ge 1$, again giving $z = 0_{\mathbb{F}^\infty}$, contradicting $z \neq 0_{\mathbb{F}^\infty}$.

   Both subcases lead to contradiction; therefore $\sigma(R) = \emptyset$.

---
### Part 2 (Backward Shift $L$: Surjective, Not Injective, $\sigma(L) = \mathbb{F}$)
1. **Surjectivity of $L$:** Let $w = (w_1, w_2, \dots) \in \mathbb{F}^\infty$ be arbitrary. Define $z := (0_{\mathbb{F}}, w_1, w_2, \dots) \in \mathbb{F}^\infty$. Then $Lz = (w_1, w_2, \dots) = w$, proving $\operatorname{range} L = \mathbb{F}^\infty$, so $L$ is surjective.
2. **Non-Injectivity of $L$:** For $e_1 = (1_{\mathbb{F}}, 0_{\mathbb{F}}, 0_{\mathbb{F}}, \dots) \in \mathbb{F}^\infty$, $e_1 \neq 0_{\mathbb{F}^\infty}$ yet $L e_1 = (0_{\mathbb{F}}, 0_{\mathbb{F}}, \dots) = 0_{\mathbb{F}^\infty}$. Hence $\operatorname{null} L \neq \{0_{\mathbb{F}^\infty}\}$, so $L$ is not injective by the [[Proof of Null-Space Criterion for Injectivity|null-space criterion for injectivity]].
3. **Complete Classification of Eigenvalues and Eigenvectors of $L$:** Let $\lambda \in \mathbb{F}$ and $z = (z_1, z_2, z_3, \dots) \in \mathbb{F}^\infty$ be arbitrary. The equation $Lz = \lambda z$ reads $(z_2, z_3, z_4, \dots) = (\lambda z_1, \lambda z_2, \lambda z_3, \dots)$, which holds if and only if:
$$
\begin{gather}
z_{k+1} = \lambda z_k \qquad \text{for every integer } k \ge 1. \tag{2}
\end{gather}
   By induction on $k \ge 1$ (with $\lambda^0 := 1_{\mathbb{F}}$), step 2 holds if and only if $z_k = \lambda^{k-1} z_1$ for every $k \ge 1$—that is, setting $c := z_1 \in \mathbb{F}$:
$$
\begin{gather}
z = c(1_{\mathbb{F}}, \lambda, \lambda^2, \lambda^3, \dots). \tag{3}
\end{gather}
   Because the first coordinate of $(1_{\mathbb{F}}, \lambda, \lambda^2, \dots)$ equals $1_{\mathbb{F}} \neq 0_{\mathbb{F}}$, the vector $z$ in step 3 is nonzero if and only if $c \neq 0_{\mathbb{F}}$. In particular, taking $c = 1_{\mathbb{F}}$ exhibits an explicit eigenvector $(1_{\mathbb{F}}, \lambda, \lambda^2, \dots)$ for every $\lambda \in \mathbb{F}$, proving $\sigma(L) = \mathbb{F}$, and step 3 shows that the eigenvectors of $L$ corresponding to $\lambda$ are precisely the vectors $\{c(1_{\mathbb{F}}, \lambda, \lambda^2, \lambda^3, \dots) : c \in \mathbb{F} \setminus \{0_{\mathbb{F}}\}\}$.
$$\textbf{Q.E.D.}$$