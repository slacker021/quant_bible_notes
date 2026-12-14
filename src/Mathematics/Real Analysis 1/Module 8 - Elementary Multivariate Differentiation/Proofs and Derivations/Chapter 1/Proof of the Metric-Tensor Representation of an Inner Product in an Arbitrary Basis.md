---
dg-publish: true
---
Let $V$ be an $m$-dimensional real inner product space ($m \in \mathbb{N}$) equipped with an [[Chapter 1 - Inner Products and Norms|inner product]] $\langle \cdot, \cdot \rangle : V \times V \to \mathbb{R}$ and [[Proof of Elementary Properties of the Induced Norm|induced norm]] $\|w\| := \sqrt{\langle w, w \rangle}$, and let $\{e_1, \dots, e_m\}$ be an ordered basis of $V$. Define the metric-tensor components $g_{ij} := \langle e_i, e_j \rangle \in \mathbb{R}$ for $i, j \in \{1, \dots, m\}$ and the $m$-by-$m$ matrix $G := (g_{ij}) \in \mathbb{R}^{m, m}$. Part 2 is proved first because positive definiteness in Part 1 evaluates its bilinear expansion on the diagonal.

---
# Proposition 1
Let $x, y \in V$ be arbitrary. By the [[Proof of the Unique Representation Criterion for a Basis|unique representation criterion for a basis]], $x$ and $y$ admit unique expansions $x = \sum_{i=1}^m x^i e_i = x^i e_i$ and $y = \sum_{j=1}^m y^j e_j = y^j e_j$ with real coordinates $(x^1, \dots, x^m), (y^1, \dots, y^m) \in \mathbb{R}^m$.

Because the scalar field is $\mathbb{R}$, every scalar equals its own conjugate ($\overline{\lambda} = \lambda$). By Part 1 of the [[Proof of Elementary Algebraic Properties of an Inner Product|elementary algebraic properties of an inner product]], for each fixed $w \in V$ the map $u \mapsto \langle u, w \rangle$ belongs to $\mathcal{L}(V, \mathbb{R})$, and by [[Chapter 1 - Inner Products and Norms|symmetry of the real inner product]], $\langle u, v \rangle = \langle v, u \rangle$ for all $u, v \in V$ (equivalently, $\langle \cdot, \cdot \rangle$ is a [[Chapter 1 - Bilinear Forms and Quadratic Forms|real bilinear form]] in $V^{(2)}$). Applying [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of linear combinations by linear maps]] (Proposition 3) first to the first slot and then—via symmetry—to the second slot yields:
$$
\begin{align}
\langle x, y \rangle &= \left\langle \sum_{i=1}^m x^i e_i, \, y \right\rangle = \sum_{i=1}^m x^i \langle e_i, y \rangle = \sum_{i=1}^m x^i \langle y, e_i \rangle \nonumber \\[2mm]
&= \sum_{i=1}^m x^i \left\langle \sum_{j=1}^m y^j e_j, \, e_i \right\rangle = \sum_{i=1}^m \sum_{j=1}^m x^i y^j \langle e_j, e_i \rangle = \sum_{i=1}^m \sum_{j=1}^m g_{ij} x^i y^j = g_{ij} x^i y^j, \tag{1}
\end{align}
$$
where the final step uses $\langle e_j, e_i \rangle = \langle e_i, e_j \rangle = g_{ij}$ by symmetry of $\langle \cdot, \cdot \rangle$. (In the notation of [[Chapter 1 - Bilinear Forms and Quadratic Forms|bilinear forms]] and the [[Proof of Matrix Isomorphism and Dimension of Bilinear Forms|matrix isomorphism of bilinear forms]], $G = \mathcal{M}\bigl(\langle \cdot, \cdot \rangle, (e_1, \dots, e_m)\bigr)$ is the matrix of the bilinear form $\langle \cdot, \cdot \rangle$ with respect to $\{e_1, \dots, e_m\}$.)

---
# Proposition 2
1. **Symmetry:** For all $i, j \in \{1, \dots, m\}$, [[Chapter 1 - Inner Products and Norms|real symmetry]] of $\langle \cdot, \cdot \rangle$ gives:
   $$
   \begin{gather}
   g_{ij} = \langle e_i, e_j \rangle = \langle e_j, e_i \rangle = g_{ji}. \tag{2}
   \end{gather}
   $$
   Step 2 confirms that $G = G^{\mathrm{t}}$ is symmetric.
2. **Positive Definiteness:** Let $(x^1, \dots, x^m) \in \mathbb{R}^m \setminus \{0\}$ be an arbitrary nonzero coordinate tuple, and define $x := \sum_{i=1}^m x^i e_i \in V$. Because $\{e_1, \dots, e_m\}$ is a basis of $V$, the [[Proof of the Unique Representation Criterion for a Basis|unique representation criterion for a basis]] guarantees that the zero vector $0_V$ has the unique representation $0_V = \sum_{i=1}^m 0 \cdot e_i$; since $(x^1, \dots, x^m) \neq (0, \dots, 0)$, it follows that $x \neq 0_V$. Setting $y = x$ in step 1 and applying [[Chapter 1 - Inner Products and Norms|positivity and definiteness of the inner product]] yields:
   $$
   \begin{gather}
   g_{ij} x^i x^j = \langle x, x \rangle > 0. \tag{3}
   \end{gather}
   $$
   Step 3 proves that $G$ is positive definite.

---
# Proposition 3
By the [[Chapter 2 - Orthonormal Bases|Orthonormal List and Orthonormal Basis definitions]], the ordered basis $\{e_1, \dots, e_m\}$ is orthonormal if and only if $\langle e_i, e_j \rangle = \delta_{ij}$ for all $i, j \in \{1, \dots, m\}$, which by $g_{ij} := \langle e_i, e_j \rangle$ is equivalent to $g_{ij} = \delta_{ij}$ for all $i, j \in \{1, \dots, m\}$—that is, $G = I_m$.

When $g_{ij} = \delta_{ij}$, substituting into step 1 eliminates every off-diagonal term ($i \neq j$, where $\delta_{ij} = 0$) and retains every diagonal term ($\delta_{ii} = 1$), yielding for all $x = x^i e_i$ and $y = y^j e_j$ in $V$:
$$
\begin{gather}
\langle x, y \rangle = \delta_{ij} x^i y^j = \sum_{i=1}^m \sum_{j=1}^m \delta_{ij} x^i y^j = \sum_{i=1}^m x^i y^i. \tag{4}
\end{gather}
$$
Setting $y = x$ in step 4 and applying the [[Chapter 1 - Inner Products and Norms|Induced Norm on an Inner Product Space]] definition (consistent with [[Proof of Fourier Expansion, Parseval's Identity, and Inner-Product Coordinates|Fourier expansion and Parseval's identity]]) produces:
$$
\begin{gather}
\|x\| = \sqrt{\langle x, x \rangle} = \sqrt{\delta_{ij} x^i x^j} = \sqrt{\sum_{i=1}^m (x^i)^2}. \tag{5}
\end{gather}
$$
Steps 4 and 5 complete Part 3.
$$\textbf{Q.E.D.}$$