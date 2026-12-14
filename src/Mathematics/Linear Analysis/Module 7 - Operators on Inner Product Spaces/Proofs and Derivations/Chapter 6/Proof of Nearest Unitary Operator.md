---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], let $V$ be a finite-dimensional [[Chapter 1 - Inner Products and Norms|inner product space]] over $\mathbb{F}$ with $n := \dim V \ge 0$ and additive identity $0_V \in V$, and let $T \in \mathcal{L}(V)$ be a linear operator with [[Chapter 5 - Singular Value Decomposition|singular values]] $s_1 \ge \dots \ge s_n \ge 0$. Taking $V = \mathbb{R}^2$ with the Euclidean inner product and $T(x_1, x_2) := (3x_1, \frac{1}{2}x_2)$ gives singular values $s_1 = 3$ and $s_2 = \frac{1}{2}$ with $e_1 = f_1 = (1, 0)$ and $e_2 = f_2 = (0, 1)$, so $S = I_{\mathbb{R}^2}$ is unitary and minimizes $\|T - E\|_{\mathrm{op}}$ over all unitary $E \in \mathcal{L}(\mathbb{R}^2)$ with $\|T - S\|_{\mathrm{op}} = \max\{|3 - 1|, |\frac{1}{2} - 1|\} = 2$, providing an explicit **Non-Vacuity Witness**.

---
### Boundary Case ($n = 0$)
If $n = \dim V = 0$, then $V = \{0_V\}$ by [[Proof of Uniqueness of Basis Classification|uniqueness of basis classification]], and $T = S = I_V$ is the unique operator in $\mathcal{L}(V)$. Thus $S$ is unitary, $\|T - S\|_{\mathrm{op}} = 0$ equals the maximum over the empty index set (under the standard convention $\max \emptyset = 0$), and $\|T - E\|_{\mathrm{op}} = 0 \ge \|T - S\|_{\mathrm{op}}$ for the unique unitary operator $E = I_V$. Assume henceforth that $n \ge 1$.

---
### Construction of $S$ and Norm of $T - S$
Let $m \in \{0, 1, \dots, n\}$ be the number of positive singular values of $T$, so $s_1 \ge \dots \ge s_m > 0$ and $s_{m+1} = \dots = s_n = 0$. By [[Proof of Singular Value Decomposition for Linear Maps|the singular value decomposition for linear maps]], there exist orthonormal lists $(e_1, \dots, e_m)$ and $(f_1, \dots, f_m)$ in $V$ such that $Tv = \sum_{k=1}^m s_k \langle v, e_k \rangle_V f_k$ for all $v \in V$. Extending these lists to [[Proof of Orthonormal Basis Extension and Dimensionality|orthonormal bases]] $(e_1, \dots, e_n)$ and $(f_1, \dots, f_n)$ of $V$ and using $s_k = 0$ for $k > m$ yields
$$
\begin{gather}
Tv = \sum_{k=1}^n s_k \langle v, e_k \rangle_V f_k \qquad \forall v \in V. \tag{1}
\end{gather}
$$
Define $S \in \mathcal{L}(V)$ by
$$
\begin{gather}
Sv := \sum_{k=1}^n \langle v, e_k \rangle_V f_k \qquad \forall v \in V. \tag{2}
\end{gather}
$$
For every $v \in V$, orthonormality of $(f_1, \dots, f_n)$ and [[Proof of Fourier Expansion, Parseval's Identity, and Inner-Product Coordinates|Parseval's identity]] for $(e_1, \dots, e_n)$ give $\|Sv\|_V^2 = \sum_{k=1}^n |\langle v, e_k \rangle_V|^2 = \|v\|_V^2$. Because $V$ is finite-dimensional and $S$ preserves norms, [[Proof of Equivalent Characterizations of Unitary Operators|the equivalent characterizations of unitary operators]] imply that $S$ is unitary.

Set $M := \max\{|s_1 - 1|, \dots, |s_n - 1|\}$, and choose an index $j \in \{1, \dots, n\}$ such that $|s_j - 1| = M$. Subtracting step 2 from step 1 gives $(T - S)v = \sum_{k=1}^n (s_k - 1) \langle v, e_k \rangle_V f_k$ for all $v \in V$. By orthonormality of $(f_1, \dots, f_n)$ and Parseval's identity, every $v \in V$ with $\|v\|_V \le 1$ satisfies
$$
\|(T - S)v\|_V^2 = \sum_{k=1}^n |s_k - 1|^2 |\langle v, e_k \rangle_V|^2 \le M^2 \sum_{k=1}^n |\langle v, e_k \rangle_V|^2 = M^2 \|v\|_V^2 \le M^2.
$$
Taking nonnegative square roots yields $\|(T - S)v\|_V \le M$ for all $v \in V$ with $\|v\|_V \le 1$, so $\|T - S\|_{\mathrm{op}} \le M$. Conversely, because $\|e_j\|_V = 1$ and $(T - S)e_j = (s_j - 1)f_j$ with $\|f_j\|_V = 1$,
$$
\|T - S\|_{\mathrm{op}} \ge \|(T - S)e_j\|_V = |s_j - 1| = M.
$$
Hence
$$
\begin{gather}
\|T - S\|_{\mathrm{op}} = \max\{|s_1 - 1|, \dots, |s_n - 1|\} = |s_j - 1|. \tag{3}
\end{gather}
$$

---
### Optimality Among All Unitary Operators
Let $E \in \mathcal{L}(V)$ be an arbitrary unitary operator. Because $E$ is unitary, [[Proof of Equivalent Characterizations of Unitary Operators|it preserves norms]], so $\|Ee_j\|_V = \|e_j\|_V = 1$. Moreover, step 1 gives $Te_j = s_j f_j$, so $\|Te_j\|_V = s_j \|f_j\|_V = s_j$ (as $s_j \ge 0$). By the triangle inequality on $V$,
$$
\|Te_j\|_V = \|(Te_j - Ee_j) + Ee_j\|_V \le \|Te_j - Ee_j\|_V + \|Ee_j\|_V,
$$
and symmetrically $\|Ee_j\|_V \le \|Te_j - Ee_j\|_V + \|Te_j\|_V$, whence $\|Te_j - Ee_j\|_V \ge \bigl|\|Te_j\|_V - \|Ee_j\|_V\bigr|$. Because $\|e_j\|_V = 1$, the definition of the operator norm and step 3 yield
$$
\|T - E\|_{\mathrm{op}} \ge \|(T - E)e_j\|_V = \|Te_j - Ee_j\|_V \ge \bigl|\|Te_j\|_V - \|Ee_j\|_V\bigr| = |s_j - 1| = \|T - S\|_{\mathrm{op}},
$$
which establishes that $S$ minimizes $\|T - E\|_{\mathrm{op}}$ over all unitary operators $E \in \mathcal{L}(V)$.
$$\textbf{Q.E.D.}$$
