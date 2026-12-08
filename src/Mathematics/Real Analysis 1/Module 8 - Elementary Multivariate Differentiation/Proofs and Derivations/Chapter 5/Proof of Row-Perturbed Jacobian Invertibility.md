---
dg-publish: true
---
Let $m, n \in \mathbb{N}$, let $U \subseteq \mathbb{R}^{m+n}$ be an open neighborhood of $(x_0, y_0) \in \mathbb{R}^m \times \mathbb{R}^n$, and let $F = (F^1, \dots, F^n) \in C^1(U, \mathbb{R}^n)$ satisfy $\det F'_y(x_0, y_0) \neq 0$. Identify $U^n \subseteq (\mathbb{R}^{m+n})^n \cong \mathbb{R}^{n(m+n)}$ with [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|Euclidean metric]] $d_{\mathbb{R}^{n(m+n)}}\bigl((P_1, \dots, P_n), (Q_1, \dots, Q_n)\bigr) = \bigl(\sum_{i=1}^n d_{\mathbb{R}^{m+n}}(P_i, Q_i)^2\bigr)^{1/2}$, and equip $\mathbb{R}^n$ with its [[Chapter 1 - The Linear Structure on R^m|standard orthonormal basis]] $\{e_1, \dots, e_n\}$ and Euclidean norm $\|\cdot\|_2$. For $(P_1, \dots, P_n) \in U^n$ with $P_i = (\xi_i, \eta_i) \in \mathbb{R}^m \times \mathbb{R}^n$, denote the row-perturbed $y$-Jacobi matrix by $\widetilde{F}'_y(P_1, \dots, P_n) := \bigl(\frac{\partial F^i}{\partial y^j}(\xi_i, \eta_i)\bigr)_{i, j = 1}^n \in \mathbb{R}^{n, n}$.

---
# Part 1
First verify that $U^n$ is open in $\mathbb{R}^{n(m+n)}$. Fix any $n$-tuple $(P_1, \dots, P_n) \in U^n$. Because $U$ is open in $\mathbb{R}^{m+n}$ and each $P_i \in U$ ($i \in \{1, \dots, n\}$), there exists $\rho_i > 0$ such that $B_{\mathbb{R}^{m+n}}(P_i; \rho_i) \subseteq U$. Setting $\rho := \min_{1 \le i \le n} \rho_i > 0$, any $(Q_1, \dots, Q_n) \in B_{\mathbb{R}^{n(m+n)}}\bigl((P_1, \dots, P_n); \rho\bigr)$ satisfies $d_{\mathbb{R}^{m+n}}(Q_i, P_i) \le d_{\mathbb{R}^{n(m+n)}}\bigl((Q_1, \dots, Q_n), (P_1, \dots, P_n)\bigr) < \rho \le \rho_i$, placing $Q_i \in U$ for every $i \in \{1, \dots, n\}$ and thus $B_{\mathbb{R}^{n(m+n)}}\bigl((P_1, \dots, P_n); \rho\bigr) \subseteq U^n$.

For each $i \in \{1, \dots, n\}$, the coordinate-slot projection $\Pi_i : U^n \to U$ defined by $\Pi_i(P_1, \dots, P_n) := P_i$ satisfies $d_{\mathbb{R}^{m+n}}\bigl(\Pi_i(P), \Pi_i(Q)\bigr) \le d_{\mathbb{R}^{n(m+n)}}(P, Q)$ for all $P, Q \in U^n$, and is therefore continuous on $U^n$. Because $F \in C^1(U, \mathbb{R}^n)$, every partial derivative $\frac{\partial F^i}{\partial y^j} : U \to \mathbb{R}$ ($i, j \in \{1, \dots, n\}$) is continuous on $U$. By [[Proof of the Local Properties of Continuous Mappings in R^m|continuity of compositions]], every entry mapping $E_{i, j} : U^n \to \mathbb{R}$ given by:
$$
\begin{gather}
E_{i, j}(P_1, \dots, P_n) := \frac{\partial F^i}{\partial y^j}(P_i) = \left(\frac{\partial F^i}{\partial y^j} \circ \Pi_i\right)(P_1, \dots, P_n) \qquad \bigl(i, j \in \{1, \dots, n\}\bigr) \tag{1}
\end{gather}
$$
is continuous on $U^n$. Define the determinant function $\Delta : U^n \to \mathbb{R}$ by $\Delta(P_1, \dots, P_n) := \det \widetilde{F}'_y(P_1, \dots, P_n)$. By the [[Proof of Leibniz Permutation Expansion Formula for the Matrix Determinant|Leibniz permutation expansion formula]] for [[Chapter 3 - Determinants|determinants]]:
$$
\begin{gather}
\Delta(P_1, \dots, P_n) = \sum_{(\sigma_1, \dots, \sigma_n) \in \operatorname{perm}_n} \operatorname{sign}(\sigma_1, \dots, \sigma_n) \prod_{j=1}^n E_{\sigma_j, j}(P_1, \dots, P_n). \tag{2}
\end{gather}
$$
Because $\Delta$ in step 2 is a finite linear combination of finite products of the continuous scalar functions $E_{i, j}$ of step 1, repeated application of the [[Proof of the Local Properties of Continuous Mappings in R^m|algebraic properties of continuous mappings]] establishes that $\Delta$ is continuous everywhere on $U^n$.

Evaluate $\Delta$ at the diagonal tuple $P_0 := \bigl((x_0, y_0), \dots, (x_0, y_0)\bigr) \in U^n$, where $\widetilde{F}'_y(P_0) = F'_y(x_0, y_0)$, so $\Delta(P_0) = \det F'_y(x_0, y_0) \neq 0$. Because $U^n$ is open in $\mathbb{R}^{n(m+n)}$, [[Proof of the Local Properties of Continuous Mappings in R^m|local sign preservation]] yields a radius $r > 0$ such that $B_{\mathbb{R}^{n(m+n)}}(P_0; r) \subseteq U^n$ and:
$$
\begin{gather}
\Delta(P_1, \dots, P_n) = \det \widetilde{F}'_y(P_1, \dots, P_n) \neq 0 \qquad \text{for all } (P_1, \dots, P_n) \in B_{\mathbb{R}^{n(m+n)}}(P_0; r). \tag{3}
\end{gather}
$$
Define the positive half-width $\delta := \frac{r}{2\sqrt{n(m + n)}} > 0$ and the open product box $I := I_x^m \times I_y^n \subset \mathbb{R}^{m+n}$ around $(x_0, y_0)$ by:
$$
\begin{gather}
I_x^m := \prod_{k=1}^m (x_0^k - \delta, x_0^k + \delta), \qquad I_y^n := \prod_{j=1}^n (y_0^j - \delta, y_0^j + \delta). \tag{4}
\end{gather}
$$
For any $n$-tuple $(P_1, \dots, P_n) \in I^n$ with $P_i = (\xi_i, \eta_i) \in I$, step 4 gives $|\xi_i^k - x_0^k| < \delta$ ($k = 1, \dots, m$) and $|\eta_i^j - y_0^j| < \delta$ ($j = 1, \dots, n$), whence:
$$
\begin{gather}
d_{\mathbb{R}^{n(m+n)}}\bigl((P_1, \dots, P_n), P_0\bigr) = \left(\sum_{i=1}^n \left(\sum_{k=1}^m (\xi_i^k - x_0^k)^2 + \sum_{j=1}^n (\eta_i^j - y_0^j)^2\right)\right)^{1/2} < \sqrt{n(m + n)\,\delta^2} = \frac{r}{2} < r. \tag{5}
\end{gather}
$$
In particular, taking $P_1 = P \in I$ and $P_2 = \cdots = P_n = (x_0, y_0) \in I$ in step 5 places $(P, (x_0, y_0), \dots, (x_0, y_0)) \in B_{\mathbb{R}^{n(m+n)}}(P_0; r) \subseteq U^n$, proving that $I \subseteq U$. Furthermore, for all $P_1, \dots, P_n \in I$, step 3 and step 5 guarantee $\det \widetilde{F}'_y(P_1, \dots, P_n) \neq 0$, and hence $\widetilde{F}'_y(P_1, \dots, P_n)$ is invertible by the [[Proof of Invertibility Criterion and Inverse Determinant Identity|determinant invertibility criterion]] for [[Chapter 4 - Invertibility and Isomorphisms|linear operators]].

---
# Part 2
Let $K \subseteq I$ be an arbitrary non-empty compact subset of $\mathbb{R}^{m+n}$. Because $K$ is non-empty, $K^n \subseteq I^n \subseteq U^n$ is non-empty. By the [[Proof of the Heine-Borel Characterization of Compactness in R^m|Heine-Borel theorem]], $K$ is closed and bounded in $\mathbb{R}^{m+n}$, so there exists $R > 0$ such that $d_{\mathbb{R}^{m+n}}(0, P) < R$ for every $P \in K$. For every $(P_1, \dots, P_n) \in K^n$, one has $d_{\mathbb{R}^{n(m+n)}}\bigl(0, (P_1, \dots, P_n)\bigr) = \bigl(\sum_{i=1}^n d_{\mathbb{R}^{m+n}}(0, P_i)^2\bigr)^{1/2} < \sqrt{n}\,R$, proving that $K^n$ is bounded in $\mathbb{R}^{n(m+n)}$. Moreover, for any point $(Q_1, \dots, Q_n) \in \mathbb{R}^{n(m+n)} \setminus K^n$, there exists an index $i_0 \in \{1, \dots, n\}$ such that $Q_{i_0} \in \mathbb{R}^{m+n} \setminus K$; because $\mathbb{R}^{m+n} \setminus K$ is open, there exists $\eta > 0$ with $B_{\mathbb{R}^{m+n}}(Q_{i_0}; \eta) \subseteq \mathbb{R}^{m+n} \setminus K$, and then every $(P_1, \dots, P_n) \in B_{\mathbb{R}^{n(m+n)}}\bigl((Q_1, \dots, Q_n); \eta\bigr)$ satisfies $d_{\mathbb{R}^{m+n}}(P_{i_0}, Q_{i_0}) < \eta$, forcing $P_{i_0} \notin K$ and $(P_1, \dots, P_n) \notin K^n$. Thus $\mathbb{R}^{n(m+n)} \setminus K^n$ is open, so $K^n$ is closed in $\mathbb{R}^{n(m+n)}$. Applying the [[Proof of the Heine-Borel Characterization of Compactness in R^m|Heine-Borel theorem]] in $\mathbb{R}^{n(m+n)}$ establishes that $K^n$ is non-empty and compact.

For every $P = (P_1, \dots, P_n) \in I^n$, Part 1 guarantees $\det \widetilde{F}'_y(P) \neq 0$, so by the [[Proof of Cofactor Expansion, Classical Adjugate Identity, and Cramers Rule|classical adjugate identity]] and [[Proof of Uniqueness and Algebraic Laws of Operator Inverses|uniqueness of operator inverses]], the entries $B_{j, i}(P) := \bigl(\bigl[\widetilde{F}'_y(P)\bigr]^{-1}\bigr)_{j, i}$ ($j, i \in \{1, \dots, n\}$) are given by $B_{1, 1}(P) = 1 / E_{1, 1}(P)$ when $n = 1$ and by:
$$
\begin{gather}
B_{j, i}(P) = \frac{(-1)^{i + j}\det M_{i, j}\bigl(\widetilde{F}'_y(P)\bigr)}{\Delta(P)} \qquad \bigl(n \ge 2,\; j, i \in \{1, \dots, n\}\bigr), \tag{6}
\end{gather}
$$
where $M_{i, j}(A)$ denotes the $(n - 1)$-by-$(n - 1)$ submatrix obtained by deleting row $i$ and column $j$ of $A$. By the [[Proof of Leibniz Permutation Expansion Formula for the Matrix Determinant|Leibniz permutation expansion formula]], each cofactor numerator $(-1)^{i+j}\det M_{i, j}\bigl(\widetilde{F}'_y(P)\bigr)$ is a polynomial in the continuous entry functions $E_{r, s}$ of step 1, while the denominator $\Delta(P)$ is continuous and non-vanishing throughout $I^n$ by step 2 and Part 1. By the [[Proof of the Local Properties of Continuous Mappings in R^m|algebraic properties of continuous mappings]], every entry function $B_{j, i}$ in step 6 is continuous on $I^n$, and hence continuous on $K^n$.

Define the squared Hilbert–Schmidt norm function $\Phi : K^n \to \mathbb{R}$ by:
$$
\begin{gather}
\Phi(P_1, \dots, P_n) := \sum_{j=1}^n \sum_{i=1}^n \bigl(B_{j, i}(P_1, \dots, P_n)\bigr)^2 \qquad \bigl((P_1, \dots, P_n) \in K^n\bigr). \tag{7}
\end{gather}
$$
By the [[Proof of the Local Properties of Continuous Mappings in R^m|algebraic properties of continuous mappings]], $\Phi$ is continuous on the non-empty compact set $K^n$, so [[Proof of the Global Properties of Continuous Mappings on Compact Sets|extreme value attainment]] guarantees that $\Phi$ attains a finite global maximum $C_K := \max_{P \in K^n} \Phi(P)$ on $K^n$.

For every $P = (P_1, \dots, P_n) \in K^n$, identifying the matrix $A := \bigl[\widetilde{F}'_y(P)\bigr]^{-1} \in \mathbb{R}^{n, n}$ with its linear operator $h \mapsto A h$ on $\mathbb{R}^n$ in the standard orthonormal basis $\{e_1, \dots, e_n\}$ via [[Proof of Action of a Linear Map via Matrix Multiplication|matrix multiplication]] gives $\|A e_i\|_2^2 = \sum_{j=1}^n B_{j, i}(P)^2$ ($i \in \{1, \dots, n\}$), so the [[Proof of Boundedness and Uniform Continuity of Linear Maps on R^m|operator-norm bound]] together with step 7 yields:
$$
\begin{gather}
\bigl\|\bigl[\widetilde{F}'_y(P_1, \dots, P_n)\bigr]^{-1}\bigr\|_{\mathrm{op}}^2 \le \sum_{i=1}^n \|A e_i\|_2^2 = \Phi(P_1, \dots, P_n) \le C_K. \tag{8}
\end{gather}
$$
Moreover, for any $P \in K^n$, the inverse matrix $A = \bigl[\widetilde{F}'_y(P)\bigr]^{-1}$ is invertible and hence satisfies $A e_1 \neq 0$, giving $C_K \ge \Phi(P) \ge \|A e_1\|_2^2 > 0$. Setting $M_K := \sqrt{C_K} > 0$, step 8 establishes:
$$
\begin{gather}
\sup_{P_1, \dots, P_n \in K} \bigl\|\bigl[\widetilde{F}'_y(P_1, \dots, P_n)\bigr]^{-1}\bigr\|_{\mathrm{op}} \le M_K < +\infty. \tag{9}
\end{gather}
$$
$$\textbf{Q.E.D.}$$
