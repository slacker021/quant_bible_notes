---
dg-publish: true
---
Let $\mathbb{F} = \mathbb{R}$ denote the [[Chapter 1 - Formal Vector Fields|real scalar field]], let $V$ be a finite-dimensional nonzero real vector space of [[Chapter 3 - Dimension|dimension]] $n := \dim V \ge 1$, and let $\rho \in V^{(2)}_{\mathrm{sym}}$ be a [[Chapter 1 - Bilinear Forms and Quadratic Forms|symmetric bilinear form]] on $V$ with associated quadratic form $q := q_\rho : V \to \mathbb{R}$ given by $q(v) = \rho(v, v)$. Suppose $(e_1, \dots, e_n)$ and $(f_1, \dots, f_n)$ are two [[Chapter 2 - Bases|bases]] of $V$ with respect to which
$$\mathcal{M}(\rho, (e_1, \dots, e_n)) = \operatorname{diag}(\lambda_1, \dots, \lambda_n), \qquad \mathcal{M}(\rho, (f_1, \dots, f_n)) = \operatorname{diag}(\mu_1, \dots, \mu_n)$$
for scalars $\lambda_1, \dots, \lambda_n, \mu_1, \dots, \mu_n \in \mathbb{R}$.

As an explicit **Non-Vacuity Witness**, taking $V = \mathbb{R}^2$ and $\rho_0((x_1, x_2), (y_1, y_2)) := x_1 y_1 - x_2 y_2$, the standard basis $(e_1, e_2) = ((1, 0), (0, 1))$ gives $(\lambda_1, \lambda_2) = (1, -1)$ with inertia $(n_+, n_-, n_0) = (1, 1, 0)$, while the basis $(f_1, f_2) = ((2, 1), (1, 2))$ satisfies $\rho_0(f_1, f_1) = 3$, $\rho_0(f_1, f_2) = 0$, and $\rho_0(f_2, f_2) = -3$, yielding $(\mu_1, \mu_2) = (3, -3)$ with the identical inertia $(1, 1, 0)$.

---
### Index Partitions and Subspace Dimensions
Define the index partitions of $\{1, \dots, n\}$ corresponding to the two bases:
$$P_e := \{j \in \{1, \dots, n\} : \lambda_j > 0\}, \quad N_e := \{j \in \{1, \dots, n\} : \lambda_j < 0\}, \quad Z_e := \{j \in \{1, \dots, n\} : \lambda_j = 0\},$$
$$P_f := \{k \in \{1, \dots, n\} : \mu_k > 0\}, \quad N_f := \{k \in \{1, \dots, n\} : \mu_k < 0\}, \quad Z_f := \{k \in \{1, \dots, n\} : \mu_k = 0\}.$$
Let $n_+ := |P_e|$, $n_- := |N_e|$, $n_0 := |Z_e|$, and $m_+ := |P_f|$, $m_- := |N_f|$, $m_0 := |Z_f|$. Because $P_e, N_e, Z_e$ are pairwise disjoint with union $\{1, \dots, n\}$ (and likewise for $P_f, N_f, Z_f$),
$$
\begin{gather}
n_+ + n_- + n_0 = n = m_+ + m_- + m_0. \tag{1}
\end{gather}
$$
Define the subspaces
$$V_e^+ := \operatorname{span}\{e_j : j \in P_e\}, \qquad V_e^{\le 0} := \operatorname{span}\{e_j : j \in N_e \cup Z_e\},$$
$$V_f^+ := \operatorname{span}\{f_k : k \in P_f\}, \qquad V_f^{\le 0} := \operatorname{span}\{f_k : k \in N_f \cup Z_f\},$$
where the [[Chapter 1 - Span and Linear Independence|span]] of an empty list is $\{0_V\}$. Because $(e_1, \dots, e_n)$ is linearly independent, every sublist of $(e_1, \dots, e_n)$ is [[Proof of Elementary Characterizations of Linear Independence|linearly independent]] and spans its own span, hence forms a [[Chapter 2 - Bases|basis]] of that span. The same holds for $(f_1, \dots, f_n)$. Consequently, by [[Chapter 3 - Dimension|the definition of dimension]],
$$
\begin{gather}
\dim V_e^+ = n_+, \qquad \dim V_e^{\le 0} = n_- + n_0 = n - n_+, \tag{2}
\end{gather}
$$
$$
\begin{gather}
\dim V_f^+ = m_+, \qquad \dim V_f^{\le 0} = m_- + m_0 = n - m_+. \tag{3}
\end{gather}
$$

---
### Sign Properties of $q$ and Equality of Positive Counts
Let $v \in V_e^+ \setminus \{0_V\}$. Writing $v = \sum_{j \in P_e} x_j e_j$ with $x_j \in \mathbb{R}$, at least one coefficient $x_{j_0}$ is nonzero (so $P_e \neq \emptyset$). Because $\rho(e_j, e_k) = 0$ for $j \neq k$ and $\rho(e_j, e_j) = \lambda_j > 0$ for all $j \in P_e$, bilinearity gives
$$
\begin{gather}
q(v) = \rho(v, v) = \sum_{j \in P_e} \lambda_j x_j^2 \ge \lambda_{j_0} x_{j_0}^2 > 0 \qquad \forall v \in V_e^+ \setminus \{0_V\}. \tag{4}
\end{gather}
$$
On the other hand, let $v \in V_f^{\le 0}$. Writing $v = \sum_{k \in N_f \cup Z_f} y_k f_k$ with $y_k \in \mathbb{R}$ (with the empty sum equal to $0_V$ if $N_f \cup Z_f = \emptyset$), the diagonal property $\rho(f_j, f_k) = 0$ for $j \neq k$ and $\rho(f_k, f_k) = \mu_k \le 0$ for all $k \in N_f \cup Z_f$ yield
$$
\begin{gather}
q(v) = \rho(v, v) = \sum_{k \in N_f \cup Z_f} \mu_k y_k^2 \le 0 \qquad \forall v \in V_f^{\le 0}. \tag{5}
\end{gather}
$$

Consider the intersection $V_e^+ \cap V_f^{\le 0}$. If $v \in V_e^+ \cap V_f^{\le 0}$ were nonzero, then step 4 would yield $q(v) > 0$ while step 5 would yield $q(v) \le 0$, a contradiction. Hence $V_e^+ \cap V_f^{\le 0} = \{0_V\}$, so $\dim(V_e^+ \cap V_f^{\le 0}) = 0$. Because $V_e^+ + V_f^{\le 0}$ is a subspace of $V$, [[Proof of Monotonicity of Subspace Dimension|monotonicity of subspace dimension]] gives $\dim(V_e^+ + V_f^{\le 0}) \le \dim V = n$. Applying [[Proof of the Dimension Formula for the Sum of Two Subspaces|the dimension formula for the sum of two subspaces]] yields
$$
\begin{gather}
\dim V_e^+ + \dim V_f^{\le 0} = \dim(V_e^+ + V_f^{\le 0}) + \dim(V_e^+ \cap V_f^{\le 0}) \le n + 0 = n. \tag{6}
\end{gather}
$$
Substituting steps 2 and 3 into step 6 gives $n_+ + (n - m_+) \le n$, whence $n_+ \le m_+$.

Reversing the roles of $(e_1, \dots, e_n)$ and $(f_1, \dots, f_n)$—applying the identical sign argument to $V_f^+ \cap V_e^{\le 0} = \{0_V\}$—yields $m_+ + (n - n_+) \le n$, whence $m_+ \le n_+$. Therefore
$$
\begin{gather}
n_+ = m_+. \tag{7}
\end{gather}
$$

---
### Equality of Negative and Zero Counts
Because $V^{(2)}_{\mathrm{sym}}$ is a [[Proof of Direct-Sum Decomposition of Bilinear Forms into Symmetric and Alternating Parts|subspace]] of $V^{(2)}$, $-\rho \in V^{(2)}_{\mathrm{sym}}$. Its matrices with respect to $(e_1, \dots, e_n)$ and $(f_1, \dots, f_n)$ are $\operatorname{diag}(-\lambda_1, \dots, -\lambda_n)$ and $\operatorname{diag}(-\mu_1, \dots, -\mu_n)$, respectively. Applying step 7 to $-\rho$ shows that the number of positive diagonal entries of $-\rho$ in the two bases coincide. Because $-\lambda_j > 0$ if and only if $\lambda_j < 0$ (and $-\mu_k > 0$ if and only if $\mu_k < 0$), it follows that
$$
\begin{gather}
n_- = m_-. \tag{8}
\end{gather}
$$
Finally, combining steps 1, 7, and 8 gives
$$n_0 = n - n_+ - n_- = n - m_+ - m_- = m_0.$$
Hence $(n_+, n_-, n_0) = (m_+, m_-, m_0)$.

---
### Equivalent Matrix-Congruence Formulation
First, assume the basis formulation established above holds, and let $A \in \mathbb{R}^{n, n}$ ($n \ge 1$) be symmetric ($A^{\mathrm{t}} = A$) with diagonal matrices $D_1 = C_1^{\mathrm{t}} A C_1$ and $D_2 = C_2^{\mathrm{t}} A C_2$ for invertible matrices $C_1, C_2 \in \mathbb{R}^{n, n}$. Equip $\mathbb{R}^n$ with its standard basis $s := (s_1, \dots, s_n)$, and let $\rho_A \in (\mathbb{R}^n)^{(2)}$ be the bilinear form satisfying $\mathcal{M}(\rho_A, s) = A$ given by $\rho_A\bigl(\sum_{j=1}^n x_j s_j, \sum_{k=1}^n y_k s_k\bigr) := \sum_{k=1}^n \sum_{j=1}^n A_{j,k} x_j y_k$ via the [[Proof of Matrix Isomorphism and Dimension of Bilinear Forms|matrix isomorphism for bilinear forms]]. Because $A_{j,k} = A_{k,j}$ for all $j, k \in \{1, \dots, n\}$, swapping dummy summation indices yields $\rho_A(y, x) = \rho_A(x, y)$ for all $x, y \in \mathbb{R}^n$, so $\rho_A \in (\mathbb{R}^n)^{(2)}_{\mathrm{sym}}$.

For each $r \in \{1, 2\}$, define the list $b^{(r)} := (b^{(r)}_1, \dots, b^{(r)}_n)$ in $\mathbb{R}^n$ by setting $b^{(r)}_k := \sum_{m=1}^n (C_r)_{m, k} s_m$ (the $k$-th column of $C_r$) for each $k \in \{1, \dots, n\}$, and let $T_r \in \mathcal{L}(\mathbb{R}^n)$ be the operator satisfying $\mathcal{M}(T_r, s) = C_r$, so $T_r s_k = b^{(r)}_k$. Because $C_r$ is invertible, $T_r$ is injective; hence any relation $\sum_{k=1}^n c_k b^{(r)}_k = 0$ implies $T_r\bigl(\sum_{k=1}^n c_k s_k\bigr) = 0$, forcing $\sum_{k=1}^n c_k s_k = 0$ and thus $c_1 = \dots = c_n = 0$. Therefore $b^{(r)}$ is a linearly independent list of length $n = \dim \mathbb{R}^n$, hence a [[Chapter 2 - Bases|basis]] of $\mathbb{R}^n$. Moreover, by [[Chapter 3 - Matrices|definition]] of the change-of-basis matrix, the $k$-th column of $\mathcal{M}\bigl(I_{\mathbb{R}^n}, b^{(r)}, s\bigr)$ records the coordinates of $I_{\mathbb{R}^n}(b^{(r)}_k) = b^{(r)}_k$ in basis $s$, so $\mathcal{M}\bigl(I_{\mathbb{R}^n}, b^{(r)}, s\bigr) = C_r$. Applying the [[Proof of Change-of-Basis Congruence Formula for Bilinear Forms|change-of-basis congruence formula for bilinear forms]] yields
$$\mathcal{M}\bigl(\rho_A, b^{(r)}\bigr) = C_r^{\mathrm{t}} \mathcal{M}(\rho_A, s) C_r = C_r^{\mathrm{t}} A C_r = D_r \qquad \text{for } r \in \{1, 2\}.$$
Because both $D_1$ and $D_2$ are diagonal, the basis formulation applied to $\rho_A$ with the bases $b^{(1)}$ and $b^{(2)}$ shows that $D_1$ and $D_2$ have the same numbers of positive, negative, and zero diagonal entries.

Conversely, suppose the matrix-congruence formulation holds, and let $\rho \in V^{(2)}_{\mathrm{sym}}$ be diagonalized by two bases $e := (e_1, \dots, e_n)$ and $f := (f_1, \dots, f_n)$ of $V$ with diagonal matrices $D_1 := \mathcal{M}(\rho, e)$ and $D_2 := \mathcal{M}(\rho, f)$. Setting $A := D_1$ (diagonal and therefore symmetric), $C_1 := I_n$ (invertible), and $C_2 := \mathcal{M}(I_V, f, e)$ (invertible because $I_V$ is an [[Chapter 4 - Invertibility and Isomorphisms|isomorphism]]), the relation $D_1 = C_1^{\mathrm{t}} A C_1$ holds immediately and the [[Proof of Change-of-Basis Congruence Formula for Bilinear Forms|change-of-basis congruence formula for bilinear forms]] gives $D_2 = C_2^{\mathrm{t}} A C_2$. Thus $D_1$ and $D_2$ have the same numbers of positive, negative, and zero diagonal entries.

$$
\textbf{Q.E.D.}
$$
