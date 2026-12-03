---
dg-publish: true
---
Let $m \in \mathbb{N}$, let $p \in \mathbb{N} \cup \{\infty\}$ with $p \ge 1$, let $G \subseteq \mathbb{R}^m$ be an open set, let $f : G \to f(G) \subseteq \mathbb{R}^m$ be a $C^p$-diffeomorphism onto an open subset $f(G) \subseteq \mathbb{R}^m$, and let $x_0 \in G$. Equip $\mathbb{R}^m$ with its standard basis $\{e_1, \dots, e_m\}$, standard Euclidean norm $\|\cdot\|_2$, and Euclidean metric $d(x, y) = \|x - y\|_2$ ([[Chapter 1 - The Linear Structure on R^m]], [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets]]). Recall that an elementary $C^p$-diffeomorphism on an open set $U \subseteq \mathbb{R}^m$ is a $C^p$-diffeomorphism $g : U \to g(U) \subseteq \mathbb{R}^m$ modifying at most one coordinate index $j \in \{1, \dots, m\}$, meaning $g^i(x) = x^i$ for all $i \in \{1, \dots, m\} \setminus \{j\}$ and all $x \in U$.

---
# Part 1: Exact Three-Factor Transposition Decomposition and Two-Factor Impossibility
Assume that $m \ge 2$, and fix distinct coordinate indices $a, b \in \{1, \dots, m\}$ ($a \neq b$). Let $\tau_{a, b} : \mathbb{R}^m \to \mathbb{R}^m$ denote the linear coordinate transposition exchanging coordinates $a$ and $b$ while leaving all remaining coordinates fixed: $\bigl(\tau_{a, b}(x)\bigr)^a := x^b$, $\bigl(\tau_{a, b}(x)\bigr)^b := x^a$, and $\bigl(\tau_{a, b}(x)\bigr)^i := x^i$ for every $i \in \{1, \dots, m\} \setminus \{a, b\}$.

First construct an explicit global factorization of $\tau_{a, b}$ into three elementary $C^\infty$-diffeomorphisms (and hence elementary $C^p$-diffeomorphisms) $e_1, e_2, e_3 : \mathbb{R}^m \to \mathbb{R}^m$. Define $e_3$, $e_2$, and $e_1$ on $\mathbb{R}^m$ by:
$$
\begin{gather}
e_3^a(x) := x^a + x^b \;\; \text{and} \;\; e_3^i(x) := x^i \;\; (i \neq a); \qquad
e_2^b(u) := u^a - u^b \;\; \text{and} \;\; e_2^i(u) := u^i \;\; (i \neq b); \nonumber \\[2mm]
e_1^a(w) := w^a - w^b \;\; \text{and} \;\; e_1^i(w) := w^i \;\; (i \neq a). \tag{1}
\end{gather}
$$
Each mapping in step 1 is a linear map on $\mathbb{R}^m$ whose component functions are linear combinations of coordinate projections, so $e_1, e_2, e_3 \in C^\infty(\mathbb{R}^m, \mathbb{R}^m) \subseteq C^p(\mathbb{R}^m, \mathbb{R}^m)$ (`Definition: Higher-Order Partial Derivatives and Smoothness Classes C^k(G, \mathbb{R})` in [[Chapter 4 - The Basic Facts of Differential Calculus of Real-Valued Functions of Several Variables]]). Furthermore, $e_1$ and $e_3$ are mutual global inverses, while $e_2$ is an involution satisfying $e_2 \circ e_2 = \operatorname{id}_{\mathbb{R}^m}$:
- For every $x \in \mathbb{R}^m$, $(e_1 \circ e_3)^a(x) = (x^a + x^b) - x^b = x^a$ and $(e_1 \circ e_3)^i(x) = x^i$ ($i \neq a$), and similarly $(e_3 \circ e_1)(w) = w$;
- For every $u \in \mathbb{R}^m$, $(e_2 \circ e_2)^b(u) = u^a - (u^a - u^b) = u^b$ and $(e_2 \circ e_2)^i(u) = u^i$ ($i \neq b$).

Thus $e_1, e_2, e_3$ are bijections onto $\mathbb{R}^m$ with $C^\infty$ inverses $e_3^{-1} = e_1$, $e_2^{-1} = e_2$, and $e_1^{-1} = e_3$. Because $e_3$ and $e_1$ modify only coordinate $a$ and $e_2$ modifies only coordinate $b$, each of $e_1, e_2, e_3$ is an elementary $C^\infty$-diffeomorphism (and hence an elementary $C^p$-diffeomorphism) globally on $\mathbb{R}^m$ (with $\det J_{e_3}(x) = 1$, $\det J_{e_2}(u) = -1$, and $\det J_{e_1}(w) = 1$). Tracing the $a$-th, $b$-th, and remaining coordinates of $x \in \mathbb{R}^m$ through step 1 yields:
$$
\begin{align}
\bigl(e_2(e_3(x))\bigr)^a &= e_3^a(x) = x^a + x^b, & \bigl(e_2(e_3(x))\bigr)^b &= e_3^a(x) - e_3^b(x) = (x^a + x^b) - x^b = x^a, \nonumber \\[2mm]
\bigl(e_1(e_2(e_3(x)))\bigr)^a &= (x^a + x^b) - x^a = x^b, & \bigl(e_1(e_2(e_3(x)))\bigr)^b &= x^a, \nonumber \\[2mm]
\bigl(e_1(e_2(e_3(x)))\bigr)^i &= x^i \quad \bigl(i \in \{1, \dots, m\} \setminus \{a, b\}\bigr), \tag{2}
\end{align}
$$
establishing the global three-factor decomposition $\tau_{a, b} = e_1 \circ e_2 \circ e_3$ on $\mathbb{R}^m$.

Prove next that for any point $x_0 \in \mathbb{R}^m$ and any open neighborhood $W \subseteq \mathbb{R}^m$ of $x_0$, the restriction $\tau_{a, b}|_W$ cannot be written as a single elementary $C^1$-diffeomorphism nor as a composition of two elementary $C^1$-diffeomorphisms.
- If $\tau_{a, b}|_W = g_1$ for a single elementary $C^1$-diffeomorphism $g_1 : W \to W_0$ modifying at most coordinate $j \in \{1, \dots, m\}$, pick $c \in \{a, b\} \setminus \{j\}$ and let $d$ denote the other index in $\{a, b\} \setminus \{c\}$ ($d \neq c$). Then $x^c = g_1^c(x) = (\tau_{a, b}(x))^c = x^d$ for all $x \in W$. Differentiating both sides with respect to $x^c$ at the interior point $x_0 \in W$ yields $1 = 0$, a contradiction.
- Suppose for contradiction that on some open neighborhood $W \subseteq \mathbb{R}^m$ of $x_0$ there exist open sets $W_1, W_0 \subseteq \mathbb{R}^m$ and elementary $C^1$-diffeomorphisms $g_2 : W \to W_1$ (modifying at most coordinate $j_2 \in \{1, \dots, m\}$) and $g_1 : W_1 \to W_0$ (modifying at most coordinate $j_1 \in \{1, \dots, m\}$) such that:
  $$
  \begin{gather}
  \tau_{a, b}(x) = (g_1 \circ g_2)(x) \qquad \text{for all } x \in W. \tag{3}
  \end{gather}
  Analyze the index pair $(j_1, j_2)$ across exhaustive cases:
  - **Case 1 ($j_1 = j_2 =: j$):** Choose $c \in \{a, b\} \setminus \{j\}$ and let $d$ be the remaining index in $\{a, b\} \setminus \{c\}$. For every $x \in W$, neither $g_2$ nor $g_1$ alters the $c$-th coordinate, so step 3 gives $x^d = (\tau_{a, b}(x))^c = g_1^c(g_2(x)) = g_2^c(x) = x^c$. Differentiating with respect to $x^c$ at $x_0 \in W$ yields $0 = 1$, a contradiction.
  - **Case 2 ($j_1 \neq j_2$, with $\{j_1, j_2\} \neq \{a, b\}$):** Either $j_2 \notin \{a, b\}$ (in which case choosing $c \in \{a, b\} \setminus \{j_1\}$ yields $c \notin \{j_1, j_2\}$) or $j_1 \notin \{a, b\}$ (in which case choosing $c \in \{a, b\} \setminus \{j_2\}$ yields $c \notin \{j_1, j_2\}$). Letting $d$ be the other index in $\{a, b\} \setminus \{c\}$, neither $g_2$ nor $g_1$ alters coordinate $c$, so step 3 again gives $x^d = (\tau_{a, b}(x))^c = x^c$ on $W$; differentiating with respect to $x^c$ at $x_0$ yields $0 = 1$, a contradiction.
  - **Case 3 ($\{j_1, j_2\} = \{a, b\}$ with $j_1 \neq j_2$):** Because $j_2 \neq j_1$, the outer factor $g_1$ leaves the $j_2$-th coordinate unchanged, while $d := j_1$ is the index in $\{a, b\} \setminus \{j_2\}$. Evaluating the $j_2$-th component of step 3 for every $x \in W$ yields:
    $$
    \begin{gather}
    g_2^{j_2}(x) = g_1^{j_2}\bigl(g_2(x)\bigr) = \bigl(\tau_{a, b}(x)\bigr)^{j_2} = x^d \qquad \text{for all } x \in W. \tag{4}
    \end{gather}
    Differentiating step 4 with respect to $x^{j_2}$ at $x_0 \in W$ (using $j_2 \neq d$) produces $\frac{\partial g_2^{j_2}}{\partial x^{j_2}}(x_0) = 0$. Since $g_2^i(x) = x^i$ for all $i \in \{1, \dots, m\} \setminus \{j_2\}$, permuting both the rows and the columns of $J_{g_2}(x_0)$ by swapping index $1$ with $j_2$ (when $j_2 > 1$) yields a block upper-triangular matrix whose upper-left $1$-by-$1$ block is $\bigl(\partial_{j_2} g_2^{j_2}(x_0)\bigr) = (0)$ and whose lower-right $(m - 1)$-by-$(m - 1)$ block is $I_{m-1}$. By Part (b) of [[Proof of Elementary Row and Column Operations on Determinants]] (performing the same swap on rows and columns multiplies the determinant by $(-1)(-1) = 1$) and [[Proof of Determinant of Upper-Triangular and Block Upper-Triangular Matrices]], $\det J_{g_2}(x_0) = \partial_{j_2} g_2^{j_2}(x_0) = 0$. However, because $g_2 : W \to W_1$ is a $C^1$-diffeomorphism, [[Proof of Continuous Partial Derivatives Imply Differentiability]] and [[Proof of the Derivative of an Inverse Mapping Between Euclidean Spaces]] guarantee $\det J_{g_2}(x_0) \neq 0$, a contradiction.

Thus every coordinate transposition $\tau_{a, b}$ ($a \neq b$, $m \ge 2$) admits a global $3$-factor decomposition via step 1 and step 2 and admits no local decomposition into $1$ or $2$ elementary diffeomorphisms on any open neighborhood of $x_0$. Because $N = 3 > 2$, when $m = 2$ (and likewise for any $m \ge 2$), the number of elementary factors $N$ cannot in general be bounded by $m$.

---
# Part 2: Domain-Chaining Lemma and Inductive Factorization
First establish a general domain-chaining lemma for finite compositions of local $C^p$-diffeomorphisms. Let $N \in \mathbb{N}$, let $x_0 \in \mathbb{R}^m$, and let $h_r : U_r \to V_r$ ($r \in \{1, \dots, N\}$) be $C^p$-diffeomorphisms between open sets $U_r, V_r \subseteq \mathbb{R}^m$ that are composable along the orbit of $x_0$: namely, $z_N := x_0 \in U_N$, and defining recursively $z_{r-1} := h_r(z_r)$ for $r = N, N - 1, \dots, 2$, one has $z_{r-1} \in U_{r-1}$ for every $r \in \{2, \dots, N\}$. Define subsets $\widetilde{W}_1, \dots, \widetilde{W}_N \subseteq \mathbb{R}^m$ recursively by:
$$
\begin{gather}
\widetilde{W}_1 := U_1, \qquad \widetilde{W}_r := \bigl\{x \in U_r \;\big|\; h_r(x) \in \widetilde{W}_{r-1}\bigr\} \qquad \bigl(r \in \{2, \dots, N\}\bigr). \tag{5}
\end{gather}
$$
Verify by finite induction on $r \in \{1, \dots, N\}$ that $\widetilde{W}_r$ is an open subset of $U_r$ containing $z_r$. At $r = 1$, $\widetilde{W}_1 = U_1$ is open and contains $z_1 \in U_1$. Assuming $\widetilde{W}_{r-1}$ is open in $\mathbb{R}^m$ and contains $z_{r-1} = h_r(z_r)$, one has $z_r \in U_r$ and $h_r(z_r) \in \widetilde{W}_{r-1}$, so $z_r \in \widetilde{W}_r$. Moreover, for any point $y \in \widetilde{W}_r$, openness of $\widetilde{W}_{r-1}$ gives $\varepsilon > 0$ with $B\bigl(h_r(y); \varepsilon\bigr) \subseteq \widetilde{W}_{r-1}$; since $h_r \in C^p(U_r, \mathbb{R}^m) \subseteq C(U_r, \mathbb{R}^m)$ ([[Proof of Continuous Partial Derivatives Imply Differentiability]], [[Proof that Differentiability Implies Continuity of a Multivariate Mapping]]) and $U_r$ is open, there exists $\delta > 0$ such that $B(y; \delta) \subseteq U_r$ and $h_r\bigl(B(y; \delta)\bigr) \subseteq B\bigl(h_r(y); \varepsilon\bigr) \subseteq \widetilde{W}_{r-1}$, placing $B(y; \delta) \subseteq \widetilde{W}_r$. Hence every $\widetilde{W}_r$ in step 5 is open in $\mathbb{R}^m$.

Now set $W := W_N := \widetilde{W}_N \subseteq U_N$ (an open neighborhood of $x_0$) and define images recursively for $r = N, N - 1, \dots, 1$:
$$
\begin{gather}
W_{r-1} := h_r(W_r), \qquad g_r := h_r|_{W_r} : W_r \longrightarrow W_{r-1}. \tag{6}
\end{gather}
$$
By finite downward induction from $r = N$ to $r = 1$, $W_r \subseteq \widetilde{W}_r \subseteq U_r$ holds at every index (because $W_N = \widetilde{W}_N$ and $W_r \subseteq \widetilde{W}_r$ implies $W_{r-1} = h_r(W_r) \subseteq h_r(\widetilde{W}_r) \subseteq \widetilde{W}_{r-1} \subseteq U_{r-1}$), and every $W_{r-1}$ is open in $\mathbb{R}^m$: for any $y \in W_{r-1} \subseteq V_r$, the point $x := h_r^{-1}(y)$ lies in the open set $W_r$, so openness of $W_r$ and $V_r$ together with continuity of $h_r^{-1} : V_r \to U_r$ yields $\delta > 0$ such that $B(y; \delta) \subseteq V_r$ and $h_r^{-1}\bigl(B(y; \delta)\bigr) \subseteq W_r$, forcing $B(y; \delta) \subseteq h_r(W_r) = W_{r-1}$. Because $g_r = h_r|_{W_r} : W_r \to W_{r-1}$ is a bijection onto $W_{r-1}$ with $g_r \in C^p(W_r, \mathbb{R}^m)$ and $g_r^{-1} = h_r^{-1}|_{W_{r-1}} \in C^p(W_{r-1}, \mathbb{R}^m)$ (as $C^p$ regularity depends only on open neighborhoods of each point), every $g_r$ in step 6 is a $C^p$-diffeomorphism that is elementary whenever $h_r$ is elementary, and $(g_1 \circ \cdots \circ g_N)(x) = (h_1 \circ \cdots \circ h_N)(x)$ for all $x \in W$ with $W_0 = (g_1 \circ \cdots \circ g_N)(W)$.

Next prove by induction on $k \in \{1, \dots, m\}$ (applying [[Proof that Induction Works]] to the statement for integers $k \in \mathbb{N}$: either $k > m$, or $1 \le k \le m$ and the claim $P(k)$ below holds) the following assertion $P(k)$: *for every open set $\Omega \subseteq \mathbb{R}^m$, every $x_0 \in \Omega$, and every $C^p$-diffeomorphism $\psi : \Omega \to \psi(\Omega) \subseteq \mathbb{R}^m$ modifying at most $k$ coordinates—meaning there exists a subset $S \subseteq \{1, \dots, m\}$ with $|S| \le k$ such that $\psi^r(x) = x^r$ for all $r \in \{1, \dots, m\} \setminus S$ and all $x \in \Omega$—there exist an integer $N \in \mathbb{N}$ with $N \le 4k - 3$ (and $N = 1$ when $k = 1$), an open neighborhood $W \subseteq \Omega$ of $x_0$, open sets $W_N := W, W_{N-1}, \dots, W_0 := \psi(W) \subseteq \mathbb{R}^m$, and elementary $C^p$-diffeomorphisms $g_r : W_r \to W_{r-1}$ ($r \in \{1, \dots, N\}$) such that $\psi(x) = (g_1 \circ g_2 \circ \cdots \circ g_N)(x)$ for all $x \in W$.*

- **Base Case ($k = 1$):** Here $|S| \le 1$, so there exists at least one coordinate index $j \in \{1, \dots, m\}$ such that $S \subseteq \{j\}$ (choosing $j := 1$ when $S = \emptyset$), whence $\psi^i(x) = x^i$ for all $i \in \{1, \dots, m\} \setminus \{j\}$ and all $x \in \Omega$. Thus $\psi$ itself is an elementary $C^p$-diffeomorphism on $\Omega$. Setting $N := 1 = 4(1) - 3$, $W := W_1 := \Omega$, $W_0 := \psi(\Omega)$, and $g_1 := \psi$ satisfies $P(1)$. (In particular, when $m = 1$, every $C^p$-diffeomorphism on $\Omega \subseteq \mathbb{R}$ modifies at most $k = 1$ coordinate and factors with $N = 1$.)

- **Inductive Step ($k - 1 \to k$, with $2 \le k \le m$):** Fix $k \in \{2, \dots, m\}$ (which implies $m \ge 2$) and assume $P(k - 1)$ holds. Let $\Omega \subseteq \mathbb{R}^m$ be open, let $x_0 \in \Omega$, and let $\psi : \Omega \to \psi(\Omega) \subseteq \mathbb{R}^m$ be a $C^p$-diffeomorphism modifying at most a subset $S \subseteq \{1, \dots, m\}$ with $|S| \le k$. If $|S| \le k - 1$, then $P(k - 1)$ supplies a factorization of length $N \le 4(k - 1) - 3 < 4k - 3$. Assume henceforth that $|S| = k \ge 2$. List the elements of $S$ in strictly increasing order as $1 \le i_1 < i_2 < \cdots < i_k \le m$, and list the complementary indices $\{1, \dots, m\} \setminus S$ (if $k < m$) in strictly increasing order as $r_1 < \dots < r_{m-k}$.

  Because $\psi : \Omega \to \psi(\Omega)$ is a $C^p$-diffeomorphism ($p \ge 1$), [[Proof of Continuous Partial Derivatives Imply Differentiability]] and [[Proof of the Derivative of an Inverse Mapping Between Euclidean Spaces]] guarantee $\det J_\psi(x_0) \neq 0$. For every $r \in \{1, \dots, m\} \setminus S$ and $x \in \Omega$, $\psi^r(x) = x^r$ gives $\frac{\partial \psi^r}{\partial x^j}(x_0) = \delta_{r, j}$. Define the $k$-by-$k$ submatrix:
  $$
  \begin{gather}
  M := \left(\frac{\partial \psi^{i_a}}{\partial x^{i_b}}(x_0)\right)_{a, b = 1}^k \in \mathbb{R}^{k, k}. \tag{7}
  \end{gather}
  $$
  If $k = m$, then $M = J_\psi(x_0)$ and $\det M = \det J_\psi(x_0) \neq 0$. If $2 \le k < m$, reordering both the rows and the columns of $J_\psi(x_0)$ by the identical permutation $(i_1, \dots, i_k, r_1, \dots, r_{m-k})$ transforms $J_\psi(x_0)$ into the block upper-triangular matrix $\begin{pmatrix} M & B \\ 0 & I_{m-k} \end{pmatrix}$ (whose bottom-left $(m - k)$-by-$k$ entries equal $\delta_{r_s, i_b} = 0$ and bottom-right entries equal $\delta_{r_s, r_t}$). Applying Column Permutation Scaling ([[Proof of Elementary Row and Column Operations on Determinants]]) to the columns and, via [[Proof of Determinant of Transpose, Dual, and Adjoint]], the identical sign factor to the rows, together with [[Proof of Determinant of Upper-Triangular and Block Upper-Triangular Matrices]], yields $\det J_\psi(x_0) = \bigl(\operatorname{sign}\bigr)^2 (\det M)(\det I_{m-k}) = \det M \neq 0$.

  Because $\det M \neq 0$, [[Proof of Invertibility Criterion and Inverse Determinant Identity]] and [[Proof of Square-Matrix Rank and Injectivity Equivalences]] guarantee that the $k$ rows of $M$ are linearly independent in $\mathbb{R}^{1, k}$. Consequently, the first $k - 1$ rows of $M$ (corresponding to indices $i_1, \dots, i_{k-1}$) form a linearly independent list in $\mathbb{R}^{1, k}$, so the $(k - 1)$-by-$k$ submatrix $M' \in \mathbb{R}^{k-1, k}$ formed by these rows has row rank $k - 1$. By [[Proof of Equality of Column Rank and Row Rank]], the column space $\operatorname{span}(M'_{\cdot, 1}, \dots, M'_{\cdot, k}) \subseteq \mathbb{R}^{k-1, 1}$ has dimension $k - 1 = \dim \mathbb{R}^{k-1, 1}$, and by [[Proof that Every Spanning List Contains a Basis]], $k - 1$ columns of $M'$ form a linearly independent basis of $\mathbb{R}^{k-1, 1}$. Let $s \in \{1, \dots, k\}$ denote the single omitted column position, so the $(k - 1)$-by-$(k - 1)$ submatrix $M'' \in \mathbb{R}^{k-1, k-1}$ formed by rows $(i_1, \dots, i_{k-1})$ and columns $S \setminus \{i_s\}$ has linearly independent columns and therefore $\det M'' \neq 0$ by [[Proof of Square-Matrix Rank and Injectivity Equivalences]] and [[Proof of Invertibility Criterion and Inverse Determinant Identity]].

  Now normalize the pivot position to $S \setminus \{i_k\}$:
  - If $s < k$, set $\tau := \tau_{i_s, i_k} : \mathbb{R}^m \to \mathbb{R}^m$, $\widetilde{\Omega} := \tau(\Omega)$, $\tilde{x}_0 := \tau(x_0)$, and $\tilde{\psi} := \psi \circ \tau|_{\widetilde{\Omega}} : \widetilde{\Omega} \to \psi(\Omega)$. Because $\tau = \tau^{-1}$ is a linear $C^\infty$-diffeomorphism, $\widetilde{\Omega}$ is open in $\mathbb{R}^m$ and $\tilde{\psi}$ is a $C^p$-diffeomorphism (by $C^p$-composition closure in Part 1 of [[Proof of the Implicit Function Theorem]] for finite $p \in \mathbb{N}$, and Part 1 of [[Proof of Higher-Order Smoothness and Second Derivative of Implicit Mappings]] for $p = \infty$). Moreover, for every $r \notin S$ and $z \in \widetilde{\Omega}$, $\tilde{\psi}^r(z) = \psi^r(\tau(z)) = (\tau(z))^r = z^r$, and by Part 1 of [[Proof of the Jacobi Matrix, Componentwise, and Differential-Invariance Chain Rule]], $J_{\tilde{\psi}}(\tilde{x}_0) = J_\psi(x_0) J_\tau(\tilde{x}_0)$ swaps columns $i_s$ and $i_k$ of $J_\psi(x_0)$.
  - If $s = k$, set $\tau := \operatorname{id}_{\mathbb{R}^m}$, $\widetilde{\Omega} := \Omega$, $\tilde{x}_0 := x_0$, and $\tilde{\psi} := \psi$.

  In both cases, $\tilde{\psi}\bigl(\tau(x)\bigr) = \psi(x)$ for all $x \in \Omega$, and the $(k - 1)$-by-$(k - 1)$ submatrix $\widetilde{M} := \bigl(\partial_{i_b} \tilde{\psi}^{i_a}(\tilde{x}_0)\bigr)_{a, b = 1}^{k-1}$ equals $M''$ up to at most one column permutation, so Part (b) of [[Proof of Elementary Row and Column Operations on Determinants]] guarantees $|\det \widetilde{M}| = |\det M''| \neq 0$.

  Define $g : \widetilde{\Omega} \to \mathbb{R}^m$ by:
  $$
  \begin{gather}
  g^{i_a}(z) := \tilde{\psi}^{i_a}(z) \quad \bigl(a \in \{1, \dots, k - 1\}\bigr), \qquad g^j(z) := z^j \quad \bigl(j \in \{1, \dots, m\} \setminus \{i_1, \dots, i_{k-1}\}\bigr). \tag{8}
  \end{gather}
  $$
  Because each component of $g$ in step 8 is either a component of $\tilde{\psi} \in C^p(\widetilde{\Omega}, \mathbb{R}^m)$ or a coordinate projection ($C^\infty$), $g \in C^p(\widetilde{\Omega}, \mathbb{R}^m)$. Permuting both the rows and columns of $J_g(\tilde{x}_0)$ into the order $(i_1, \dots, i_{k-1}, i_k, r_1, \dots, r_{m-k})$ produces the block upper-triangular matrix $\begin{pmatrix} \widetilde{M} & B' \\ 0 & I_{m - k + 1} \end{pmatrix}$, whence [[Proof of Elementary Row and Column Operations on Determinants]] and [[Proof of Determinant of Upper-Triangular and Block Upper-Triangular Matrices]] yield $\det J_g(\tilde{x}_0) = \det \widetilde{M} \neq 0$. Applying [[Proof of the Inverse Function Theorem in R^m]] to $g$ at $\tilde{x}_0 \in \widetilde{\Omega}$ provides an open neighborhood $U_g \subseteq \widetilde{\Omega}$ of $\tilde{x}_0$ and an open neighborhood $V_g := g(U_g) \subseteq \mathbb{R}^m$ of $u_0 := g(\tilde{x}_0)$ such that $g|_{U_g} : U_g \to V_g$ is a $C^p$-diffeomorphism.

  Because $\tilde{\psi} : \widetilde{\Omega} \to \psi(\Omega)$ is a $C^p$-diffeomorphism, the image $\tilde{\psi}(U_g) = \bigl((\tilde{\psi})^{-1}\bigr)^{-1}(U_g)$ is open in $\mathbb{R}^m$ and $\tilde{\psi}|_{U_g} : U_g \to \tilde{\psi}(U_g)$ is a $C^p$-diffeomorphism. Define:
  $$
  \begin{gather}
  h := \tilde{\psi}|_{U_g} \circ \bigl(g|_{U_g}\bigr)^{-1} : V_g \longrightarrow \tilde{\psi}(U_g). \tag{9}
  \end{gather}
  $$
  By $C^p$-composition closure (Part 1 of [[Proof of the Implicit Function Theorem]] and Part 1 of [[Proof of Higher-Order Smoothness and Second Derivative of Implicit Mappings]]), $h$ in step 9 is a $C^p$-diffeomorphism between open sets. For every $u \in V_g$, setting $z := (g|_{U_g})^{-1}(u) \in U_g$ gives $u = g(z)$; substituting step 8 into step 9 produces $h^{i_a}(u) = \tilde{\psi}^{i_a}(z) = g^{i_a}(z) = u^{i_a}$ for all $a \in \{1, \dots, k - 1\}$ and $h^r(u) = \tilde{\psi}^r(z) = z^r = g^r(z) = u^r$ for all $r \in \{1, \dots, m\} \setminus S$. Hence $h$ modifies at most the single coordinate $i_k$, making $h : V_g \to \tilde{\psi}(U_g)$ an elementary $C^p$-diffeomorphism.

  Because $g|_{U_g} : U_g \to V_g$ is a $C^p$-diffeomorphism modifying at most the $k - 1$ coordinates $\{i_1, \dots, i_{k-1}\}$, applying the induction hypothesis $P(k - 1)$ at $\tilde{x}_0 \in U_g$ produces $M_g \in \mathbb{N}$ with $M_g \le 4(k - 1) - 3$, an open neighborhood $\widetilde{W} \subseteq U_g$ of $\tilde{x}_0$, open sets $\widetilde{W}_{M_g} := \widetilde{W}, \widetilde{W}_{M_g - 1}, \dots, \widetilde{W}_0 := g(\widetilde{W}) \subseteq V_g$, and elementary $C^p$-diffeomorphisms $\tilde{g}_q : \widetilde{W}_q \to \widetilde{W}_{q-1}$ ($q \in \{1, \dots, M_g\}$) satisfying $g(z) = (\tilde{g}_1 \circ \cdots \circ \tilde{g}_{M_g})(z)$ on $\widetilde{W}$.

  Assemble the composable chain of elementary $C^p$-diffeomorphisms along the orbit of $x_0$:
  - When $s = k$: set $N := 1 + M_g$, $h_1 := h : V_g \to \tilde{\psi}(U_g)$, and $h_{1+q} := \tilde{g}_q : \widetilde{W}_q \to \widetilde{W}_{q-1}$ ($q \in \{1, \dots, M_g\}$). Here $N \le 1 + 4(k - 1) - 3 = 4k - 6 < 4k - 3$.
  - When $s < k$: set $N := M_g + 4$, $h_1 := h : V_g \to \tilde{\psi}(U_g)$, $h_{1+q} := \tilde{g}_q : \widetilde{W}_q \to \widetilde{W}_{q-1}$ ($q \in \{1, \dots, M_g\}$), $h_{M_g + 2} := e_1 : \mathbb{R}^m \to \mathbb{R}^m$, $h_{M_g + 3} := e_2 : \mathbb{R}^m \to \mathbb{R}^m$, and $h_{M_g + 4} := e_3 : \mathbb{R}^m \to \mathbb{R}^m$ from step 1 (with $a = i_s$, $b = i_k$), so that $h_{M_g + 2} \circ h_{M_g + 3} \circ h_{M_g + 4} = \tau_{i_s, i_k}$ by step 2. Here $N \le (4(k - 1) - 3) + 4 = 4k - 3$.

  In both cases, the orbit of $x_0$ passes through $\tau(x_0) = \tilde{x}_0 \in \widetilde{W}_{M_g}$ and $g(\tilde{x}_0) \in g(\widetilde{W}) = \widetilde{W}_0 \subseteq V_g$. Applying the domain-chaining construction of step 5 and step 6 yields an open neighborhood $W := W_N$ of $x_0$, open sets $W_N, W_{N-1}, \dots, W_0$, and elementary $C^p$-diffeomorphisms $g_r : W_r \to W_{r-1}$ ($r \in \{1, \dots, N\}$). Every $x \in W$ satisfies $\tau(x) \in \widetilde{W} \subseteq U_g \subseteq \widetilde{\Omega} = \tau(\Omega)$, so $x = \tau(\tau(x)) \in \Omega$ (thus $W \subseteq \Omega$), and combining step 2, step 8, and step 9 yields:
  $$
  \begin{gather}
  (g_1 \circ g_2 \circ \cdots \circ g_N)(x) = (h \circ \tilde{g}_1 \circ \cdots \circ \tilde{g}_{M_g} \circ \tau)(x) = (h \circ g \circ \tau)(x) = \tilde{\psi}(\tau(x)) = \psi(x) \qquad \text{for all } x \in W, \tag{10}
  \end{gather}
  $$
  with $W_0 = (g_1 \circ \cdots \circ g_N)(W) = \psi(W)$ and $N \le 4k - 3$, completing the inductive step.

By [[Proof that Induction Works]], $P(k)$ holds for every $k \in \{1, \dots, m\}$. Specializing $P(m)$ to $\Omega := G$, $\psi := f$, and $S := \{1, \dots, m\}$ produces step 10 for $f$ on an open neighborhood $W \subseteq G$ of $x_0$ with $N = 1$ when $m = 1$ and $N \le 4m - 3$ in general.

$$\textbf{Q.E.D.}$$
