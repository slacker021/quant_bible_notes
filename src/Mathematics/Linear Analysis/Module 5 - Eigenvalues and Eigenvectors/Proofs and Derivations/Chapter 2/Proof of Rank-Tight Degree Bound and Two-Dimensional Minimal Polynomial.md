---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, and let $T \in \mathcal{L}(V)$ be a linear operator on $V$ with [[Proof of Existence, Uniqueness, and Degree Bound of the Minimal Polynomial|minimal polynomial]] $p_T \in \mathcal{P}(\mathbb{F})$. Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ (a [[Proof of Algebraic Properties of Fn|coordinate space]]) with $T(x_1, x_2) := (x_1 + x_2, 0_{\mathbb{F}})$—where $\dim \operatorname{range} T = 1$, $\deg p_T = 2 \le 1 + 1$, and $\mathcal{M}(T) = \begin{pmatrix} 1_{\mathbb{F}} & 1_{\mathbb{F}} \\ 0_{\mathbb{F}} & 0_{\mathbb{F}} \end{pmatrix}$ yields $p_T(z) = z^2 - z$—supplies an explicit non-degenerate witness satisfying both parts simultaneously.

---
### Part 1 (Rank-Tight Bound $\deg p_T \le 1 + \dim \operatorname{range} T$)
Set $U := \operatorname{range} T$. Because [[Proof of Canonical Invariant Subspaces of a Linear Operator|the range is $T$-invariant]], $U$ is a $T$-invariant subspace of $V$; by [[Proof of Monotonicity of Subspace Dimension|monotonicity of subspace dimension]], $U$ is finite-dimensional, and the [[Proof of Canonical Invariant Subspaces of a Linear Operator|restriction to an invariant subspace]] gives $T|_U \in \mathcal{L}(U)$. Let $q := p_{T|_U} \in \mathcal{P}(\mathbb{F})$ be the minimal polynomial of $T|_U$. By the [[Proof of Existence, Uniqueness, and Degree Bound of the Minimal Polynomial|degree bound on the minimal polynomial]] applied to $T|_U \in \mathcal{L}(U)$:
$$
\begin{gather}
\deg q \le \dim U = \dim \operatorname{range} T. \tag{1}
\end{gather}
Define $r \in \mathcal{P}(\mathbb{F})$ by $r(z) := z q(z)$ for all $z \in \mathbb{F}$. Because $q$ is monic, [[Proof of Degree Arithmetic and Integral-Domain Property of Polynomials|polynomial degree arithmetic]] guarantees that $r$ is monic and $\deg r = 1 + \deg q$. For every vector $v \in V$, $Tv \in \operatorname{range} T = U$; using [[Proof of Algebraic Properties of Operator Polynomial Evaluation|multiplicativity of operator polynomial evaluation]] and the identity $(T|_U)^k u = T^k u$ for all $u \in U$ and $k \ge 0$ from [[Proof of Minimal Polynomial Divisibility for Restrictions and Quotients|restriction polynomial evaluation]] gives:
$$
\begin{gather}
r(T)v = q(T)(Tv) = q(T|_U)(Tv) = 0_{\mathcal{L}(U)}(Tv) = 0_V. \tag{2}
\end{gather}
Because step 2 holds for every $v \in V$, $r(T) = 0_{\mathcal{L}(V)}$. By the [[Proof of Divisibility Characterization of Annihilating Polynomials|divisibility characterization of annihilating polynomials]], $p_T$ divides $r$ in $\mathcal{P}(\mathbb{F})$, whence step 1 yields:
$$
\begin{gather}
\deg p_T \le \deg r = 1 + \deg q \le 1 + \dim \operatorname{range} T. \tag{3}
\end{gather}

---
### Part 2 (Two-Dimensional Annihilator and Explicit Minimal Polynomial)
Assume $\dim V = 2$ and let $v_1, v_2$ be a basis of $V$ with respect to which $\mathcal{M}(T) = \begin{pmatrix} a & c \\ b & d \end{pmatrix}$ ($a, b, c, d \in \mathbb{F}$). By the [[Chapter 3 - Matrices|matrix of a linear operator]] and [[Proof of Columns of Matrix of a Linear Map as Basis Image Coordinates|its columns as basis image coordinates]]:
$$
\begin{gather}
Tv_1 = a v_1 + b v_2 \qquad \text{and} \qquad Tv_2 = c v_1 + d v_2. \tag{4}
\end{gather}
Applying $T$ to both equations of step 4 via linearity of $T$ gives:
$$
\begin{align}
T^2 v_1 &= T(a v_1 + b v_2) = a(a v_1 + b v_2) + b(c v_1 + d v_2) = (a^2 + bc)v_1 + b(a + d)v_2, \tag{5} \\[2mm]
T^2 v_2 &= T(c v_1 + d v_2) = c(a v_1 + b v_2) + d(c v_1 + d v_2) = c(a + d)v_1 + (bc + d^2)v_2. \tag{6}
\end{align}
$$
Define $q(z) := z^2 - (a + d)z + (ad - bc) \in \mathcal{P}(\mathbb{F})$, so $q(T) = T^2 - (a + d)T + (ad - bc)I_V$. Evaluating $q(T)$ on $v_1$ and $v_2$ using step 4, step 5, and step 6 yields:
$$
\begin{align}
q(T)v_1 &= \big((a^2 + bc) - a(a + d) + ad - bc\big)v_1 + \big(b(a + d) - b(a + d)\big)v_2 = 0_{\mathbb{F}} v_1 + 0_{\mathbb{F}} v_2 = 0_V, \tag{7} \\[2mm]
q(T)v_2 &= \big(c(a + d) - c(a + d)\big)v_1 + \big((bc + d^2) - d(a + d) + ad - bc\big)v_2 = 0_{\mathbb{F}} v_1 + 0_{\mathbb{F}} v_2 = 0_V. \tag{8}
\end{align}
$$
Because $q(T)$ vanishes on both vectors of the basis $v_1, v_2$ of $V$ by step 7 and step 8, the [[Proof of the Linear Map Lemma|Linear Map Lemma]] establishes:
$$
\begin{gather}
T^2 - (a + d)T + (ad - bc)I_V = q(T) = 0_{\mathcal{L}(V)}. \tag{9}
\end{gather}

Now determine $p_T$. Because $\dim V = 2 \ge 1$, $I_V \neq 0_{\mathcal{L}(V)}$, so $\deg p_T \ge 1$. By step 9 and the [[Proof of Divisibility Characterization of Annihilating Polynomials|divisibility characterization of annihilating polynomials]], $p_T$ divides the monic degree-$2$ polynomial $q$, forcing $\deg p_T \in \{1, 2\}$.
- **Case 1 ($b = c = 0_{\mathbb{F}}$ and $a = d$):** Then step 4 becomes $Tv_1 = a v_1$ and $Tv_2 = a v_2$, so $(T - a I_V)v_1 = (T - a I_V)v_2 = 0_V$. By the [[Proof of the Linear Map Lemma|Linear Map Lemma]], $T - a I_V = 0_{\mathcal{L}(V)}$. Because $z - a$ is monic of degree $1$ and $\deg p_T \ge 1$, uniqueness of the minimal polynomial gives $p_T(z) = z - a$.
- **Case 2 (not both $b = c = 0_{\mathbb{F}}$ and $a = d$):** Suppose for contradiction that $\deg p_T = 1$, so $p_T(z) = z - \lambda$ for some $\lambda \in \mathbb{F}$. Then $T - \lambda I_V = 0_{\mathcal{L}(V)}$, i.e., $T = \lambda I_V$, so $Tv_1 = \lambda v_1 + 0_{\mathbb{F}} v_2$ and $Tv_2 = 0_{\mathbb{F}} v_1 + \lambda v_2$. By [[Proof of the Unique Representation Criterion for a Basis|unique basis representation]] applied to step 4, this forces $a = d = \lambda$ and $b = c = 0_{\mathbb{F}}$, contradicting the hypothesis of Case 2. Hence $\deg p_T = 2 = \deg q$. Because both $p_T$ and $q$ are monic polynomials of degree $2$ with $p_T \mid q$, $p_T = q = z^2 - (a + d)z + (ad - bc)$.
$$\textbf{Q.E.D.}$$
