---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], let $V$ and $W$ be finite-dimensional inner product spaces over $\mathbb{F}$ with additive identities $0_V \in V$ and $0_W \in W$, inner products $\langle \cdot, \cdot \rangle_V$ and $\langle \cdot, \cdot \rangle_W$ (written $\langle \cdot, \cdot \rangle$ when unambiguous), and [[Chapter 1 - Inner Products and Norms|induced norms]] $\|\cdot\|$, let $S \in \mathcal{L}(V, W)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear map]], and let $(e_1, \dots, e_n)$ and $(f_1, \dots, f_m)$ be [[Chapter 2 - Orthonormal Bases|orthonormal bases]] of $V$ and $W$, respectively, where $n := \dim V \ge 0$ and $m := \dim W \ge 0$. Taking $V = \mathbb{R}^2$ and $W = \mathbb{R}^3$ with their Euclidean inner products, standard orthonormal bases $(e_1, e_2)$ and $(f_1, f_2, f_3)$, and $S(x_1, x_2) := (x_1, x_2, 0)$—which satisfies $\|S(x_1, x_2)\| = \|(x_1, x_2)\|$, $S^* S = I_{\mathbb{R}^2}$ with $S^*(y_1, y_2, y_3) = (y_1, y_2)$, $\langle Su, Sv \rangle = \langle u, v \rangle$, orthonormality of $(Se_1, Se_2) = ((1,0,0), (0,1,0))$, and orthonormality of the columns of $\mathcal{M}(S, (e_1, e_2), (f_1, f_2, f_3))$ in $\mathbb{R}^3$—supplies an explicit **Non-Vacuity Witness** satisfying all five conditions (a)–(e) simultaneously.

---
### Boundary Case ($\dim V = 0$)
If $n = \dim V = 0$, then [[Proof of Uniqueness of Basis Classification|$V = \{0_V\}$]] and $S = 0_{\mathcal{L}(\{0_V\}, W)}$. Then $\|S 0_V\| = 0 = \|0_V\|$, $S^* S = 0_{\mathcal{L}(\{0_V\})} = I_V$, $\langle S 0_V, S 0_V \rangle = 0 = \langle 0_V, 0_V \rangle$, the empty list $()$ mapped by $S$ is vacuously an orthonormal list in $W$, and the $m$-by-$0$ matrix $\mathcal{M}(S, (), (f_1, \dots, f_m))$ has no columns, which vacuously form an orthonormal list in $\mathbb{F}^m$. Thus all five conditions (a)–(e) hold simultaneously. Assume henceforth that $n \ge 1$.

---
### (a) $\implies$ (b): Isometry Implies $S^* S = I_V$
Suppose $S$ is an isometry, so $\|Sv\| = \|v\|$ for every $v \in V$. By the [[Proof of Algebraic Properties of the Adjoint|algebraic properties of the adjoint]], the operator $I_V - S^* S \in \mathcal{L}(V)$ satisfies
$$
(I_V - S^* S)^* = I_V^* - (S^* S)^* = I_V - S^* (S^*)^* = I_V - S^* S,
$$
so $I_V - S^* S$ is [[Chapter 1 - Self-Adjoint and Normal Operators|self-adjoint]]. For every $v \in V$, the defining property of the adjoint gives:
$$
\langle (I_V - S^* S)v, v \rangle = \langle v, v \rangle - \langle S^* S v, v \rangle = \|v\|^2 - \langle Sv, Sv \rangle = \|v\|^2 - \|Sv\|^2 = 0.
$$
Because $V$ is a nonzero finite-dimensional inner product space and $I_V - S^* S$ is self-adjoint, all preconditions of [[Proof of Real and Complex Quadratic-Form Vanishing for Self-Adjoint Operators|quadratic-form vanishing for self-adjoint operators]] hold, yielding $I_V - S^* S = 0_{\mathcal{L}(V)}$, and therefore $S^* S = I_V$.

---
### (b) $\implies$ (c): $S^* S = I_V$ Implies Preservation of Inner Products
Suppose $S^* S = I_V$. For arbitrary $u, v \in V$, the defining property of the adjoint yields:
$$
\langle Su, Sv \rangle = \langle S^* S u, v \rangle = \langle I_V u, v \rangle = \langle u, v \rangle.
$$

---
### (c) $\implies$ (d): Preservation of Inner Products Implies Orthonormal Image of Basis
Suppose $\langle Su, Sv \rangle = \langle u, v \rangle$ for all $u, v \in V$. Because $(e_1, \dots, e_n)$ is an orthonormal list in $V$, for all $j, k \in \{1, \dots, n\}$:
$$
\langle Se_j, Se_k \rangle = \langle e_j, e_k \rangle = \begin{cases} 1 & \text{if } j = k, \\ 0 & \text{if } j \neq k. \end{cases}
$$
Thus $(Se_1, \dots, Se_n)$ is an orthonormal list in $W$.

---
### (d) $\implies$ (e): Orthonormal Image Implies Orthonormal Matrix Columns
Suppose $(Se_1, \dots, Se_n)$ is an orthonormal list in $W$. Since $n \ge 1$, the nonzero vector $Se_1$ satisfies $\|Se_1\| = 1$, which forces $m = \dim W \ge 1$. Let $A := \mathcal{M}(S, (e_1, \dots, e_n), (f_1, \dots, f_m)) \in \mathbb{F}^{m \times n}$, and let $c_1, \dots, c_n \in \mathbb{F}^m$ denote the columns of $A$. By [[Proof of Columns of Matrix of a Linear Map as Basis Image Coordinates|the basis-image coordinate characterization of matrix columns]], $Se_k = \sum_{j=1}^m A_{j,k} f_j$ for each $k \in \{1, \dots, n\}$. Using sesquilinearity of $\langle \cdot, \cdot \rangle_W$ and orthonormality of $(f_1, \dots, f_m)$, for all $k, r \in \{1, \dots, n\}$:
$$
\begin{gather}
\langle c_k, c_r \rangle_{\mathbb{F}^m} = \sum_{j=1}^m A_{j,k} \overline{A_{j,r}} = \sum_{j=1}^m \sum_{i=1}^m A_{j,k} \overline{A_{i,r}} \langle f_j, f_i \rangle_W = \left\langle \sum_{j=1}^m A_{j,k} f_j, \, \sum_{i=1}^m A_{i,r} f_i \right\rangle_W = \langle Se_k, Se_r \rangle_W. \tag{1}
\end{gather}
$$
Because $(Se_1, \dots, Se_n)$ is an orthonormal list in $W$, step 1 evaluates to $1$ if $k = r$ and $0$ if $k \neq r$. Hence $(c_1, \dots, c_n)$ is an orthonormal list in $\mathbb{F}^m$ with respect to the Euclidean inner product.

---
### (e) $\implies$ (a): Orthonormal Matrix Columns Imply Isometry
Suppose the columns $c_1, \dots, c_n$ of $A := \mathcal{M}(S, (e_1, \dots, e_n), (f_1, \dots, f_m))$ form an orthonormal list in $\mathbb{F}^m$ with respect to the Euclidean inner product (which forces $m \ge 1$ since $n \ge 1$ and $\|c_1\| = 1$). By step 1, $\langle Se_k, Se_r \rangle_W = \langle c_k, c_r \rangle_{\mathbb{F}^m}$ equals $1$ if $k = r$ and $0$ if $k \neq r$, so $(Se_1, \dots, Se_n)$ is an orthonormal list in $W$.

Let $v \in V$ be arbitrary. Because $(e_1, \dots, e_n)$ is an orthonormal basis of $V$, [[Proof of Fourier Expansion, Parseval's Identity, and Inner-Product Coordinates|Fourier expansion and Parseval's identity]] give:
$$
\begin{gather}
v = \sum_{k=1}^n \langle v, e_k \rangle_V e_k \qquad \text{and} \qquad \|v\|^2 = \sum_{k=1}^n |\langle v, e_k \rangle_V|^2. \tag{2}
\end{gather}
$$
Applying the linear map $S$ to the expansion in step 2 yields $Sv = \sum_{k=1}^n \langle v, e_k \rangle_V Se_k$. Because $(Se_1, \dots, Se_n)$ is an orthonormal list in $W$, sesquilinearity of $\langle \cdot, \cdot \rangle_W$ and step 2 produce:
$$
\|Sv\|^2 = \left\langle \sum_{k=1}^n \langle v, e_k \rangle_V Se_k, \, \sum_{r=1}^n \langle v, e_r \rangle_V Se_r \right\rangle_W = \sum_{k=1}^n \sum_{r=1}^n \langle v, e_k \rangle_V \overline{\langle v, e_r \rangle_V} \langle Se_k, Se_r \rangle_W = \sum_{k=1}^n |\langle v, e_k \rangle_V|^2 = \|v\|^2.
$$
Taking nonnegative square roots gives $\|Sv\| = \|v\|$ for every $v \in V$, so $S$ is an isometry.
$$\textbf{Q.E.D.}$$