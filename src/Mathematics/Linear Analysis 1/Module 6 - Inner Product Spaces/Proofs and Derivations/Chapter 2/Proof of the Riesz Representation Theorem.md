---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional inner product space over $\mathbb{F}$ with dimension $n := \dim V \ge 0$, [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, [[Chapter 1 - Inner Products and Norms|inner product]] $\langle \cdot, \cdot \rangle$, and induced norm $\|\cdot\|$, and let $\varphi \in V' := \mathcal{L}(V, \mathbb{F})$ be a [[Chapter 2 - Orthonormal Bases|linear functional]] on $V$ (an element of the [[Chapter 1 - Vector Space of Linear Maps|space of linear maps]]). Taking the [[Proof of Algebraic Properties of Fn|coordinate space]] $V = \mathbb{F}^3$ over $\mathbb{F}$ with the Euclidean inner product and $\varphi(z_1, z_2, z_3) := 2z_1 - 5z_2 + z_3$—for which $v := (2, -5, 1) \in \mathbb{F}^3$ is the unique vector satisfying $\langle z, v \rangle = 2z_1 - 5z_2 + z_3 = \varphi(z)$ for all $z \in \mathbb{F}^3$—supplies an explicit non-degenerate **Non-Vacuity Witness** satisfying all hypotheses.

---
### Boundary Case ($\dim V = 0$)
Suppose $\dim V = 0$. By [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|existence of a basis]] and [[Proof of Invariance of Basis Length|invariance of basis length]], the empty list $()$ is the unique basis of $V$, and [[Proof that Span is the Smallest Containing Subspace|the span characterization]] yields $V = \operatorname{span}(()) = \{0_V\}$, so $v = 0_V$ is the sole element of $V$, making uniqueness immediate. For the only vector $u = 0_V \in V$, [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]] yields $\varphi(0_V) = 0_{\mathbb{F}}$, while [[Chapter 1 - Inner Products and Norms|definiteness of the inner product]] gives $\langle 0_V, 0_V \rangle = 0_{\mathbb{F}}$. Thus $v = 0_V$—matching the empty sum $\sum_{k=1}^0 \overline{\varphi(e_k)}\,e_k = 0_V$ for the empty orthonormal basis $()$—is the unique vector in $V$ satisfying $\varphi(u) = \langle u, v \rangle$ for every $u \in V$. Assume henceforth that $n := \dim V \ge 1$.

---
### Existence of a Representing Vector ($n \ge 1$)
By [[Proof of Existence of an Orthonormal Basis in Finite-Dimensional Spaces|the existence of an orthonormal basis in finite-dimensional spaces]], $V$ possesses at least one orthonormal basis. Let $e_1, \dots, e_n$ be an arbitrary orthonormal basis of $V$, and define the vector $v \in V$ by
$$
\begin{gather}
v := \sum_{k=1}^n \overline{\varphi(e_k)}\, e_k, \tag{1}
\end{gather}
$$
where $\overline{\lambda}$ denotes the [[Proof of Algebraic and Modulus Identities for Complex Conjugation|complex conjugate]] of $\lambda$ when $\mathbb{F} = \mathbb{C}$ and $\overline{\lambda} := \lambda$ when $\mathbb{F} = \mathbb{R}$.

Let $u \in V$ be arbitrary. By [[Proof of Fourier Expansion, Parseval's Identity, and Inner-Product Coordinates|the Fourier expansion]], $u$ expands in the orthonormal basis $e_1, \dots, e_n$ as
$$
\begin{gather}
u = \sum_{k=1}^n \langle u, e_k \rangle e_k. \tag{2}
\end{gather}
$$
Applying [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|linearity]] of $\varphi$ to step 2 yields
$$
\begin{gather}
\varphi(u) = \varphi\!\left(\sum_{k=1}^n \langle u, e_k \rangle e_k\right) = \sum_{k=1}^n \langle u, e_k \rangle \varphi(e_k). \tag{3}
\end{gather}
$$
On the other hand, applying [[Proof of Elementary Algebraic Properties of an Inner Product|additivity and conjugate homogeneity in the second slot]] of $\langle \cdot, \cdot \rangle$ to step 1, together with [[Proof of Algebraic and Modulus Identities for Complex Conjugation|involutivity of conjugation]] ($\overline{\overline{z}} = z$ for all $z \in \mathbb{F}$ when $\mathbb{F} = \mathbb{C}$ and $\overline{x} = x$ when $\mathbb{F} = \mathbb{R}$), gives
$$
\begin{gather}
\langle u, v \rangle = \left\langle u, \sum_{k=1}^n \overline{\varphi(e_k)}\, e_k \right\rangle = \sum_{k=1}^n \overline{\overline{\varphi(e_k)}}\, \langle u, e_k \rangle = \sum_{k=1}^n \langle u, e_k \rangle \varphi(e_k). \tag{4}
\end{gather}
$$
Comparing step 3 and step 4 establishes $\varphi(u) = \langle u, v \rangle$ for every $u \in V$.

---
### Uniqueness of the Representing Vector ($n \ge 1$)
Suppose $v_1, v_2 \in V$ both satisfy $\varphi(u) = \langle u, v_1 \rangle = \langle u, v_2 \rangle$ for every $u \in V$. Using [[Proof of Elementary Algebraic Properties of an Inner Product|additivity and conjugate homogeneity in the second slot]] with $\overline{-1_{\mathbb{F}}} = -1_{\mathbb{F}}$ yields, for every $u \in V$,
$$
\begin{gather}
0_{\mathbb{F}} = \langle u, v_1 \rangle - \langle u, v_2 \rangle = \langle u, v_1 - v_2 \rangle. \tag{5}
\end{gather}
$$
Evaluating step 5 at $u := v_1 - v_2 \in V$ gives $\langle v_1 - v_2, v_1 - v_2 \rangle = 0_{\mathbb{F}}$. By [[Chapter 1 - Inner Products and Norms|definiteness of the inner product]], $v_1 - v_2 = 0_V$; adding $v_2$ to both sides yields $v_1 = v_2$. Because $e_1, \dots, e_n$ in step 1 was an arbitrary orthonormal basis of $V$, uniqueness ensures that step 1 produces the same unique representing vector $v$ for every orthonormal basis of $V$.
$$\textbf{Q.E.D.}$$
