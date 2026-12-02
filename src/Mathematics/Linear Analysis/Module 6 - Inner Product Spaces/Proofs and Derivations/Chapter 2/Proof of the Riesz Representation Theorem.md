---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be a finite-dimensional inner product space over $\mathbb{F}$ with dimension $n := \dim V \ge 0$, unique additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), inner product $\langle \cdot, \cdot \rangle$, and induced norm $\|\cdot\|$ ([[Chapter 1 - Inner Products and Norms]]), and let $\varphi \in V' := \mathcal{L}(V, \mathbb{F})$ be a linear functional on $V$ ([[Chapter 1 - Vector Space of Linear Maps]], [[Chapter 2 - Orthonormal Bases]]). Taking $V = \mathbb{F}^3$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with the Euclidean inner product and $\varphi(z_1, z_2, z_3) := 2z_1 - 5z_2 + z_3$—for which $v := (2, -5, 1) \in \mathbb{F}^3$ is the unique vector satisfying $\langle z, v \rangle = 2z_1 - 5z_2 + z_3 = \varphi(z)$ for all $z \in \mathbb{F}^3$—supplies an explicit non-degenerate **Non-Vacuity Witness** satisfying all hypotheses.

---
### Boundary Case ($\dim V = 0$)
Suppose $\dim V = 0$. Then $V = \{0_V\}$ ([[Proof of Uniqueness of Basis Classification]]), so $v = 0_V$ is the sole element of $V$, making uniqueness immediate. For the only vector $u = 0_V \in V$, Proposition 1 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]] yields $\varphi(0_V) = 0_{\mathbb{F}}$, while definiteness of the inner product ([[Chapter 1 - Inner Products and Norms]]) gives $\langle 0_V, 0_V \rangle = 0_{\mathbb{F}}$. Thus $v = 0_V$ is the unique vector in $V$ satisfying $\varphi(u) = \langle u, v \rangle$ for every $u \in V$. Assume henceforth that $n := \dim V \ge 1$.

---
### Existence of a Representing Vector ($n \ge 1$)
By [[Proof of Existence of an Orthonormal Basis in Finite-Dimensional Spaces]], $V$ possesses an orthonormal basis $e_1, \dots, e_n$. Define the vector $v \in V$ by
$$
\begin{gather}
v := \sum_{k=1}^n \overline{\varphi(e_k)}\, e_k, \tag{1}
\end{gather}
$$
where $\overline{\lambda}$ denotes the complex conjugate of $\lambda$ when $\mathbb{F} = \mathbb{C}$ and $\overline{\lambda} := \lambda$ when $\mathbb{F} = \mathbb{R}$ ([[Proof of Algebraic and Modulus Identities for Complex Conjugation]]).

Let $u \in V$ be arbitrary. By [[Proof of Fourier Expansion, Parseval's Identity, and Inner-Product Coordinates]], $u$ expands in the orthonormal basis $e_1, \dots, e_n$ as
$$
\begin{gather}
u = \sum_{k=1}^n \langle u, e_k \rangle e_k. \tag{2}
\end{gather}
$$
Applying linearity of $\varphi$ (Proposition 3 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]]) to step 2 yields
$$
\begin{gather}
\varphi(u) = \varphi\!\left(\sum_{k=1}^n \langle u, e_k \rangle e_k\right) = \sum_{k=1}^n \langle u, e_k \rangle \varphi(e_k). \tag{3}
\end{gather}
$$
On the other hand, applying additivity and conjugate homogeneity in the second slot of $\langle \cdot, \cdot \rangle$ (parts (d) and (e) of [[Proof of Elementary Algebraic Properties of an Inner Product]]) to step 1, together with involutivity of conjugation ($\overline{\overline{z}} = z$ for all $z \in \mathbb{F}$, by item 1 of [[Proof of Algebraic and Modulus Identities for Complex Conjugation]] when $\mathbb{F} = \mathbb{C}$ and $\overline{x} = x$ when $\mathbb{F} = \mathbb{R}$), gives
$$
\begin{gather}
\langle u, v \rangle = \left\langle u, \sum_{k=1}^n \overline{\varphi(e_k)}\, e_k \right\rangle = \sum_{k=1}^n \overline{\overline{\varphi(e_k)}}\, \langle u, e_k \rangle = \sum_{k=1}^n \langle u, e_k \rangle \varphi(e_k). \tag{4}
\end{gather}
$$
Comparing step 3 and step 4 establishes $\varphi(u) = \langle u, v \rangle$ for every $u \in V$.

---
### Uniqueness of the Representing Vector ($n \ge 1$)
Suppose $v_1, v_2 \in V$ both satisfy $\varphi(u) = \langle u, v_1 \rangle = \langle u, v_2 \rangle$ for every $u \in V$. Using additivity and conjugate homogeneity in the second slot (parts (d) and (e) of [[Proof of Elementary Algebraic Properties of an Inner Product]]) with $\overline{-1_{\mathbb{F}}} = -1_{\mathbb{F}}$ yields, for every $u \in V$,
$$
\begin{gather}
0_{\mathbb{F}} = \langle u, v_1 \rangle - \langle u, v_2 \rangle = \langle u, v_1 - v_2 \rangle. \tag{5}
\end{gather}
$$
Evaluating step 5 at $u := v_1 - v_2 \in V$ gives $\langle v_1 - v_2, v_1 - v_2 \rangle = 0_{\mathbb{F}}$. By definiteness of the inner product ([[Chapter 1 - Inner Products and Norms]]), $v_1 - v_2 = 0_V$, whence $v_1 = v_2$ ([[Proof of Uniqueness of Additive Identity and Inverses]]).
$$\textbf{Q.E.D.}$$
