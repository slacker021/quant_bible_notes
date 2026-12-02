---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be a finite-dimensional inner product space over $\mathbb{F}$ of dimension $n := \dim V \ge 0$ with unique additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), inner product $\langle \cdot, \cdot \rangle$, and induced norm $\|\cdot\|$ ([[Chapter 1 - Inner Products and Norms]]), and let $V' := \mathcal{L}(V, \mathbb{F})$ denote the dual space of $V$ ([[Chapter 6 - Duality]]). For each $v \in V$, define $\varphi_v : V \to \mathbb{F}$ by $\varphi_v(u) := \langle u, v \rangle$ for all $u \in V$, and define the correspondence $\Phi : V \to V'$ by $\Phi(v) := \varphi_v$. Taking $V = \mathbb{F}^2$ with the Euclidean inner product ([[Proof of Algebraic Properties of Fn]], [[Chapter 1 - Inner Products and Norms]]), standard orthonormal basis $e_1 = (1_{\mathbb{F}}, 0_{\mathbb{F}}), e_2 = (0_{\mathbb{F}}, 1_{\mathbb{F}})$, and $\varphi(z_1, z_2) := 3z_1 - 4z_2$—where $v = (3, -4)$ satisfies $\varphi_v = \varphi$ and $\varphi_{e_1}, \varphi_{e_2}$ satisfy $\varphi_{e_k}(e_j) = \delta_{jk}$—supplies an explicit non-degenerate **Non-Vacuity Witness** satisfying all parts simultaneously.

---
### Linearity of $\varphi_v$, Injectivity of $v \mapsto \varphi_v$, and Scalar Scaling Behavior
First verify that $\varphi_v \in V'$ for every $v \in V$. For arbitrary $u_1, u_2, u \in V$ and $\lambda \in \mathbb{F}$, linearity in the first slot of the inner product ([[Chapter 1 - Inner Products and Norms]]) gives
$$
\begin{align}
\varphi_v(u_1 + u_2) &= \langle u_1 + u_2, v \rangle = \langle u_1, v \rangle + \langle u_2, v \rangle = \varphi_v(u_1) + \varphi_v(u_2), \tag{1} \\
\varphi_v(\lambda u) &= \langle \lambda u, v \rangle = \lambda \langle u, v \rangle = \lambda \varphi_v(u). \tag{2}
\end{align}
$$
Thus $\varphi_v \in \mathcal{L}(V, \mathbb{F}) = V'$, so $\Phi : V \to V'$ is well-defined.

Next check additivity and scalar scaling of $\Phi$. For any $v_1, v_2, u \in V$ and $\lambda \in \mathbb{F}$, parts (d) and (e) of [[Proof of Elementary Algebraic Properties of an Inner Product]] yield
$$
\begin{align}
\varphi_{v_1 + v_2}(u) &= \langle u, v_1 + v_2 \rangle = \langle u, v_1 \rangle + \langle u, v_2 \rangle = (\varphi_{v_1} + \varphi_{v_2})(u), \tag{3} \\
\varphi_{\lambda v_1}(u) &= \langle u, \lambda v_1 \rangle = \overline{\lambda}\langle u, v_1 \rangle = (\overline{\lambda}\varphi_{v_1})(u), \tag{4}
\end{align}
$$
where $\overline{\lambda}$ denotes the complex conjugate when $\mathbb{F} = \mathbb{C}$ and $\overline{\lambda} := \lambda$ when $\mathbb{F} = \mathbb{R}$ ([[Proof of Algebraic and Modulus Identities for Complex Conjugation]]). Consequently, $\Phi(v_1 + v_2) = \Phi(v_1) + \Phi(v_2)$ and $\Phi(\lambda v_1) = \overline{\lambda}\Phi(v_1)$. In particular, $\Phi$ is a linear map from $V$ to $V'$ when $\mathbb{F} = \mathbb{R}$, whereas over $\mathbb{F} = \mathbb{C}$ it is conjugate-linear ($\varphi_{\lambda v} = \overline{\lambda}\varphi_v$).

To prove injectivity of $\Phi$, suppose $v_1, v_2 \in V$ satisfy $\varphi_{v_1} = \varphi_{v_2}$. Then for every $u \in V$, equation 3 and equation 4 (with $\lambda = -1_{\mathbb{F}} = \overline{-1_{\mathbb{F}}}$) give
$$
0_{\mathbb{F}} = \varphi_{v_1}(u) - \varphi_{v_2}(u) = \langle u, v_1 \rangle - \langle u, v_2 \rangle = \langle u, v_1 - v_2 \rangle. \tag{5}
$$
Evaluating equation 5 at $u := v_1 - v_2 \in V$ gives $\langle v_1 - v_2, v_1 - v_2 \rangle = 0_{\mathbb{F}}$. By definiteness of the inner product ([[Chapter 1 - Inner Products and Norms]]), $v_1 - v_2 = 0_V$, whence $v_1 = v_2$ ([[Proof of Uniqueness of Additive Identity and Inverses]]). Hence $v \mapsto \varphi_v$ is injective.

---
### Basis-Free Surjectivity via Orthogonal Complements
Let $\varphi \in V'$ be arbitrary.
- **Boundary Case ($\dim V = 0$ or $\varphi = 0_{V'}$):** If $\varphi = 0_{V'}$, then for every $u \in V$, Proposition 1 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]] and [[Proof of Orthogonality Properties of the Zero Vector]] yield $\varphi_0(u) = \langle u, 0_V \rangle = 0_{\mathbb{F}} = \varphi(u)$, so $\varphi = \varphi_{0_V}$. Notice that if $\dim V = 0$, then $V = \{0_V\}$ ([[Proof of Uniqueness of Basis Classification]]) forces $\varphi = 0_{V'} = \varphi_{0_V}$ automatically.

Assume henceforth that $n = \dim V \ge 1$ and $\varphi \neq 0_{V'}$. Because $\varphi \neq 0_{V'}$, $\operatorname{null} \varphi \neq V$. Moreover, $\operatorname{null} \varphi$ is a subspace of $V$ ([[Proof that the Null Space Is a Subspace]]) and hence finite-dimensional ([[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional]]). By [[Proof of Direct-Sum Decomposition of a Subspace and Its Orthogonal Complement]] (or [[Proof of Codimension-One Decomposition for Nonzero Linear Functionals]] and [[Proof of Dimension of the Orthogonal Complement]], which give $\dim(\operatorname{null} \varphi)^\perp = 1$), $V = \operatorname{null} \varphi \oplus (\operatorname{null} \varphi)^\perp$. Since $\operatorname{null} \varphi \neq V$, it follows that $(\operatorname{null} \varphi)^\perp \neq \{0_V\}$.

Choose a nonzero vector $w \in (\operatorname{null} \varphi)^\perp$. Because $\operatorname{null} \varphi \cap (\operatorname{null} \varphi)^\perp = \{0_V\}$ ([[Proof of Elementary Properties of Orthogonal Complements]]), $w \notin \operatorname{null} \varphi$, so $\varphi(w) \neq 0_{\mathbb{F}}$. By definiteness and positivity of the inner product ([[Chapter 1 - Inner Products and Norms]]), $\|w\|^2 > 0$. Define
$$
v := \frac{\overline{\varphi(w)}}{\|w\|^2}\, w \in (\operatorname{null} \varphi)^\perp. \tag{6}
$$
Because $\varphi(w) \neq 0_{\mathbb{F}}$ implies $\overline{\varphi(w)} \neq 0_{\mathbb{F}}$ ([[Proof of Algebraic and Modulus Identities for Complex Conjugation]]) and $w \neq 0_V$, $v \neq 0_V$ and hence $\|v\|^2 > 0$. Taking the norm of equation 6 via homogeneity of the norm ([[Proof of Elementary Properties of the Induced Norm]]) and $|\overline{z}| = |z|$ ([[Proof of Algebraic and Modulus Identities for Complex Conjugation]]) yields
$$
\|v\| = \frac{|\overline{\varphi(w)}|}{\|w\|^2}\, \|w\| = \frac{|\varphi(w)|}{\|w\|}, \quad \text{whence} \quad \|v\|^2 = \frac{|\varphi(w)|^2}{\|w\|^2}. \tag{7}
$$
On the other hand, applying linearity of $\varphi$ to equation 6 and using $z\overline{z} = |z|^2$ ([[Proof of Algebraic and Modulus Identities for Complex Conjugation]]) gives
$$
\varphi(v) = \frac{\overline{\varphi(w)}}{\|w\|^2}\, \varphi(w) = \frac{|\varphi(w)|^2}{\|w\|^2} = \|v\|^2. \tag{8}
$$
Now let $u \in V$ be arbitrary. Because $\varphi(v) = \|v\|^2 \neq 0_{\mathbb{F}}$, $u$ decomposes as
$$
u = \left(u - \frac{\varphi(u)}{\varphi(v)} v\right) + \frac{\varphi(u)}{\|v\|^2} v. \tag{9}
$$
By linearity of $\varphi$,
$$
\varphi\!\left(u - \frac{\varphi(u)}{\varphi(v)} v\right) = \varphi(u) - \frac{\varphi(u)}{\varphi(v)}\varphi(v) = 0_{\mathbb{F}}, \tag{10}
$$
so $u - \frac{\varphi(u)}{\varphi(v)} v \in \operatorname{null} \varphi$. Since $v \in (\operatorname{null} \varphi)^\perp$, it follows that $\left\langle u - \frac{\varphi(u)}{\varphi(v)} v, v \right\rangle = 0_{\mathbb{F}}$. Taking the inner product of both sides of equation 9 with $v$ using linearity in the first slot ([[Chapter 1 - Inner Products and Norms]]) produces
$$
\langle u, v \rangle = \left\langle u - \frac{\varphi(u)}{\varphi(v)} v, v \right\rangle + \frac{\varphi(u)}{\|v\|^2} \langle v, v \rangle = 0_{\mathbb{F}} + \frac{\varphi(u)}{\|v\|^2} \|v\|^2 = \varphi(u). \tag{11}
$$
Thus $\varphi = \varphi_v$, proving that $v \mapsto \varphi_v$ is a bijection from $V$ onto $V'$.

---
### Alternative Real-Case Proof via Dimension Counting
Suppose $\mathbb{F} = \mathbb{R}$. As shown in equation 3 and equation 4 (where $\overline{\lambda} = \lambda$ for $\lambda \in \mathbb{R}$), the map $\Phi : V \to V'$ defined by $\Phi(v) := \varphi_v$ is linear over $\mathbb{R}$, and equation 5 shows that $\Phi$ is injective without invoking any prior version of the Riesz representation theorem. Because $V$ is finite-dimensional, [[Proof of Dichotomy of Linear Functionals and Dimension of the Dual Space]] guarantees that $V'$ is finite-dimensional with $\dim V' = \dim V$. By [[Proof of Equivalence of Invertibility Injectivity and Surjectivity on Equidimensional Spaces]], any injective linear map between finite-dimensional vector spaces of equal dimension is invertible, and hence surjective ([[Proof of Equivalence of Invertibility and Bijectivity for Linear Maps]]). Therefore $\Phi : V \to V'$ is a linear isomorphism from $V$ onto $V'$.

---
### Dual Basis Correspondence for Orthonormal Bases
Suppose $e_1, \dots, e_n$ is an orthonormal basis of $V$ ([[Chapter 2 - Orthonormal Bases]]). If $n = 0$, the empty basis corresponds to the empty dual basis of $V' = \{0_{V'}\}$ ([[Proof that the Dual Basis Is a Basis of the Dual Space]]). Assume $n \ge 1$. Under the bijection $v \mapsto \varphi_v$ identifying $V$ with $V'$, the list $e_1, \dots, e_n$ corresponds to the list of linear functionals $\varphi_{e_1}, \dots, \varphi_{e_n} \in V'$. By definition of an orthonormal list ([[Chapter 2 - Orthonormal Bases]]), for all $j, k \in \{1, \dots, n\}$,
$$
\varphi_{e_k}(e_j) = \langle e_j, e_k \rangle = \begin{cases} 1_{\mathbb{F}} & \text{if } j = k, \\ 0_{\mathbb{F}} & \text{if } j \neq k. \end{cases} \tag{12}
$$
Equation 12 is the defining biorthogonality relation of the dual basis in [[Chapter 6 - Duality]] (verified to form a basis of $V'$ in [[Proof that the Dual Basis Is a Basis of the Dual Space]]). Consequently, under the identification $v \mapsto \varphi_v$ of $V$ with $V'$, the dual basis of $e_1, \dots, e_n$ is $e_1, \dots, e_n$ itself (precisely, $\varphi_{e_1}, \dots, \varphi_{e_n}$).
$$\textbf{Q.E.D.}$$