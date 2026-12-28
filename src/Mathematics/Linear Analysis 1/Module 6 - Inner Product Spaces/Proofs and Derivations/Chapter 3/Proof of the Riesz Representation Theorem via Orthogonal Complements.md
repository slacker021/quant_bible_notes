---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional [[Chapter 1 - Inner Products and Norms|inner product space]] over $\mathbb{F}$ of dimension $n := \dim V \ge 0$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, inner product $\langle \cdot, \cdot \rangle$, and induced norm $\|\cdot\|$, and let $V' := \mathcal{L}(V, \mathbb{F})$ denote the [[Chapter 6 - Duality|dual space]] of $V$. For each $v \in V$, define $\varphi_v : V \to \mathbb{F}$ by $\varphi_v(u) := \langle u, v \rangle$ for all $u \in V$, and define the correspondence $\Phi : V \to V'$ by $\Phi(v) := \varphi_v$. Taking $V = \mathbb{F}^2$ with the [[Chapter 1 - Inner Products and Norms|Euclidean inner product]] (satisfying the [[Proof of Algebraic Properties of Fn|algebraic properties of coordinate spaces]]), standard orthonormal basis $e_1 = (1_{\mathbb{F}}, 0_{\mathbb{F}}), e_2 = (0_{\mathbb{F}}, 1_{\mathbb{F}})$, and $\varphi(z_1, z_2) := 3z_1 - 4z_2$—where $v = (3, -4)$ satisfies $\varphi_v = \varphi$ and $\varphi_{e_1}, \varphi_{e_2}$ satisfy $\varphi_{e_k}(e_j) = \delta_{jk}$—supplies an explicit non-degenerate **Non-Vacuity Witness** satisfying all parts simultaneously.

---
### Linearity of $\varphi_v$, Injectivity of $v \mapsto \varphi_v$, and Scalar Scaling Behavior
First verify that $\varphi_v \in V'$ for every $v \in V$. For arbitrary $u_1, u_2, u \in V$ and $\lambda \in \mathbb{F}$, [[Chapter 1 - Inner Products and Norms|linearity in the first slot of the inner product]] gives
$$
\begin{align}
\varphi_v(u_1 + u_2) &= \langle u_1 + u_2, v \rangle = \langle u_1, v \rangle + \langle u_2, v \rangle = \varphi_v(u_1) + \varphi_v(u_2), \tag{1} \\
\varphi_v(\lambda u) &= \langle \lambda u, v \rangle = \lambda \langle u, v \rangle = \lambda \varphi_v(u). \tag{2}
\end{align}
$$
Thus $\varphi_v \in \mathcal{L}(V, \mathbb{F}) = V'$, so $\Phi : V \to V'$ is well-defined.

Next check additivity and scalar scaling of $\Phi$. For any $v_1, v_2, u \in V$ and $\lambda \in \mathbb{F}$, [[Proof of Elementary Algebraic Properties of an Inner Product|additivity and conjugate-homogeneity in the second slot]] yield
$$
\begin{align}
\varphi_{v_1 + v_2}(u) &= \langle u, v_1 + v_2 \rangle = \langle u, v_1 \rangle + \langle u, v_2 \rangle = (\varphi_{v_1} + \varphi_{v_2})(u), \tag{3} \\
\varphi_{\lambda v_1}(u) &= \langle u, \lambda v_1 \rangle = \overline{\lambda}\langle u, v_1 \rangle = (\overline{\lambda}\varphi_{v_1})(u), \tag{4}
\end{align}
$$
where $\overline{\lambda}$ denotes the [[Proof of Algebraic and Modulus Identities for Complex Conjugation|complex conjugate]] when $\mathbb{F} = \mathbb{C}$ and $\overline{\lambda} := \lambda$ when $\mathbb{F} = \mathbb{R}$. Consequently, $\Phi(v_1 + v_2) = \Phi(v_1) + \Phi(v_2)$ and $\Phi(\lambda v_1) = \overline{\lambda}\Phi(v_1)$. In particular, $\Phi$ is a linear map from $V$ to $V'$ when $\mathbb{F} = \mathbb{R}$, whereas over $\mathbb{F} = \mathbb{C}$ it is conjugate-linear ($\varphi_{\lambda v} = \overline{\lambda}\varphi_v$).

To prove injectivity of $\Phi$, suppose $v_1, v_2 \in V$ satisfy $\varphi_{v_1} = \varphi_{v_2}$. Then for every $u \in V$, equation 3 and equation 4 (with $\lambda = -1_{\mathbb{F}} = \overline{-1_{\mathbb{F}}}$) give
$$
0_{\mathbb{F}} = \varphi_{v_1}(u) - \varphi_{v_2}(u) = \langle u, v_1 \rangle - \langle u, v_2 \rangle = \langle u, v_1 - v_2 \rangle. \tag{5}
$$
Evaluating equation 5 at $u := v_1 - v_2 \in V$ gives $\langle v_1 - v_2, v_1 - v_2 \rangle = 0_{\mathbb{F}}$. By [[Chapter 1 - Inner Products and Norms|definiteness of the inner product]], $v_1 - v_2 = 0_V$, whence $v_1 = v_2$ by [[Proof of Uniqueness of Additive Identity and Inverses|uniqueness of additive inverses]]. Hence $v \mapsto \varphi_v$ is injective.

---
### Basis-Free Surjectivity via Orthogonal Complements
Let $\varphi \in V'$ be arbitrary.
- **Boundary Case ($\dim V = 0$ or $\varphi = 0_{V'}$):** If $\varphi = 0_{V'}$, then for every $u \in V$, [[Proof of Orthogonality Properties of the Zero Vector|orthogonality of the zero vector]] yields $\varphi_{0_V}(u) = \langle u, 0_V \rangle = 0_{\mathbb{F}} = \varphi(u)$, so $\varphi = \varphi_{0_V}$. Notice that if $\dim V = 0$, then $V$ has basis $()$ and hence $V = \operatorname{span}(()) = \{0_V\}$ by the [[Proof that Span is the Smallest Containing Subspace|span of the empty list]], and [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero]] forces $\varphi(0_V) = 0_{\mathbb{F}}$ and hence $\varphi = 0_{V'} = \varphi_{0_V}$ automatically.

Assume henceforth that $n = \dim V \ge 1$ and $\varphi \neq 0_{V'}$. Because $\varphi \neq 0_{V'}$, $\operatorname{null} \varphi \neq V$. Moreover, $\operatorname{null} \varphi$ is a [[Proof that the Null Space Is a Subspace|subspace]] of $V$ and hence [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional|finite-dimensional]]. By the [[Proof of Direct-Sum Decomposition of a Subspace and Its Orthogonal Complement|orthogonal complement direct-sum decomposition]] (or the [[Proof of Codimension-One Decomposition for Nonzero Linear Functionals|codimension-one decomposition]] and the [[Proof of Dimension of the Orthogonal Complement|dimension of the orthogonal complement]], which give $\dim(\operatorname{null} \varphi)^\perp = 1$), $V = \operatorname{null} \varphi \oplus (\operatorname{null} \varphi)^\perp$. Since $\operatorname{null} \varphi \neq V$, it follows that $(\operatorname{null} \varphi)^\perp \neq \{0_V\}$.

Choose a nonzero vector $w \in (\operatorname{null} \varphi)^\perp$. Because $\operatorname{null} \varphi \cap (\operatorname{null} \varphi)^\perp = \{0_V\}$ by the [[Proof of Elementary Properties of Orthogonal Complements|elementary properties of orthogonal complements]], $w \notin \operatorname{null} \varphi$, so $\varphi(w) \neq 0_{\mathbb{F}}$. By [[Chapter 1 - Inner Products and Norms|definiteness and positivity of the inner product]], $\|w\|^2 > 0$. Define
$$
v := \frac{\overline{\varphi(w)}}{\|w\|^2}\, w \in (\operatorname{null} \varphi)^\perp. \tag{6}
$$
Because $\varphi(w) \neq 0_{\mathbb{F}}$ implies $\overline{\varphi(w)} \neq 0_{\mathbb{F}}$ (by [[Proof of Algebraic and Modulus Identities for Complex Conjugation|conjugate modulus invariance]]) and $w \neq 0_V$, $v \neq 0_V$ and hence $\|v\|^2 > 0$. Taking the norm of equation 6 via [[Proof of Elementary Properties of the Induced Norm|homogeneity of the norm]] and [[Proof of Algebraic and Modulus Identities for Complex Conjugation|conjugate modulus invariance]] ($|\overline{z}| = |z|$) yields
$$
\|v\| = \frac{|\overline{\varphi(w)}|}{\|w\|^2}\, \|w\| = \frac{|\varphi(w)|}{\|w\|}, \quad \text{whence} \quad \|v\|^2 = \frac{|\varphi(w)|^2}{\|w\|^2}. \tag{7}
$$
On the other hand, applying linearity of $\varphi$ to equation 6 and using the [[Proof of Algebraic and Modulus Identities for Complex Conjugation|modulus-square identity]] ($z\overline{z} = |z|^2$) gives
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
so $u - \frac{\varphi(u)}{\varphi(v)} v \in \operatorname{null} \varphi$. Since $v \in (\operatorname{null} \varphi)^\perp$, it follows that $\left\langle u - \frac{\varphi(u)}{\varphi(v)} v, v \right\rangle = 0_{\mathbb{F}}$. Taking the inner product of both sides of equation 9 with $v$ using [[Chapter 1 - Inner Products and Norms|linearity in the first slot]] produces
$$
\langle u, v \rangle = \left\langle u - \frac{\varphi(u)}{\varphi(v)} v, v \right\rangle + \frac{\varphi(u)}{\|v\|^2} \langle v, v \rangle = 0_{\mathbb{F}} + \frac{\varphi(u)}{\|v\|^2} \|v\|^2 = \varphi(u). \tag{11}
$$
Thus $\varphi = \varphi_v$, proving that $v \mapsto \varphi_v$ is a bijection from $V$ onto $V'$.

---
### Alternative Real-Case Proof via Dimension Counting
Suppose $\mathbb{F} = \mathbb{R}$. As shown in equation 3 and equation 4 (where $\overline{\lambda} = \lambda$ for $\lambda \in \mathbb{R}$), the map $\Phi : V \to V'$ defined by $\Phi(v) := \varphi_v$ is linear over $\mathbb{R}$, and equation 5 shows that $\Phi$ is injective without invoking any prior version of the Riesz representation theorem. Because $V$ is finite-dimensional, the [[Proof of Dichotomy of Linear Functionals and Dimension of the Dual Space|dimension of the dual space]] satisfies $\dim V' = \dim V$. By the [[Proof of Equivalence of Invertibility Injectivity and Surjectivity on Equidimensional Spaces|equivalence of invertibility, injectivity, and surjectivity on equidimensional spaces]], any injective linear map between finite-dimensional vector spaces of equal dimension is invertible, and hence [[Proof of Equivalence of Invertibility and Bijectivity for Linear Maps|surjective]]. Therefore $\Phi : V \to V'$ is a linear isomorphism from $V$ onto $V'$.

---
### Dual Basis Correspondence for Orthonormal Bases
Suppose $e_1, \dots, e_n$ is an [[Chapter 2 - Orthonormal Bases|orthonormal basis]] of $V$. If $n = 0$, the empty basis corresponds to the [[Proof that the Dual Basis Is a Basis of the Dual Space|empty dual basis]] of $V' = \{0_{V'}\}$. Assume $n \ge 1$. Under the bijection $v \mapsto \varphi_v$ identifying $V$ with $V'$, the list $e_1, \dots, e_n$ corresponds to the list of linear functionals $\varphi_{e_1}, \dots, \varphi_{e_n} \in V'$. By definition of an [[Chapter 2 - Orthonormal Bases|orthonormal list]], for all $j, k \in \{1, \dots, n\}$,
$$
\varphi_{e_k}(e_j) = \langle e_j, e_k \rangle = \begin{cases} 1_{\mathbb{F}} & \text{if } j = k, \\ 0_{\mathbb{F}} & \text{if } j \neq k. \end{cases} \tag{12}
$$
Equation 12 is the defining biorthogonality relation of the [[Chapter 6 - Duality|dual basis]] (verified to [[Proof that the Dual Basis Is a Basis of the Dual Space|form a basis of the dual space]]). Consequently, under the identification $v \mapsto \varphi_v$ of $V$ with $V'$, the dual basis of $e_1, \dots, e_n$ is $e_1, \dots, e_n$ itself (precisely, $\varphi_{e_1}, \dots, \varphi_{e_n}$).
$$\textbf{Q.E.D.}$$