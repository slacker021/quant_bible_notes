---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with [[Chapter 1 - Formal Vector Fields|additive identity]] $0_{\mathbb{F}}$, let $V$ and $W$ be [[Chapter 1 - Inner Products and Norms|finite-dimensional inner product spaces]] over $\mathbb{F}$ with $n := \dim V \ge 0$ and additive identities $0_V \in V$ and $0_W \in W$, let $T \in \mathcal{L}(V, W)$ be a linear map with [[Proof of Linearity of the Adjoint Map|adjoint]] $T^* \in \mathcal{L}(W, V)$, let $m \ge 0$ be an integer, let $s_1 \ge s_2 \ge \dots \ge s_m > 0$ be real numbers, let $(e_1, \dots, e_m)$ be an orthonormal list in $V$, and let $(f_1, \dots, f_m)$ be an orthonormal list in $W$ such that
$$
\begin{gather}
Tv = \sum_{k=1}^m s_k \langle v, e_k \rangle_V f_k \qquad \forall v \in V. \tag{1}
\end{gather}
$$
Taking $V = \mathbb{R}^4$ and $W = \mathbb{R}^3$ with their Euclidean inner products, $T(x_1, x_2, x_3, x_4) := (-5x_4, 0, x_1 + x_2)$, $m = 2$, $s_1 = 5 > s_2 = \sqrt{2} > 0$, $e_1 = (0, 0, 0, 1)$, $e_2 = \bigl(\frac{1}{\sqrt{2}}, \frac{1}{\sqrt{2}}, 0, 0\bigr)$, $f_1 = (-1, 0, 0)$, and $f_2 = (0, 0, 1)$ satisfies step 1 as well as all five conclusions (a)–(e), providing an explicit **Non-Vacuity Witness**.

---
### Boundary Case ($m = 0$)
If $m = 0$, then $(e_1, \dots, e_m)$ and $(f_1, \dots, f_m)$ are empty lists, and the empty sum in step 1 gives $Tv = 0_W$ for every $v \in V$, so $T = 0_{\mathcal{L}(V, W)}$ and $T^* = 0_{\mathcal{L}(W, V)}$. Then $\operatorname{range} T = \{0_W\}$ has the empty list as an orthonormal basis; $\operatorname{null} T = V$, so $(\operatorname{null} T)^\perp = V^\perp = \{0_V\}$ has the empty list as an orthonormal basis; $T^*T = 0_{\mathcal{L}(V)}$ has no positive eigenvalues, so $T$ has no positive singular values (matching the empty list $(s_1, \dots, s_m)$); part (d) holds vacuously because $\{1, \dots, m\} = \emptyset$; and $(TT^*)w = 0_W$ for all $w \in W$ (matching the empty sum in part (e)). Assume henceforth that $m \ge 1$, which implies $\dim V \ge m \ge 1$ and $\dim W \ge m \ge 1$ because [[Proof of Linear Independence of Orthonormal Lists|orthonormal lists are linearly independent]].

---
### (a) Orthonormal Basis of $\operatorname{range} T$
By step 1, for every $v \in V$, $Tv = \sum_{k=1}^m s_k \langle v, e_k \rangle_V f_k \in \operatorname{span}(f_1, \dots, f_m)$, so $\operatorname{range} T \subseteq \operatorname{span}(f_1, \dots, f_m)$. Conversely, for each $j \in \{1, \dots, m\}$, evaluating step 1 at $v = e_j$ and using orthonormality of $(e_1, \dots, e_m)$ gives
$$
\begin{gather}
Te_j = \sum_{k=1}^m s_k \langle e_j, e_k \rangle_V f_k = s_j f_j. \tag{2}
\end{gather}
$$
Because $s_j > 0$, $f_j = T(s_j^{-1} e_j) \in \operatorname{range} T$ for every $j \in \{1, \dots, m\}$. Since [[Proof that the Range Is a Subspace|$\operatorname{range} T$ is a subspace of $W$]], [[Proof that Span is the Smallest Containing Subspace|the span is the smallest containing subspace]], which yields $\operatorname{span}(f_1, \dots, f_m) \subseteq \operatorname{range} T$, and hence $\operatorname{range} T = \operatorname{span}(f_1, \dots, f_m)$. Because $(f_1, \dots, f_m)$ is an orthonormal list in $W$, it is [[Proof of Linear Independence of Orthonormal Lists|linearly independent]] and therefore an orthonormal basis of $\operatorname{range} T$.

---
### (b) Orthonormal Basis of $(\operatorname{null} T)^\perp$
Let $v \in V$ be arbitrary. Because $(f_1, \dots, f_m)$ is [[Proof of Linear Independence of Orthonormal Lists|linearly independent]] and $s_k > 0$ for each $k \in \{1, \dots, m\}$, step 1 yields the equivalences
$$
\begin{align*}
v \in \operatorname{null} T &\iff \sum_{k=1}^m s_k \langle v, e_k \rangle_V f_k = 0_W \\
&\iff s_k \langle v, e_k \rangle_V = 0_{\mathbb{F}} \quad \forall k \in \{1, \dots, m\} \\
&\iff \langle v, e_k \rangle_V = 0_{\mathbb{F}} \quad \forall k \in \{1, \dots, m\} \\
&\iff v \in (\operatorname{span}(e_1, \dots, e_m))^\perp,
\end{align*}
$$
where the final equivalence follows from [[Chapter 3 - Orthogonal Complements and Minimization Problems|sesquilinearity]] of $\langle \cdot, \cdot \rangle_V$. Thus $\operatorname{null} T = (\operatorname{span}(e_1, \dots, e_m))^\perp$. Because $\operatorname{span}(e_1, \dots, e_m)$ is a subspace of the finite-dimensional inner product space $V$, all preconditions of [[Proof of Double Orthogonal Complement Recovery|double orthogonal complement recovery]] hold, yielding
$$
(\operatorname{null} T)^\perp = \bigl((\operatorname{span}(e_1, \dots, e_m))^\perp\bigr)^\perp = \operatorname{span}(e_1, \dots, e_m).
$$
Since $(e_1, \dots, e_m)$ is an orthonormal list in $V$, it is [[Proof of Linear Independence of Orthonormal Lists|linearly independent]] and spans $(\operatorname{null} T)^\perp$, hence is an orthonormal basis of $(\operatorname{null} T)^\perp$.

---
### (c) Identification of the Positive Singular Values of $T$
For arbitrary $v \in V$ and $w \in W$, step 1, sesquilinearity of $\langle \cdot, \cdot \rangle_W$ and $\langle \cdot, \cdot \rangle_V$, and $s_k \in \mathbb{R}$ give
$$
\langle Tv, w \rangle_W = \left\langle \sum_{k=1}^m s_k \langle v, e_k \rangle_V f_k, \, w \right\rangle_W = \sum_{k=1}^m s_k \langle v, e_k \rangle_V \langle f_k, w \rangle_W = \sum_{k=1}^m \bigl\langle v, \, s_k \overline{\langle f_k, w \rangle_W} e_k \bigr\rangle_V = \left\langle v, \, \sum_{k=1}^m s_k \langle w, f_k \rangle_W e_k \right\rangle_V.
$$
By the [[Proof of Linearity of the Adjoint Map|defining property and uniqueness of the adjoint]],
$$
\begin{gather}
T^*w = \sum_{k=1}^m s_k \langle w, f_k \rangle_W e_k \qquad \forall w \in W. \tag{3}
\end{gather}
$$
Substituting $w = Tv$ from step 1 into step 3 and using sesquilinearity together with orthonormality of $(f_1, \dots, f_m)$ yields, for every $v \in V$,
$$
\begin{gather}
(T^*T)v = \sum_{k=1}^m s_k \left\langle \sum_{j=1}^m s_j \langle v, e_j \rangle_V f_j, \, f_k \right\rangle_W e_k = \sum_{k=1}^m \sum_{j=1}^m s_k s_j \langle v, e_j \rangle_V \langle f_j, f_k \rangle_W e_k = \sum_{k=1}^m s_k^2 \langle v, e_k \rangle_V e_k. \tag{4}
\end{gather}
$$
Because $(e_1, \dots, e_m)$ is an orthonormal list in the finite-dimensional inner product space $V$, [[Proof of Extension of an Orthonormal List to an Orthonormal Basis|extending the orthonormal list]] yields an orthonormal basis $(e_1, \dots, e_n)$ of $V$. Define $\mu_k := s_k^2 > 0$ for $k \in \{1, \dots, m\}$ and $\mu_k := 0$ for $k \in \{m+1, \dots, n\}$. Evaluating step 4 at each $e_j$ ($j \in \{1, \dots, n\}$) gives $(T^*T)e_j = \mu_j e_j$.

For any $\lambda \in \mathbb{F}$ and any $v \in V$, [[Proof of Fourier Expansion, Parseval's Identity, and Inner-Product Coordinates|expanding]] $v = \sum_{j=1}^n \langle v, e_j \rangle_V e_j$ gives
$$
(T^*T - \lambda I_V)v = \sum_{j=1}^n (\mu_j - \lambda)\langle v, e_j \rangle_V e_j.
$$
By linear independence of $(e_1, \dots, e_n)$, $v \in E(\lambda, T^*T) = \operatorname{null}(T^*T - \lambda I_V)$ if and only if $\langle v, e_j \rangle_V = 0_{\mathbb{F}}$ for all $j \in \{1, \dots, n\}$ with $\mu_j \neq \lambda$. Hence $E(\lambda, T^*T) = \operatorname{span}\{e_j : j \in \{1, \dots, n\},\, \mu_j = \lambda\}$, so $\dim E(\lambda, T^*T)$ equals the number of indices $j \in \{1, \dots, n\}$ with $\mu_j = \lambda$. Because $s_1 \ge \dots \ge s_m > 0$, the positive eigenvalues of $T^*T$ counted with eigenspace multiplicity are $s_1^2 \ge \dots \ge s_m^2 > 0$, and taking nonnegative square roots shows that the [[Chapter 5 - Singular Value Decomposition|positive singular values]] of $T$ are precisely $s_1, \dots, s_m$.

---
### (d) Eigenvector Relation for $T^*T$
Let $k \in \{1, \dots, m\}$ be arbitrary. Evaluating step 4 at $v = e_k$ and using orthonormality of $(e_1, \dots, e_m)$ gives
$$
(T^*T)e_k = \sum_{j=1}^m s_j^2 \langle e_k, e_j \rangle_V e_j = s_k^2 e_k.
$$
Because $\|e_k\|_V = 1 \neq 0$, the vector $e_k$ is nonzero, so $e_k$ is an eigenvector of $T^*T$ with corresponding eigenvalue $s_k^2$.

---
### (e) Spectral Expansion of $TT^*$
Let $w \in W$ be arbitrary. Applying the linear map $T$ to step 3 and substituting $Te_k = s_k f_k$ from step 2 yields
$$
(TT^*)w = T\left(\sum_{k=1}^m s_k \langle w, f_k \rangle_W e_k\right) = \sum_{k=1}^m s_k \langle w, f_k \rangle_W Te_k = \sum_{k=1}^m s_k^2 \langle w, f_k \rangle_W f_k,
$$
completing the proof of all five parts.
$$\textbf{Q.E.D.}$$