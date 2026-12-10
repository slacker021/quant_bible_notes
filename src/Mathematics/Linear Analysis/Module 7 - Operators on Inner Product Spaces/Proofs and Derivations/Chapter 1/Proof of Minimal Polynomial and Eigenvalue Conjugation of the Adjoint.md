---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]], let $V$ be a nonzero finite-dimensional [[Chapter 1 - Inner Products and Norms|inner product space]] over $\mathbb{F}$, and let $T \in \mathcal{L}(V)$ be an operator with [[Proof of Linearity of the Adjoint Map|adjoint]] $T^* \in \mathcal{L}(V)$. Taking $V = \mathbb{C}^2$ with the standard inner product and $T(z_1, z_2) := (iz_1 + z_2, 2iz_2)$ gives $T^*(w_1, w_2) = (-iw_1, w_1 - 2iw_2)$; the eigenvalues of $T$ are $i, 2i$, the eigenvalues of $T^*$ are $-i, -2i$, the minimal polynomial of $T$ is $p_T(z) = (z - i)(z - 2i) = z^2 - 3iz - 2$, and the minimal polynomial of $T^*$ is $p_{T^*}(z) = (z + i)(z + 2i) = z^2 + 3iz - 2 = \overline{p_T}(z)$, providing an explicit **Non-Vacuity Witness**.

---
### Eigenvalue Conjugation ($\lambda$ is an eigenvalue of $T \iff \overline{\lambda}$ is an eigenvalue of $T^*$)
Let $\lambda \in \mathbb{F}$ be arbitrary. By parts (a), (b), and (e) of [[Proof of Algebraic Properties of the Adjoint|the algebraic properties of the adjoint]]:
$$
\begin{gather}
(T - \lambda I)^* = T^* + (-\lambda I)^* = T^* - \overline{\lambda}I. \tag{1}
\end{gather}
By definition, $\lambda$ is an eigenvalue of $T$ if and only if $\operatorname{null}(T - \lambda I) \neq \{0_V\}$, which by [[Proof of Null-Space Criterion for Injectivity|the null-space criterion for injectivity]] holds if and only if $T - \lambda I$ is [[Chapter 1 - Invariant Subspaces|not injective]]. Because $V$ is finite-dimensional, an operator in $\mathcal{L}(V)$ is [[Chapter 4 - Invertibility and Isomorphisms|injective if and only if it is surjective]]. Combining this with part (a) of [[Proof of Injectivity, Surjectivity, and Rank-Nullity Duality of the Adjoint|the injectivity, surjectivity, and rank-nullity duality of the adjoint]] and step 1 yields the chain of equivalences:
$$
\begin{align*}
\lambda \text{ is an eigenvalue of } T &\iff T - \lambda I \text{ is not injective} \\
&\iff (T - \lambda I)^* \text{ is not surjective} \\
&\iff T^* - \overline{\lambda}I \text{ is not surjective} \\
&\iff T^* - \overline{\lambda}I \text{ is not injective} \\
&\iff \overline{\lambda} \text{ is an eigenvalue of } T^*.
\end{align*}
$$

---
### Minimal Polynomial Conjugation ($p_{T^*}(z) = \overline{p_T}(z)$)
Because $V$ is nonzero and finite-dimensional, [[Proof of Existence, Uniqueness, and Degree Bound of the Minimal Polynomial|the existence, uniqueness, and degree bound of the minimal polynomial]] guarantees that $T$ and $T^*$ possess unique monic minimal polynomials $p_T, p_{T^*} \in \mathcal{P}(\mathbb{F})$ of degree at least $1$. Write:
$$
\begin{gather}
p_T(z) = a_0 + a_1 z + \dots + a_{m-1} z^{m-1} + z^m \tag{2}
\end{gather}
with $m \ge 1$ and $a_0, \dots, a_{m-1} \in \mathbb{F}$, and define the monic polynomial $q \in \mathcal{P}(\mathbb{F})$ by:
$$
\begin{gather}
q(z) := \overline{a_0} + \overline{a_1} z + \dots + \overline{a_{m-1}} z^{m-1} + z^m. \tag{3}
\end{gather}
By induction on $k \ge 0$, $(T^k)^* = (T^*)^k$ for all integers $k \ge 0$: the base case $k = 0$ is $I^* = I$ from part (e) of [[Proof of Algebraic Properties of the Adjoint|the algebraic properties of the adjoint]], and if $(T^k)^* = (T^*)^k$ then part (d) of [[Proof of Algebraic Properties of the Adjoint|the algebraic properties of the adjoint]] gives $(T^{k+1})^* = (T^k T)^* = T^*(T^k)^* = T^*(T^*)^k = (T^*)^{k+1}$. Using parts (a) and (b) of [[Proof of Algebraic Properties of the Adjoint|the algebraic properties of the adjoint]], [[Proof of Zero-Operator Equivalence for the Adjoint and Gram Products|the zero-operator equivalence for the adjoint]], and $p_T(T) = 0_{\mathcal{L}(V)}$:
$$
\begin{gather}
q(T^*) = \sum_{k=0}^{m-1} \overline{a_k}(T^*)^k + (T^*)^m = \sum_{k=0}^{m-1} \overline{a_k}(T^k)^* + (T^m)^* = \left(\sum_{k=0}^{m-1} a_k T^k + T^m\right)^* = (p_T(T))^* = 0_{\mathcal{L}(V)}^* = 0_{\mathcal{L}(V)}. \tag{4}
\end{gather}
Step 4 shows that $q$ annihilates $T^*$. By [[Proof of Divisibility Characterization of Annihilating Polynomials|the divisibility characterization of annihilating polynomials]], $p_{T^*}$ divides $q$ in $\mathcal{P}(\mathbb{F})$, so $\deg p_{T^*} \le \deg q = m = \deg p_T$.

Applying the exact same argument to $T^*$ in place of $T$ shows that the polynomial $\overline{p_{T^*}}$ (obtained by conjugating each coefficient of $p_{T^*}$) annihilates $(T^*)^*$. Because $(T^*)^* = T$ by part (c) of [[Proof of Algebraic Properties of the Adjoint|the algebraic properties of the adjoint]], $\overline{p_{T^*}}$ annihilates $T$, so [[Proof of Divisibility Characterization of Annihilating Polynomials|the divisibility characterization of annihilating polynomials]] implies that $p_T$ divides $\overline{p_{T^*}}$ and hence $\deg p_T \le \deg \overline{p_{T^*}} = \deg p_{T^*}$. Therefore $\deg p_{T^*} = \deg q = m$. Because $p_{T^*}$ and $q$ are both monic polynomials of degree $m$ and $p_{T^*}$ divides $q$, the quotient $q / p_{T^*}$ is a monic polynomial of degree $0$, namely $1_{\mathbb{F}}$, forcing $p_{T^*} = q$.
$$\textbf{Q.E.D.}$$