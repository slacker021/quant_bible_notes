---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]] with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional inner product space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, inner product $\langle \cdot, \cdot \rangle$, and [[Chapter 1 - Inner Products and Norms|induced norm]] $\|\cdot\|$, let $W$ be a vector space over $\mathbb{F}$ (in particular, any inner product space over $\mathbb{F}$) with additive identity $0_W \in W$, and let $T \in \mathcal{L}(V, W)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear map]] from $V$ to $W$. Taking $V = \mathbb{F}^2$ with the [[Chapter 1 - Inner Products and Norms|Euclidean inner product]] on the [[Proof of Algebraic Properties of Fn|coordinate space]] $\mathbb{F}^2$, $W = \mathbb{F}^2$, and $T(x_1, x_2) := (x_1 + x_2, 0_{\mathbb{F}})$—for which $\operatorname{null} T = \operatorname{span}((1_{\mathbb{F}}, -1_{\mathbb{F}}))$, $(\operatorname{null} T)^\perp = \operatorname{span}((1_{\mathbb{F}}, 1_{\mathbb{F}}))$, $\operatorname{range} T = \operatorname{span}((1_{\mathbb{F}}, 0_{\mathbb{F}}))$, and the restriction sends $(\lambda, \lambda) \mapsto (2\lambda, 0_{\mathbb{F}})$ bijectively onto $\operatorname{range} T$—supplies an explicit non-degenerate **Non-Vacuity Witness** satisfying all hypotheses.

---
### Boundary Cases ($\dim V = 0$ or $T = 0_{\mathcal{L}(V, W)}$)
- **Zero-Dimensional Domain ($\dim V = 0$):** If $\dim V = 0$, then the empty list $()$ is a basis of $V$, so [[Proof that Span is the Smallest Containing Subspace|the span of the empty list]] yields $V = \operatorname{span}(()) = \{0_V\}$; consequently $\operatorname{null} T = \{0_V\}$, [[Proof of Elementary Properties of Orthogonal Complements|the orthogonal complement of the zero subspace]] gives $(\operatorname{null} T)^\perp = \{0_V\}$, and [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]] gives $\operatorname{range} T = \{0_W\}$. The restriction $T|_{(\operatorname{null} T)^\perp}$ sends $0_V \mapsto 0_W$ and is therefore a linear isomorphism from $(\operatorname{null} T)^\perp$ onto $\operatorname{range} T$.
- **Zero Map ($T = 0_{\mathcal{L}(V, W)}$):** If $T = 0_{\mathcal{L}(V, W)}$ on any finite-dimensional $V$, then $\operatorname{null} T = V$ and $\operatorname{range} T = \{0_W\}$. By [[Proof of Elementary Properties of Orthogonal Complements|elementary properties of orthogonal complements]], $(\operatorname{null} T)^\perp = V^\perp = \{0_V\}$, so $T|_{(\operatorname{null} T)^\perp}$ maps $\{0_V\}$ onto $\{0_W\}$ via $0_V \mapsto 0_W$, which is again a linear isomorphism.

Assume henceforth that $\dim V \ge 1$ and $T \neq 0_{\mathcal{L}(V, W)}$.

---
### Well-Definedness and Linearity of the Restriction
Both $\operatorname{null} T$ (as the [[Proof that the Null Space Is a Subspace|null space is a subspace]]) and $(\operatorname{null} T)^\perp$ (by [[Proof of Elementary Properties of Orthogonal Complements|elementary properties of orthogonal complements]]) are subspaces of $V$, and $\operatorname{range} T$ is a subspace of $W$ (as the [[Proof that the Range Is a Subspace|range is a subspace]]). For every $x \in (\operatorname{null} T)^\perp \subseteq V$, the image $Tx$ lies in $\operatorname{range} T$ by [[Chapter 2 - Null Spaces and Ranges|definition]]. Hence the restriction map
$$
S := T|_{(\operatorname{null} T)^\perp} : (\operatorname{null} T)^\perp \to \operatorname{range} T, \qquad Sx := Tx, \tag{1}
$$
is well-defined. For arbitrary $x_1, x_2, x \in (\operatorname{null} T)^\perp$ and $\lambda \in \mathbb{F}$, subspace closure yields $x_1 + x_2 \in (\operatorname{null} T)^\perp$ and $\lambda x \in (\operatorname{null} T)^\perp$, and [[Chapter 1 - Vector Space of Linear Maps|linearity]] of $T$ gives
$$
\begin{align}
S(x_1 + x_2) &= T(x_1 + x_2) = Tx_1 + Tx_2 = Sx_1 + Sx_2, \tag{2} \\
S(\lambda x) &= T(\lambda x) = \lambda (Tx) = \lambda Sx. \tag{3}
\end{align}
$$
Equations 2 and 3 confirm that $S \in \mathcal{L}((\operatorname{null} T)^\perp, \operatorname{range} T)$.

---
### Injectivity of $T|_{(\operatorname{null} T)^\perp}$
Suppose $v \in \operatorname{null} S$. Then $v \in (\operatorname{null} T)^\perp$ and $Tv = Sv = 0_W$, which means $v \in \operatorname{null} T$ as well, by [[Chapter 2 - Null Spaces and Ranges|definition of the null space]]. Consequently, $v \in \operatorname{null} T \cap (\operatorname{null} T)^\perp$. Since $\operatorname{null} T \cap (\operatorname{null} T)^\perp \subseteq \{0_V\}$ by [[Proof of Elementary Properties of Orthogonal Complements|elementary properties of orthogonal complements]], this forces $v = 0_V$. Because $0_V \in \operatorname{null} S$ (as the [[Proof that the Null Space Is a Subspace|null space is a subspace]]), it follows that $\operatorname{null} S = \{0_V\}$. By the [[Proof of Null-Space Criterion for Injectivity|null-space criterion for injectivity]], $S = T|_{(\operatorname{null} T)^\perp}$ is injective.

---
### Surjectivity onto $\operatorname{range} T$ and Conclusion
Let $w \in \operatorname{range} T$ be arbitrary. By [[Chapter 2 - Null Spaces and Ranges|definition of the range]], there exists $v \in V$ such that $w = Tv$. Because $V$ is finite-dimensional, the subspace $\operatorname{null} T$ is [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional|finite-dimensional]]. Applying the [[Proof of Direct-Sum Decomposition of a Subspace and Its Orthogonal Complement|direct-sum decomposition of a subspace and its orthogonal complement]] to $U := \operatorname{null} T$ yields
$$
V = \operatorname{null} T \oplus (\operatorname{null} T)^\perp. \tag{4}
$$
By equation 4, there exist $u \in \operatorname{null} T$ and $x \in (\operatorname{null} T)^\perp$ such that $v = u + x$. Since $u \in \operatorname{null} T$, $Tu = 0_W$, and [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of linear combinations]] by $T$ gives
$$
Sx = Tx = T(v - u) = Tv - Tu = w - 0_W = w. \tag{5}
$$
Thus $w \in \operatorname{range} S$, establishing $\operatorname{range} T \subseteq \operatorname{range} S$. Together with $\operatorname{range} S \subseteq \operatorname{range} T$, this proves $\operatorname{range} S = \operatorname{range} T$, so $S$ is surjective onto $\operatorname{range} T$.

Because $S = T|_{(\operatorname{null} T)^\perp} \in \mathcal{L}((\operatorname{null} T)^\perp, \operatorname{range} T)$ is both injective and surjective, the [[Proof of Equivalence of Invertibility and Bijectivity for Linear Maps|equivalence of invertibility and bijectivity for linear maps]] guarantees that $T|_{(\operatorname{null} T)^\perp}$ is a linear isomorphism (bijective linear map) from $(\operatorname{null} T)^\perp$ onto $\operatorname{range} T$.
$$\textbf{Q.E.D.}$$