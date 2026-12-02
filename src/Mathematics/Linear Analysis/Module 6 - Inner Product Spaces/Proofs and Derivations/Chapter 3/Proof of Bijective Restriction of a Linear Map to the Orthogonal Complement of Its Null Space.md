---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$ ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be a finite-dimensional inner product space over $\mathbb{F}$ with unique additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), inner product $\langle \cdot, \cdot \rangle$, and induced norm $\|\cdot\|$ ([[Chapter 1 - Inner Products and Norms]]), let $W$ be a vector space over $\mathbb{F}$ (in particular, any inner product space over $\mathbb{F}$) with additive identity $0_W \in W$, and let $T \in \mathcal{L}(V, W)$ be a linear map from $V$ to $W$ ([[Chapter 1 - Vector Space of Linear Maps]]). Taking $V = \mathbb{F}^2$ with the Euclidean inner product ([[Proof of Algebraic Properties of Fn]], [[Chapter 1 - Inner Products and Norms]]), $W = \mathbb{F}^2$, and $T(x_1, x_2) := (x_1 + x_2, 0_{\mathbb{F}})$—for which $\operatorname{null} T = \operatorname{span}((1_{\mathbb{F}}, -1_{\mathbb{F}}))$, $(\operatorname{null} T)^\perp = \operatorname{span}((1_{\mathbb{F}}, 1_{\mathbb{F}}))$, $\operatorname{range} T = \operatorname{span}((1_{\mathbb{F}}, 0_{\mathbb{F}}))$, and the restriction sends $(\lambda, \lambda) \mapsto (2\lambda, 0_{\mathbb{F}})$ bijectively onto $\operatorname{range} T$—supplies an explicit non-degenerate **Non-Vacuity Witness** satisfying all hypotheses.

---
### Boundary Cases ($\dim V = 0$ or $T = 0_{\mathcal{L}(V, W)}$)
- **Zero-Dimensional Domain ($\dim V = 0$):** If $\dim V = 0$, then $V = \{0_V\}$ ([[Proof of Uniqueness of Basis Classification]]), so $\operatorname{null} T = \{0_V\}$, $(\operatorname{null} T)^\perp = \{0_V\}$ by [[Proof of Elementary Properties of Orthogonal Complements]], and $\operatorname{range} T = \{0_W\}$ by Proposition 1 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]]. The restriction $T|_{(\operatorname{null} T)^\perp}$ sends $0_V \mapsto 0_W$ and is therefore a linear isomorphism from $(\operatorname{null} T)^\perp$ onto $\operatorname{range} T$.
- **Zero Map ($T = 0_{\mathcal{L}(V, W)}$):** If $T = 0_{\mathcal{L}(V, W)}$ on any finite-dimensional $V$, then $\operatorname{null} T = V$ and $\operatorname{range} T = \{0_W\}$. By [[Proof of Elementary Properties of Orthogonal Complements]], $(\operatorname{null} T)^\perp = V^\perp = \{0_V\}$, so $T|_{(\operatorname{null} T)^\perp}$ maps $\{0_V\}$ onto $\{0_W\}$ via $0_V \mapsto 0_W$, which is again a linear isomorphism.

Assume henceforth that $\dim V \ge 1$ and $T \neq 0_{\mathcal{L}(V, W)}$.

---
### Well-Definedness and Linearity of the Restriction
By [[Proof that the Null Space Is a Subspace]] and [[Proof of Elementary Properties of Orthogonal Complements]], $\operatorname{null} T$ and $(\operatorname{null} T)^\perp$ are subspaces of $V$, and by [[Proof that the Range Is a Subspace]], $\operatorname{range} T$ is a subspace of $W$. For every $x \in (\operatorname{null} T)^\perp \subseteq V$, the image $Tx$ lies in $\operatorname{range} T$ by definition ([[Chapter 2 - Null Spaces and Ranges]]). Hence the restriction map
$$
S := T|_{(\operatorname{null} T)^\perp} : (\operatorname{null} T)^\perp \to \operatorname{range} T, \qquad Sx := Tx, \tag{1}
$$
is well-defined. For arbitrary $x_1, x_2, x \in (\operatorname{null} T)^\perp$ and $\lambda \in \mathbb{F}$, subspace closure yields $x_1 + x_2 \in (\operatorname{null} T)^\perp$ and $\lambda x \in (\operatorname{null} T)^\perp$, and linearity of $T$ ([[Chapter 1 - Vector Space of Linear Maps]]) gives
$$
\begin{align}
S(x_1 + x_2) &= T(x_1 + x_2) = Tx_1 + Tx_2 = Sx_1 + Sx_2, \tag{2} \\
S(\lambda x) &= T(\lambda x) = \lambda (Tx) = \lambda Sx. \tag{3}
\end{align}
$$
Equations 2 and 3 confirm that $S \in \mathcal{L}((\operatorname{null} T)^\perp, \operatorname{range} T)$.

---
### Injectivity of $T|_{(\operatorname{null} T)^\perp}$
Suppose $v \in \operatorname{null} S$. Then $v \in (\operatorname{null} T)^\perp$ and $Tv = Sv = 0_W$, which means $v \in \operatorname{null} T$ as well ([[Chapter 2 - Null Spaces and Ranges]]). Consequently, $v \in \operatorname{null} T \cap (\operatorname{null} T)^\perp$. By [[Proof of Elementary Properties of Orthogonal Complements]], $\operatorname{null} T \cap (\operatorname{null} T)^\perp \subseteq \{0_V\}$, forcing $v = 0_V$. Since $0_V \in \operatorname{null} S$ ([[Proof that the Null Space Is a Subspace]]), it follows that $\operatorname{null} S = \{0_V\}$. By [[Proof of Null-Space Criterion for Injectivity]], $S = T|_{(\operatorname{null} T)^\perp}$ is injective.

---
### Surjectivity onto $\operatorname{range} T$ and Conclusion
Let $w \in \operatorname{range} T$ be arbitrary. By definition of the range ([[Chapter 2 - Null Spaces and Ranges]]), there exists $v \in V$ such that $w = Tv$. Because $V$ is finite-dimensional, the subspace $\operatorname{null} T$ is finite-dimensional ([[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional]]). Applying [[Proof of Direct-Sum Decomposition of a Subspace and Its Orthogonal Complement]] to $U := \operatorname{null} T$ yields
$$
V = \operatorname{null} T \oplus (\operatorname{null} T)^\perp. \tag{4}
$$
By equation 4, there exist $u \in \operatorname{null} T$ and $x \in (\operatorname{null} T)^\perp$ such that $v = u + x$. Since $u \in \operatorname{null} T$, $Tu = 0_W$, and linearity of $T$ (Proposition 2 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]]) gives
$$
Sx = Tx = T(v - u) = Tv - Tu = w - 0_W = w. \tag{5}
$$
Thus $w \in \operatorname{range} S$, establishing $\operatorname{range} T \subseteq \operatorname{range} S$. Together with $\operatorname{range} S \subseteq \operatorname{range} T$, this proves $\operatorname{range} S = \operatorname{range} T$, so $S$ is surjective onto $\operatorname{range} T$.

Because $S = T|_{(\operatorname{null} T)^\perp} \in \mathcal{L}((\operatorname{null} T)^\perp, \operatorname{range} T)$ is both injective and surjective, [[Proof of Equivalence of Invertibility and Bijectivity for Linear Maps]] guarantees that $T|_{(\operatorname{null} T)^\perp}$ is a linear isomorphism (bijective linear map) from $(\operatorname{null} T)^\perp$ onto $\operatorname{range} T$.
$$\textbf{Q.E.D.}$$