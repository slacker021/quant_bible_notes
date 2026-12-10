---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]], let $V$ be a finite-dimensional vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|additive identity]] $0_V \in V$, let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]] on $V$, and let $\lambda \in \mathbb{F}$ be an arbitrary scalar. Because $\mathcal{L}(V)$ is a [[Proof of Vector Space Structure of the Space of Linear Maps|vector space over $\mathbb{F}$]], $T - \lambda I_V \in \mathcal{L}(V)$ is a linear operator from $V$ to $V$. Taking [[Proof of Algebraic Properties of Fn|$V = \mathbb{F}^2$]] over $\mathbb{F}$ with $T(x_1, x_2) := (2x_1, 3x_2)$ and $\lambda := 2$—where $(T - 2I_{\mathbb{F}^2})(x_1, x_2) = (0_{\mathbb{F}}, x_2)$ has $\operatorname{null}(T - 2I_{\mathbb{F}^2}) = \operatorname{span}((1_{\mathbb{F}}, 0_{\mathbb{F}})) \neq \{0_{\mathbb{F}^2}\}$ and $\operatorname{range}(T - 2I_{\mathbb{F}^2}) = \operatorname{span}((0_{\mathbb{F}}, 1_{\mathbb{F}})) \neq \mathbb{F}^2$, so all four conditions hold simultaneously—supplies an explicit non-degenerate witness satisfying all hypotheses.

---
### Boundary Case ($\dim V = 0$)
If $\dim V = 0$, then [[Proof of Uniqueness of Basis Classification|$V = \{0_V\}$]]. In this case $V$ contains no nonzero vectors, so $\lambda$ is not an eigenvalue of $T$, meaning condition (a) is false. Meanwhile, the sole operator $T - \lambda I_V = 0_{\mathcal{L}(\{0_V\})}$ is injective, surjective, and invertible (with itself as inverse), so conditions (b), (c), and (d) are also false. Thus all four conditions are equivalent when $\dim V = 0$.

---
### Equivalence of (a) and (b)
Let $v \in V$ be arbitrary. Using the [[Chapter 1 - Vector Space of Linear Maps|pointwise vector space operations]] in $\mathcal{L}(V)$, the definition of $I_V$, and [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of linear combinations]] (specifically $(-\lambda)v = -(\lambda v)$), one has:
$$
\begin{gather}
(T - \lambda I_V)v = Tv - \lambda(I_V v) = Tv - \lambda v. \tag{1}
\end{gather}
$$
Consequently, for every $v \in V$:
$$
\begin{gather}
Tv = \lambda v \iff Tv - \lambda v = 0_V \iff (T - \lambda I_V)v = 0_V \iff v \in \operatorname{null}(T - \lambda I_V). \tag{2}
\end{gather}
$$
By definition, condition (a) holds if and only if there exists $v \in V$ with $v \neq 0_V$ and $Tv = \lambda v$. By step 2, this holds if and only if $\operatorname{null}(T - \lambda I_V) \neq \{0_V\}$. By the [[Proof of Null-Space Criterion for Injectivity|null-space criterion for injectivity]], $\operatorname{null}(T - \lambda I_V) \neq \{0_V\}$ holds if and only if $T - \lambda I_V$ is not injective—which is precisely condition (b). Thus (a) $\iff$ (b).

---
### Equivalence of (b), (c), and (d)
Because $V$ is finite-dimensional and $T - \lambda I_V \in \mathcal{L}(V)$ maps $V$ to $V$ (two spaces of equal finite dimension $\dim V = \dim V$), the [[Proof of Equivalence of Invertibility Injectivity and Surjectivity on Equidimensional Spaces|equivalence of invertibility, injectivity, and surjectivity on equidimensional spaces]] certifies that:
$$
\begin{gather}
T - \lambda I_V \text{ is invertible} \iff T - \lambda I_V \text{ is injective} \iff T - \lambda I_V \text{ is surjective}. \tag{3}
\end{gather}
$$
Negating every statement in step 3 yields the equivalence of conditions (d), (b), and (c). Combining this with (a) $\iff$ (b) establishes the mutual equivalence of (a), (b), (c), and (d).
$$\textbf{Q.E.D.}$$