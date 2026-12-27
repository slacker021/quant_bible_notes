---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ and $W$ be finite-dimensional vector spaces over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identities]] $0_V \in V$ and $0_W \in W$ satisfying $\dim V = \dim W$, and let $T \in \mathcal{L}(V, W)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear map]]. Taking the [[Proof of Algebraic Properties of Fn|vector space]] $V = W = \mathbb{F}^2$ over $\mathbb{F}$ with $T(x_1, x_2) := (x_1 + x_2, x_2)$—where $\dim V = \dim W = 2$, $T$ is invertible with $T^{-1}(x_1, x_2) = (x_1 - x_2, x_2)$, $\operatorname{null} T = \{0_{\mathbb{F}^2}\}$, and $\operatorname{range} T = \mathbb{F}^2$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Case ($\dim V = \dim W = 0$)
Assume that $\dim V = \dim W = 0$. Because $V$ and $W$ are finite-dimensional, each [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|possesses a basis]] of length $0$—necessarily the empty list $()$—so the [[Proof that Span is the Smallest Containing Subspace|span of the empty list]] gives $V = \operatorname{span}(()) = \{0_V\}$ and $W = \operatorname{span}(()) = \{0_W\}$. By the [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]], $T(0_V) = 0_W$. Consequently, $T$ is injective (since $0_V$ is the sole element of $V$), $T$ is surjective (since $\operatorname{range} T = \{0_W\} = W$), and the zero map $S \in \mathcal{L}(W, V)$ defined by $S(0_W) := 0_V$ satisfies $ST = I_V$ and $TS = I_W$, making $T$ invertible. Thus all three conditions hold simultaneously.

---
### Equivalence of Injectivity and Surjectivity ($\dim V = \dim W \ge 1$)
Assume henceforth that $\dim V = \dim W \ge 1$. Because $V$ is finite-dimensional, the [[Proof of the Fundamental Theorem of Linear Maps|Fundamental Theorem of Linear Maps]] ensures that $\operatorname{null} T$ and $\operatorname{range} T$ are finite-dimensional and satisfy:
$$
\begin{gather}
\dim V = \dim \operatorname{null} T + \dim \operatorname{range} T \tag{1}
\end{gather}
$$

1. **Injective Implies Surjective:** Assume that $T$ is injective. By the [[Proof of Null-Space Criterion for Injectivity|null-space criterion for injectivity]], $\operatorname{null} T = \{0_V\}$, so the [[Proof of Uniqueness of Basis Classification|uniqueness of basis classification]] identifies $()$ (of length $0$) as the unique basis of $\operatorname{null} T$, giving $\dim \operatorname{null} T = 0$. Substituting this into step 1 and using $\dim V = \dim W$ yields:
$$
\begin{gather}
\dim \operatorname{range} T = \dim V - \dim \operatorname{null} T = \dim V - 0 = \dim W \tag{2}
\end{gather}
$$
   Because $\operatorname{range} T$ is a [[Proof that the Range Is a Subspace|subspace]] of the finite-dimensional space $W$ with $\dim \operatorname{range} T = \dim W$ by step 2, the fact that a [[Proof that a Subspace of Full Dimension Equals the Ambient Space|subspace of full dimension equals the ambient space]] forces $\operatorname{range} T = W$, proving that $T$ is [[Chapter 2 - Null Spaces and Ranges|surjective]].
2. **Surjective Implies Injective:** Conversely, assume that $T$ is surjective, so $\operatorname{range} T = W$ and hence $\dim \operatorname{range} T = \dim W = \dim V$. Substituting into step 1 yields:
$$
\begin{gather}
\dim \operatorname{null} T = \dim V - \dim \operatorname{range} T = \dim V - \dim V = 0 \tag{3}
\end{gather}
$$
   Because $\operatorname{null} T$ is a finite-dimensional [[Proof that the Null Space Is a Subspace|subspace]] of $V$ with $\dim \operatorname{null} T = 0$ by step 3, it [[Proof of Existence of a Basis in Finite-Dimensional Vector Spaces|possesses a basis]] of length $0$—necessarily the empty list $()$—so the [[Proof that Span is the Smallest Containing Subspace|span of the empty list]] forces $\operatorname{null} T = \operatorname{span}(()) = \{0_V\}$. Applying the [[Proof of Null-Space Criterion for Injectivity|null-space criterion for injectivity]] shows that $T$ is injective.

---
### Equivalence with Invertibility
By the preceding section, $T$ is injective if and only if $T$ is surjective. Therefore, if $T$ is either injective or surjective, $T$ is both injective and surjective. Combining this equivalence with the [[Proof of Equivalence of Invertibility and Bijectivity for Linear Maps|equivalence of invertibility and bijectivity for linear maps]] yields:
$$
\begin{gather}
T \text{ is invertible} \iff T \text{ is injective and surjective} \iff T \text{ is injective} \iff T \text{ is surjective} \tag{4}
\end{gather}
$$
Combining step 4 (for $\dim V = \dim W \ge 1$) with the boundary case $\dim V = \dim W = 0$ completes the proof.
$$\textbf{Q.E.D.}$$