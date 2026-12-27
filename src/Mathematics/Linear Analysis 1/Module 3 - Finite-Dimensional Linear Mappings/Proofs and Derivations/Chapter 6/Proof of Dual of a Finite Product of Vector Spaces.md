---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $m \in \mathbb{N}$ be a positive integer, and let $V_1, \dots, V_m$ be arbitrary (not necessarily finite-dimensional) vector spaces over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identities]] $0_{V_1}, \dots, 0_{V_m}$. Equip the [[Chapter 5 - Products and Quotients of Vector Spaces|product]] $V_1 \times \cdots \times V_m$ and the dual product $V_1' \times \cdots \times V_m'$ with their [[Proof of Vector Space Structure of the Product of Vector Spaces|componentwise vector space structures]] over $\mathbb{F}$, where each [[Chapter 6 - Duality|dual space]] $V_k' := \mathcal{L}(V_k, \mathbb{F})$ and $(V_1 \times \cdots \times V_m)' := \mathcal{L}(V_1 \times \cdots \times V_m, \mathbb{F})$ carries its [[Chapter 1 - Vector Space of Linear Maps|pointwise vector space structure]] over $\mathbb{F}$. Taking $m = 2$, $V_1 = \mathbb{F}$ (a vector space over itself by the [[Chapter 1 - Scalar Fields and Coordinate Spaces|field axioms]]), and $V_2 = \mathbb{F}^2$ (a vector space over $\mathbb{F}$ by [[Proof of Algebraic Properties of Fn|the algebraic properties of coordinate spaces]])—where the canonical slot embeddings $\iota_1(a) := (a, (0_{\mathbb{F}}, 0_{\mathbb{F}}))$ and $\iota_2(b, c) := (0_{\mathbb{F}}, (b, c))$ induce $\Phi(\varphi) := (\varphi \circ \iota_1, \varphi \circ \iota_2)$ mapping $(\mathbb{F} \times \mathbb{F}^2)'$ isomorphically onto $\mathbb{F}' \times (\mathbb{F}^2)'$, with the nonzero functional $\varphi(a, (b, c)) := a + b$ mapped to $(a \mapsto a,\, (b, c) \mapsto b)$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Cases ($m = 1$ and Zero Factor Spaces)
1. **Single Factor ($m = 1$):** Here the single-factor product $V_1^1 := \{(v_1) : v_1 \in V_1\}$ consists of $1$-tuples of elements of $V_1$, and $(V_1')^1 := \{(\varphi_1) : \varphi_1 \in V_1'\}$ consists of $1$-tuples of elements of $V_1'$. The canonical embedding $\iota_1 : V_1 \to V_1^1$ given by $\iota_1(v_1) := (v_1)$ is linear and bijective (hence an isomorphism, with inverse $\iota_1^{-1}((v_1)) = v_1$), and the linear map $\Phi_1 : (V_1^1)' \to (V_1')^1$ given by $\Phi_1(\varphi) := (\varphi \circ \iota_1)$ is a bijection—hence an isomorphism—with inverse $\Phi_1^{-1}((\varphi_1)) = \varphi_1 \circ \iota_1^{-1}$ (which maps $(v_1) \mapsto \varphi_1(v_1)$), since $(\varphi \circ \iota_1) \circ \iota_1^{-1} = \varphi$ for all $\varphi \in (V_1^1)'$ and $\big((\varphi_1 \circ \iota_1^{-1}) \circ \iota_1\big) = (\varphi_1)$ for all $(\varphi_1) \in (V_1')^1$.
2. **All Factors Zero ($V_k = \{0_{V_k}\}$ for all $k \in \{1, \dots, m\}$):** Here $V_1 \times \cdots \times V_m = \{(0_{V_1}, \dots, 0_{V_m})\}$. Because [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|linear maps preserve zero]], every linear functional on a zero space is the zero functional, so $(V_1 \times \cdots \times V_m)'$ and $V_1' \times \cdots \times V_m'$ are both zero spaces, and the unique map sending $0_{(V_1 \times \cdots \times V_m)'}$ to $(0_{V_1'}, \dots, 0_{V_m'})$ is an isomorphism.

---
### Application of the Product Universal-Property Isomorphism
By the [[Chapter 1 - Scalar Fields and Coordinate Spaces|field axioms]] of $\mathbb{F}$ (with scalar distributivity $(a + b)x = ax + bx$ following from distributivity and commutativity of multiplication), the scalar field $W := \mathbb{F}$ is a [[Chapter 2 - Axiomatic Vector Spaces and Elementary Properties|vector space]] over $\mathbb{F}$ under its field addition and multiplication. For each $k \in \{1, \dots, m\}$, let $\iota_k \in \mathcal{L}(V_k, V_1 \times \cdots \times V_m)$ denote the $k$-th canonical embedding, defined for all $v_k \in V_k$ by:
$$
\begin{gather}
\iota_k(v_k) := (0_{V_1}, \dots, 0_{V_{k-1}}, v_k, 0_{V_{k+1}}, \dots, 0_{V_m}) \tag{1}
\end{gather}
$$
Because $m \ge 1$ and $V_1, \dots, V_m, \mathbb{F}$ are arbitrary vector spaces over $\mathbb{F}$, the [[Proof of Universal-Property Isomorphisms for Products of Vector Spaces|universal-property isomorphism for products]] applies directly with $W = \mathbb{F}$ (without any finite-dimensionality assumption on $V_1, \dots, V_m$) and proves that the map:
$$
\begin{gather}
\Phi : \mathcal{L}(V_1 \times \cdots \times V_m, \mathbb{F}) \to \mathcal{L}(V_1, \mathbb{F}) \times \cdots \times \mathcal{L}(V_m, \mathbb{F}), \qquad \Phi(\varphi) := (\varphi \circ \iota_1, \dots, \varphi \circ \iota_m) \tag{2}
\end{gather}
$$
is a [[Chapter 4 - Invertibility and Isomorphisms|linear isomorphism]]. Moreover, because $\Phi$ is bijective and the surjectivity construction in the [[Proof of Universal-Property Isomorphisms for Products of Vector Spaces|universal-property isomorphism for products]] maps the linear functional $(v_1, \dots, v_m) \mapsto \sum_{k=1}^m \varphi_k(v_k)$ to $(\varphi_1, \dots, \varphi_m)$, the inverse $\Phi^{-1} : V_1' \times \cdots \times V_m' \to (V_1 \times \cdots \times V_m)'$ satisfies, for all $(\varphi_1, \dots, \varphi_m) \in V_1' \times \cdots \times V_m'$ and all $(v_1, \dots, v_m) \in V_1 \times \cdots \times V_m$:
$$
\begin{gather}
\big(\Phi^{-1}(\varphi_1, \dots, \varphi_m)\big)(v_1, \dots, v_m) = \sum_{k=1}^m \varphi_k(v_k) \tag{3}
\end{gather}
$$
Substituting the [[Chapter 6 - Duality|dual-space identifications]] $(V_1 \times \cdots \times V_m)' = \mathcal{L}(V_1 \times \cdots \times V_m, \mathbb{F})$ and $V_k' = \mathcal{L}(V_k, \mathbb{F})$ into step 2 (consistent with the domain and codomain of $\Phi^{-1}$ in step 3) establishes that $(V_1 \times \cdots \times V_m)'$ and $V_1' \times \cdots \times V_m'$ are isomorphic vector spaces.
$$\textbf{Q.E.D.}$$