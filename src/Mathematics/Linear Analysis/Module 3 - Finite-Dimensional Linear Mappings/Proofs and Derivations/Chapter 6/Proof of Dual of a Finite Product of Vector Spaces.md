---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $m \in \mathbb{N}$ be a positive integer, and let $V_1, \dots, V_m$ be arbitrary (not necessarily finite-dimensional) vector spaces over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identities]] $0_{V_1}, \dots, 0_{V_m}$. Equip the [[Chapter 5 - Products and Quotients of Vector Spaces|product]] $V_1 \times \cdots \times V_m$ and the dual product $V_1' \times \cdots \times V_m'$ with their [[Proof of Vector Space Structure of the Product of Vector Spaces|componentwise vector space structures]] over $\mathbb{F}$, where each [[Chapter 6 - Duality|dual space]] $V_k' := \mathcal{L}(V_k, \mathbb{F})$ and $(V_1 \times \cdots \times V_m)' := \mathcal{L}(V_1 \times \cdots \times V_m, \mathbb{F})$ carries its [[Chapter 1 - Vector Space of Linear Maps|pointwise vector space structure]] over $\mathbb{F}$. Taking $m = 2$, $V_1 = \mathbb{F}$, and $V_2 = \mathbb{F}^2$ [[Proof of Algebraic Properties of Fn|over $\mathbb{F}$]]—where $\Phi(\varphi) := (\varphi \circ \iota_1, \varphi \circ \iota_2)$ maps $(\mathbb{F} \times \mathbb{F}^2)'$ isomorphically onto $\mathbb{F}' \times (\mathbb{F}^2)'$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Cases ($m = 1$ and Zero Factor Spaces)
1. **Single Factor ($m = 1$):** Here $V_1 \times \cdots \times V_1$ consists of $1$-tuples $(v_1)$ for $v_1 \in V_1$, and $V_1' \times \cdots \times V_1'$ consists of $1$-tuples $(\varphi_1)$ for $\varphi_1 \in V_1'$. The canonical embedding $\iota_1 : V_1 \to (V_1)$ given by $\iota_1(v_1) := (v_1)$ is an isomorphism, and $\varphi \mapsto (\varphi \circ \iota_1)$ is an isomorphism from $(V_1)'$ onto $(V_1')^1$ with inverse $(\varphi_1) \mapsto \big((v_1) \mapsto \varphi_1(v_1)\big)$.
2. **All Factors Zero ($V_k = \{0_{V_k}\}$ for all $k \in \{1, \dots, m\}$):** Here $V_1 \times \cdots \times V_m = \{(0_{V_1}, \dots, 0_{V_m})\}$. Because [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|linear maps preserve zero]], every linear functional on a zero space is the zero functional, so $(V_1 \times \cdots \times V_m)'$ and $V_1' \times \cdots \times V_m'$ are both zero spaces, and the unique map sending $0_{(V_1 \times \cdots \times V_m)'}$ to $(0_{V_1'}, \dots, 0_{V_m'})$ is an isomorphism.

---
### Application of the Product Universal-Property Isomorphism
Since [[Proof of Algebraic Properties of Fn|$\mathbb{F}^n$ is a vector space over $\mathbb{F}$]] (with $n = 1$), the scalar field $W := \mathbb{F}$ is a vector space over $\mathbb{F}$. For each $k \in \{1, \dots, m\}$, let $\iota_k \in \mathcal{L}(V_k, V_1 \times \cdots \times V_m)$ denote the $k$-th canonical embedding:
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
is a [[Chapter 4 - Invertibility and Isomorphisms|linear isomorphism]]. Moreover, by [[Proof of Universal-Property Isomorphisms for Products of Vector Spaces|the explicit inverse formula]], $\Phi^{-1} : V_1' \times \cdots \times V_m' \to (V_1 \times \cdots \times V_m)'$ is given by:
$$
\begin{gather}
\big(\Phi^{-1}(\varphi_1, \dots, \varphi_m)\big)(v_1, \dots, v_m) = \sum_{k=1}^m \varphi_k(v_k) \tag{3}
\end{gather}
$$
Substituting the [[Chapter 6 - Duality|dual-space identifications]] $(V_1 \times \cdots \times V_m)' = \mathcal{L}(V_1 \times \cdots \times V_m, \mathbb{F})$ and $V_k' = \mathcal{L}(V_k, \mathbb{F})$ into step 2 and step 3 establishes that $(V_1 \times \cdots \times V_m)'$ and $V_1' \times \cdots \times V_m'$ are isomorphic vector spaces.
$$\textbf{Q.E.D.}$$