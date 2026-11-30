---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a vector space over $\mathbb{F}$ (assumed finite-dimensional in parts (b) and (c) of Proposition 1, and arbitrary in part (a) of Proposition 1 and in Proposition 2) with unique additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), and let $U$ be a subspace of $V$. Let $i : U \to V$ denote the inclusion map $i(u) := u$ (verified linear in [[Proof of Dimension of the Annihilator]]), and let $\pi \in \mathcal{L}(V, V/U)$ denote the quotient map $\pi(v) := v + U$ ([[Chapter 5 - Products and Quotients of Vector Spaces]], verified linear in [[Proof of Dimension of a Quotient Space]]), where $V/U$ and $V'/U^0$ carry their quotient vector space structures over $\mathbb{F}$ ([[Proof of Vector Space Structure of the Quotient Space]], [[Proof that the Annihilator Is a Subspace]]). Taking $V = \mathbb{F}^3$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $U = \{(x_1, x_2, 0_{\mathbb{F}}) : x_1, x_2 \in \mathbb{F}\}$—where $U^0 = \operatorname{span}(\varphi_3)$, $\widetilde{i'}(\varphi + U^0) = \varphi \circ i$ is an isomorphism from $(\mathbb{F}^3)'/U^0$ onto $U'$, and $\pi' : (\mathbb{F}^3/U)' \to U^0$ is an isomorphism—supplies an explicit non-degenerate witness satisfying the hypotheses of both propositions simultaneously.

---
# Proposition 1

### Boundary Cases ($U = \{0_V\}$ and $U = V$)
1. **Zero Subspace ($U = \{0_V\}$):** Here $U^0 = V'$ ([[Proof that the Annihilator Is a Subspace]]), so $V'/U^0 = \{V'\}$ and $U' = \{0_{U'}\}$ are both $0$-dimensional spaces, and $\widetilde{i'}(V') = 0_{U'}$ is an isomorphism.
2. **Full Ambient Subspace ($U = V$):** Here $U^0 = \{0_{V'}\}$ and $i = I_V$, so $i' = I_{V'}$ (Proposition 2 of [[Proof of Algebraic Properties of Dual Maps]]), $V'/\{0_{V'}\} = \{\{\varphi\} : \varphi \in V'\}$, and $\widetilde{i'}(\{\varphi\}) = \varphi$ is an isomorphism onto $V' = U'$.

### Parts (a)–(c): Null Space, Range, and Natural Isomorphism $\widetilde{i'} : V'/U^0 \to U'$
Because $i \in \mathcal{L}(U, V)$, Proposition 1 of [[Proof of Algebraic Properties of Dual Maps]] gives $i' \in \mathcal{L}(V', U')$, defined by $i'(\varphi) = \varphi \circ i$ for each $\varphi \in V'$.

1. **Part (a) ($\operatorname{null} i' = U^0$, for arbitrary $V$):** Let $\varphi \in V'$ be arbitrary. Using function equality ([[Chapter 4 - Functions and Cardinality]]) and $i(u) = u$:
$$
\begin{gather}
\varphi \in \operatorname{null} i' \iff i'(\varphi) = 0_{U'} \iff (\varphi \circ i)(u) = 0_{\mathbb{F}}\ \forall u \in U \iff \varphi(u) = 0_{\mathbb{F}}\ \forall u \in U \iff \varphi \in U^0 \tag{1}
\end{gather}
$$
   Step 1 proves $\operatorname{null} i' = U^0$ without any finite-dimensionality assumption.
2. **Part (b) ($\operatorname{range} i' = U'$, for finite-dimensional $V$):** By definition, $\operatorname{range} i' \subseteq U'$. Conversely, suppose $V$ is finite-dimensional and let $\psi \in U' = \mathcal{L}(U, \mathbb{F})$ be arbitrary. Because $U$ is a subspace of the finite-dimensional space $V$, [[Proof of Extension of Linear Maps from Subspaces]] yields a linear functional $\varphi \in \mathcal{L}(V, \mathbb{F}) = V'$ such that $\varphi(u) = \psi(u)$ for every $u \in U$. Thus $(i'(\varphi))(u) = (\varphi \circ i)(u) = \varphi(u) = \psi(u)$ for all $u \in U$, so function equality gives $i'(\varphi) = \psi \in \operatorname{range} i'$. Hence $\operatorname{range} i' = U'$.
3. **Part (c) ($\widetilde{i'} : V'/U^0 \to U'$ is an isomorphism, for finite-dimensional $V$):** Applying [[Proof of the First Isomorphism Theorem for Vector Spaces]] to $i' \in \mathcal{L}(V', U')$ together with $\operatorname{null} i' = U^0$ (step 1) shows that the induced map $\widetilde{i'} : V'/U^0 \to U'$ defined by $\widetilde{i'}(\varphi + U^0) := i'(\varphi) = \varphi \circ i$ is well-defined, linear, injective, and satisfies $\operatorname{range} \widetilde{i'} = \operatorname{range} i'$. By Part (b), $\operatorname{range} \widetilde{i'} = U'$, so $\widetilde{i'}$ is surjective onto $U'$. Applying [[Proof of Equivalence of Invertibility and Bijectivity for Linear Maps]] concludes that $\widetilde{i'}$ is an isomorphism from $V'/U^0$ onto $U'$ ([[Chapter 4 - Invertibility and Isomorphisms]]).

---
# Proposition 2

### Boundary Cases ($U = \{0_V\}$ and $U = V$)
1. **Zero Subspace ($U = \{0_V\}$):** Here $U^0 = V'$, $\pi(v) = \{v\}$ is invertible with inverse $\{v\} \mapsto v$, and $\pi' \in \mathcal{L}((V/\{0_V\})', V')$ is invertible by Proposition 2 of [[Proof of Algebraic Properties of Dual Maps]] (with inverse $(\pi^{-1})'$).
2. **Full Ambient Subspace ($U = V$):** Here $V/V = \{V\} = \{0_{V/V}\}$ is a zero space, $(V/V)' = \{0_{(V/V)'}\}$, and $U^0 = V^0 = \{0_{V'}\}$ ([[Proof that the Annihilator Is a Subspace]]). Then $\pi'$ maps the sole element $0_{(V/V)'}$ to $0_{V'}$, giving an isomorphism $(V/V)' \to U^0$.

### Parts (a)–(c): Natural Isomorphism $\pi' : (V/U)' \to U^0$ (Arbitrary $V$)
Notice that no finite-dimensionality hypothesis on $V$ or $U$ is required. Because $\pi \in \mathcal{L}(V, V/U)$, Proposition 1 of [[Proof of Algebraic Properties of Dual Maps]] gives $\pi' \in \mathcal{L}((V/U)', V')$, defined by $\pi'(\psi) = \psi \circ \pi$ for each $\psi \in (V/U)'$.

1. **Part (a) (Injectivity of $\pi'$):** Suppose $\psi \in \operatorname{null} \pi'$, so $\pi'(\psi) = \psi \circ \pi = 0_{V'}$. Let $x \in V/U$ be arbitrary. By definition of the quotient space $V/U$ ([[Chapter 5 - Products and Quotients of Vector Spaces]]), there exists $v \in V$ such that $x = v + U = \pi(v)$. Evaluating $\psi$ at $x$ gives:
$$
\begin{gather}
\psi(x) = \psi(\pi(v)) = (\psi \circ \pi)(v) = 0_{V'}(v) = 0_{\mathbb{F}} \tag{2}
\end{gather}
   Because step 2 holds for every $x \in V/U$, function equality ([[Chapter 4 - Functions and Cardinality]]) gives $\psi = 0_{(V/U)'}$. Thus $\operatorname{null} \pi' = \{0_{(V/U)'}\}$, so $\pi'$ is injective ([[Proof of Null-Space Criterion for Injectivity]]).
2. **Part (b) ($\operatorname{range} \pi' = U^0$):**
   - ($\subseteq$): Suppose $\varphi \in \operatorname{range} \pi'$, so $\varphi = \pi'(\psi) = \psi \circ \pi$ for some $\psi \in (V/U)'$. For every $u \in U$, since $u - 0_V = u \in U$, [[Proof of Equality and Disjointness Criterion for Translates]] gives $\pi(u) = u + U = 0_V + U = 0_{V/U}$. Applying Proposition 1 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]] to $\psi$ yields:
$$
\begin{gather}
\varphi(u) = (\psi \circ \pi)(u) = \psi(\pi(u)) = \psi(0_{V/U}) = 0_{\mathbb{F}} \tag{3}
\end{gather}
     Step 3 places $\varphi \in U^0$, proving $\operatorname{range} \pi' \subseteq U^0$.
   - ($\supseteq$): Conversely, suppose $\varphi \in U^0 \subseteq \mathcal{L}(V, \mathbb{F})$. By definition of $U^0$, $\varphi(u) = 0_{\mathbb{F}}$ for all $u \in U$, meaning $U \subseteq \operatorname{null} \varphi$. Applying [[Proof of Universal Property of Quotient Spaces]] (which holds without finite-dimensionality assumptions) produces a (unique) linear map $\psi \in \mathcal{L}(V/U, \mathbb{F}) = (V/U)'$ such that $\varphi = \psi \circ \pi = \pi'(\psi)$. Hence $\varphi \in \operatorname{range} \pi'$, proving $U^0 \subseteq \operatorname{range} \pi'$.
   Combining both inclusions yields $\operatorname{range} \pi' = U^0$.
3. **Part (c) (Isomorphism onto $U^0$):** By [[Proof that the Annihilator Is a Subspace]], $U^0$ is a subspace of $V'$ and hence a vector space over $\mathbb{F}$ under the restricted operations from $V'$. Restricting the codomain of $\pi'$ to $\operatorname{range} \pi' = U^0$ defines $\widehat{\pi'} : (V/U)' \to U^0$ by $\widehat{\pi'}(\psi) := \pi'(\psi)$, which belongs to $\mathcal{L}((V/U)', U^0)$ because the operations on $U^0$ agree with those on $V'$. By Part (a), $\widehat{\pi'}$ is injective; by Part (b), $\widehat{\pi'}$ is surjective onto $U^0$. Applying [[Proof of Equivalence of Invertibility and Bijectivity for Linear Maps]] (which holds without finite-dimensionality assumptions) establishes that $\widehat{\pi'}$ (that is, $\pi'$ viewed with codomain $U^0$) is an isomorphism from $(V/U)'$ onto $U^0$ ([[Chapter 4 - Invertibility and Isomorphisms]]).
$$\textbf{Q.E.D.}$$