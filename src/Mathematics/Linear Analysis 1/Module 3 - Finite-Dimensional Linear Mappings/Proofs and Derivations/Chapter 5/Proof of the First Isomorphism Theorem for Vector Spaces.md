---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ and $W$ be arbitrary (not necessarily finite-dimensional) vector spaces over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identities]] $0_V \in V$ and $0_W \in W$, and let $T \in \mathcal{L}(V, W)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear map]]. Since $\operatorname{null} T$ is a [[Proof that the Null Space Is a Subspace|subspace]] of $V$, $V/\operatorname{null} T$ is a vector space over $\mathbb{F}$ with additive identity $0_{V/\operatorname{null} T} = 0_V + \operatorname{null} T$ under the [[Proof of Vector Space Structure of the Quotient Space|vector space structure]] of the [[Chapter 5 - Products and Quotients of Vector Spaces|quotient space]]. Let $\pi : V \to V/\operatorname{null} T$ be the quotient map $\pi(v) := v + \operatorname{null} T$, which belongs to $\mathcal{L}(V, V/\operatorname{null} T)$ directly from the [[Chapter 5 - Products and Quotients of Vector Spaces|quotient-space operations]] ($\pi(u + v) = (u + v) + \operatorname{null} T = \pi(u) + \pi(v)$ and $\pi(\lambda v) = (\lambda v) + \operatorname{null} T = \lambda \pi(v)$ for all $u, v \in V$ and $\lambda \in \mathbb{F}$), and define $\widetilde{T} : V/\operatorname{null} T \to W$ by $\widetilde{T}(v + \operatorname{null} T) := Tv$. Taking $V = \mathbb{F}^3$ and $W = \mathbb{F}^2$ ([[Proof of Algebraic Properties of Fn|coordinate spaces]] over $\mathbb{F}$) with $T(x_1, x_2, x_3) := (x_1, x_2)$—where $\operatorname{null} T = \{(0_{\mathbb{F}}, 0_{\mathbb{F}}, x_3) : x_3 \in \mathbb{F}\}$, $\operatorname{range} T = \mathbb{F}^2$, and $\widetilde{T}((x_1, x_2, x_3) + \operatorname{null} T) = (x_1, x_2)$ is an isomorphism from $V/\operatorname{null} T$ onto $\mathbb{F}^2$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Cases ($V = \{0_V\}$ and $T = 0_{\mathcal{L}(V, W)}$)
1. **Zero Domain ($V = \{0_V\}$):** Here $\operatorname{null} T = \{0_V\}$, $V/\operatorname{null} T = \{0_V + \{0_V\}\}$, and $\operatorname{range} T = \{0_W\}$ by [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero]]. The map $\widetilde{T}$ sends the sole element $0_V + \{0_V\}$ to $0_W$, satisfying $\widetilde{T} \circ \pi = T$, $\operatorname{null} \widetilde{T} = \{0_{V/\operatorname{null} T}\}$, $\operatorname{range} \widetilde{T} = \{0_W\} = \operatorname{range} T$, and $V/\operatorname{null} T \cong \{0_W\}$.
2. **Zero Map ($T = 0_{\mathcal{L}(V, W)}$):** Here $\operatorname{null} T = V$, $V/\operatorname{null} T = \{V\} = \{0_{V/V}\}$, and $\operatorname{range} T = \{0_W\}$. Every representative $v \in V$ satisfies $Tv = 0_W$, so $\widetilde{T}(V) = 0_W$ is well-defined and linear, satisfies $\widetilde{T} \circ \pi = T$, is injective ($\operatorname{null} \widetilde{T} = \{V\}$), has $\operatorname{range} \widetilde{T} = \{0_W\} = \operatorname{range} T$, and induces an isomorphism $V/V \cong \{0_W\}$.

---
### Item 1: Well-Definedness and Linearity of $\widetilde{T}$
1. **Well-Definedness:** Because translates in $V/\operatorname{null} T$ can admit distinct representatives, verify that $\widetilde{T}(v + \operatorname{null} T) := Tv$ is [[Chapter 4 - Functions and Cardinality|well-defined]] (depends only on the translate). Suppose $u, v \in V$ satisfy:
$$
\begin{gather}
u + \operatorname{null} T = v + \operatorname{null} T \tag{1}
\end{gather}
$$
   By the [[Proof of Equality and Disjointness Criterion for Translates|equality criterion for translates]], step 1 forces $u - v \in \operatorname{null} T$, whence $T(u - v) = 0_W$. Applying additivity of $T$ and [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of additive inverses]] ($T(-v) = -Tv$) yields:
$$
\begin{gather}
Tu - Tv = T(u + (-v)) = T(u - v) = 0_W \tag{2}
\end{gather}
   Adding $Tv$ to both sides of step 2 gives $Tu = Tv$. Therefore $\widetilde{T} : V/\operatorname{null} T \to W$ is well-defined.
2. **Linearity:** Let $u + \operatorname{null} T, v + \operatorname{null} T \in V/\operatorname{null} T$ (with $u, v \in V$) and $\lambda \in \mathbb{F}$ be arbitrary. Using the [[Chapter 5 - Products and Quotients of Vector Spaces|quotient-space operations]] and [[Chapter 1 - Vector Space of Linear Maps|linearity]] of $T$ yields:
$$
\begin{align}
\widetilde{T}\big((u + \operatorname{null} T) + (v + \operatorname{null} T)\big) &= \widetilde{T}\big((u + v) + \operatorname{null} T\big) = T(u + v) \\[2mm]
&= Tu + Tv = \widetilde{T}(u + \operatorname{null} T) + \widetilde{T}(v + \operatorname{null} T) \tag{3} \\[3mm]
\widetilde{T}\big(\lambda(v + \operatorname{null} T)\big) &= \widetilde{T}\big((\lambda v) + \operatorname{null} T\big) = T(\lambda v) \\[2mm]
&= \lambda (Tv) = \lambda \widetilde{T}(v + \operatorname{null} T) \tag{4}
\end{align}
$$
   Step 3 and step 4 prove $\widetilde{T} \in \mathcal{L}(V/\operatorname{null} T, W)$.

---
### Verification of Items 2–5
1. **Item 2 ($\widetilde{T} \circ \pi = T$):** For every $v \in V$:
$$
\begin{gather}
(\widetilde{T} \circ \pi)(v) = \widetilde{T}(\pi(v)) = \widetilde{T}(v + \operatorname{null} T) = Tv \tag{5}
\end{gather}
$$
   By [[Chapter 4 - Functions and Cardinality|function equality]], step 5 establishes $\widetilde{T} \circ \pi = T$.
2. **Item 3 (Injectivity of $\widetilde{T}$):** Suppose $v + \operatorname{null} T \in \operatorname{null} \widetilde{T}$ (with $v \in V$). Then $0_W = \widetilde{T}(v + \operatorname{null} T) = Tv$, placing $v \in \operatorname{null} T$. Because $v - 0_V = v \in \operatorname{null} T$, the [[Proof of Equality and Disjointness Criterion for Translates|equality criterion for translates]] yields:
$$
\begin{gather}
v + \operatorname{null} T = 0_V + \operatorname{null} T = 0_{V/\operatorname{null} T} \tag{6}
\end{gather}
   Step 6 gives $\operatorname{null} \widetilde{T} \subseteq \{0_{V/\operatorname{null} T}\}$; because $0_{V/\operatorname{null} T} \in \operatorname{null} \widetilde{T}$ by [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero]], $\operatorname{null} \widetilde{T} = \{0_{V/\operatorname{null} T}\}$. By the [[Proof of Null-Space Criterion for Injectivity|null-space criterion for injectivity]], $\widetilde{T}$ is injective.
3. **Item 4 ($\operatorname{range} \widetilde{T} = \operatorname{range} T$):** By definition of $\widetilde{T}$ and the quotient space $V/\operatorname{null} T$:
$$
\begin{gather}
\operatorname{range} \widetilde{T} = \{\widetilde{T}(v + \operatorname{null} T) : v \in V\} = \{Tv : v \in V\} = \operatorname{range} T \tag{7}
\end{gather}
$$
4. **Item 5 ($V/\operatorname{null} T \cong \operatorname{range} T$):** Since $\operatorname{range} T$ is a [[Proof that the Range Is a Subspace|subspace]] of $W$, it is a vector space over $\mathbb{F}$ whose operations are the restrictions of those on $W$. Define the codomain-restricted map $\widehat{T} : V/\operatorname{null} T \to \operatorname{range} T$ by $\widehat{T}(v + \operatorname{null} T) := \widetilde{T}(v + \operatorname{null} T) = Tv$. By step 3 and step 4 (because operations on $\operatorname{range} T$ agree with those on $W$), $\widehat{T} \in \mathcal{L}(V/\operatorname{null} T, \operatorname{range} T)$. By step 6, $\operatorname{null} \widehat{T} = \operatorname{null} \widetilde{T} = \{0_{V/\operatorname{null} T}\}$, so $\widehat{T}$ is [[Proof of Null-Space Criterion for Injectivity|injective]]; by step 7, $\operatorname{range} \widehat{T} = \operatorname{range} \widetilde{T} = \operatorname{range} T$, so $\widehat{T}$ is [[Chapter 2 - Null Spaces and Ranges|surjective]] onto $\operatorname{range} T$. Applying the [[Proof of Equivalence of Invertibility and Bijectivity for Linear Maps|equivalence of invertibility and bijectivity]] (which holds without finite-dimensionality assumptions on $V$ or $W$) certifies that $\widehat{T}$ is invertible, hence an [[Chapter 4 - Invertibility and Isomorphisms|isomorphism]] of $V/\operatorname{null} T$ onto $\operatorname{range} T$. Thus $V/\operatorname{null} T \cong \operatorname{range} T$ canonically (without any choice of basis or complement).
$$\textbf{Q.E.D.}$$
