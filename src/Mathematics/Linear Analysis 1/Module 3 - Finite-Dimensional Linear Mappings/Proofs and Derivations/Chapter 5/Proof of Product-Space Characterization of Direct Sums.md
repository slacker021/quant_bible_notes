---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be an arbitrary (not necessarily finite-dimensional) vector space over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identity]] $0_V \in V$, let $m \in \mathbb{N}$ be a positive integer, and let $V_1, \dots, V_m$ be subspaces of $V$. Equip the [[Chapter 5 - Products and Quotients of Vector Spaces|product]] $V_1 \times \cdots \times V_m$ with its [[Proof of Vector Space Structure of the Product of Vector Spaces|vector space structure]] over $\mathbb{F}$, whose additive identity is $(0_V, \dots, 0_V)$ because each $V_k$ [[Proof of the Subspace Criterion|has additive identity]] $0_V$. Define $\Gamma : V_1 \times \cdots \times V_m \to V_1 + \cdots + V_m$ by:
$$
\begin{gather}
\Gamma(v_1, \dots, v_m) := v_1 + \cdots + v_m \tag{1}
\end{gather}
$$
Taking $V = \mathbb{F}^2$ as a [[Proof of Algebraic Properties of Fn|vector space over]] $\mathbb{F}$ with $m = 2$, $V_1 = \{(x, 0_{\mathbb{F}}) : x \in \mathbb{F}\}$, and $V_2 = \{(0_{\mathbb{F}}, y) : y \in \mathbb{F}\}$—where $\Gamma((x, 0_{\mathbb{F}}), (0_{\mathbb{F}}, y)) = (x, y)$ is injective and $V_1 + V_2 = V_1 \oplus V_2 = \mathbb{F}^2$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Subspace Structure of the Codomain and Linearity of $\Gamma$
First verify that $V_1 + \cdots + V_m$ is a subspace of $V$ via the [[Proof of the Subspace Criterion|subspace criterion]] (so that $V_1 + \cdots + V_m$ is a vector space over $\mathbb{F}$ with additive identity $0_V$):
1. Because $0_V \in V_k$ for each $k \in \{1, \dots, m\}$, $0_V = 0_V + \cdots + 0_V \in V_1 + \cdots + V_m$.
2. For any $u = u_1 + \cdots + u_m$ and $v = v_1 + \cdots + v_m$ in $V_1 + \cdots + V_m$ (with $u_k, v_k \in V_k$), commutativity and associativity of addition in $V$ give $u + v = (u_1 + v_1) + \cdots + (u_m + v_m) \in V_1 + \cdots + V_m$ because $u_k + v_k \in V_k$ for each $k$.
3. For any $\lambda \in \mathbb{F}$ and $v = v_1 + \cdots + v_m \in V_1 + \cdots + V_m$ (with $v_k \in V_k$), vector distributivity in $V$ gives $\lambda v = (\lambda v_1) + \cdots + (\lambda v_m) \in V_1 + \cdots + V_m$ because $\lambda v_k \in V_k$ for each $k$.

By step 1, $\Gamma(v_1, \dots, v_m) \in V_1 + \cdots + V_m$ for every $(v_1, \dots, v_m) \in V_1 \times \cdots \times V_m$, so $\Gamma$ is well-defined. Moreover, for arbitrary $(u_1, \dots, u_m), (v_1, \dots, v_m) \in V_1 \times \cdots \times V_m$ and $\lambda \in \mathbb{F}$:
$$
\begin{align}
\Gamma\big((u_1, \dots, u_m) + (v_1, \dots, v_m)\big) &= \Gamma(u_1 + v_1, \dots, u_m + v_m) \\[2mm]
&= (u_1 + v_1) + \cdots + (u_m + v_m) \\[2mm]
&= (u_1 + \cdots + u_m) + (v_1 + \cdots + v_m) \\[2mm]
&= \Gamma(u_1, \dots, u_m) + \Gamma(v_1, \dots, v_m) \tag{2} \\[3mm]
\Gamma\big(\lambda(v_1, \dots, v_m)\big) &= \Gamma(\lambda v_1, \dots, \lambda v_m) \\[2mm]
&= \lambda v_1 + \cdots + \lambda v_m \\[2mm]
&= \lambda(v_1 + \cdots + v_m) = \lambda \Gamma(v_1, \dots, v_m) \tag{3}
\end{align}
$$
Step 2 and step 3 verify additivity and homogeneity of $\Gamma$, proving that $\Gamma$ is a [[Chapter 1 - Vector Space of Linear Maps|linear map]] in $\mathcal{L}(V_1 \times \cdots \times V_m, V_1 + \cdots + V_m)$.

---
### Boundary Cases ($m = 1$ and $V_k = \{0_V\}$ for All $k$)
1. **Single Subspace ($m = 1$):** Here $V_1$ is a direct sum because every $v \in V_1$ has the unique $1$-term representation $v = v_1$ with $v_1 \in V_1$ (namely $v_1 = v$), and $\Gamma(v_1) = v_1$ satisfies $\operatorname{null} \Gamma = \{(0_V)\}$, so $\Gamma$ is injective by the [[Proof of Null-Space Criterion for Injectivity|null-space criterion for injectivity]].
2. **All Subspaces Zero ($V_k = \{0_V\}$ for all $k \in \{1, \dots, m\}$):** Here $V_1 \times \cdots \times V_m = \{(0_V, \dots, 0_V)\}$ and $V_1 + \cdots + V_m = \{0_V\}$. The sole element $0_V$ has the unique representation $0_V = 0_V + \cdots + 0_V$ with each summand in $V_k$, so $V_1 + \cdots + V_m$ is a direct sum; simultaneously, $\operatorname{null} \Gamma = \{(0_V, \dots, 0_V)\}$, so $\Gamma$ is injective.

---
### Equivalence of Direct Sum and Injectivity of $\Gamma$
Because $\Gamma \in \mathcal{L}(V_1 \times \cdots \times V_m, V_1 + \cdots + V_m)$, the [[Proof of Null-Space Criterion for Injectivity|null-space criterion for injectivity]] states that $\Gamma$ is injective if and only if:
$$
\begin{gather}
\operatorname{null} \Gamma = \{0_{V_1 \times \cdots \times V_m}\} = \{(0_V, \dots, 0_V)\} \tag{4}
\end{gather}
$$
By definition of the [[Chapter 2 - Null Spaces and Ranges|null space]] $\operatorname{null} \Gamma$ and step 1, $(v_1, \dots, v_m) \in \operatorname{null} \Gamma$ if and only if $v_1 \in V_1, \dots, v_m \in V_m$ satisfy:
$$
\begin{gather}
v_1 + \cdots + v_m = 0_V \tag{5}
\end{gather}
$$
Hence step 4 holds if and only if the sole tuple $(v_1, \dots, v_m) \in V_1 \times \cdots \times V_m$ satisfying step 5 is $(v_1, \dots, v_m) = (0_V, \dots, 0_V)$—that is, if and only if the only way to write $0_V$ as $v_1 + \cdots + v_m$ with $v_k \in V_k$ for all $k \in \{1, \dots, m\}$ is by taking $v_1 = \cdots = v_m = 0_V$.

By the [[Proof of Zero-Representation Criterion for Direct Sums|zero-representation criterion for direct sums]], that zero-representation condition holds if and only if $V_1 + \cdots + V_m$ is a direct sum. Combining these two equivalences shows that $V_1 + \cdots + V_m$ is a direct sum if and only if $\Gamma$ is injective. Moreover, by definition of $V_1 + \cdots + V_m$, every $w \in V_1 + \cdots + V_m$ has the form $w = v_1 + \cdots + v_m = \Gamma(v_1, \dots, v_m)$ for some $(v_1, \dots, v_m) \in V_1 \times \cdots \times V_m$, so $\Gamma$ is surjective; hence the [[Proof of Equivalence of Invertibility and Bijectivity for Linear Maps|equivalence of invertibility and bijectivity]] shows that $\Gamma$ is injective if and only if $\Gamma$ is invertible—that is, because $\Gamma$ is linear, if and only if $\Gamma$ is an [[Chapter 4 - Invertibility and Isomorphisms|isomorphism]], establishing $V_1 \times \cdots \times V_m \cong V_1 \oplus \cdots \oplus V_m$ whenever $V_1 + \cdots + V_m$ is a direct sum.
$$\textbf{Q.E.D.}$$
