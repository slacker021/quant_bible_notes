---
dg-publish: true
---
Let $V$ and $W$ be real vector spaces over $\mathbb{R}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identities]] $0_V \in V$ and $0_W \in W$, and let $T \in \mathcal{L}(V, W)$ be a [[Chapter 1 - Vector Space of Linear Maps|real-linear map]]. By [[Proof of Complex Vector Space Structure of Complexification|the complex vector space structure of complexification]], the complexifications $V_{\mathbb{C}} := V \times V$ and $W_{\mathbb{C}} := W \times W$ (whose elements $(u, v)$ are written $u + iv$) are complex vector spaces over $\mathbb{C}$ with additive identities $0_{V_{\mathbb{C}}} = 0_V + i0_V$ and $0_{W_{\mathbb{C}}} = 0_W + i0_W$, and two elements $u_1 + iv_1$ and $u_2 + iv_2$ coincide if and only if $u_1 = u_2$ and $v_1 = v_2$. Define the complexification $T_{\mathbb{C}} : V_{\mathbb{C}} \to W_{\mathbb{C}}$ by:
$$
\begin{gather}
T_{\mathbb{C}}(u + iv) := Tu + iTv \qquad \text{for all } u, v \in V \tag{1}
\end{gather}
$$
Because $u, v \in V$ are uniquely determined by $u + iv \in V_{\mathbb{C}}$, step 1 defines a single-valued function from $V_{\mathbb{C}}$ to $W_{\mathbb{C}}$. Taking $V = W = \mathbb{R}$ [[Proof of Algebraic Properties of Fn|over]] $\mathbb{R}$ with $T = I_{\mathbb{R}}$—for which $T_{\mathbb{C}}(u + iv) = u + iv = I_{\mathbb{R}_{\mathbb{C}}}(u + iv)$ is complex-linear, injective, and surjective—supplies an explicit non-degenerate witness satisfying the hypotheses of all three propositions simultaneously.

---
# Proposition 1
The map $T_{\mathbb{C}}$ belongs to $\mathcal{L}(V_{\mathbb{C}}, W_{\mathbb{C}})$, meaning that $T_{\mathbb{C}}$ is [[Chapter 1 - Vector Space of Linear Maps|complex-linear]].

1. **Additivity:** Let $z_1 = u_1 + iv_1$ and $z_2 = u_2 + iv_2$ in $V_{\mathbb{C}}$ be arbitrary ($u_1, v_1, u_2, v_2 \in V$). By [[Proof of Complex Vector Space Structure of Complexification|the definition of addition]] in $V_{\mathbb{C}}$ and $W_{\mathbb{C}}$, step 1, and additivity of $T$:
$$
\begin{align}
T_{\mathbb{C}}(z_1 + z_2) &= T_{\mathbb{C}}\big((u_1 + u_2) + i(v_1 + v_2)\big) \\[2mm]
&= T(u_1 + u_2) + iT(v_1 + v_2) \\[2mm]
&= (Tu_1 + Tu_2) + i(Tv_1 + Tv_2) \\[2mm]
&= (Tu_1 + iTv_1) + (Tu_2 + iTv_2) \\[2mm]
&= T_{\mathbb{C}}(z_1) + T_{\mathbb{C}}(z_2) \tag{2}
\end{align}
$$
2. **Complex Homogeneity:** Let $\lambda = a + bi \in \mathbb{C}$ ($a, b \in \mathbb{R}$) and $z = u + iv \in V_{\mathbb{C}}$ ($u, v \in V$) be arbitrary. By [[Proof of Complex Vector Space Structure of Complexification|the definition of scalar multiplication]] in $V_{\mathbb{C}}$ and $W_{\mathbb{C}}$, step 1, and real-linearity of $T$ (specifically additivity, homogeneity over $\mathbb{R}$, and [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of additive inverses]], giving $T(au - bv) = aTu - bTv$ and $T(av + bu) = aTv + bTu$):
$$
\begin{align}
T_{\mathbb{C}}(\lambda z) &= T_{\mathbb{C}}\big((au - bv) + i(av + bu)\big) \\[2mm]
&= T(au - bv) + iT(av + bu) \\[2mm]
&= (aTu - bTv) + i(aTv + bTu) \\[2mm]
&= (a + bi)(Tu + iTv) \\[2mm]
&= \lambda T_{\mathbb{C}}(z) \tag{3}
\end{align}
$$

Step 2 and step 3 verify additivity and complex homogeneity of $T_{\mathbb{C}}$, proving $T_{\mathbb{C}} \in \mathcal{L}(V_{\mathbb{C}}, W_{\mathbb{C}})$.

---
# Proposition 2
The complexified map $T_{\mathbb{C}}$ is [[Chapter 2 - Null Spaces and Ranges|injective]] if and only if $T$ is injective.

By Proposition 1, $T_{\mathbb{C}} \in \mathcal{L}(V_{\mathbb{C}}, W_{\mathbb{C}})$. By [[Proof of Null-Space Criterion for Injectivity|the null-space criterion for injectivity]], $T_{\mathbb{C}}$ is injective if and only if $\operatorname{null} T_{\mathbb{C}} = \{0_V + i0_V\}$, and $T$ is injective if and only if $\operatorname{null} T = \{0_V\}$.

For an arbitrary element $u + iv \in V_{\mathbb{C}}$ ($u, v \in V$), [[Proof of Complex Vector Space Structure of Complexification|ordered pair equality]] in $W_{\mathbb{C}}$ and step 1 give:
$$
\begin{align}
u + iv \in \operatorname{null} T_{\mathbb{C}} &\iff T_{\mathbb{C}}(u + iv) = 0_W + i0_W \\[2mm]
&\iff Tu + iTv = 0_W + i0_W \\[2mm]
&\iff Tu = 0_W \text{ and } Tv = 0_W \\[2mm]
&\iff u \in \operatorname{null} T \text{ and } v \in \operatorname{null} T \tag{4}
\end{align}
$$
In the boundary case $V = \{0_V\}$, step 4 gives $\operatorname{null} T_{\mathbb{C}} = \{0_V + i0_V\}$ and $\operatorname{null} T = \{0_V\}$, so both maps are injective. In full generality:

- **Converse Direction ($T$ Injective $\implies T_{\mathbb{C}}$ Injective):** Assume $T$ is injective, so $\operatorname{null} T = \{0_V\}$. For any $u + iv \in \operatorname{null} T_{\mathbb{C}}$, step 4 forces $u, v \in \operatorname{null} T = \{0_V\}$, whence $u = v = 0_V$ and $u + iv = 0_V + i0_V$. Combined with $0_V + i0_V \in \operatorname{null} T_{\mathbb{C}}$ (as [[Proof that the Null Space Is a Subspace|the null space is a subspace]]), $\operatorname{null} T_{\mathbb{C}} = \{0_V + i0_V\}$, so $T_{\mathbb{C}}$ is injective.
- **Forward Direction ($T_{\mathbb{C}}$ Injective $\implies T$ Injective):** Assume $T_{\mathbb{C}}$ is injective, so $\operatorname{null} T_{\mathbb{C}} = \{0_V + i0_V\}$. Let $u \in \operatorname{null} T$ be arbitrary. Because $0_V \in \operatorname{null} T$ (as [[Proof that the Null Space Is a Subspace|the null space is a subspace]]), step 4 places $u + i0_V \in \operatorname{null} T_{\mathbb{C}} = \{0_V + i0_V\}$. Ordered pair equality forces $u = 0_V$, so $\operatorname{null} T = \{0_V\}$ and $T$ is injective.

---
# Proposition 3
It holds that $\operatorname{range} T_{\mathbb{C}} = W_{\mathbb{C}}$ if and only if $\operatorname{range} T = W$ (equivalently, $T_{\mathbb{C}}$ is [[Chapter 2 - Null Spaces and Ranges|surjective]] if and only if $T$ is surjective).

In the boundary case $W = \{0_W\}$, $W_{\mathbb{C}} = \{0_W + i0_W\}$; because $0_V \in V$ and $0_V + i0_V \in V_{\mathbb{C}}$ [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|map to the additive identities]] $0_W$ and $0_W + i0_W$ respectively, both $\operatorname{range} T = W$ and $\operatorname{range} T_{\mathbb{C}} = W_{\mathbb{C}}$ hold simultaneously. In full generality:

- **Forward Direction ($\operatorname{range} T_{\mathbb{C}} = W_{\mathbb{C}} \implies \operatorname{range} T = W$):** Assume $\operatorname{range} T_{\mathbb{C}} = W_{\mathbb{C}}$, and let $w \in W$ be arbitrary. Because $w + i0_W \in W_{\mathbb{C}} = \operatorname{range} T_{\mathbb{C}}$, there exists $u + iv \in V_{\mathbb{C}}$ ($u, v \in V$) such that $T_{\mathbb{C}}(u + iv) = w + i0_W$. By step 1, $Tu + iTv = w + i0_W$, so [[Proof of Complex Vector Space Structure of Complexification|ordered pair equality]] in $W_{\mathbb{C}}$ forces $Tu = w$, placing $w \in \operatorname{range} T$. Thus $W \subseteq \operatorname{range} T \subseteq W$, establishing $\operatorname{range} T = W$.
- **Converse Direction ($\operatorname{range} T = W \implies \operatorname{range} T_{\mathbb{C}} = W_{\mathbb{C}}$):** Assume $\operatorname{range} T = W$, and let $x + iy \in W_{\mathbb{C}}$ ($x, y \in W$) be arbitrary. Because $\operatorname{range} T = W$, there exist $u, v \in V$ such that $Tu = x$ and $Tv = y$. Then $u + iv \in V_{\mathbb{C}}$ satisfies:
$$
\begin{gather}
T_{\mathbb{C}}(u + iv) = Tu + iTv = x + iy \tag{5}
\end{gather}
$$
Step 5 places $x + iy \in \operatorname{range} T_{\mathbb{C}}$, yielding $W_{\mathbb{C}} \subseteq \operatorname{range} T_{\mathbb{C}} \subseteq W_{\mathbb{C}}$ and establishing $\operatorname{range} T_{\mathbb{C}} = W_{\mathbb{C}}$.
$$\textbf{Q.E.D.}$$