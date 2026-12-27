---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ and $W$ be finite-dimensional vector spaces over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identities]] $0_V \in V$ and $0_W \in W$, and let $T \in \mathcal{L}(V, W)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear map]] with [[Chapter 6 - Duality|dual map]] $T' \in \mathcal{L}(W', V')$ (which is linear by [[Proof of Algebraic Properties of Dual Maps|the algebraic properties of dual maps]]). Taking $V = \mathbb{F}^3$ and $W = \mathbb{F}^2$ [[Proof of Algebraic Properties of Fn|over]] $\mathbb{F}$ with $T(x_1, x_2, x_3) := (x_1, 0_{\mathbb{F}})$—where $\operatorname{range} T = \operatorname{span}(e_1)$ has dimension $1$ (with $e_1 := (1_{\mathbb{F}}, 0_{\mathbb{F}})$), $\operatorname{null} T = \{(0_{\mathbb{F}}, x_2, x_3) : x_2, x_3 \in \mathbb{F}\}$, and $\operatorname{range} T' = \operatorname{span}(\psi_1) = (\operatorname{null} T)^0$ has dimension $1$ (with $\psi_1(x_1, x_2, x_3) := x_1$)—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Cases ($\dim V = 0$, $\dim W = 0$, or $T = 0_{\mathcal{L}(V, W)}$)
If $\dim V = 0$ or $\dim W = 0$, then [[Proof of Uniqueness of Basis Classification|the uniqueness of basis classification]] gives $V = \{0_V\}$ or $W = \{0_W\}$, forcing $T = 0_{\mathcal{L}(V, W)}$ (using [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]] when $V = \{0_V\}$). Thus in all three cases $T = 0_{\mathcal{L}(V, W)}$, so $\operatorname{range} T = \{0_W\}$, $\operatorname{null} T = V$, and [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]] applied to every $\psi \in W'$ yields $(T'(\psi))(v) = \psi(Tv) = \psi(0_W) = 0_{\mathbb{F}} = 0_{V'}(v)$ for all $v \in V$, giving $T' = 0_{\mathcal{L}(W', V')}$. Hence $\operatorname{range} T' = \{0_{V'}\} = V^0 = (\operatorname{null} T)^0$ by [[Proof of Boundary Characterizations of the Annihilator|the boundary characterization of the annihilator]], and [[Proof of Uniqueness of Basis Classification|the uniqueness of basis classification]] gives $\dim \operatorname{range} T' = 0 = \dim \operatorname{range} T$.

---
### Part (a): Rank Equality ($\dim \operatorname{range} T' = \dim \operatorname{range} T$)
Because $W$ is finite-dimensional, [[Proof of Dichotomy of Linear Functionals and Dimension of the Dual Space|the dimension of the dual space]] certifies that $W'$ is finite-dimensional with $\dim W' = \dim W$. Because $\operatorname{range} T$ is a [[Proof that the Range Is a Subspace|subspace]] of $W$, applying [[Proof of the Fundamental Theorem of Linear Maps|the Fundamental Theorem of Linear Maps]] to $T' \in \mathcal{L}(W', V')$, [[Proof of Null Space and Nullity of the Dual Map|the null space of the dual map]] ($\operatorname{null} T' = (\operatorname{range} T)^0$), and [[Proof of Dimension of the Annihilator|the dimension of the annihilator]] to $\operatorname{range} T \subseteq W$ gives:
$$
\begin{align}
\dim \operatorname{range} T' &= \dim W' - \dim \operatorname{null} T' \tag{1} \\[2mm]
&= \dim W - \dim(\operatorname{range} T)^0 \tag{2} \\[2mm]
&= \dim W - (\dim W - \dim \operatorname{range} T) = \dim \operatorname{range} T \tag{3}
\end{align}
$$
Step 1–step 3 establish $\dim \operatorname{range} T' = \dim \operatorname{range} T$.

---
### Part (b): Identification of the Dual Range ($\operatorname{range} T' = (\operatorname{null} T)^0$)
1. **Inclusion $\operatorname{range} T' \subseteq (\operatorname{null} T)^0$:** Suppose $\varphi \in \operatorname{range} T'$, so there exists $\psi \in W'$ such that $\varphi = T'(\psi) = \psi \circ T$. For an arbitrary $v \in \operatorname{null} T$, $Tv = 0_W$, so [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero by linear maps]] applied to $\psi$ yields:
$$
\begin{gather}
\varphi(v) = \big(T'(\psi)\big)(v) = (\psi \circ T)(v) = \psi(Tv) = \psi(0_W) = 0_{\mathbb{F}} \tag{4}
\end{gather}
$$
   Step 4 places $\varphi \in (\operatorname{null} T)^0$, proving $\operatorname{range} T' \subseteq (\operatorname{null} T)^0$. (Notice that this inclusion holds without finite-dimensionality.)
2. **Dimension Equality and Full Inclusion:** Both $\operatorname{range} T'$ ([[Proof that the Range Is a Subspace|as a range]]) and $(\operatorname{null} T)^0$ ([[Proof that the Annihilator Is a Subspace|as an annihilator]]) are subspaces of $V'$, which is finite-dimensional by [[Proof of Dichotomy of Linear Functionals and Dimension of the Dual Space|the dimension of the dual space]], making $(\operatorname{null} T)^0$ [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional|finite-dimensional]]. Applying step 3 of Part (a), [[Proof of the Fundamental Theorem of Linear Maps|the Fundamental Theorem of Linear Maps]] to $T \in \mathcal{L}(V, W)$, and [[Proof of Dimension of the Annihilator|the dimension of the annihilator]] to the [[Proof that the Null Space Is a Subspace|subspace]] $\operatorname{null} T \subseteq V$ gives:
$$
\begin{gather}
\dim \operatorname{range} T' = \dim \operatorname{range} T = \dim V - \dim \operatorname{null} T = \dim(\operatorname{null} T)^0 \tag{5}
\end{gather}
$$
   Because item 1 gives $\operatorname{range} T' \subseteq (\operatorname{null} T)^0$, making $\operatorname{range} T'$ a subspace of the finite-dimensional space $(\operatorname{null} T)^0$, and step 5 gives $\dim \operatorname{range} T' = \dim(\operatorname{null} T)^0$, [[Proof that a Subspace of Full Dimension Equals the Ambient Space|a subspace of full dimension equals the ambient space]], forcing $\operatorname{range} T' = (\operatorname{null} T)^0$.
$$\textbf{Q.E.D.}$$