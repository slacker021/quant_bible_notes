---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ and $W$ be finite-dimensional vector spaces over $\mathbb{F}$ with unique additive identities $0_V \in V$ and $0_W \in W$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), and let $T \in \mathcal{L}(V, W)$ be a linear map ([[Chapter 1 - Vector Space of Linear Maps]]) with dual map $T' \in \mathcal{L}(W', V')$ ([[Chapter 6 - Duality]], Proposition 1 of [[Proof of Algebraic Properties of Dual Maps]]). Taking $V = \mathbb{F}^3$ and $W = \mathbb{F}^2$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $T(x_1, x_2, x_3) := (x_1, 0_{\mathbb{F}})$—where $\operatorname{range} T = \operatorname{span}(e_1)$ has dimension $1$, $\operatorname{null} T = \{(0_{\mathbb{F}}, x_2, x_3) : x_2, x_3 \in \mathbb{F}\}$, and $\operatorname{range} T' = \operatorname{span}(\psi_1) = (\operatorname{null} T)^0$ has dimension $1$ (with $\psi_1(x_1, x_2, x_3) := x_1$)—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Boundary Cases ($\dim V = 0$, $\dim W = 0$, or $T = 0_{\mathcal{L}(V, W)}$)
If $\dim V = 0$, $\dim W = 0$, or $T = 0_{\mathcal{L}(V, W)}$, then Proposition 1 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]] gives $\operatorname{range} T = \{0_W\}$, $\operatorname{null} T = V$, and $T' = 0_{\mathcal{L}(W', V')}$. Hence $\operatorname{range} T' = \{0_{V'}\} = V^0 = (\operatorname{null} T)^0$ ([[Proof of Boundary Characterizations of the Annihilator]](a)), and [[Proof of Uniqueness of Basis Classification]] gives $\dim \operatorname{range} T' = 0 = \dim \operatorname{range} T$.

---
### Part (a): Rank Equality ($\dim \operatorname{range} T' = \dim \operatorname{range} T$)
Because $W$ is finite-dimensional, Proposition 2 of [[Proof of Dichotomy of Linear Functionals and Dimension of the Dual Space]] certifies that $W'$ is finite-dimensional with $\dim W' = \dim W$. Because $\operatorname{range} T$ is a subspace of $W$ ([[Proof that the Range Is a Subspace]]), applying [[Proof of the Fundamental Theorem of Linear Maps]] to $T' \in \mathcal{L}(W', V')$, Proposition 1 of [[Proof of Null Space and Nullity of the Dual Map]] ($\operatorname{null} T' = (\operatorname{range} T)^0$), and [[Proof of Dimension of the Annihilator]] to $\operatorname{range} T \subseteq W$ gives:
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
1. **Inclusion $\operatorname{range} T' \subseteq (\operatorname{null} T)^0$:** Suppose $\varphi \in \operatorname{range} T'$, so there exists $\psi \in W'$ such that $\varphi = T'(\psi) = \psi \circ T$. For an arbitrary $v \in \operatorname{null} T$, $Tv = 0_W$, so Proposition 1 of [[Proof of Preservation of Zero and Linear Combinations by Linear Maps]] applied to $\psi$ yields:
$$
\begin{gather}
\varphi(v) = \big(T'(\psi)\big)(v) = (\psi \circ T)(v) = \psi(Tv) = \psi(0_W) = 0_{\mathbb{F}} \tag{4}
\end{gather}
$$
   Step 4 places $\varphi \in (\operatorname{null} T)^0$, proving $\operatorname{range} T' \subseteq (\operatorname{null} T)^0$. (Notice that this inclusion holds without finite-dimensionality.)
2. **Dimension Equality and Full Inclusion:** By [[Proof that the Range Is a Subspace]], $\operatorname{range} T'$ is a subspace of $V'$; by [[Proof that the Annihilator Is a Subspace]], $(\operatorname{null} T)^0$ is a subspace of $V'$ (which is finite-dimensional by Proposition 2 of [[Proof of Dichotomy of Linear Functionals and Dimension of the Dual Space]], so $(\operatorname{null} T)^0$ is finite-dimensional by [[Proof that Every Subspace of a Finite-Dimensional Vector Space is Finite-Dimensional]]). Applying Part (a) (step 3), [[Proof of the Fundamental Theorem of Linear Maps]] to $T \in \mathcal{L}(V, W)$, and [[Proof of Dimension of the Annihilator]] to the subspace $\operatorname{null} T \subseteq V$ ([[Proof that the Null Space Is a Subspace]]) gives:
$$
\begin{gather}
\dim \operatorname{range} T' = \dim \operatorname{range} T = \dim V - \dim \operatorname{null} T = \dim(\operatorname{null} T)^0 \tag{5}
\end{gather}
$$
   Because $\operatorname{range} T'$ is a subspace of the finite-dimensional space $(\operatorname{null} T)^0$ with $\dim \operatorname{range} T' = \dim(\operatorname{null} T)^0$ by step 5, [[Proof that a Subspace of Full Dimension Equals the Ambient Space]] forces $\operatorname{range} T' = (\operatorname{null} T)^0$.
$$\textbf{Q.E.D.}$$