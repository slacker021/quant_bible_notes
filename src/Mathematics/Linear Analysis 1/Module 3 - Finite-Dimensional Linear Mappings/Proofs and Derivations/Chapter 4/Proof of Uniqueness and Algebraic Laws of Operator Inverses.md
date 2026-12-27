---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $U$, $V$, and $W$ be vector spaces over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identities]] $0_U \in U$, $0_V \in V$, and $0_W \in W$, and let $I_U \in \mathcal{L}(U)$, $I_V \in \mathcal{L}(V)$, and $I_W \in \mathcal{L}(W)$ denote the respective [[Chapter 1 - Vector Space of Linear Maps|identity operators]]. Taking $U = V = W = \mathbb{F}^2$ as [[Proof of Algebraic Properties of Fn|vector spaces]] over $\mathbb{F}$ with $T(x_1, x_2) := (x_1 + x_2, x_2)$ and $S(x_1, x_2) := ((1_{\mathbb{F}} + 1_{\mathbb{F}})x_1, x_2)$—which are invertible with inverses $T^{-1}(x_1, x_2) = (x_1 - x_2, x_2)$ and $S^{-1}(x_1, x_2) = ((1_{\mathbb{F}} + 1_{\mathbb{F}})^{-1} x_1, x_2)$, satisfying $(ST)^{-1}(x_1, x_2) = ((1_{\mathbb{F}} + 1_{\mathbb{F}})^{-1} x_1 - x_2, x_2) = (T^{-1}S^{-1})(x_1, x_2)$—supplies an explicit non-degenerate witness satisfying the hypotheses of all three propositions simultaneously. Note that under the invertibility hypotheses below, if any of $V, W$ (in Propositions 1 and 2) or $U, V, W$ (in Proposition 3) equals the zero space $\{0\}$, then every space linked to it by an invertible map also equals $\{0\}$ (for any linear map $R \in \mathcal{L}(X, Y)$ with inverse $Q \in \mathcal{L}(Y, X)$, the identities $RQ = I_Y$ and $QR = I_X$ together with [[Proof of Preservation of Zero and Linear Combinations by Linear Maps|preservation of zero]] force $X = \{0_X\} \iff Y = \{0_Y\}$), so every operator equality below holds at the sole vector $0$.

---
# Proposition 1
Suppose that $T \in \mathcal{L}(V, W)$ is [[Chapter 4 - Invertibility and Isomorphisms|invertible]], and let $S_1, S_2 \in \mathcal{L}(W, V)$ both be inverses of $T$. By definition of an inverse, $S_1$ and $S_2$ satisfy:
$$
\begin{gather}
S_1 T = I_V, \qquad T S_2 = I_W \tag{1}
\end{gather}
$$
Applying the [[Proof of Algebraic Properties of Products of Linear Maps|identity]] ($S_1 I_W = S_1$ and $I_V S_2 = S_2$) and [[Proof of Algebraic Properties of Products of Linear Maps|associativity]] properties of linear-map composition together with step 1 yields:
$$
\begin{align}
S_1 &= S_1 I_W \\[2mm]
&= S_1 (T S_2) \\[2mm]
&= (S_1 T) S_2 \\[2mm]
&= I_V S_2 = S_2 \tag{2}
\end{align}
$$
Step 2 establishes $S_1 = S_2$, proving that an invertible linear map has a unique inverse ([[Chapter 4 - Invertibility and Isomorphisms|denoted]] $T^{-1} \in \mathcal{L}(W, V)$).

---
# Proposition 2
Suppose that $T \in \mathcal{L}(V, W)$ is invertible, with unique inverse $T^{-1} \in \mathcal{L}(W, V)$ furnished by Proposition 1. By [[Chapter 4 - Invertibility and Isomorphisms|definition]] of $T^{-1}$:
$$
\begin{gather}
T^{-1} T = I_V \qquad \text{and} \qquad T T^{-1} = I_W \tag{3}
\end{gather}
$$
Reading the two equations in step 3 with the roles of $T$ and $T^{-1}$ interchanged shows that $T \in \mathcal{L}(V, W)$ satisfies $T (T^{-1}) = I_W$ and $(T^{-1}) T = I_V$. By [[Chapter 4 - Invertibility and Isomorphisms|definition of invertibility and an inverse]], $T^{-1}$ is invertible and $T$ is an inverse of $T^{-1}$. Applying Proposition 1 to the invertible map $T^{-1}$ forces $(T^{-1})^{-1} = T$.

---
# Proposition 3
Suppose that $T \in \mathcal{L}(U, V)$ and $S \in \mathcal{L}(V, W)$ are both invertible, with unique inverses $T^{-1} \in \mathcal{L}(V, U)$ and $S^{-1} \in \mathcal{L}(W, V)$ furnished by Proposition 1. By [[Proof of Algebraic Properties of Products of Linear Maps|closure of linear-map composition]], $ST \in \mathcal{L}(U, W)$ and $T^{-1} S^{-1} \in \mathcal{L}(W, U)$.

Using [[Proof of Algebraic Properties of Products of Linear Maps|associativity and identity properties of linear-map products]] together with the defining inverse equations $S^{-1} S = I_V$, $S S^{-1} = I_W$, $T^{-1} T = I_U$, and $T T^{-1} = I_V$ yields:
$$
\begin{align}
(T^{-1} S^{-1})(S T) &= T^{-1} (S^{-1} S) T = T^{-1} I_V T = T^{-1} T = I_U \tag{4} \\[2mm]
(S T)(T^{-1} S^{-1}) &= S (T T^{-1}) S^{-1} = S I_V S^{-1} = S S^{-1} = I_W \tag{5}
\end{align}
$$
Step 4 and step 5 verify that $T^{-1} S^{-1} \in \mathcal{L}(W, U)$ is [[Chapter 4 - Invertibility and Isomorphisms|an inverse]] of $ST \in \mathcal{L}(U, W)$. Therefore $ST$ is invertible, and Proposition 1 gives $(ST)^{-1} = T^{-1} S^{-1}$.
$$\textbf{Q.E.D.}$$