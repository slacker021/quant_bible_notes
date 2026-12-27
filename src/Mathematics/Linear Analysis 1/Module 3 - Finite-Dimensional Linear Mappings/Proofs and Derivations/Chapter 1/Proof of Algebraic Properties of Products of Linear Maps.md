---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, and let $U, V, W, Z$ be vector spaces over $\mathbb{F}$ with [[Proof of Uniqueness of Additive Identity and Inverses|unique additive identities]] $0_U, 0_V, 0_W, 0_Z$. Taking $U = V = W = Z = \mathbb{F}^2$ as a [[Proof of Algebraic Properties of Fn|vector space]] over $\mathbb{F}$ with $T(x_1, x_2) := (x_1 + x_2, x_2)$, $S(x_1, x_2) := (x_1, 0_{\mathbb{F}})$, and $\lambda := 1_{\mathbb{F}} + 1_{\mathbb{F}}$—where $(ST)(1_{\mathbb{F}}, 0_{\mathbb{F}}) = (1_{\mathbb{F}}, 0_{\mathbb{F}}) \neq (0_{\mathbb{F}}, 0_{\mathbb{F}})$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously. Note that when the domain of a composite equals the zero space, every pointwise function equality below holds at its sole element $0$; when an intermediate space or the codomain equals the zero space, both sides evaluate to the zero vector of the codomain for every element of the domain.

---
# Proposition 1
Let $T \in \mathcal{L}(U, V)$ and $S \in \mathcal{L}(V, W)$, and define the [[Chapter 1 - Vector Space of Linear Maps|product]] $ST : U \to W$ by $(ST)(u) := S(T u)$ for all $u \in U$.

1. **Additivity:** For arbitrary $u_1, u_2 \in U$, applying additivity of $T$ followed by additivity of $S$ yields:
$$
\begin{align}
(ST)(u_1 + u_2) &= S(T(u_1 + u_2)) \\[2mm]
&= S(T u_1 + T u_2) \\[2mm]
&= S(T u_1) + S(T u_2) \\[2mm]
&= (ST)(u_1) + (ST)(u_2) \tag{1}
\end{align}
$$
2. **Homogeneity:** For arbitrary $\lambda \in \mathbb{F}$ and $u \in U$, applying homogeneity of $T$ followed by homogeneity of $S$ yields:
$$
\begin{align}
(ST)(\lambda u) &= S(T(\lambda u)) \\[2mm]
&= S(\lambda (T u)) \\[2mm]
&= \lambda (S(T u)) \\[2mm]
&= \lambda ((ST)(u)) \tag{2}
\end{align}
$$

Step 1 and step 2 verify that $ST \in \mathcal{L}(U, W)$.

---
# Proposition 2
Let $T_3 \in \mathcal{L}(U, V)$, $T_2 \in \mathcal{L}(V, W)$, and $T_1 \in \mathcal{L}(W, Z)$. By Proposition 1, $T_2 T_3 \in \mathcal{L}(U, W)$ and $T_1 T_2 \in \mathcal{L}(V, Z)$, and applying Proposition 1 once more places both $(T_1 T_2) T_3$ and $T_1 (T_2 T_3)$ in $\mathcal{L}(U, Z)$.

Because the [[Chapter 1 - Vector Space of Linear Maps|product of linear maps]] is function composition, [[Proof of the Associative Property of Composite Functions|Associativity of Composite Functions]] directly gives $(T_1 T_2) T_3 = T_1 (T_2 T_3)$. Equivalently, evaluating at an arbitrary $u \in U$ yields:
$$
\begin{gather}
((T_1 T_2) T_3)(u) = (T_1 T_2)(T_3 u) = T_1(T_2(T_3 u)) = T_1((T_2 T_3)(u)) = (T_1 (T_2 T_3))(u) \tag{3}
\end{gather}
$$
Because both sides share domain $U$ and codomain $Z$ and step 3 holds for every $u \in U$, extensionality for functions gives $(T_1 T_2) T_3 = T_1 (T_2 T_3)$.

---
# Proposition 3
For any vector space $X$ over $\mathbb{F}$, the identity operator $I_X : X \to X$ defined by $I_X x := x$ belongs to $\mathcal{L}(X)$ because $I_X(x_1 + x_2) = x_1 + x_2 = I_X x_1 + I_X x_2$ and $I_X(\lambda x) = \lambda x = \lambda (I_X x)$ for all $x, x_1, x_2 \in X$ and $\lambda \in \mathbb{F}$.

Let $T \in \mathcal{L}(V, W)$ be arbitrary. By Proposition 1, $T I_V \in \mathcal{L}(V, W)$ and $I_W T \in \mathcal{L}(V, W)$. For every $v \in V$:
$$
\begin{gather}
(T I_V)(v) = T(I_V v) = T v, \qquad (I_W T)(v) = I_W(T v) = T v \tag{4}
\end{gather}
$$
Because all three maps share domain $V$ and codomain $W$ and step 4 holds for all $v \in V$, extensionality for functions establishes $T I_V = T = I_W T$.

---
# Proposition 4
Let $T, T_1, T_2 \in \mathcal{L}(U, V)$ and $S, S_1, S_2 \in \mathcal{L}(V, W)$ be arbitrary. By the [[Proof of Vector Space Structure of the Space of Linear Maps|vector space structure of linear maps]] and Proposition 1, $(S_1 + S_2)T$, $S_1 T + S_2 T$, $S(T_1 + T_2)$, and $S T_1 + S T_2$ all belong to $\mathcal{L}(U, W)$. Let $u \in U$ be arbitrary.

1. **Right Distributivity:** Applying [[Chapter 1 - Vector Space of Linear Maps|pointwise addition]] on $\mathcal{L}(V, W)$ and $\mathcal{L}(U, W)$ yields:
$$
\begin{align}
((S_1 + S_2)T)(u) &= (S_1 + S_2)(T u) \\[2mm]
&= S_1(T u) + S_2(T u) \\[2mm]
&= (S_1 T)(u) + (S_2 T)(u) \\[2mm]
&= (S_1 T + S_2 T)(u) \tag{5}
\end{align}
$$
2. **Left Distributivity:** Applying pointwise addition on $\mathcal{L}(U, V)$ and $\mathcal{L}(U, W)$ together with additivity of $S$ yields:
$$
\begin{align}
(S(T_1 + T_2))(u) &= S((T_1 + T_2)(u)) \\[2mm]
&= S(T_1 u + T_2 u) \\[2mm]
&= S(T_1 u) + S(T_2 u) \\[2mm]
&= (S T_1)(u) + (S T_2)(u) \\[2mm]
&= (S T_1 + S T_2)(u) \tag{6}
\end{align}
$$

Because all maps share domain $U$ and codomain $W$ and step 5 and step 6 hold for every $u \in U$, extensionality for functions gives $(S_1 + S_2)T = S_1 T + S_2 T$ and $S(T_1 + T_2) = S T_1 + S T_2$.

---
# Proposition 5
Let $T \in \mathcal{L}(U, V)$, $S \in \mathcal{L}(V, W)$, and $\lambda \in \mathbb{F}$ be arbitrary. By the [[Proof of Vector Space Structure of the Space of Linear Maps|vector space structure of linear maps]] and Proposition 1, $(\lambda S)T$, $S(\lambda T)$, and $\lambda(ST)$ all belong to $\mathcal{L}(U, W)$. For every $u \in U$, applying pointwise scalar multiplication and homogeneity of $S$ yields:
$$
\begin{gather}
((\lambda S)T)(u) = (\lambda S)(T u) = \lambda (S(T u)) = \lambda ((ST)(u)) = (\lambda (ST))(u) \tag{7} \\[2mm]
(S(\lambda T))(u) = S((\lambda T)(u)) = S(\lambda (T u)) = \lambda (S(T u)) = (\lambda (ST))(u) \tag{8}
\end{gather}
$$
Because all three maps share domain $U$ and codomain $W$ and step 7 and step 8 hold for every $u \in U$, extensionality for functions establishes $(\lambda S)T = S(\lambda T) = \lambda(ST)$.
$$\textbf{Q.E.D.}$$
