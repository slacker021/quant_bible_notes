---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a vector space over $\mathbb{F}$ with unique additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), let $v_1, \dots, v_m$ be a finite list of length $m \ge 0$ in $V$ (where $m = 0$ denotes the empty list $()$), and define the synthesis function $T : \mathbb{F}^m \to V$ by:
$$
\begin{gather}
T(z_1, \dots, z_m) := z_1 v_1 + \cdots + z_m v_m \tag{1}
\end{gather}
$$
for all $(z_1, \dots, z_m) \in \mathbb{F}^m$ (where for $m = 0$, $\mathbb{F}^0 = \{()\}$ is the zero-dimensional coordinate space and the empty sum in step 1 evaluates to $0_V$). Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $m = 2$, $v_1 = (1_{\mathbb{F}}, 0_{\mathbb{F}})$, and $v_2 = (0_{\mathbb{F}}, 1_{\mathbb{F}})$—for which $T(z_1, z_2) = (z_1, z_2)$ is both surjective and injective—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

---
### Linearity of the Synthesis Map
Before characterizing spanning and linear independence, verify that $T \in \mathcal{L}(\mathbb{F}^m, V)$ ([[Chapter 1 - Vector Space of Linear Maps]]):

- **Boundary Case ($m = 0$):** Because $\mathbb{F}^0 = \{()\}$ is the zero space and $T(()) = 0_V$, the sole element $() \in \mathbb{F}^0$ and every scalar $\lambda \in \mathbb{F}$ satisfy $T(() + ()) = T(()) = 0_V = 0_V + 0_V = T(()) + T(())$ and $T(\lambda ()) = T(()) = 0_V = \lambda 0_V = \lambda T(())$ (Proposition 2 of [[Proof of Elementary Arithmetic Properties of Vector Spaces]]), so $T \in \mathcal{L}(\mathbb{F}^0, V)$.
- **General Case ($m \ge 1$):** Let $z = (z_1, \dots, z_m), w = (w_1, \dots, w_m) \in \mathbb{F}^m$ and $\lambda \in \mathbb{F}$ be arbitrary. By coordinatewise operations in $\mathbb{F}^m$ ([[Proof of Algebraic Properties of Fn]]) together with commutativity, associativity, scalar distributivity, vector distributivity, and scalar associativity in $V$:
$$
\begin{align}
T(z + w) &= T(z_1 + w_1, \dots, z_m + w_m) \\[2mm]
&= \sum_{k=1}^m (z_k + w_k) v_k \\[2mm]
&= \sum_{k=1}^m z_k v_k + \sum_{k=1}^m w_k v_k = Tz + Tw \tag{2} \\[3.5mm]
T(\lambda z) &= T(\lambda z_1, \dots, \lambda z_m) \\[2mm]
&= \sum_{k=1}^m (\lambda z_k) v_k \\[2mm]
&= \lambda \sum_{k=1}^m z_k v_k = \lambda (Tz) \tag{3}
\end{align}
$$
Step 2 and step 3 verify additivity and homogeneity of $T$, so $T \in \mathcal{L}(\mathbb{F}^m, V)$.

---
# Proposition 1
The list $v_1, \dots, v_m$ spans $V$ if and only if $T$ is surjective ([[Chapter 2 - Null Spaces and Ranges]]).

By definition of span and step 1, $\operatorname{span}(v_1, \dots, v_m)$ consists precisely of all linear combinations $z_1 v_1 + \cdots + z_m v_m$ as $(z_1, \dots, z_m)$ ranges over $\mathbb{F}^m$ (yielding $\{0_V\} = \operatorname{span}(())$ by [[Proof that Span is the Smallest Containing Subspace]] when $m = 0$). By definition of the range ([[Chapter 2 - Null Spaces and Ranges]]):
$$
\begin{gather}
\operatorname{range} T = \{T(z_1, \dots, z_m) : (z_1, \dots, z_m) \in \mathbb{F}^m\} = \operatorname{span}(v_1, \dots, v_m) \tag{4}
\end{gather}
$$
By [[Chapter 2 - Null Spaces and Ranges]], $T$ is surjective if and only if $\operatorname{range} T = V$. By step 4, $\operatorname{range} T = V$ holds if and only if $\operatorname{span}(v_1, \dots, v_m) = V$, which is the exact condition that $v_1, \dots, v_m$ spans $V$.

---
# Proposition 2
The list $v_1, \dots, v_m$ is linearly independent in $V$ if and only if $T$ is injective ([[Chapter 2 - Null Spaces and Ranges]]).

By [[Proof of Null-Space Criterion for Injectivity]] (applicable because $T \in \mathcal{L}(\mathbb{F}^m, V)$), $T$ is injective if and only if $\operatorname{null} T = \{0_{\mathbb{F}^m}\}$, where $0_{\mathbb{F}^m} = (0_{\mathbb{F}}, \dots, 0_{\mathbb{F}})$ (or $()$ when $m = 0$).

- **Boundary Case ($m = 0$):** The empty list $()$ is linearly independent by definition, and $\mathbb{F}^0 = \{0_{\mathbb{F}^0}\}$ forces $\operatorname{null} T = \{0_{\mathbb{F}^0}\}$ ([[Proof that the Null Space Is a Subspace]]), so $T$ is injective. Both sides of the equivalence hold.
- **General Case ($m \ge 1$):** By step 1 and the definition of the null space ([[Chapter 2 - Null Spaces and Ranges]]):
$$
\begin{gather}
(z_1, \dots, z_m) \in \operatorname{null} T \iff z_1 v_1 + \cdots + z_m v_m = 0_V \tag{5}
\end{gather}
$$
By definition of linear independence, $v_1, \dots, v_m$ is linearly independent in $V$ if and only if the only tuple $(z_1, \dots, z_m) \in \mathbb{F}^m$ satisfying $z_1 v_1 + \cdots + z_m v_m = 0_V$ is $(0_{\mathbb{F}}, \dots, 0_{\mathbb{F}}) = 0_{\mathbb{F}^m}$. By step 5, this condition holds if and only if $\operatorname{null} T = \{0_{\mathbb{F}^m}\}$, which by [[Proof of Null-Space Criterion for Injectivity]] holds if and only if $T$ is injective.
$$\textbf{Q.E.D.}$$