---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field, let $V$ be a nonzero finite-dimensional inner product space over $\mathbb{F}$ ([[Chapter 1 - Inner Products and Norms]]), and let $T \in \mathcal{L}(V)$ be a linear operator with adjoint $T^* \in \mathcal{L}(V)$ ([[Chapter 1 - Self-Adjoint and Normal Operators]]). An operator $B \in \mathcal{L}(V)$ is called *skew-adjoint* (or *skew*) if $B^* = -B$. Taking $V = \mathbb{R}^2$ with the Euclidean inner product and $T(x_1, x_2) := (2x_1 - 3x_2, 3x_1 + 2x_2)$—a normal operator decomposing as $T = A + B$ with commuting self-adjoint $A = 2I$ and skew-adjoint $B(x_1, x_2) = (-3x_2, 3x_1)$, and over $\mathbb{C}^2$ as $T = A + iB_0$ with commuting self-adjoint $A = 2I$ and $B_0 = -iB$—supplies an explicit **Non-Vacuity Witness** satisfying all hypotheses.

---
### General Characterization over $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$
1. **Forward Implication ($T$ normal $\implies T = A + B$ with commuting self-adjoint $A$ and skew-adjoint $B$):** Assume $T$ is normal, so $TT^* = T^*T$. Because $2 \neq 0_{\mathbb{F}}$ in $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$, define operators $A, B \in \mathcal{L}(V)$ by:
$$
\begin{gather}
A := \frac{T + T^*}{2}, \qquad B := \frac{T - T^*}{2}. \tag{1}
\end{gather}
$$
   By linearity of operator addition and scalar multiplication, $A + B = \frac{T + T^*}{2} + \frac{T - T^*}{2} = T$. Using additivity, real scalar homogeneity, and the involution $(T^*)^* = T$ of the adjoint ([[Chapter 1 - Self-Adjoint and Normal Operators]]):
$$
A^* = \frac{T^* + (T^*)^*}{2} = \frac{T^* + T}{2} = A, \qquad B^* = \frac{T^* - (T^*)^*}{2} = \frac{T^* - T}{2} = -B,
$$
   so $A$ is self-adjoint and $B$ is skew-adjoint. Expanding $AB - BA$ from step 1 yields:
$$
\begin{align}
AB - BA &= \frac{1}{4}\big((T + T^*)(T - T^*) - (T - T^*)(T + T^*)\big) \\
&= \frac{1}{4}\big((T^2 - TT^* + T^*T - (T^*)^2) - (T^2 + TT^* - T^*T - (T^*)^2)\big) \\
&= \frac{1}{2}(T^*T - TT^*). \tag{2}
\end{align}
$$
   Because $T$ is normal, $T^*T - TT^* = 0$, so step 2 gives $AB - BA = 0$, i.e., $AB = BA$.

2. **Converse Implication ($T = A + B$ with commuting self-adjoint $A$ and skew-adjoint $B \implies T$ normal):** Suppose there exist $A, B \in \mathcal{L}(V)$ such that $A^* = A$, $B^* = -B$, $AB = BA$, and $T = A + B$. Taking adjoints gives $T^* = A^* + B^* = A - B$. Adding and subtracting $T = A + B$ and $T^* = A - B$ and dividing by $2$ recovers step 1, namely $A = \frac{T + T^*}{2}$ and $B = \frac{T - T^*}{2}$. Therefore step 2 also holds, and because $AB = BA$,
$$
\frac{1}{2}(T^*T - TT^*) = AB - BA = 0.
$$
   Multiplying by $2$ gives $T^*T = TT^*$, so $T$ is normal.

---
### Complex Cartesian Decomposition ($\mathbb{F} = \mathbb{C}$)
Assume $\mathbb{F} = \mathbb{C}$. For any operator $B \in \mathcal{L}(V)$, define $B_0 := -iB \in \mathcal{L}(V)$ so that $B = iB_0$. By conjugate homogeneity of the adjoint ([[Chapter 1 - Self-Adjoint and Normal Operators]]),
$$
B_0^* = \overline{(-i)}B^* = iB^*.
$$
Thus $B^* = -B$ if and only if $B_0^* = i(-B) = -iB = B_0$, i.e., $B$ is skew-adjoint if and only if $B_0$ is self-adjoint. Furthermore, for any $A \in \mathcal{L}(V)$, linearity of composition gives $A(iB_0) - (iB_0)A = i(AB_0 - B_0A)$; since $i \neq 0$, $A$ commutes with $B = iB_0$ if and only if $A$ commutes with $B_0$.

Applying the general characterization above (with $B_0 = \frac{T - T^*}{2i}$ when $T$ is normal) shows that $T$ is normal if and only if there exist commuting self-adjoint operators $A, B_0 \in \mathcal{L}(V)$ such that $T = A + iB_0$.
$$\textbf{Q.E.D.}$$