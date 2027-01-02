---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], let $V$ be a [[Chapter 3 - Dimension|finite-dimensional]] nonzero vector space over $\mathbb{F}$ with $n := \dim V \ge 1$, let $S, T \in \mathcal{L}(V)$, let $m \ge 1$ be a positive integer, and let $A, B \in \mathbb{F}^{m,m}$ be $m$-by-$m$ square matrices.

Taking $V = \mathbb{F}^2$ ($n = m = 2$), $A = \begin{pmatrix} 1 & 2 \\ 0 & 3 \end{pmatrix}$, and $B = \begin{pmatrix} 4 & 0 \\ 1 & 2 \end{pmatrix}$ supplies an explicit **Non-Vacuity Witness**: $AB = \begin{pmatrix} 6 & 4 \\ 3 & 6 \end{pmatrix}$, $\det A = 3$, $\det B = 8$, and $\det(AB) = 36 - 12 = 24 = 3 \cdot 8 = (\det A)(\det B)$.

---
### Multiplicativity for Linear Operators
Because $V^{(n)}_{\mathrm{alt}}$ is [[Proof of One-Dimensionality of Top-Degree Alternating Forms|one-dimensional]] ($\dim V^{(n)}_{\mathrm{alt}} = 1$), there exists a nonzero alternating $n$-linear form $\alpha \in V^{(n)}_{\mathrm{alt}}$. For any $v_1, \dots, v_n \in V$, applying the definitions of $\alpha_{ST}$, $\alpha_S$, $\det S$, $\alpha_T$, and $\det T$ in succession yields
$$
\begin{aligned}
\alpha_{ST}(v_1, \dots, v_n) &= \alpha(ST v_1, \dots, ST v_n) \\
&= \alpha_S(T v_1, \dots, T v_n) \\
&= (\det S)\,\alpha(T v_1, \dots, T v_n) \\
&= (\det S)\,\alpha_T(v_1, \dots, v_n) \\
&= (\det S)(\det T)\,\alpha(v_1, \dots, v_n).
\end{aligned} \tag{1}
$$
On the other hand, by definition of $\det(ST)$,
$$
\alpha_{ST}(v_1, \dots, v_n) = \det(ST)\,\alpha(v_1, \dots, v_n) \tag{2}
$$
for all $v_1, \dots, v_n \in V$. Because $\alpha$ is not the zero function on $V^n$, there exist $v_1, \dots, v_n \in V$ such that $\alpha(v_1, \dots, v_n) \neq 0$. Comparing step 1 and step 2 at this tuple and multiplying by $\alpha(v_1, \dots, v_n)^{-1}$ establishes $\det(ST) = (\det S)(\det T)$.

---
### Multiplicativity for Square Matrices
Let $(e_1, \dots, e_m)$ denote the [[Chapter 2 - Bases|standard basis]] of $\mathbb{F}^m$. Let $S_A, T_B \in \mathcal{L}(\mathbb{F}^m)$ be the unique operators whose [[Chapter 3 - Matrices|matrices]] with respect to $(e_1, \dots, e_m)$ are $\mathcal{M}(S_A, (e_1, \dots, e_m)) = A$ and $\mathcal{M}(T_B, (e_1, \dots, e_m)) = B$.

By the [[Chapter 3 - Matrices|multiplicativity of the matrix representation of a composition of linear operators]],
$$
\mathcal{M}(S_A T_B, (e_1, \dots, e_m)) = \mathcal{M}(S_A, (e_1, \dots, e_m))\,\mathcal{M}(T_B, (e_1, \dots, e_m)) = AB.
$$
By definition of the matrix determinant and the operator multiplicativity identity proved above (applied to $\mathbb{F}^m$ with $\dim \mathbb{F}^m = m \ge 1$),
$$
\det(AB) = \det(S_A T_B) = (\det S_A)(\det T_B) = (\det A)(\det B).
$$

$$
\textbf{Q.E.D.}
$$
