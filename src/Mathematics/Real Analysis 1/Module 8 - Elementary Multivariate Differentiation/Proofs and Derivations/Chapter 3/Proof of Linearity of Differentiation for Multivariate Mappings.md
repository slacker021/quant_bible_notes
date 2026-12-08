---
dg-publish: true
---
Let $m, n \in \mathbb{N}$, let $E \subseteq \mathbb{R}^m$ be a non-empty subset, and let $x \in E \cap E'$ be a limit point of $E$. Let $f_1, f_2 : E \to \mathbb{R}^n$ be mappings differentiable at $x$ with differentials $L_1(x), L_2(x) \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}^n)$, and let $\lambda_1, \lambda_2 \in \mathbb{R}$ be arbitrary real scalars. Equip $\mathbb{R}^m$ and $\mathbb{R}^n$ with their standard Euclidean norms $\|\cdot\|_2$ as defined in [[Chapter 1 - The Space R^m and the Most Important Classes of Its Subsets|the space $\mathbb{R}^m$]] and [[Chapter 1 - The Linear Structure on R^m|the linear structure on $\mathbb{R}^m$]]. Because $x \in E'$ is a limit point of $E$, every deleted ball $\mathring{B}(x; \delta)$ ($\delta > 0$) intersects $E$; under the displacement shift $h = y - x$, the set $E - x := \{h \in \mathbb{R}^m \mid x + h \in E\}$ satisfies $(E - x) \cap \mathring{B}(0; \delta) \neq \emptyset$ for every $\delta > 0$, and for any $\delta_1, \delta_2 > 0$, setting $\delta_3 := \min(\delta_1, \delta_2) > 0$ gives $(E - x) \cap \mathring{B}(0; \delta_3) \subseteq \bigl((E - x) \cap \mathring{B}(0; \delta_1)\bigr) \cap \bigl((E - x) \cap \mathring{B}(0; \delta_2)\bigr)$. Thus $\mathcal{B}_{E - x}(0) := \{(E - x) \cap \mathring{B}(0; \delta) \mid \delta > 0\}$ is a well-defined [[Chapter 2 - Limits and Continuity of Functions of Several Variables|filter base]] in $E - x$.

---
# Part 1
By the [[Chapter 2 - The Differential of a Function of Several Variables|definition of pointwise differentiability, increments, and the differential of a multivariate mapping]], there exist remainder mappings $\alpha_1(x; \cdot), \alpha_2(x; \cdot) : E - x \to \mathbb{R}^n$ satisfying, for all $h \in E - x$:
$$
\begin{gather}
f_1(x + h) - f_1(x) = L_1(x)h + \alpha_1(x; h), \qquad f_2(x + h) - f_2(x) = L_2(x)h + \alpha_2(x; h), \tag{1}
\end{gather}
$$
where $\alpha_1(x; h) = o(\|h\|_2)$ and $\alpha_2(x; h) = o(\|h\|_2)$ over $\mathcal{B}_{E - x}(0)$. Since $\mathcal{L}(\mathbb{R}^m, \mathbb{R}^n)$ is a [[Proof of Vector Space Structure of the Space of Linear Maps|real vector space]] under pointwise addition and scalar multiplication (as established in [[Chapter 1 - Vector Space of Linear Maps|the vector space of linear maps]]), the linear combination
$$
\begin{gather}
L(x) := \lambda_1 L_1(x) + \lambda_2 L_2(x) \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}^n) \tag{2}
\end{gather}
$$
is a well-defined linear transformation acting by $L(x)h = \lambda_1 L_1(x)h + \lambda_2 L_2(x)h$ for all $h \in \mathbb{R}^m$.

For every $h \in E - x$, define $\gamma(x; h) := \lambda_1 \alpha_1(x; h) + \lambda_2 \alpha_2(x; h) \in \mathbb{R}^n$. Substituting step 1 and step 2 into the increment of $\lambda_1 f_1 + \lambda_2 f_2 : E \to \mathbb{R}^n$ at $x$ yields:
$$
\begin{align}
(\lambda_1 f_1 + \lambda_2 f_2)(x + h) - (\lambda_1 f_1 + \lambda_2 f_2)(x) &= \lambda_1\bigl(f_1(x + h) - f_1(x)\bigr) + \lambda_2\bigl(f_2(x + h) - f_2(x)\bigr) \nonumber \\[2mm]
&= \lambda_1\bigl(L_1(x)h + \alpha_1(x; h)\bigr) + \lambda_2\bigl(L_2(x)h + \alpha_2(x; h)\bigr) \nonumber \\[2mm]
&= \bigl(\lambda_1 L_1(x) + \lambda_2 L_2(x)\bigr)h + \gamma(x; h). \tag{3}
\end{align}
$$

To verify that $\gamma(x; h) = o(\|h\|_2)$ over $\mathcal{B}_{E - x}(0)$ using the $\varepsilon$-formulation of [[Chapter 1 - The Linear Structure on R^m|Landau asymptotic comparison ($o$ and $O$) for vector-valued mappings over a filter base]], let $\varepsilon > 0$ be an arbitrary tolerance and set:
$$
\begin{gather}
\tilde{\varepsilon} := \frac{\varepsilon}{|\lambda_1| + |\lambda_2| + 1} > 0, \tag{4}
\end{gather}
$$
which avoids zero-denominator degeneracy even when $\lambda_1 = \lambda_2 = 0$. Because $\alpha_1(x; h) = o(\|h\|_2)$ and $\alpha_2(x; h) = o(\|h\|_2)$ over $\mathcal{B}_{E - x}(0)$, there exist base elements $B_1 := (E - x) \cap \mathring{B}(0; \delta_1)$ and $B_2 := (E - x) \cap \mathring{B}(0; \delta_2)$ in $\mathcal{B}_{E - x}(0)$ ($\delta_1, \delta_2 > 0$) such that:
$$
\begin{gather}
\|\alpha_1(x; h)\|_2 \le \tilde{\varepsilon}\,\|h\|_2 \quad \text{for all } h \in B_1, \qquad \|\alpha_2(x; h)\|_2 \le \tilde{\varepsilon}\,\|h\|_2 \quad \text{for all } h \in B_2. \tag{5}
\end{gather}
$$
Setting $\delta := \min(\delta_1, \delta_2) > 0$ produces a common tail element $B_3 := (E - x) \cap \mathring{B}(0; \delta) \in \mathcal{B}_{E - x}(0)$ satisfying $B_3 \subseteq B_1 \cap B_2$. For every $h \in B_3$, applying the [[Proof of the Generalized Triangle Inequality for Finite Sums in Normed Spaces|generalized triangle inequality for finite sums in normed spaces]] together with the [[Proof of the Triangle Inequality and Reverse Triangle Inequality|triangle inequality]] in $(\mathbb{R}^n, \|\cdot\|_2)$, step 4, and step 5 gives:
$$
\begin{align}
\|\gamma(x; h)\|_2 &= \|\lambda_1 \alpha_1(x; h) + \lambda_2 \alpha_2(x; h)\|_2 \nonumber \\[2mm]
&\le |\lambda_1|\,\|\alpha_1(x; h)\|_2 + |\lambda_2|\,\|\alpha_2(x; h)\|_2 \nonumber \\[2mm]
&\le \bigl(|\lambda_1| + |\lambda_2|\bigr)\,\tilde{\varepsilon}\,\|h\|_2 = \frac{|\lambda_1| + |\lambda_2|}{|\lambda_1| + |\lambda_2| + 1}\,\varepsilon\,\|h\|_2 \le \varepsilon\,\|h\|_2. \tag{6}
\end{align}
$$
Because $\varepsilon > 0$ was arbitrary, step 6 establishes that $\gamma(x; h) = o(\|h\|_2)$ over $\mathcal{B}_{E - x}(0)$. Combining step 2, step 3, and step 6 proves that $(\lambda_1 f_1 + \lambda_2 f_2) : E \to \mathbb{R}^n$ is differentiable at $x$, with differential $\lambda_1 L_1(x) + \lambda_2 L_2(x) \in \mathcal{L}(\mathbb{R}^m, \mathbb{R}^n)$.

---
# Part 2
Assume now that $x \in \operatorname{int}(E)$ is an interior point of $E$. Under the canonical [[Chapter 2 - The Differential of a Function of Several Variables|tangent-space identifications]] $T_x\mathbb{R}^m \cong \mathbb{R}^m$ and $T_y\mathbb{R}^n \cong \mathbb{R}^n$, the [[Proof of Uniqueness and Jacobian Matrix Representation of the Multivariate Differential|uniqueness of the multivariate differential]] guarantees that $df_1(x)$, $df_2(x)$, and $d(\lambda_1 f_1 + \lambda_2 f_2)(x)$ are uniquely determined linear transformations in $\mathcal{L}(T_x\mathbb{R}^m, \mathbb{R}^n) \cong \mathcal{L}(\mathbb{R}^m, \mathbb{R}^n)$. Consequently, $L_1(x) = df_1(x)$ and $L_2(x) = df_2(x)$, and because Part 1 shows that $\lambda_1 df_1(x) + \lambda_2 df_2(x)$ satisfies the differentiability condition for $\lambda_1 f_1 + \lambda_2 f_2$ at $x$, uniqueness forces:
$$
\begin{gather}
d(\lambda_1 f_1 + \lambda_2 f_2)(x) = \lambda_1\,df_1(x) + \lambda_2\,df_2(x). \tag{7}
\end{gather}
$$
In tangent-map notation ($f'(x) := df(x)$), step 7 assumes the equivalent form $(\lambda_1 f_1 + \lambda_2 f_2)'(x) = (\lambda_1 f_1' + \lambda_2 f_2')(x)$.
$$\textbf{Q.E.D.}$$