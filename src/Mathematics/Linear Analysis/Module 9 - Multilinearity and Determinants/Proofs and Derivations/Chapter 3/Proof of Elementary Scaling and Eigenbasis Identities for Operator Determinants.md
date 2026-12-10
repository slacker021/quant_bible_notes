---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], let $V$ be a finite-dimensional nonzero vector space over $\mathbb{F}$ with [[Chapter 3 - Dimension|dimension]] $n := \dim V \ge 1$, let $I_V \in \mathcal{L}(V)$ denote the [[Chapter 1 - Vector Space of Linear Maps|identity operator]] on $V$, let $T \in \mathcal{L}(V)$, and let $\lambda \in \mathbb{F}$. For any $S \in \mathcal{L}(V)$ and any $\alpha \in V^{(n)}_{\mathrm{alt}}$, $\alpha_S \in V^{(n)}_{\mathrm{alt}}$ is defined by $\alpha_S(v_1, \dots, v_n) := \alpha(Sv_1, \dots, Sv_n)$, and $\det S \in \mathbb{F}$ is the unique scalar satisfying $\alpha_S = (\det S)\alpha$ for all $\alpha \in V^{(n)}_{\mathrm{alt}}$ (well-defined and unique because $\dim V^{(n)}_{\mathrm{alt}} = 1$ by the [[Proof of One-Dimensionality of Top-Degree Alternating Forms|one-dimensionality of top-degree alternating forms]]).

Taking $V = \mathbb{F}^2$ ($n = 2$) with standard basis $(e_1, e_2)$, $T(x_1, x_2) := (2x_1, 3x_2)$ (having eigenbasis $(e_1, e_2)$ with eigenvalues $\lambda_1 = 2$ and $\lambda_2 = 3$), and $\lambda = 5$ supplies an explicit **Non-Vacuity Witness**: $\det I_{\mathbb{F}^2} = 1$, $\det(5 I_{\mathbb{F}^2}) = 25 = 5^2$, $\det T = 2 \cdot 3 = 6$, and $\det(5T) = 10 \cdot 15 = 150 = 5^2 \cdot 6$.

---
### Identity Operator Determinant ($\det I_V = 1$)
Let $\alpha \in V^{(n)}_{\mathrm{alt}}$ and $v_1, \dots, v_n \in V$ be arbitrary. Because $I_V v_k = v_k$ for each $k \in \{1, \dots, n\}$,
$$
\alpha_{I_V}(v_1, \dots, v_n) = \alpha(I_V v_1, \dots, I_V v_n) = \alpha(v_1, \dots, v_n) = 1 \cdot \alpha(v_1, \dots, v_n). \tag{1}
$$
Since $v_1, \dots, v_n \in V$ were arbitrary, step 1 gives $\alpha_{I_V} = 1 \cdot \alpha$ for all $\alpha \in V^{(n)}_{\mathrm{alt}}$. By uniqueness of $\det I_V$ (guaranteed because $\dim V^{(n)}_{\mathrm{alt}} = 1$ implies the existence of a nonzero element of $V^{(n)}_{\mathrm{alt}}$), $\det I_V = 1$.

---
### Scalar Homogeneity ($\det(\lambda T) = \lambda^n \det T$ and $\det(\lambda I_V) = \lambda^n$)
Let $\alpha \in V^{(n)}_{\mathrm{alt}}$ and $v_1, \dots, v_n \in V$ be arbitrary. Applying homogeneity of $\alpha$ in each of its $n$ slots in succession (holding the remaining $n - 1$ slots fixed) yields
$$
\begin{aligned}
\alpha_{\lambda T}(v_1, \dots, v_n) &= \alpha(\lambda T v_1, \dots, \lambda T v_n) \\
&= \lambda^n \alpha(T v_1, \dots, T v_n) \\
&= \lambda^n \alpha_T(v_1, \dots, v_n) \\
&= (\lambda^n \det T)\,\alpha(v_1, \dots, v_n).
\end{aligned} \tag{2}
$$
Because $v_1, \dots, v_n \in V$ and $\alpha \in V^{(n)}_{\mathrm{alt}}$ were arbitrary, step 2 establishes $\alpha_{\lambda T} = (\lambda^n \det T)\alpha$ for all $\alpha \in V^{(n)}_{\mathrm{alt}}$. By uniqueness of $\det(\lambda T)$, $\det(\lambda T) = \lambda^n \det T$.

Specializing this identity to $T = I_V$ and substituting $\det I_V = 1$ gives $\det(\lambda I_V) = \lambda^n \det I_V = \lambda^n$.

---
### Eigenbasis Product Formula ($\det T = \lambda_1 \cdots \lambda_n$)
Suppose now that there exists a [[Chapter 2 - Bases|basis]] $(e_1, \dots, e_n)$ of $V$ consisting of eigenvectors of $T$, with corresponding eigenvalues $\lambda_1, \dots, \lambda_n \in \mathbb{F}$ satisfying $T e_k = \lambda_k e_k$ for all $k \in \{1, \dots, n\}$.

Because $\dim V^{(n)}_{\mathrm{alt}} = 1$ by the [[Proof of One-Dimensionality of Top-Degree Alternating Forms|one-dimensionality of top-degree alternating forms]], there exists a nonzero alternating $n$-linear form $\alpha \in V^{(n)}_{\mathrm{alt}}$. Because $(e_1, \dots, e_n)$ is a basis of $V$, it is linearly independent, so the [[Proof of Top-Degree Alternating Form Criterion for Linear Independence|top-degree alternating form criterion for linear independence]] implies $\alpha(e_1, \dots, e_n) \neq 0$.

Evaluating $\alpha_T$ at $(e_1, \dots, e_n)$ and applying homogeneity of $\alpha$ in each of its $n$ slots yields
$$
\begin{aligned}
(\det T)\,\alpha(e_1, \dots, e_n) &= \alpha_T(e_1, \dots, e_n) \\
&= \alpha(Te_1, \dots, Te_n) \\
&= \alpha(\lambda_1 e_1, \dots, \lambda_n e_n) \\
&= (\lambda_1 \cdots \lambda_n)\,\alpha(e_1, \dots, e_n).
\end{aligned} \tag{3}
$$
Because $\alpha(e_1, \dots, e_n) \in \mathbb{F}$ is nonzero, multiplying both sides of step 3 by $\alpha(e_1, \dots, e_n)^{-1}$ establishes $\det T = \lambda_1 \cdots \lambda_n$.

$$
\textbf{Q.E.D.}
$$
