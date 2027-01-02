---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], let $n \ge 1$ be a positive integer, and let $(e_1, \dots, e_n)$ denote the [[Chapter 2 - Bases|standard basis]] of $\mathbb{F}^n$. For any $v_1, \dots, v_n \in \mathbb{F}^n$ (viewed as $n$-by-$1$ column vectors), let $(v_1 \ \cdots \ v_n) \in \mathbb{F}^{n,n}$ denote the $n$-by-$n$ matrix whose $k$-th column is $v_k$ for each $k \in \{1, \dots, n\}$. Recall that for any $A \in \mathbb{F}^{n,n}$, $\det A := \det T$, where $T \in \mathcal{L}(\mathbb{F}^n)$ is the unique operator whose [[Chapter 3 - Matrices|matrix]] with respect to $(e_1, \dots, e_n)$ is $A$.

Taking $n = 2$, $v_1 = (2, 1)^t$, and $v_2 = (3, 4)^t$ supplies an explicit **Non-Vacuity Witness**: $(v_1 \ v_2) = \begin{pmatrix} 2 & 3 \\ 1 & 4 \end{pmatrix}$ has $\det(v_1 \ v_2) = 2 \cdot 4 - 1 \cdot 3 = 5 \neq 0$, and the map $(v_1, v_2) \mapsto \det(v_1 \ v_2)$ is an alternating $2$-linear form on $\mathbb{F}^2$.

---
### Normalization of a Top-Degree Alternating Form
Because $\dim \mathbb{F}^n = n \ge 1$, [[Proof of One-Dimensionality of Top-Degree Alternating Forms|the one-dimensionality of top-degree alternating forms]] gives $\dim (\mathbb{F}^n)^{(n)}_{\mathrm{alt}} = 1$, so there exists a nonzero alternating $n$-linear form $\beta \in (\mathbb{F}^n)^{(n)}_{\mathrm{alt}}$. Because the standard basis $(e_1, \dots, e_n)$ is linearly independent, [[Proof of Top-Degree Alternating Form Criterion for Linear Independence|the top-degree alternating form criterion for linear independence]] implies $\beta(e_1, \dots, e_n) \neq 0$.

Define $\alpha : (\mathbb{F}^n)^n \to \mathbb{F}$ by
$$
\alpha := \beta(e_1, \dots, e_n)^{-1}\beta.
$$
Because $(\mathbb{F}^n)^{(n)}_{\mathrm{alt}}$ is a [[Proof of One-Dimensionality of Top-Degree Alternating Forms|vector space over $\mathbb{F}$]], $\alpha \in (\mathbb{F}^n)^{(n)}_{\mathrm{alt}}$, and by construction $\alpha(e_1, \dots, e_n) = 1$.

---
### Identification of the Column Determinant with $\alpha$
Let $v_1, \dots, v_n \in \mathbb{F}^n$ be arbitrary. Because $(e_1, \dots, e_n)$ is a basis of $\mathbb{F}^n$, there exists a [[Chapter 1 - Vector Space of Linear Maps|unique linear operator]] $T \in \mathcal{L}(\mathbb{F}^n)$ such that $T e_k = v_k$ for all $k \in \{1, \dots, n\}$.

For each $k \in \{1, \dots, n\}$, the $k$-th column of the [[Chapter 3 - Matrices|matrix]] $\mathcal{M}(T, (e_1, \dots, e_n))$ is the coordinate vector of $T e_k = v_k$ in the standard basis $(e_1, \dots, e_n)$, which is $v_k$ itself. Therefore $\mathcal{M}(T, (e_1, \dots, e_n)) = (v_1 \ \cdots \ v_n)$, so by definition of the matrix determinant,
$$
\det(v_1 \ \cdots \ v_n) = \det T. \tag{1}
$$
Applying step 1, $\alpha(e_1, \dots, e_n) = 1$, and the definition of $\det T$ yields
$$
\begin{aligned}
\det(v_1 \ \cdots \ v_n) &= \det T \\
&= (\det T)\,\alpha(e_1, \dots, e_n) \\
&= \alpha_T(e_1, \dots, e_n) \\
&= \alpha(Te_1, \dots, Te_n) \\
&= \alpha(v_1, \dots, v_n).
\end{aligned} \tag{2}
$$
Since $v_1, \dots, v_n \in \mathbb{F}^n$ were arbitrary, step 2 proves that the map $(v_1, \dots, v_n) \mapsto \det(v_1 \ \cdots \ v_n)$ is identically equal to $\alpha$, and hence is an alternating $n$-linear form on $\mathbb{F}^n$. Evaluating step 2 at the standard basis $(e_1, \dots, e_n)$ and noting that $(e_1 \ \cdots \ e_n) = I_n$ further yields
$$
\det(e_1 \ \cdots \ e_n) = \det I_n = \alpha(e_1, \dots, e_n) = 1.
$$

$$
\textbf{Q.E.D.}
$$
