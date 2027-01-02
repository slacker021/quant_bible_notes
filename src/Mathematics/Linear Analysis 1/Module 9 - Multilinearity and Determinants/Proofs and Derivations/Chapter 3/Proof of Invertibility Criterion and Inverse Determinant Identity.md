---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], let $V$ be a [[Chapter 3 - Dimension|finite-dimensional]] nonzero vector space over $\mathbb{F}$ with $n := \dim V \ge 1$, and let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]].

Taking $V = \mathbb{F}^2$ ($n = 2$) and $T(x_1, x_2) := (2x_1, 3x_2)$ supplies an explicit **Non-Vacuity Witness**: $T$ is invertible with $T^{-1}(x_1, x_2) = (\tfrac{1}{2}x_1, \tfrac{1}{3}x_2)$, $\det T = 6 \neq 0$, and $\det(T^{-1}) = \tfrac{1}{6} = (\det T)^{-1}$.

---
### Invertibility Implies Nonzero Determinant and Inverse Identity
Suppose first that $T$ is [[Chapter 4 - Invertibility and Isomorphisms|invertible]], so there exists $T^{-1} \in \mathcal{L}(V)$ satisfying $T T^{-1} = I_V$. Since [[Proof of Elementary Scaling and Eigenbasis Identities for Operator Determinants|$\det I_V = 1$]] and the [[Proof of Multiplicativity of the Determinant for Operators and Matrices|determinant is multiplicative]], it follows that
$$
1 = \det I_V = \det(T T^{-1}) = (\det T)(\det(T^{-1})). \tag{1}
$$
If $\det T$ were $0$, the right-hand side of step 1 would equal $0$, contradicting $1 \neq 0$ in $\mathbb{F}$. Therefore $\det T \neq 0$, and multiplying both sides of step 1 by $(\det T)^{-1}$ yields $\det(T^{-1}) = (\det T)^{-1}$.

---
### Nonzero Determinant Implies Invertibility
Conversely, suppose $\det T \neq 0$. Because $V$ is finite-dimensional, $T \in \mathcal{L}(V)$ is [[Chapter 4 - Invertibility and Isomorphisms|invertible if and only if]] $T$ is injective, i.e., $\operatorname{null} T = \{0\}$.

Suppose for contradiction that there exists a nonzero vector $v \in V \setminus \{0\}$ such that $Tv = 0$. Because $(v)$ is a linearly independent list of length $1$ in $V$, it can be [[Chapter 2 - Bases|extended to a basis]] $(v, e_2, \dots, e_n)$ of $V$ (when $n = 1$, $(v)$ is already a basis of $V$).

Because [[Proof of One-Dimensionality of Top-Degree Alternating Forms|$\dim V^{(n)}_{\mathrm{alt}} = 1$]], there exists a nonzero alternating $n$-linear form $\alpha \in V^{(n)}_{\mathrm{alt}}$. Because $(v, e_2, \dots, e_n)$ is a basis of $V$, it is linearly independent, so [[Proof of Top-Degree Alternating Form Criterion for Linear Independence|$\alpha(v, e_2, \dots, e_n) \neq 0$]]. Since $\det T \neq 0$ and $\mathbb{F}$ has no zero divisors,
$$
\alpha_T(v, e_2, \dots, e_n) = (\det T)\,\alpha(v, e_2, \dots, e_n) \neq 0. \tag{2}
$$
On the other hand, because $Tv = 0$ and $\alpha$ is linear in its first slot,
$$
\alpha_T(v, e_2, \dots, e_n) = \alpha(Tv, Te_2, \dots, Te_n) = \alpha(0, Te_2, \dots, Te_n) = 0,
$$
contradicting step 2. Thus $\operatorname{null} T = \{0\}$, so $T$ is injective and therefore [[Chapter 4 - Invertibility and Isomorphisms|invertible]].

---
### Equivalent Formulation for Square Matrices
For any square matrix $A \in \mathbb{F}^{n, n}$ (with $n \ge 1$), let $T_A \in \mathcal{L}(\mathbb{F}^n)$ be the unique linear operator whose matrix with respect to the [[Chapter 2 - Bases|standard basis]] of $\mathbb{F}^n$ is $\mathcal{M}(T_A) = A$, so that $\det A = \det T_A$ by definition of the matrix determinant. By the [[Proof of Algebraic Laws and One-Sided Invertibility of Square Matrices|operator–matrix invertibility correspondence]], $A$ is invertible if and only if $T_A$ is invertible. Applying the operator result established above to $T_A \in \mathcal{L}(\mathbb{F}^n)$ (where $\dim \mathbb{F}^n = n \ge 1$) shows that $A$ is invertible if and only if $\det A = \det T_A \neq 0$. Moreover, when $A$ (and hence $T_A$) is invertible, the [[Proof of Matrix of an Inverse Operator|matrix of an inverse operator]] identity gives $\mathcal{M}(T_A^{-1}) = (\mathcal{M}(T_A))^{-1} = A^{-1}$, so
$$
\det(A^{-1}) = \det(T_A^{-1}) = \frac{1}{\det T_A} = \frac{1}{\det A}.
$$

$$
\textbf{Q.E.D.}
$$
