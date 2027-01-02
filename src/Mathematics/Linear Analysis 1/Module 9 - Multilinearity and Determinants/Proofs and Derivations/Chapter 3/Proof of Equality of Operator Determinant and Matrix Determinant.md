---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Scalar Fields and Coordinate Spaces|scalar field]], let $V$ be a finite-dimensional nonzero vector space over $\mathbb{F}$ with [[Chapter 3 - Dimension|dimension]] $n := \dim V \ge 1$, let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]], and let $(e_1, \dots, e_n)$ be a [[Chapter 2 - Bases|basis]] of $V$.

Taking $V = \mathcal{P}_1(\mathbb{F})$ ($n = 2$), the basis $(1, x)$, and $T(p) := p + p'$ supplies an explicit **Non-Vacuity Witness**: $\mathcal{M}(T, (1, x)) = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ has determinant $1$, while for a nonzero $\alpha \in V^{(2)}_{\mathrm{alt}}$ (which exists because $V^{(2)}_{\mathrm{alt}}$ is [[Proof of One-Dimensionality of Top-Degree Alternating Forms|one-dimensional]] and satisfies $\alpha(1, x) \neq 0$ by the [[Proof of Top-Degree Alternating Form Criterion for Linear Independence|top-degree linear independence criterion]]), $(\det T)\alpha(1, x) = \alpha_T(1, x) = \alpha(1, x + 1) = \alpha(1, x) + \alpha(1, 1) = \alpha(1, x)$, so $\det T = 1 = \det \mathcal{M}(T, (1, x))$.

---
### Coordinate Isomorphism to $\mathbb{F}^n$
Let $(f_1, \dots, f_n)$ be the [[Chapter 2 - Bases|standard basis]] of $\mathbb{F}^n$. By the [[Proof of the Linear Map Lemma|Linear Map Lemma]], there exist unique linear maps $S \in \mathcal{L}(\mathbb{F}^n, V)$ and $R \in \mathcal{L}(V, \mathbb{F}^n)$ satisfying $Sf_k = e_k$ and $Re_k = f_k$ for each $k \in \{1, \dots, n\}$. Then $(RS)f_k = f_k = I_{\mathbb{F}^n}f_k$ and $(SR)e_k = e_k = I_Ve_k$ for all $k \in \{1, \dots, n\}$, so uniqueness in the Linear Map Lemma yields $RS = I_{\mathbb{F}^n}$ and $SR = I_V$; hence $S$ is an [[Chapter 4 - Invertibility and Isomorphisms|invertible linear map]] with $S^{-1} = R$ and $S^{-1}e_k = f_k$ for all $k \in \{1, \dots, n\}$.

By the [[Chapter 3 - Matrices|definition of the matrix of a linear map]], each $Sf_k = e_k$ has coordinate vector $f_k$ in the basis $(e_1, \dots, e_n)$ and each $S^{-1}e_k = f_k$ has coordinate vector $f_k$ in the basis $(f_1, \dots, f_n)$, so
$$
\mathcal{M}\bigl(S, (f_1, \dots, f_n), (e_1, \dots, e_n)\bigr) = I_n \qquad \text{and} \qquad \mathcal{M}\bigl(S^{-1}, (e_1, \dots, e_n), (f_1, \dots, f_n)\bigr) = I_n,
$$
where $I_n$ denotes the $n \times n$ identity matrix. Applying the [[Chapter 3 - Matrices|multiplicativity of matrix representation under composition]] twice to $S^{-1}TS \in \mathcal{L}(\mathbb{F}^n)$ gives
$$
\begin{aligned}
\mathcal{M}\bigl(S^{-1}TS, (f_1, \dots, f_n)\bigr)
&= \mathcal{M}\bigl(S^{-1}, (e_1, \dots, e_n), (f_1, \dots, f_n)\bigr)\,\mathcal{M}\bigl(T, (e_1, \dots, e_n)\bigr)\,\mathcal{M}\bigl(S, (f_1, \dots, f_n), (e_1, \dots, e_n)\bigr) \\
&= I_n\,\mathcal{M}\bigl(T, (e_1, \dots, e_n)\bigr)\,I_n \\
&= \mathcal{M}\bigl(T, (e_1, \dots, e_n)\bigr).
\end{aligned}
\tag{1}
$$

---
### Reduction via Similarity Invariance
Applying [[Proof of Similarity Invariance of the Operator Determinant|similarity invariance of the operator determinant]] to $T \in \mathcal{L}(V)$ and the invertible linear map $S \in \mathcal{L}(\mathbb{F}^n, V)$ yields $\det T = \det(S^{-1}TS)$. Because $(f_1, \dots, f_n)$ is the standard basis of $\mathbb{F}^n$, the [[Chapter 3 - Determinants|definition of the determinant of a square matrix]] gives $\det(S^{-1}TS) = \det \mathcal{M}\bigl(S^{-1}TS, (f_1, \dots, f_n)\bigr)$. Combining these equalities with step 1 establishes
$$
\det T = \det(S^{-1}TS) = \det \mathcal{M}\bigl(S^{-1}TS, (f_1, \dots, f_n)\bigr) = \det \mathcal{M}\bigl(T, (e_1, \dots, e_n)\bigr).
$$

$$
\textbf{Q.E.D.}
$$
