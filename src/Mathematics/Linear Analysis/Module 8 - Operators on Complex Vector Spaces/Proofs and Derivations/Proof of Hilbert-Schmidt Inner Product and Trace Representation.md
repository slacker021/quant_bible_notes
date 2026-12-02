---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be a finite-dimensional inner product space over $\mathbb{F}$ with inner product $\langle \cdot, \cdot \rangle$ and norm $\|\cdot\|$ ([[Chapter 1 - Inner Products and Norms]]), additive identity $0_V \in V$ ([[Proof of Uniqueness of Additive Identity and Inverses]]), and dimension $n := \dim V \ge 0$ ([[Chapter 3 - Dimension]]). Taking $V = \mathbb{C}^2$ ($n = 2$) with the Euclidean inner product and operators $S(z_1, z_2) := (z_1, 2z_2)$ and $T(z_1, z_2) := (3z_1, i z_2)$—where $\langle S, T \rangle_{\mathrm{HS}} = \operatorname{tr}(S T^*) = 3 - 2i$ and $\|T\|_{\mathrm{HS}} = \sqrt{\operatorname{tr}(T T^*)} = \sqrt{10}$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously.

For $S, T \in \mathcal{L}(V)$ ([[Chapter 1 - Vector Space of Linear Maps]]), define
$$
\begin{gather}
\langle S, T \rangle_{\mathrm{HS}} := \operatorname{tr}(S T^*), \qquad \|T\|_{\mathrm{HS}} := \sqrt{\langle T, T \rangle_{\mathrm{HS}}}, \tag{1}
\end{gather}
where $T^* \in \mathcal{L}(V)$ is the adjoint of $T$ ([[Chapter 1 - Self-Adjoint and Normal Operators]]).

If $n = 0$, then $V = \{0_V\}$ ([[Chapter 3 - Dimension]]), so $\mathcal{L}(V) = \{0_{\mathcal{L}(V)}\}$ and $\langle 0_{\mathcal{L}(V)}, 0_{\mathcal{L}(V)} \rangle_{\mathrm{HS}} = \operatorname{tr}(0_{\mathcal{L}(V)}) = 0_{\mathbb{F}}$. In this case $\langle \cdot, \cdot \rangle_{\mathrm{HS}}$ satisfies all inner product axioms on the zero space by definition, the empty orthonormal basis sum equals $0$, $T$ has an empty tuple of singular values, and every linear functional $\varphi \in (\mathcal{L}(V))'$ is identically $0_{\mathbb{F}} = \operatorname{tr}(S \cdot 0_{\mathcal{L}(V)})$. Assume henceforth that $n \ge 1$.

---
### Step 1 (Orthonormal-Basis Representation and Basis Independence)
By [[Chapter 2 - Orthonormal Bases]], $V$ admits an orthonormal basis $\mathcal{E} = (e_1, \dots, e_n)$. By cyclicity of the trace ($\operatorname{tr}(AB) = \operatorname{tr}(BA)$) and the definition of the adjoint ([[Chapter 1 - Self-Adjoint and Normal Operators]]),
$$
\begin{gather}
\langle S, T \rangle_{\mathrm{HS}} = \operatorname{tr}(S T^*) = \operatorname{tr}(T^* S) = \sum_{k=1}^n \langle T^* S e_k, e_k \rangle = \sum_{k=1}^n \langle S e_k, T e_k \rangle. \tag{2}
\end{gather}
Expanding $S e_k$ and $T e_k$ in the orthonormal basis $\mathcal{E}$ via [[Chapter 2 - Orthonormal Bases]] gives
$$
\begin{gather}
\langle S e_k, T e_k \rangle = \sum_{j=1}^n \langle S e_k, e_j \rangle \overline{\langle T e_k, e_j \rangle} = \sum_{j=1}^n \mathcal{M}(S, \mathcal{E})_{j,k} \overline{\mathcal{M}(T, \mathcal{E})_{j,k}}, \tag{3}
\end{gather}
and substituting step 3 into step 2 yields
$$
\begin{gather}
\langle S, T \rangle_{\mathrm{HS}} = \sum_{j=1}^n \sum_{k=1}^n \mathcal{M}(S, \mathcal{E})_{j,k} \overline{\mathcal{M}(T, \mathcal{E})_{j,k}}. \tag{4}
\end{gather}
Because $\operatorname{tr}(S T^*)$ does not depend on any choice of basis, step 2 establishes that $\sum_{k=1}^n \langle S e_k, T e_k \rangle$ is invariant across all orthonormal bases of $V$.

---
### Step 2 (Verification of the Inner Product Axioms on $\mathcal{L}(V)$)
The four defining axioms of an inner product ([[Chapter 1 - Inner Products and Norms]]) are verified for $\langle \cdot, \cdot \rangle_{\mathrm{HS}}$:

- **Positivity and Definiteness:** Setting $S = T$ in step 2 and step 4 gives
  $$
  \begin{gather}
  \langle T, T \rangle_{\mathrm{HS}} = \operatorname{tr}(T T^*) = \sum_{k=1}^n \|T e_k\|^2 = \sum_{j=1}^n \sum_{k=1}^n \lvert \mathcal{M}(T, \mathcal{E})_{j,k} \rvert^2 \ge 0. \tag{5}
  \end{gather}
  If $T = 0_{\mathcal{L}(V)}$, then $\|T e_k\| = 0$ for every $k$, so $\langle T, T \rangle_{\mathrm{HS}} = 0$. Conversely, if $\langle T, T \rangle_{\mathrm{HS}} = 0$, then step 5 forces $\|T e_k\|^2 = 0$ for every $k \in \{1, \dots, n\}$, whence $T e_k = 0_V$ for every $k \in \{1, \dots, n\}$ by definiteness of the norm on $V$ ([[Chapter 1 - Inner Products and Norms]]). Because $\mathcal{E}$ spans $V$ ([[Chapter 2 - Bases]]), linearity of $T$ implies $T = 0_{\mathcal{L}(V)}$.

- **Additivity in the First Slot:** For $S_1, S_2, T \in \mathcal{L}(V)$, distributivity of composition ([[Chapter 1 - Vector Space of Linear Maps]]) and linearity of the trace yield
  $$
  \begin{gather}
  \langle S_1 + S_2, T \rangle_{\mathrm{HS}} = \operatorname{tr}\big((S_1 + S_2) T^*\big) = \operatorname{tr}(S_1 T^* + S_2 T^*) = \operatorname{tr}(S_1 T^*) + \operatorname{tr}(S_2 T^*) = \langle S_1, T \rangle_{\mathrm{HS}} + \langle S_2, T \rangle_{\mathrm{HS}}. \tag{6}
  \end{gather}

- **Homogeneity in the First Slot:** For $S, T \in \mathcal{L}(V)$ and $\alpha \in \mathbb{F}$, linearity of the trace yields
  $$
  \begin{gather}
  \langle \alpha S, T \rangle_{\mathrm{HS}} = \operatorname{tr}\big((\alpha S) T^*\big) = \operatorname{tr}\big(\alpha (S T^*)\big) = \alpha \operatorname{tr}(S T^*) = \alpha \langle S, T \rangle_{\mathrm{HS}}. \tag{7}
  \end{gather}

- **Conjugate Symmetry:** Using $(T S^*)^* = (S^*)^* T^* = S T^*$ ([[Chapter 1 - Self-Adjoint and Normal Operators]]) and Part 4 of [[Proof of Trace of Nilpotent, Projection, Dual, and Adjoint Operators]],
  $$
  \begin{gather}
  \overline{\langle T, S \rangle_{\mathrm{HS}}} = \overline{\operatorname{tr}(T S^*)} = \operatorname{tr}\big((T S^*)^*\big) = \operatorname{tr}(S T^*) = \langle S, T \rangle_{\mathrm{HS}}. \tag{8}
  \end{gather}

Steps 5 through 8 confirm that $\langle \cdot, \cdot \rangle_{\mathrm{HS}}$ is an inner product on $\mathcal{L}(V)$ and that $\|\cdot\|_{\mathrm{HS}}$ is its induced norm.

---
### Step 3 (Singular Value Representation of the Hilbert-Schmidt Norm)
Let $s_1, \dots, s_n \ge 0$ be the singular values of $T$ ([[Chapter 5 - Singular Value Decomposition]]). By the singular value decomposition ([[Chapter 5 - Singular Value Decomposition]]), there exist orthonormal bases $(e_1, \dots, e_n)$ and $(f_1, \dots, f_n)$ of $V$ such that $T e_k = s_k f_k$ for every $k \in \{1, \dots, n\}$. Applying step 5 with the orthonormal basis $(e_1, \dots, e_n)$ gives
$$
\begin{gather}
\|T\|_{\mathrm{HS}}^2 = \sum_{k=1}^n \|T e_k\|^2 = \sum_{k=1}^n \|s_k f_k\|^2 = \sum_{k=1}^n s_k^2 \|f_k\|^2 = \sum_{k=1}^n s_k^2, \tag{9}
\end{gather}
and taking non-negative square roots yields $\|T\|_{\mathrm{HS}} = \left(\sum_{k=1}^n s_k^2\right)^{1/2}$.

---
### Step 4 (Trace Representation of Linear Functionals on $\mathcal{L}(V)$)
Because $\mathcal{L}(V)$ is finite-dimensional over $\mathbb{F}$ ([[Chapter 1 - Vector Space of Linear Maps]] and [[Chapter 3 - Matrices]]) and equipped with the inner product $\langle \cdot, \cdot \rangle_{\mathrm{HS}}$ by step 2, the Riesz Representation Theorem ([[Chapter 3 - Orthogonal Complements and Minimization Problems]]) implies that for every linear functional $\varphi \in (\mathcal{L}(V))'$, there exists a unique operator $B \in \mathcal{L}(V)$ such that
$$
\begin{gather}
\varphi(S) = \langle S, B \rangle_{\mathrm{HS}} = \operatorname{tr}(S B^*) \quad \text{for all } S \in \mathcal{L}(V). \tag{10}
\end{gather}
Setting $A := B^* \in \mathcal{L}(V)$—which is uniquely determined by $B$ because $(A^*)^* = A$ ([[Chapter 1 - Self-Adjoint and Normal Operators]])—gives the unique trace representation $\varphi(S) = \operatorname{tr}(S A)$ for all $S \in \mathcal{L}(V)$.
$$\textbf{Q.E.D.}$$
