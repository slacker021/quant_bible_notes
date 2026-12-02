---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field ([[Chapter 1 - Scalar Fields and Coordinate Spaces]]), let $V$ be a finite-dimensional nonzero vector space over $\mathbb{F}$ with $n := \dim V \ge 1$ ([[Chapter 3 - Dimension]]), and let $(e_1, \dots, e_n)$ be a basis of $V$ ([[Chapter 2 - Bases]]). Let $\beta \in V^{(2)}$ be a bilinear form on $V$ and let $T \in \mathcal{L}(V)$ be a linear operator on $V$. Define functions $\alpha, \rho : V \times V \to \mathbb{F}$ by
$$
\alpha(u, v) := \beta(u, Tv) \quad \text{and} \quad \rho(u, v) := \beta(Tu, v)
$$
for all $u, v \in V$.

Taking $V = \mathbb{F}^2$ with standard basis $(e_1, e_2)$, $\beta((x_1, x_2), (y_1, y_2)) = x_1 y_1 + 2x_2 y_2$ (so $\mathcal{M}(\beta) = \begin{pmatrix} 1 & 0 \\ 0 & 2 \end{pmatrix}$), and $T(x_1, x_2) = (x_2, x_1)$ (so $\mathcal{M}(T) = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$) supplies an explicit **Non-Vacuity Witness**: direct evaluation gives $\mathcal{M}(\alpha) = \begin{pmatrix} 0 & 1 \\ 2 & 0 \end{pmatrix} = \mathcal{M}(\beta)\mathcal{M}(T)$ and $\mathcal{M}(\rho) = \begin{pmatrix} 0 & 2 \\ 1 & 0 \end{pmatrix} = \mathcal{M}(T)^{\mathrm{t}}\mathcal{M}(\beta)$.

---
### Bilinearity of $\alpha$ and $\rho$
First, verify that $\alpha, \rho \in V^{(2)}$. Fix $u \in V$:
- The map $v \mapsto \alpha(u, v) = \beta(u, Tv)$ is the composition of the linear map $T \in \mathcal{L}(V)$ and the linear functional $w \mapsto \beta(u, w)$ on $V$, hence is a linear functional on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]). The map $v \mapsto \alpha(v, u) = \beta(v, Tu)$ is a linear functional on $V$ because $\beta \in V^{(2)}$ is linear in its first slot. Thus $\alpha \in V^{(2)}$.
- The map $v \mapsto \rho(u, v) = \beta(Tu, v)$ is a linear functional on $V$ because $\beta \in V^{(2)}$ is linear in its second slot. The map $v \mapsto \rho(v, u) = \beta(Tv, u)$ is the composition of $T \in \mathcal{L}(V)$ and the linear functional $w \mapsto \beta(w, u)$ on $V$, hence is a linear functional on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]). Thus $\rho \in V^{(2)}$.

---
### Matrix of $\alpha$
By definition of the matrix of $T$ with respect to the basis $(e_1, \dots, e_n)$ ([[Chapter 3 - Matrices]]), for every index $r \in \{1, \dots, n\}$,
$$
\begin{gather}
Te_r = \sum_{m=1}^n \mathcal{M}(T)_{m,r} e_m. \tag{1}
\end{gather}
$$
Let $j, k \in \{1, \dots, n\}$. Applying step 1 with $r = k$ and using the linearity of $\beta$ in its second slot yields
$$
\begin{aligned}
\mathcal{M}(\alpha)_{j,k} &= \alpha(e_j, e_k) \\
&= \beta(e_j, Te_k) \\
&= \beta\!\left(e_j, \sum_{m=1}^n \mathcal{M}(T)_{m,k} e_m\right) \\
&= \sum_{m=1}^n \beta(e_j, e_m) \mathcal{M}(T)_{m,k} \\
&= \sum_{m=1}^n \mathcal{M}(\beta)_{j,m} \mathcal{M}(T)_{m,k} \\
&= \bigl(\mathcal{M}(\beta)\mathcal{M}(T)\bigr)_{j,k}.
\end{aligned}
$$
Because this equality holds for all $j, k \in \{1, \dots, n\}$, $\mathcal{M}(\alpha) = \mathcal{M}(\beta)\mathcal{M}(T)$.

---
### Matrix of $\rho$
Let $j, k \in \{1, \dots, n\}$. Applying step 1 with $r = j$ gives $Te_j = \sum_{m=1}^n \mathcal{M}(T)_{m,j} e_m$. Using the linearity of $\beta$ in its first slot and the definition of the matrix transpose $\bigl(\mathcal{M}(T)^{\mathrm{t}}\bigr)_{j,m} = \mathcal{M}(T)_{m,j}$ ([[Chapter 3 - Matrices]]) yields
$$
\begin{aligned}
\mathcal{M}(\rho)_{j,k} &= \rho(e_j, e_k) \\
&= \beta(Te_j, e_k) \\
&= \beta\!\left(\sum_{m=1}^n \mathcal{M}(T)_{m,j} e_m, e_k\right) \\
&= \sum_{m=1}^n \mathcal{M}(T)_{m,j} \beta(e_m, e_k) \\
&= \sum_{m=1}^n \bigl(\mathcal{M}(T)^{\mathrm{t}}\bigr)_{j,m} \mathcal{M}(\beta)_{m,k} \\
&= \bigl(\mathcal{M}(T)^{\mathrm{t}}\mathcal{M}(\beta)\bigr)_{j,k}.
\end{aligned}
$$
Because this equality holds for all $j, k \in \{1, \dots, n\}$, $\mathcal{M}(\rho) = \mathcal{M}(T)^{\mathrm{t}}\mathcal{M}(\beta)$.
$$
\textbf{Q.E.D.}
$$
