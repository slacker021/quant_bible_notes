---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ of dimension $n := \dim V \ge 1$ with fixed basis $v_1, \dots, v_n$, and let $T \in \mathcal{L}(V)$ be an invertible linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]], [[Chapter 4 - Invertibility and Isomorphisms]]). Taking $V = \mathbb{F}^2$ with the standard basis ([[Proof of Algebraic Properties of Fn]]) and $T(x_1, x_2) := (x_1 + x_2, 2x_2)$—for which $T^{-1}(x_1, x_2) = (x_1 - \frac{1}{2}x_2, \frac{1}{2}x_2)$ and $\mathcal{M}(T^{-1}) = \begin{pmatrix} 1_{\mathbb{F}} & -\frac{1}{2} \\ 0_{\mathbb{F}} & \frac{1}{2} \end{pmatrix} = \left(\begin{pmatrix} 1_{\mathbb{F}} & 1_{\mathbb{F}} \\ 0_{\mathbb{F}} & 2 \end{pmatrix}\right)^{-1} = (\mathcal{M}(T))^{-1}$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously. (Note that at the degenerate boundary $n = 0$, $V = \{0_V\}$, $T = T^{-1} = I_{\{0_V\}}$, and $\mathcal{M}(T^{-1})$ and $(\mathcal{M}(T))^{-1}$ are both the unique empty $0$-by-$0$ matrix.)

---
### Inversion via Matrix Multiplication of Compositions
Write $\mathcal{M}(S) := \mathcal{M}(S, (v_1, \dots, v_n))$ for every $S \in \mathcal{L}(V)$ ([[Chapter 4 - Invertibility and Isomorphisms]]). By [[Proof of Uniqueness and Algebraic Laws of Operator Inverses]], $T$ possesses a unique inverse $T^{-1} \in \mathcal{L}(V)$ satisfying:
$$
\begin{gather}
T T^{-1} = I_V \qquad \text{and} \qquad T^{-1} T = I_V \tag{1}
\end{gather}
$$
Because $I_V v_k = v_k = \sum_{j=1}^n (I_n)_{j, k} v_j$ for each $k \in \{1, \dots, n\}$, [[Proof of the Unique Representation Criterion for a Basis]] yields $\mathcal{M}(I_V) = I_n$, where $I_n \in \mathbb{F}^{n, n}$ is the $n$-by-$n$ identity matrix ([[Chapter 4 - Invertibility and Isomorphisms]]).

Applying [[Proof of Matrix of a Product of Linear Maps]] (with all three spaces equal to $V$ and the same basis $v_1, \dots, v_n$ throughout) to both equations in step 1 produces:
$$
\begin{align}
\mathcal{M}(T)\mathcal{M}(T^{-1}) &= \mathcal{M}(T T^{-1}) = \mathcal{M}(I_V) = I_n \tag{2} \\[2mm]
\mathcal{M}(T^{-1})\mathcal{M}(T) &= \mathcal{M}(T^{-1} T) = \mathcal{M}(I_V) = I_n \tag{3}
\end{align}
$$
Step 2 and step 3 verify that $\mathcal{M}(T) \in \mathbb{F}^{n, n}$ is invertible and that $\mathcal{M}(T^{-1}) \in \mathbb{F}^{n, n}$ is an inverse of $\mathcal{M}(T)$ ([[Chapter 4 - Invertibility and Isomorphisms]]). By uniqueness of the matrix inverse (Proposition 1 of [[Proof of Algebraic Laws and One-Sided Invertibility of Square Matrices]]), $\mathcal{M}(T^{-1}) = (\mathcal{M}(T))^{-1}$.
$$\textbf{Q.E.D.}$$