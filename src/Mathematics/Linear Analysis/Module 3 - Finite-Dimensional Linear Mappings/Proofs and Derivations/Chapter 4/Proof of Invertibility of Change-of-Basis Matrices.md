---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ of dimension $n := \dim V \ge 1$, let $u_1, \dots, u_n$ and $v_1, \dots, v_n$ be bases of $V$, and let $I_V \in \mathcal{L}(V)$ denote the [[Chapter 1 - Vector Space of Linear Maps|identity operator]] on $V$. Taking $V = \mathbb{F}^2$ [[Proof of Algebraic Properties of Fn|over $\mathbb{F}$]] with $u_1 = (1_{\mathbb{F}}, 0_{\mathbb{F}})$, $u_2 = (1_{\mathbb{F}}, 1_{\mathbb{F}})$ and the standard basis $v_1 = (1_{\mathbb{F}}, 0_{\mathbb{F}})$, $v_2 = (0_{\mathbb{F}}, 1_{\mathbb{F}})$—where $\mathcal{M}(I_V, (u_1, u_2), (v_1, v_2)) = \begin{pmatrix} 1_{\mathbb{F}} & 1_{\mathbb{F}} \\ 0_{\mathbb{F}} & 1_{\mathbb{F}} \end{pmatrix}$ and $\mathcal{M}(I_V, (v_1, v_2), (u_1, u_2)) = \begin{pmatrix} 1_{\mathbb{F}} & -1_{\mathbb{F}} \\ 0_{\mathbb{F}} & 1_{\mathbb{F}} \end{pmatrix}$ multiply to $I_2$ in both orders—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously. (Note that at the degenerate boundary $n = 0$, $V = \{0_V\}$ has the unique empty basis $()$, and the empty $0$-by-$0$ matrix is vacuously its own inverse.)

---
### Matrix of the Identity Operator with Equal Bases
Let $I_n \in \mathbb{F}^{n, n}$ denote the [[Chapter 4 - Invertibility and Isomorphisms|$n$-by-$n$ identity matrix]]. For each $k \in \{1, \dots, n\}$:
$$
\begin{gather}
I_V u_k = u_k = \sum_{j=1}^n (I_n)_{j, k} u_j \qquad \text{and} \qquad I_V v_k = v_k = \sum_{j=1}^n (I_n)_{j, k} v_j \tag{1}
\end{gather}
$$
Because $u_1, \dots, u_n$ and $v_1, \dots, v_n$ are bases of $V$, the [[Proof of the Unique Representation Criterion for a Basis|unique representation criterion for a basis]] applied to step 1 yields:
$$
\begin{gather}
\mathcal{M}\big(I_V, (u_1, \dots, u_n), (u_1, \dots, u_n)\big) = I_n \qquad \text{and} \qquad \mathcal{M}\big(I_V, (v_1, \dots, v_n), (v_1, \dots, v_n)\big) = I_n \tag{2}
\end{gather}
$$

---
### Multiplicative Inversion via Composition
Set $C := \mathcal{M}(I_V, (u_1, \dots, u_n), (v_1, \dots, v_n)) \in \mathbb{F}^{n, n}$ and $D := \mathcal{M}(I_V, (v_1, \dots, v_n), (u_1, \dots, u_n)) \in \mathbb{F}^{n, n}$ using the [[Chapter 3 - Matrices|matrix of a linear map]]. By the [[Proof of Algebraic Properties of Products of Linear Maps|multiplicative identity property of the identity operator]], $I_V I_V = I_V$. Applying the [[Proof of Matrix of a Product of Linear Maps|matrix of a product of linear maps]] to $I_V I_V = I_V$ with the basis triple $(u_1, \dots, u_n)$, $(v_1, \dots, v_n)$, $(u_1, \dots, u_n)$ and substituting step 2 yields:
$$
\begin{align}
D C &= \mathcal{M}\big(I_V, (v_1, \dots, v_n), (u_1, \dots, u_n)\big)\, \mathcal{M}\big(I_V, (u_1, \dots, u_n), (v_1, \dots, v_n)\big) \\[2mm]
&= \mathcal{M}\big(I_V I_V, (u_1, \dots, u_n), (u_1, \dots, u_n)\big) \\[2mm]
&= \mathcal{M}\big(I_V, (u_1, \dots, u_n), (u_1, \dots, u_n)\big) = I_n \tag{3}
\end{align}
$$
Repeating the exact same calculation with the roles of $(u_1, \dots, u_n)$ and $(v_1, \dots, v_n)$ interchanged (applying the [[Proof of Matrix of a Product of Linear Maps|matrix of a product of linear maps]] to the basis triple $(v_1, \dots, v_n)$, $(u_1, \dots, u_n)$, $(v_1, \dots, v_n)$ and substituting step 2) yields:
$$
\begin{align}
C D &= \mathcal{M}\big(I_V, (u_1, \dots, u_n), (v_1, \dots, v_n)\big)\, \mathcal{M}\big(I_V, (v_1, \dots, v_n), (u_1, \dots, u_n)\big) \\[2mm]
&= \mathcal{M}\big(I_V I_V, (v_1, \dots, v_n), (v_1, \dots, v_n)\big) \\[2mm]
&= \mathcal{M}\big(I_V, (v_1, \dots, v_n), (v_1, \dots, v_n)\big) = I_n \tag{4}
\end{align}
$$
Step 3 and step 4 verify that $CD = DC = I_n$. By the [[Chapter 4 - Invertibility and Isomorphisms|definition of matrix invertibility]] and the [[Proof of Algebraic Laws and One-Sided Invertibility of Square Matrices|uniqueness of the matrix inverse]], both $C$ and $D$ are invertible and each is the inverse of the other ($D = C^{-1}$ and $C = D^{-1}$).
$$\textbf{Q.E.D.}$$