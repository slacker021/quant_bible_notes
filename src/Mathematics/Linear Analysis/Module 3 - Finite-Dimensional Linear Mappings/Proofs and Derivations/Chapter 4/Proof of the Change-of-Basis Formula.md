---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ of dimension $n := \dim V \ge 1$, let $u_1, \dots, u_n$ and $v_1, \dots, v_n$ be bases of $V$, let $T \in \mathcal{L}(V)$ be a linear operator on $V$ ([[Chapter 1 - Vector Space of Linear Maps]]), and set $A := \mathcal{M}(T, (u_1, \dots, u_n)) \in \mathbb{F}^{n, n}$, $B := \mathcal{M}(T, (v_1, \dots, v_n)) \in \mathbb{F}^{n, n}$, and $C := \mathcal{M}(I_V, (u_1, \dots, u_n), (v_1, \dots, v_n)) \in \mathbb{F}^{n, n}$ ([[Chapter 3 - Matrices]], [[Chapter 4 - Invertibility and Isomorphisms]]). Taking $V = \mathbb{F}^2$ over $\mathbb{F}$ ([[Proof of Algebraic Properties of Fn]]) with $T(x_1, x_2) := (x_1 + x_2, 2x_2)$, $u_1 = (1_{\mathbb{F}}, 0_{\mathbb{F}})$, $u_2 = (1_{\mathbb{F}}, 1_{\mathbb{F}})$, and the standard basis $v_1 = (1_{\mathbb{F}}, 0_{\mathbb{F}})$, $v_2 = (0_{\mathbb{F}}, 1_{\mathbb{F}})$—where $B = \begin{pmatrix} 1_{\mathbb{F}} & 1_{\mathbb{F}} \\ 0_{\mathbb{F}} & 2 \end{pmatrix}$, $C = \begin{pmatrix} 1_{\mathbb{F}} & 1_{\mathbb{F}} \\ 0_{\mathbb{F}} & 1_{\mathbb{F}} \end{pmatrix}$, $C^{-1} = \begin{pmatrix} 1_{\mathbb{F}} & -1_{\mathbb{F}} \\ 0_{\mathbb{F}} & 1_{\mathbb{F}} \end{pmatrix}$, and $A = \begin{pmatrix} 1_{\mathbb{F}} & 0_{\mathbb{F}} \\ 0_{\mathbb{F}} & 2 \end{pmatrix} = C^{-1} B C$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously. (Note that at the degenerate boundary $n = 0$, $A$, $B$, and $C$ are all the unique empty $0$-by-$0$ matrix, so $A = C^{-1} B C$ holds vacuously.)

---
### Factorization Through the Mixed-Basis Matrix
By [[Proof of Invertibility of Change-of-Basis Matrices]], the change-of-basis matrix $C = \mathcal{M}(I_V, (u_1, \dots, u_n), (v_1, \dots, v_n))$ is invertible, and its unique inverse is:
$$
\begin{gather}
C^{-1} = \mathcal{M}\big(I_V, (v_1, \dots, v_n), (u_1, \dots, u_n)\big) \tag{1}
\end{gather}
$$
By Proposition 3 of [[Proof of Algebraic Properties of Products of Linear Maps]], $I_V T = T = T I_V$. Applying [[Proof of Matrix of a Product of Linear Maps]] to $T = I_V T$ with the basis triple $(u_1, \dots, u_n)$, $(v_1, \dots, v_n)$, $(u_1, \dots, u_n)$ and substituting step 1 yields:
$$
\begin{align}
A &= \mathcal{M}\big(I_V T, (u_1, \dots, u_n), (u_1, \dots, u_n)\big) \\[2mm]
&= \mathcal{M}\big(I_V, (v_1, \dots, v_n), (u_1, \dots, u_n)\big)\, \mathcal{M}\big(T, (u_1, \dots, u_n), (v_1, \dots, v_n)\big) \\[2mm]
&= C^{-1}\, \mathcal{M}\big(T, (u_1, \dots, u_n), (v_1, \dots, v_n)\big) \tag{2}
\end{align}
$$
Next, applying [[Proof of Matrix of a Product of Linear Maps]] to $T = T I_V$ with the basis triple $(u_1, \dots, u_n)$, $(v_1, \dots, v_n)$, $(v_1, \dots, v_n)$ yields:
$$
\begin{align}
\mathcal{M}\big(T, (u_1, \dots, u_n), (v_1, \dots, v_n)\big) &= \mathcal{M}\big(T I_V, (u_1, \dots, u_n), (v_1, \dots, v_n)\big) \\[2mm]
&= \mathcal{M}\big(T, (v_1, \dots, v_n), (v_1, \dots, v_n)\big)\, \mathcal{M}\big(I_V, (u_1, \dots, u_n), (v_1, \dots, v_n)\big) \\[2mm]
&= B C \tag{3}
\end{align}
$$
Substituting step 3 into step 2 gives $A = C^{-1} (B C) = C^{-1} B C$ (by associativity of matrix multiplication, Proposition 2 of [[Proof of Algebraic Properties of Matrix Multiplication]]).
$$\textbf{Q.E.D.}$$