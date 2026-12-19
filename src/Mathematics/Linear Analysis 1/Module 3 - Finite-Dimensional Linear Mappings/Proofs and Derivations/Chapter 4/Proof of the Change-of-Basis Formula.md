---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the scalar field with additive identity $0_{\mathbb{F}}$ and multiplicative identity $1_{\mathbb{F}}$, let $V$ be a finite-dimensional vector space over $\mathbb{F}$ of dimension $n := \dim V \ge 1$, let $u_1, \dots, u_n$ and $v_1, \dots, v_n$ be bases of $V$, let $T \in \mathcal{L}(V)$ be a [[Chapter 1 - Vector Space of Linear Maps|linear operator]] on $V$, and set $A := \mathcal{M}(T, (u_1, \dots, u_n)) \in \mathbb{F}^{n, n}$, $B := \mathcal{M}(T, (v_1, \dots, v_n)) \in \mathbb{F}^{n, n}$, and $C := \mathcal{M}(I_V, (u_1, \dots, u_n), (v_1, \dots, v_n)) \in \mathbb{F}^{n, n}$ as the corresponding [[Chapter 3 - Matrices|matrix]] and [[Chapter 4 - Invertibility and Isomorphisms|change-of-basis]] representations. Taking the [[Proof of Algebraic Properties of Fn|coordinate space]] $V = \mathbb{F}^2$ over $\mathbb{F}$ with $T(x_1, x_2) := (x_1 + x_2, 2x_2)$, $u_1 = (1_{\mathbb{F}}, 0_{\mathbb{F}})$, $u_2 = (1_{\mathbb{F}}, 1_{\mathbb{F}})$, and the standard basis $v_1 = (1_{\mathbb{F}}, 0_{\mathbb{F}})$, $v_2 = (0_{\mathbb{F}}, 1_{\mathbb{F}})$—where $B = \begin{pmatrix} 1_{\mathbb{F}} & 1_{\mathbb{F}} \\ 0_{\mathbb{F}} & 2 \end{pmatrix}$, $C = \begin{pmatrix} 1_{\mathbb{F}} & 1_{\mathbb{F}} \\ 0_{\mathbb{F}} & 1_{\mathbb{F}} \end{pmatrix}$, $C^{-1} = \begin{pmatrix} 1_{\mathbb{F}} & -1_{\mathbb{F}} \\ 0_{\mathbb{F}} & 1_{\mathbb{F}} \end{pmatrix}$, and $A = \begin{pmatrix} 1_{\mathbb{F}} & 0_{\mathbb{F}} \\ 0_{\mathbb{F}} & 2 \end{pmatrix} = C^{-1} B C$—supplies an explicit non-degenerate witness satisfying all hypotheses simultaneously. (Note that at the degenerate boundary $n = 0$, $A$, $B$, and $C$ are all the unique empty $0$-by-$0$ matrix, so $A = C^{-1} B C$ holds vacuously.)

---
### Factorization Through the Mixed-Basis Matrix
The [[Proof of Invertibility of Change-of-Basis Matrices|change-of-basis matrix]] $C = \mathcal{M}(I_V, (u_1, \dots, u_n), (v_1, \dots, v_n))$ is invertible, and its unique inverse is:
$$
\begin{gather}
C^{-1} = \mathcal{M}\big(I_V, (v_1, \dots, v_n), (u_1, \dots, u_n)\big) \tag{1}
\end{gather}
$$
By [[Proof of Algebraic Properties of Products of Linear Maps|multiplicative identity properties of linear maps]], $I_V T = T = T I_V$. Applying the [[Proof of Matrix of a Product of Linear Maps|matrix of a product of linear maps]] to $T = I_V T$ with the basis triple $(u_1, \dots, u_n)$, $(v_1, \dots, v_n)$, $(u_1, \dots, u_n)$ and substituting step 1 yields:
$$
\begin{align}
A &= \mathcal{M}\big(I_V T, (u_1, \dots, u_n), (u_1, \dots, u_n)\big) \\[2mm]
&= \mathcal{M}\big(I_V, (v_1, \dots, v_n), (u_1, \dots, u_n)\big)\, \mathcal{M}\big(T, (u_1, \dots, u_n), (v_1, \dots, v_n)\big) \\[2mm]
&= C^{-1}\, \mathcal{M}\big(T, (u_1, \dots, u_n), (v_1, \dots, v_n)\big) \tag{2}
\end{align}
$$
Next, applying the [[Proof of Matrix of a Product of Linear Maps|matrix of a product of linear maps]] to $T = T I_V$ with the basis triple $(u_1, \dots, u_n)$, $(v_1, \dots, v_n)$, $(v_1, \dots, v_n)$ yields:
$$
\begin{align}
\mathcal{M}\big(T, (u_1, \dots, u_n), (v_1, \dots, v_n)\big) &= \mathcal{M}\big(T I_V, (u_1, \dots, u_n), (v_1, \dots, v_n)\big) \\[2mm]
&= \mathcal{M}\big(T, (v_1, \dots, v_n), (v_1, \dots, v_n)\big)\, \mathcal{M}\big(I_V, (u_1, \dots, u_n), (v_1, \dots, v_n)\big) \\[2mm]
&= B C \tag{3}
\end{align}
$$
Substituting step 3 into step 2 gives $A = C^{-1} (B C) = C^{-1} B C$ by [[Proof of Algebraic Properties of Matrix Multiplication|associativity of matrix multiplication]].
$$\textbf{Q.E.D.}$$