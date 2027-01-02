---
dg-publish: true
---
Let $\mathbb{F} \in \{\mathbb{R}, \mathbb{C}\}$ denote the [[Chapter 1 - Formal Vector Fields|scalar field]], and let $V$ be a finite-dimensional nonzero vector space over $\mathbb{F}$ with [[Chapter 3 - Dimension|dimension]] $n := \dim V \ge 1$. Let $(e_1, \dots, e_n)$ be a [[Chapter 2 - Bases|basis]] of $V$. Recall that $\mathbb{F}^{n,n}$ denotes the [[Chapter 3 - Matrices|vector space of $n$-by-$n$ matrices]] with entries in $\mathbb{F}$, and $\dim \mathbb{F}^{n,n} = n^2$. By the [[Proof of Vector Space Structure of Bilinear Forms and Linear-Bilinear Triviality|vector space structure of bilinear forms]], $V^{(2)}$ is a vector space over $\mathbb{F}$.

Define $\Phi : V^{(2)} \to \mathbb{F}^{n,n}$ by $\Phi(\beta) := \mathcal{M}(\beta)$, where $\mathcal{M}(\beta)_{j,k} := \beta(e_j, e_k)$ for all $j, k \in \{1, \dots, n\}$. Conversely, for each $A \in \mathbb{F}^{n,n}$, define $\beta_A : V \times V \to \mathbb{F}$ by
$$
\beta_A\!\left(\sum_{j=1}^n x_j e_j, \sum_{k=1}^n y_k e_k\right) := \sum_{k=1}^n \sum_{j=1}^n A_{j,k} x_j y_k
$$
for all $x_1, \dots, x_n, y_1, \dots, y_n \in \mathbb{F}$; this map is well-defined because every vector in $V$ has a [[Chapter 2 - Bases|unique coordinate representation]] with respect to the basis $(e_1, \dots, e_n)$.

Taking $n = 2$, $V = \mathbb{F}^2$ with standard basis $(e_1, e_2)$, and $A = \begin{pmatrix} 1 & 2 \\ 0 & -3 \end{pmatrix} \in \mathbb{F}^{2,2}$ supplies an explicit **Non-Vacuity Witness**: $\beta_A((x_1, x_2), (y_1, y_2)) = x_1 y_1 + 2x_1 y_2 - 3x_2 y_2$ lies in $(\mathbb{F}^2)^{(2)}$, $\mathcal{M}(\beta_A) = A$, and $\dim (\mathbb{F}^2)^{(2)} = 2^2 = 4$.

---
### Well-Definedness and Linearity of $A \mapsto \beta_A$ and $\beta \mapsto \mathcal{M}(\beta)$
First, verify that $\beta_A \in V^{(2)}$ for every $A \in \mathbb{F}^{n,n}$. Fix $A \in \mathbb{F}^{n,n}$ and $u = \sum_{j=1}^n x_j e_j \in V$. For any $v = \sum_{k=1}^n y_k e_k \in V$, $w = \sum_{k=1}^n z_k e_k \in V$, and $\lambda \in \mathbb{F}$,
$$
\begin{aligned}
\beta_A(u, v + \lambda w) &= \beta_A\!\left(\sum_{j=1}^n x_j e_j, \sum_{k=1}^n (y_k + \lambda z_k) e_k\right) \\
&= \sum_{k=1}^n \sum_{j=1}^n A_{j,k} x_j (y_k + \lambda z_k) \\
&= \sum_{k=1}^n \sum_{j=1}^n A_{j,k} x_j y_k + \lambda \sum_{k=1}^n \sum_{j=1}^n A_{j,k} x_j z_k \\
&= \beta_A(u, v) + \lambda \beta_A(u, w),
\end{aligned}
$$
so $v \mapsto \beta_A(u, v)$ is a linear functional on $V$. By the same calculation in the first slot, for $v = \sum_{j=1}^n y_j e_j$, $w = \sum_{j=1}^n z_j e_j$, $u = \sum_{k=1}^n x_k e_k \in V$, and $\lambda \in \mathbb{F}$,
$$
\beta_A(v + \lambda w, u) = \sum_{k=1}^n \sum_{j=1}^n A_{j,k} (y_j + \lambda z_j) x_k = \beta_A(v, u) + \lambda \beta_A(w, u),
$$
so $v \mapsto \beta_A(v, u)$ is also a linear functional on $V$. Hence $\beta_A \in V^{(2)}$, and the map $\Psi : \mathbb{F}^{n,n} \to V^{(2)}$ given by $\Psi(A) := \beta_A$ is well-defined.

Next, verify that $\Phi$ and $\Psi$ are linear maps:
- For $\alpha, \beta \in V^{(2)}$, $\lambda \in \mathbb{F}$, and $j, k \in \{1, \dots, n\}$,
  $$
  \mathcal{M}(\alpha + \lambda \beta)_{j,k} = (\alpha + \lambda \beta)(e_j, e_k) = \alpha(e_j, e_k) + \lambda \beta(e_j, e_k) = \bigl(\mathcal{M}(\alpha) + \lambda \mathcal{M}(\beta)\bigr)_{j,k},
  $$
  so $\Phi(\alpha + \lambda \beta) = \Phi(\alpha) + \lambda \Phi(\beta)$.
- For $A, B \in \mathbb{F}^{n,n}$, $\lambda \in \mathbb{F}$, and $u = \sum_{j=1}^n x_j e_j$, $v = \sum_{k=1}^n y_k e_k \in V$,
  $$
  \beta_{A + \lambda B}(u, v) = \sum_{k=1}^n \sum_{j=1}^n (A_{j,k} + \lambda B_{j,k}) x_j y_k = \beta_A(u, v) + \lambda \beta_B(u, v) = (\beta_A + \lambda \beta_B)(u, v),
  $$
  so $\Psi(A + \lambda B) = \Psi(A) + \lambda \Psi(B)$.

---
### Mutual Inverses and Dimension
Verify that $\Phi \circ \Psi = I_{\mathbb{F}^{n,n}}$ and $\Psi \circ \Phi = I_{V^{(2)}}$:
1. Let $A \in \mathbb{F}^{n,n}$. For any $j, k \in \{1, \dots, n\}$, writing $e_j = \sum_{r=1}^n \delta_{r,j} e_r$ and $e_k = \sum_{s=1}^n \delta_{s,k} e_s$ (where $\delta_{r,j} = 1$ if $r = j$ and $0$ otherwise),
   $$
   \bigl(\Phi(\Psi(A))\bigr)_{j,k} = \mathcal{M}(\beta_A)_{j,k} = \beta_A(e_j, e_k) = \sum_{s=1}^n \sum_{r=1}^n A_{r,s} \delta_{r,j} \delta_{s,k} = A_{j,k}.
   $$
   Thus $\Phi(\Psi(A)) = \mathcal{M}(\beta_A) = A$.

2. Let $\beta \in V^{(2)}$. For any $u = \sum_{j=1}^n x_j e_j$ and $v = \sum_{k=1}^n y_k e_k$ in $V$, linearity of $\beta$ in the first slot followed by linearity of $\beta$ in the second slot yields
   $$
   \begin{aligned}
   \beta(u, v) &= \beta\!\left(\sum_{j=1}^n x_j e_j, v\right) \\
   &= \sum_{j=1}^n x_j \beta(e_j, v) \\
   &= \sum_{j=1}^n x_j \beta\!\left(e_j, \sum_{k=1}^n y_k e_k\right) \\
   &= \sum_{k=1}^n \sum_{j=1}^n \beta(e_j, e_k) x_j y_k \\
   &= \sum_{k=1}^n \sum_{j=1}^n \mathcal{M}(\beta)_{j,k} x_j y_k \\
   &= \beta_{\mathcal{M}(\beta)}(u, v) = \bigl(\Psi(\Phi(\beta))\bigr)(u, v).
   \end{aligned}
   $$
   Thus $\Psi(\Phi(\beta)) = \beta_{\mathcal{M}(\beta)} = \beta$.

Because $\Phi$ and $\Psi$ are linear maps that are mutual inverses, both $\beta \mapsto \mathcal{M}(\beta)$ and $A \mapsto \beta_A$ are [[Chapter 4 - Invertibility and Isomorphisms|isomorphisms]] between $V^{(2)}$ and $\mathbb{F}^{n,n}$. By the [[Proof of Equivalence of Invertibility and Bijectivity for Linear Maps|equivalence of invertibility and bijectivity for linear maps]], $\Psi$ is both injective and surjective. By the [[Proof of Vector Space Structure and Dimension of Matrix Spaces|vector space structure and dimension of matrix spaces]], the $n^2$ standard matrix units $E_{j,k} \in \mathbb{F}^{n,n}$ ($1 \le j, k \le n$) form a basis of $\mathbb{F}^{n,n}$. Applying [[Proof of Image Preservation of Linear Independence and Spanning Lists|image preservation of linear independence and spanning lists]] to $\Psi$ shows that the $n^2$ bilinear forms $\Psi(E_{j,k}) = \beta_{E_{j,k}}$ ($1 \le j, k \le n$) are linearly independent in $V^{(2)}$ and span $\operatorname{range} \Psi = V^{(2)}$, forming a finite basis of $V^{(2)}$. Thus $V^{(2)}$ is finite-dimensional, and since [[Chapter 4 - Invertibility and Isomorphisms|isomorphic finite-dimensional vector spaces have equal dimension]],
$$
\dim V^{(2)} = \dim \mathbb{F}^{n,n} = n^2 = (\dim V)^2.
$$
$$
\textbf{Q.E.D.}
$$
